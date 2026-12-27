import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s28141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 127550597431364) (lf 57349)) (node (lf 105563922071696) (lf 927847081589604376) (lf 105563922071696) (lf 105563922071696)) (node (lf 15570878600) (lf 1004418175557320724) (lf 15570878600) (lf 15570878600)) (node (lf 13724936103172250681444) (lf 76971183210508) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731907719) (lf 927848736091652124) (lf 9731907719) (lf 9731907719)) (node (lf 15772115115) (lf 927837192024866862) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248672278) (lf 122606955561002) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606779068) (lf 81369229721620) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2214731785) (lf 981891934036115520) (lf 2214731785) (lf 2214731785)) (node (lf 12685090965) (lf 7600923349557583544374) (lf 12685090965) (lf 12685090965)) (node (lf 1990891) (lf 120959097602116) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 945846087204864036) (lf 3424537) (lf 3424537))) (node (node (lf 12550643867) (lf 6862972500923845558288) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 1004384089891045384) (lf 68723570860061) (lf 68723570860061)) (node (lf 13429788193594314408036) (lf 738665111048454152) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293511) (lf 1098976173398458418) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 13087211555) (lf 1204359) (lf 1204359)) (node (lf 1351813) (lf 1135039055815114776) (lf 1351813) (lf 1351813)) (node (lf 1802380) (lf 860290893927120932) (lf 1802380) (lf 1802380)) (node (lf 7986798647) (lf 7305649324896429572116) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403029131) (lf 107215269986368) (lf 10403029131) (lf 10403029131)) (node (lf 3154468879) (lf 102265856655418) (lf 3154468879) (lf 3154468879)) (node (lf 8191345281055680184474) (lf 1004411580500721714) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 6789149506826970382372) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 13087014998) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 1135009369001230394) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852564517) (lf 108864469827654) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 846767993974652966) (lf 3162407) (lf 3162407))) (node (node (lf 33537319477261) (lf 864770299735310352) (lf 33537319477261) (lf 33537319477261)) (node (lf 2072765) (lf 105012488142856) (lf 2072765) (lf 2072765)) (node (lf 16175194319) (lf 8560117987306438590472) (lf 16175194319) (lf 16175194319)) (node (lf 3490135) (lf 9002857885863061717048) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 927820693310300176) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 7600842270470639566876) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 1044957720103157796) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255266875) (lf 765693305077186580) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731940491) (lf 138551552704636) (lf 9731940491) (lf 9731940491)) (node (lf 7583834159) (lf 1135026964140097626) (lf 7583834159) (lf 7583834159)) (node (lf 1810589) (lf 945860937456959544) (lf 1810589) (lf 1810589)) (node (lf 17249050817) (lf 801730898994544676) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537312403) (lf 92368640606224) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 981897976518230094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638257831) (lf 122609640243282) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 828755794488393770) (lf 3195187) (lf 3195187))) (node (node (lf 270359) (lf 783712100156669976) (lf 270359) (lf 270359)) (node (lf 869299194305118368) (lf 105012756250636) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 70926084186193) (lf 74774039003144) (lf 70926084186193) (lf 70926084186193)) (node (lf 3539297) (lf 103359462277180) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79187223900077411688054791) (lf 107214866432024) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 128104447385737) (lf 864776898415689756) (lf 128104447385737) (lf 128104447385737)) (node (lf 133605361344659) (lf 909832139229970470) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926889558125) (lf 6936804515414115024916) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892722831) (lf 927848737836482614) (lf 13892722831) (lf 13892722831)) (node (lf 16308986035) (lf 864786791738638382) (lf 16308986035) (lf 16308986035)) (node (lf 876645) (lf 1044957721713770556) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 8117414159328276348964) (lf 3260681) (lf 3260681))) (node (node (lf 31337759301653) (lf 8043483056850111528976) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232307) (lf 1135039055815114848) (lf 67624059232307) (lf 67624059232307)) (node (lf 1080992019110461608) (lf 630578719186059272) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277117) (lf 9003056036550084984874) (lf 3277117) (lf 3277117))) (node (node (lf 1826959) (lf 11275075608) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 860280997248581652) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986896979) (lf 8560027917512914272268) (lf 7986896979) (lf 7986896979)) (node (lf 3342701) (lf 108857020432452) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 548869) (lf 3416479) (lf 1098989367538090058) (lf 548869)) (node (lf 417827) (lf 1135012667535654936) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 1044957719029415956) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1675407239156768868) (lf 891789697402585100) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 11342585993) (lf 1080971123422527516) (lf 11342585993) (lf 11342585993)) (node (lf 8633913991695749628042) (lf 1135002774884286510) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 67626206978131) (lf 1004418177033715754) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138689183988937637950) (lf 1098959680724041748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 79724123619464) (lf 1080971125838446656) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443187349) (lf 1080963973643943990) (lf 16443187349) (lf 16443187349)) (node (lf 1990819) (lf 127550328922180) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 1098968476817162276) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 8855220860888101011472) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656265465884) (lf 1004396184519131144) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1639378441399517284) (lf 6789167505832317108232) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 1098976173398556722) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7158066364012550996100) (lf 878287698908119056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 837761900137103388) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028331806791) (lf 891817740586237988) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528440393833) (lf 8560027921910960783380) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11476885643) (lf 11275624544) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810447) (lf 1080969474960392256) (lf 61026049810447) (lf 61026049810447)) (node (lf 1810525) (lf 105015306715186) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 747687703466000420) (lf 2105473) (lf 2105473))) (node (node (lf 12013756563) (lf 119859854442586) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 1080969471202082880) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155989721252) (lf 1044946177043005514) (lf 134155989721252) (lf 134155989721252)) (node (lf 3309863) (lf 9002857875967457067046) (lf 3309863) (lf 3309863))) (node (node (lf 85835946946058649289785356) (lf 927820693847523344) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 1004384090159480844) (lf 532543) (lf 532543)) (node (lf 16040911055) (lf 7453331357280361742344) (lf 16040911055) (lf 16040911055)) (node (lf 3440987) (lf 990893079265837112) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 981891930814890000) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 783712105122873372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513262256791076880) (lf 1098983323445657636) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980599003) (lf 765693307761541140) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187981) (lf 864786790463569966) (lf 1187981) (lf 1187981)) (node (lf 167133284139054) (lf 131952670605424) (lf 167133284139054) (lf 167133284139054)) (node (lf 778331) (lf 105015709368376) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 6936804524210208047140) (lf 3187075) (lf 3187075))) (node (node (lf 1220741) (lf 864770297587499024) (lf 1220741) (lf 1220741)) (node (lf 66524816023607) (lf 9298239990318203011150) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076870068535266164902) (lf 122610311331932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326259) (lf 846770195682263082) (lf 3326259) (lf 3326259))) (node (node (lf 1319067) (lf 927827290380009496) (lf 1319067) (lf 1319067)) (node (lf 1153027620231119008) (lf 1004418175020449804) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8657969233) (lf 9003056017858387312648) (lf 8657969233) (lf 8657969233)) (node (lf 3342691) (lf 1098981670956597308) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355786375) (lf 13086933016) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 8855364982673246896156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728661) (lf 1004418176765280294) (lf 1728661) (lf 1728661)) (node (lf 68727329366077) (lf 7748461254658811691028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892706439) (lf 1080963977066709046) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 9298023799943902789678) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942187) (lf 122608163848252) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 909817289648930852) (lf 3195149) (lf 3195149))) (node (node (lf 10330320810210796666888) (lf 783718703803252752) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550600218) (lf 105014367084580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742795) (lf 6051198663690790535176) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 9002839868166017318962) (lf 3440961) (lf 3440961))) (node (node (lf 2214830097) (lf 837765192095219736) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 860288693830090772) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577896691) (lf 801717704049704972) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 111056043720772) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 1098999263142838352) (lf 155659)) (node (lf 1466531) (lf 119853210615832) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 860278799299035172) (lf 15772377291) (lf 15772377291)) (node (lf 2072821) (lf 1098955282677628940) (lf 2072821) (lf 2072821))) (node (node (lf 2885787659) (lf 95668787241006) (lf 2885787659) (lf 2885787659)) (node (lf 12684927117) (lf 100066833121334) (lf 12684927117) (lf 12684927117)) (node (lf 67626072694811) (lf 105014769844266) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105567) (lf 8117477200926966628372) (lf 2105567) (lf 2105567))) (node (node (lf 1204243) (lf 113260637192270) (lf 1204243) (lf 1204243)) (node (lf 16443023509) (lf 1080963974181027894) (lf 16443023509) (lf 16443023509)) (node (lf 7315726437) (lf 134153237332036) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 9003056033251550101540) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 8855256889685120040976) (lf 1286173) (lf 1286173)) (node (lf 1548475) (lf 846751500964691976) (lf 1548475) (lf 1548475)) (node (lf 7584211047) (lf 801715505026449416) (lf 7584211047) (lf 7584211047)) (node (lf 3244369) (lf 1098976173398786098) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 783715955024183312) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 981877088213221404) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 61028197556239) (lf 105014366961700) (lf 61028197556239) (lf 61028197556239)) (node (lf 113643749955258445950943288) (lf 6789149498030877360148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1155085) (lf 131952670539843) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 113260972736590) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 860290895269298232) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 765702101170208804) (lf 8658067521) (lf 8658067521))) (node (node (lf 1220629) (lf 131952334995552) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1135012667535917120) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047274567) (lf 122610311200848) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 1044926379994939430) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 1080943082923016208) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 1004393985764278284) (lf 1581247) (lf 1581247)) (node (lf 1974385) (lf 8560136001704948105224) (lf 1974385) (lf 1974385)) (node (lf 3277149) (lf 1044936275599687736) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1006706695) (lf 1080971122617221136) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335525) (lf 9297978754052024352796) (lf 101716168335525) (lf 101716168335525)) (node (lf 63228026216531) (lf 860285396503117862) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250171) (lf 801722102096216084) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973575) (lf 981891932828155950) (lf 1140973575) (lf 1140973575)) (node (lf 63225878470707) (lf 7084369475098456277038) (lf 63225878470707) (lf 63225878470707)) (node (lf 1827023) (lf 105015977476156) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 7748461263454904713252) (lf 3285391) (lf 3285391))) (node (node (lf 3691192343) (lf 1080943082922508304) (lf 3691192343) (lf 3691192343)) (node (lf 12953526455) (lf 8053850198) (lf 12953526455) (lf 12953526455)) (node (lf 13282196226605860044900) (lf 1099005865245966440) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522871) (lf 93463857627178) (lf 3522871) (lf 3522871))) (node (node (lf 1826977) (lf 85769960259608) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 105012756578316) (lf 614467) (lf 614467)) (node (lf 16175186152) (lf 6789068428839538032652) (lf 16175186152) (lf 16175186152)) (node (lf 3260777) (lf 1044938474622943292) (lf 3260777) (lf 3260777)))) (node (node (node (lf 7305658333200028598407) (lf 131954482479128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 85769960816668) (lf 32438747488267) (lf 32438747488267)) (node (lf 2007261) (lf 122606687453222) (lf 2007261) (lf 2007261)) (node (lf 114852675792889672658288700) (lf 7305757411287486660628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9346855575561) (lf 927848738104918074) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443187379) (lf 1080959575597514798) (lf 16443187379) (lf 16443187379)) (node (lf 1925349) (lf 122608834625604) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 90167201792036) (lf 3178773) (lf 3178773))) (node (node (lf 10330428900450345582600) (lf 927833891879370768) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7010609527555859234970) (lf 122608163479612) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7181262891) (lf 666607516205088776) (lf 7181262891) (lf 7181262891)) (node (lf 3178821) (lf 8560136024794692288562) (lf 3178821) (lf 3178821))) (node (node (lf 4362346521) (lf 1135002771930857496) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 1004406080929234964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880243) (lf 6936804511016068513804) (lf 16577880243) (lf 16577880243)) (node (lf 3309941) (lf 115454224498756) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1044956067077619804) (lf 1204357)) (node (lf 1315106069256880132) (lf 131948912312344) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1802442) (lf 860285396368900132) (lf 1802442) (lf 1802442)) (node (lf 8121147495) (lf 6272631656766815633428) (lf 8121147495) (lf 8121147495))) (node (node (lf 2885902347) (lf 107214867333178) (lf 2885902347) (lf 2885902347)) (node (lf 103365502861452) (lf 1135007172930797622) (lf 103365502861452) (lf 103365502861452)) (node (lf 138003542139083) (lf 1004403883919212594) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))) (node (node (lf 5570207763) (lf 1080977173353726030) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476094877844) (lf 8855301948771138011194) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7852630117) (lf 122608834707526) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 801732000385220646) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569883) (lf 837748703581650960) (lf 51131384569883) (lf 51131384569883)) (node (lf 16980123837) (lf 1004411577682149384) (lf 16980123837) (lf 16980123837)) (node (lf 7449731119) (lf 828737102790721544) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 846777890384609336) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630618117) (lf 837759150552727568) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 1134999475544096796) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770998050958) (lf 990896932388569124) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615731) (lf 9002758786880050085908) (lf 8389615731) (lf 8389615731))) (node (node (lf 1206980094371930122) (lf 11275272259) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1071961176664260750) (lf 11275075670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810651) (lf 1004411580903374904) (lf 1810651) (lf 1810651)) (node (lf 8657969249) (lf 8560054952304818077732) (lf 8657969249) (lf 8657969249))) (node (node (lf 1243008891927830546) (lf 131954482544752) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 135801968320663) (lf 981897974504931406) (lf 135801968320663) (lf 135801968320663)) (node (lf 6912794663) (lf 14966161488) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 891803992932794406) (lf 3211569) (lf 3211569))) (node (node (lf 8117288054694580748428) (lf 1080943083460100112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 860288693293219852) (lf 1581121) (lf 1581121)) (node (lf 7584211049) (lf 74772159954952) (lf 7584211049) (lf 7584211049)) (node (lf 3440993) (lf 9003002001051137835064) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617368583) (lf 107212852920344) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160359) (lf 837755300651417628) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668770955282) (lf 860290894061338662) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727732084829) (lf 8117369114535909539860) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3154239495) (lf 107214061633582) (lf 3154239495) (lf 3154239495)) (node (lf 12550856883) (lf 7084387489496965791790) (lf 12550856883) (lf 12550856883)) (node (lf 12987084341976450695200) (lf 122608163618876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 846766894463025188) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 6420169578360718196752) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 1080983765390327898) (lf 105565532897448) (lf 105565532897448)) (node (lf 15638257833) (lf 5460866824533992112136) (lf 15638257833) (lf 15638257833)) (node (lf 3440955) (lf 1044928579018293290) (lf 3440955) (lf 3440955))) (node (node (lf 1826971) (lf 102265856147480) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 860277698713649172) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 666609717912698892) (lf 1990771) (lf 1990771)) (node (lf 3195245) (lf 990895279363031100) (lf 3195245) (lf 3195245)))) (node (node (node (lf 9739988966106397196292) (lf 878297595318222876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550791339) (lf 1134992876326813724) (lf 12550791339) (lf 12550791339)) (node (lf 134155184259220) (lf 860288695306485802) (lf 134155184259220) (lf 134155184259220)) (node (lf 141304224719037) (lf 8117414150532183326740) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5435957263) (lf 107214866939962) (lf 5435957263) (lf 5435957263)) (node (lf 12013838485) (lf 9298239972726016966702) (lf 12013838485) (lf 12013838485)) (node (lf 1925351) (lf 12818448452) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 891802893421166628) (lf 3293461) (lf 3293461))) (node (node (lf 3959644179) (lf 1080956279210246160) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 127558314950719) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250155) (lf 6936714436824497684488) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 97861904138290) (lf 3293509) (lf 3293509))) (node (node (lf 6510092321) (lf 1135007169977434136) (lf 6510092321) (lf 6510092321)) (node (lf 1908935) (lf 1004411578487455764) (lf 1908935) (lf 1908935)) (node (lf 2007157) (lf 846753701128798220) (lf 2007157) (lf 2007157)) (node (lf 3424633) (lf 134148203872324) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 1099005860212703300) (lf 90117)) (node (lf 303139) (lf 981890277923356696) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 990873288056496148) (lf 1663051) (lf 1663051)) (node (lf 1675407239156768882) (lf 1044912086343778316) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 11342520455) (lf 107212853395484) (lf 11342520455) (lf 11342520455)) (node (lf 15771984011) (lf 95668786692142) (lf 15771984011) (lf 15771984011)) (node (lf 12618104422856248573974) (lf 891817740988891178) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1139548161054572732) (lf 990873288056537108) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5435957257) (lf 105564055797824) (lf 5435957257) (lf 5435957257)) (node (lf 16443220153) (lf 864791190456238134) (lf 16443220153) (lf 16443220153)) (node (lf 1925315) (lf 122610311200836) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 990882084149657636) (lf 3490073) (lf 3490073))) (node (node (lf 14698127515) (lf 7084333429808762830864) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 860277697908342792) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429788193594314408036) (lf 8117306057544056471560) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 9002902918560800620594) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 138551552344099) (lf 1597575) (lf 1597575)) (node (lf 1876133) (lf 138546787581976) (lf 1876133) (lf 1876133)) (node (lf 1695823) (lf 1004406082002976804) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 7453223277486374420500) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 113262785265742) (lf 11476770955) (lf 11476770955)) (node (lf 7449468971) (lf 1135009371954053178) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675162) (lf 122607492530226) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 6936723459416915230756) (lf 1958079) (lf 1958079))) (node (node (lf 12013707411) (lf 131954482479190) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 927847082797678656) (lf 31339772796951) (lf 31339772796951)) (node (lf 6778560549) (lf 122608834936902) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 7305757421183091310630) (lf 3211559) (lf 3211559))) (node (node (lf 33537050976269) (lf 8855301925681393827856) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 122604674187272) (lf 16980091037) (lf 16980091037)) (node (lf 16175194287) (lf 828737105475076104) (lf 16175194287) (lf 16175194287)) (node (lf 3539287) (lf 891813885987291192) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10000343173) (lf 927831143100301328) (lf 10000343173) (lf 10000343173)) (node (lf 127005338427527) (lf 8043564128240474112028) (lf 127005338427527) (lf 127005338427527)) (node (lf 62127843434513) (lf 90167201751076) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255135803) (lf 7453250299084138692628) (lf 8255135803) (lf 8255135803))) (node (node (lf 1155211) (lf 878301994572759086) (lf 1155211) (lf 1155211)) (node (lf 7583686673) (lf 131952670539872) (lf 7583686673) (lf 7583686673)) (node (lf 16980353181) (lf 1004418177973239864) (lf 16980353181) (lf 16980353181)) (node (lf 17248952513) (lf 8560090981101837107236) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220755) (lf 783705503086870544) (lf 1220755) (lf 1220755)) (node (lf 9076653868811560468630) (lf 113257751511118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911015) (lf 1098993770618060882) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 828755795293700138) (lf 3227955) (lf 3227955))) (node (node (lf 221199) (lf 819740897712504856) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 122604942295052) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657969261) (lf 1098953083654275080) (lf 8657969261) (lf 8657969261)) (node (lf 3162467) (lf 990895278289092668) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597689991) (lf 105564055535640) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 9298023790048298139676) (lf 128105521160329) (lf 128105521160329)) (node (lf 1089990970752647314) (lf 1004413778718703654) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926889558077) (lf 828743699860488212) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 11745222795) (lf 107214598225974) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 864786792409727022) (lf 16308920467) (lf 16308920467)) (node (lf 942181) (lf 103361341284412) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 8560136017098110894116) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301641) (lf 702640713149677584) (lf 31337759301641) (lf 31337759301641)) (node (lf 32439015923739) (lf 138546787582048) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925227) (lf 630578719991365640) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 1098971775352274986) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 131952670539800) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 1004396185324437524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255332435) (lf 738667311950757900) (lf 8255332435) (lf 8255332435)) (node (lf 3211631) (lf 990900775847247940) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 90119) (lf 3506557) (lf 9003056054142271029322) (lf 90119)) (node (lf 1351843) (lf 113256140750872) (lf 1351843) (lf 1351843)) (node (lf 14698537163) (lf 105013293449236) (lf 14698537163) (lf 14698537163)) (node (lf 16980549875) (lf 945832893065330700) (lf 16980549875) (lf 16980549875))) (node (node (lf 756683911430455428) (lf 107212853674012) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12684976293) (lf 837769597523804214) (lf 12684976293) (lf 12684976293)) (node (lf 51133398278171) (lf 1004423674591936554) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 8117459186528457113620) (lf 2105595) (lf 2105595))) (node (node (lf 87970662170764) (lf 105564055994432) (lf 87970662170764) (lf 87970662170764)) (node (lf 12684927125) (lf 9298140897932261146678) (lf 12684927125) (lf 12684927125)) (node (lf 1597603) (lf 127558314950724) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 8560280132286187012132) (lf 3522845) (lf 3522845))) (node (node (lf 14698111115) (lf 783705508053106704) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 1004400582565707784) (lf 12953559227) (lf 12953559227)) (node (lf 1639378441600868452) (lf 765686708007419912) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359055) (lf 945853785531105330) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 92369916657680) (lf 1089541) (lf 1089541)) (node (lf 56628003266567) (lf 864783497901375516) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535523106831) (lf 1004411579561197604) (lf 44535523106831) (lf 44535523106831)) (node (lf 70926621122665) (lf 738671709997269012) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624369291) (lf 13087604832) (lf 13624369291) (lf 13624369291)) (node (lf 61026049777679) (lf 105564391538752) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725987057755) (lf 97863783407666) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 8560036937906308562980) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161240211) (lf 119859854639194) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 9298140903429819285568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892455) (lf 1044957722653294666) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 891803990382641190) (lf 3326247) (lf 3326247))) (node (node (lf 85837127537679366701088780) (lf 927820694518611984) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 860277698176778252) (lf 516155) (lf 516155)) (node (lf 16040911023) (lf 846751502105542664) (lf 16040911023) (lf 16040911023)) (node (lf 3490139) (lf 1044936275599589432) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 89619862126608) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 7084369465202851627036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271052884099088) (lf 1099000915631702052) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980598971) (lf 9002776801278559600660) (lf 16980598971) (lf 16980598971))) (node (node (lf 1155205) (lf 878307492130979886) (lf 1155205) (lf 1155205)) (node (lf 167133283991568) (lf 1135039058768003184) (lf 167133283991568) (lf 167133283991568)) (node (lf 778327) (lf 122607895412792) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 828752495953510436) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 927820693310210064) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 119853210615894) (lf 66524279136281) (lf 66524279136281)) (node (lf 1908841) (lf 1099000919389798492) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 9002857878166480322602) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 981870486713761816) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 1004423672578670604) (lf 1597507) (lf 1597507)) (node (lf 111225898279995991999184976) (lf 1098953083654602760) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3178857) (lf 909830484191166524) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 119859854393368) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 8855419025868775440412) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443482323) (lf 1004423674323501094) (lf 16443482323) (lf 16443482323)) (node (lf 68727329235005) (lf 8560117993903508357140) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892968591) (lf 107214598504502) (lf 13892968591) (lf 13892968591)) (node (lf 12685090995) (lf 8855364992568851546158) (lf 12685090995) (lf 12685090995)) (node (lf 876579) (lf 1098983325056270396) (lf 876579) (lf 876579)) (node (lf 3260685) (lf 90165322743844) (lf 3260685) (lf 3260685))) (node (node (lf 10330428900450345598996) (lf 819747500822282256) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648939) (lf 122606687084582) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315742763) (lf 6567707497755597504520) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 846774591044419634) (lf 3506497) (lf 3506497))) (node (node (lf 4362346525) (lf 864786790262095896) (lf 4362346525) (lf 4362346525)) (node (lf 56630687883271) (lf 1004403881905946644) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846332147) (lf 801717704855011340) (lf 16846332147) (lf 16846332147)) (node (lf 3178869) (lf 1044946171204288580) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 127550597431376) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1080983764853276696) (lf 1351717) (lf 1351717)) (node (lf 15772246155) (lf 1004393987374891044) (lf 15772246155) (lf 15772246155)) (node (lf 2007269) (lf 9003056020057410568204) (lf 2007269) (lf 2007269))) (node (node (lf 5033271307) (lf 95668786454574) (lf 5033271307) (lf 5033271307)) (node (lf 12617859236) (lf 100066833203254) (lf 12617859236) (lf 12617859236)) (node (lf 104576584825608357357961242) (lf 122606955888682) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 1044916484390387732) (lf 2105535) (lf 2105535))) (node (node (lf 1543675923) (lf 113262784675918) (lf 1543675923) (lf 1543675923)) (node (lf 846777896962130068) (lf 9298239977124063477814) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 7852597349) (lf 134155384815684) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 1098968476817391652) (lf 3522847) (lf 3522847))) (node (node (lf 15944730714125) (lf 819734305072136208) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 1004406080123928584) (lf 12685107357) (lf 12685107357)) (node (lf 7584211023) (lf 801715507710803976) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 846777889579302968) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630585349) (lf 878297594512916496) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 92369446502428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100949364644900102929465358) (lf 122606553006116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872528070710259515448) (lf 6936723450620822208532) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15944059559947) (lf 131954482937968) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 1080977171541786702) (lf 131403384971407) (lf 131403384971407)) (node (lf 1567320846489067610) (lf 1004406083345154104) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658034801) (lf 7453250307880231714852) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944596496403) (lf 131954482479200) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 1080969471739166784) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274535) (lf 127556167467088) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 91266713419814) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 1080943082923098128) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 1004396184787566604) (lf 1564859) (lf 1564859)) (node (lf 62129856946281) (lf 846751503984590856) (lf 62129856946281) (lf 62129856946281)) (node (lf 3318163) (lf 101162318168120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 107212048367632) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 7084387479601361141788) (lf 92919941079177) (lf 92919941079177)) (node (lf 63228026183699) (lf 1004400584578973734) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846119099) (lf 7305712375291212873748) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154255887) (lf 107214061436974) (lf 3154255887) (lf 3154255887)) (node (lf 11289920815357227327522) (lf 819750796135940142) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 70925010313297) (lf 122608163520572) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293443) (lf 8117396144929766834212) (lf 3293443) (lf 3293443))) (node (node (lf 5838675991) (lf 79172890460176) (lf 5838675991) (lf 5838675991)) (node (lf 12416639145) (lf 131949449314390) (lf 12416639145) (lf 12416639145)) (node (lf 1621357445551800420) (lf 1099005867393450088) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211577) (lf 1044928579018194986) (lf 3211577) (lf 3211577))) (node (node (lf 1269911) (lf 1134992876326060056) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 122604942622732) (lf 680003) (lf 680003)) (node (lf 17181843694) (lf 6936642381429482881036) (lf 17181843694) (lf 17181843694)) (node (lf 3309929) (lf 103361341423676) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 13087211544) (lf 1122313) (lf 1122313)) (node (lf 10994736881380318601250) (lf 1134992876326617116) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1810581) (lf 1098983323579875366) (lf 1810581) (lf 1810581)) (node (lf 114852675792889672121417788) (lf 7453331363877431509012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1140973581) (lf 107214866661434) (lf 1140973581) (lf 1140973581)) (node (lf 12685041829) (lf 95665565466670) (lf 12685041829) (lf 12685041829)) (node (lf 1990885) (lf 111063492804676) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 1098968476817063972) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 92368641114128) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 12818571332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040943819) (lf 666607518889443336) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 846774593728774194) (lf 3195205) (lf 3195205))) (node (node (lf 6509830169) (lf 981884780365135896) (lf 6509830169) (lf 6509830169)) (node (lf 15503843527) (lf 105013293121556) (lf 15503843527) (lf 15503843527)) (node (lf 16846315699) (lf 828739301813977100) (lf 16846315699) (lf 16846315699)) (node (lf 3342709) (lf 120952453726276) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335429) (lf 107214061027363) (lf 9003056064037875679324) (lf 1335429)) (node (lf 1315106069256880132) (lf 8053850136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1654924) (lf 1004400584444756004) (lf 1654924) (lf 1654924)) (node (lf 8121147479) (lf 6789140490831622602772) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033385995) (lf 105564391079971) (lf 5033385995) (lf 5033385995)) (node (lf 12617810060) (lf 864793394311331898) (lf 12617810060) (lf 12617810060)) (node (lf 121510733373595) (lf 1004406082942500914) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056383) (lf 1044916484659019796) (lf 2056383) (lf 2056383))) (node (node (lf 5570256915) (lf 113262784872526) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675118133396) (lf 864793391090106426) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 7315693637) (lf 1004418178912763974) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 9002812839971183280166) (lf 3260709) (lf 3260709))) (node (node (lf 18143888187405) (lf 9297996761853464100880) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 122604673957896) (lf 12953559197) (lf 12953559197)) (node (lf 110620845065368920025317422) (lf 7453313342881852227592) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342675) (lf 7748479288848530505784) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483200005) (lf 878304191582781456) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 6715398554930970476572) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998018190) (lf 1004423674189283364) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615723) (lf 6567806583544469602324) (lf 8389615723) (lf 8389615723))) (node (node (lf 1206980094170578948) (lf 13087604856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176664227982) (lf 138549740404822) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353243) (lf 1004413779926663224) (lf 16980353243) (lf 16980353243)) (node (lf 8657969217) (lf 765702103854563364) (lf 8657969217) (lf 8657969217))) (node (node (lf 1243006692703223812) (lf 1135039060579942512) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 7010591510958326464662) (lf 113256140816462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16040927463) (lf 134155384815696) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 1098969576329019430) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939732) (lf 9298239956233342550032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362575929) (lf 1004403881369075724) (lf 4362575929) (lf 4362575929)) (node (lf 70926084186217) (lf 945830694041976840) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473761) (lf 1044936275868319800) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764852231) (lf 13087604760) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402121) (lf 8043645193033766928412) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309248211) (lf 1004406082137194534) (lf 16309248211) (lf 16309248211)) (node (lf 68727732084797) (lf 8560090972305744085012) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5301723143) (lf 1135014320159031342) (lf 5301723143) (lf 5301723143)) (node (lf 12282388627) (lf 837765194645454894) (lf 12282388627) (lf 12282388627)) (node (lf 106390194929471084095471648) (lf 945860937725395004) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408135) (lf 7305757420083579682852) (lf 3408135) (lf 3408135))) (node (node (lf 12282159239) (lf 6862891436130552741904) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 9298239996915272777818) (lf 1531963) (lf 1531963)) (node (lf 16175145189) (lf 6051162634893771505672) (lf 16175145189) (lf 16175145189)) (node (lf 3506491) (lf 93465736773674) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 105564391079960) (lf 1237135) (lf 1237135)) (node (lf 178127595151426) (lf 1004392886789505044) (lf 178127595151426) (lf 178127595151426)) (node (lf 8255348851) (lf 9002677717688710758412) (lf 8255348851) (lf 8255348851)) (node (lf 3244397) (lf 1044938474891575356) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188959098322862084) (lf 878301993364799516) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452171) (lf 819750800967778350) (lf 11745452171) (lf 11745452171)) (node (lf 65426781003847) (lf 1004403883382341674) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609606975708) (lf 8560136008302017871892) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1140957193) (lf 1135014320964337722) (lf 1140957193) (lf 1140957193)) (node (lf 16443138213) (lf 1135002771931463726) (lf 16443138213) (lf 16443138213)) (node (lf 1990887) (lf 14965932100) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 909817290051633188) (lf 3326229) (lf 3326229))) (node (node (lf 6107389979) (lf 92368641392656) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 860264503768612872) (lf 1548349) (lf 1548349)) (node (lf 15772246187) (lf 738665110243147784) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 990889780730953778) (lf 3342661) (lf 3342661))) (node (node (lf 10805813393) (lf 864793387331960856) (lf 10805813393) (lf 10805813393)) (node (lf 1630345) (lf 1004413777510744084) (lf 1630345) (lf 1630345)) (node (lf 68727597867123) (lf 846753703007846412) (lf 68727597867123) (lf 68727597867123)) (node (lf 3449251) (lf 1044956066809086020) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 134148204101700) (lf 155653)) (node (lf 319523) (lf 105559559241752) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 1004423673115541524) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1675405039932162148) (lf 76973062258700) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9731907717) (lf 981891931620196380) (lf 9731907717) (lf 9731907717)) (node (lf 102816082649227) (lf 1080959579355742254) (lf 102816082649227) (lf 102816082649227)) (node (lf 1794139) (lf 1004411579963850794) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 1044916484390289428) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 720655664502898824) (lf 107215269396544) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416491669) (lf 8855301946572114755638) (lf 12416491669) (lf 12416491669)) (node (lf 1925283) (lf 127550328700991) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 1044925280483409956) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 783705505771405328) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656265465914) (lf 1004392885984198664) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1639371844329750628) (lf 8560027915313891016712) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195211) (lf 990889780731052082) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 107212047581200) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 783718704608559132) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 105014366863396) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880247) (lf 738671708118220820) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 13087604822) (lf 13624254603) (lf 13624254603)) (node (lf 3154436111) (lf 927847087629516864) (lf 3154436111) (lf 3154436111)) (node (lf 9224371956933029609626) (lf 1004418177570586674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1827007) (lf 747687702660694052) (lf 1827007) (lf 1827007))) (node (node (lf 14161191059) (lf 13087211606) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508531) (lf 8855365002464456196160) (lf 65424767508531) (lf 65424767508531)) (node (lf 16443580645) (lf 1099000917913403462) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 846767994779959334) (lf 3227943) (lf 3227943))) (node (node (lf 51129237020685) (lf 864770301345923088) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091037) (lf 1099000913752653832) (lf 16980091037) (lf 16980091037)) (node (lf 16040943823) (lf 9002839845076273135624) (lf 16040943823) (lf 16040943823)) (node (lf 3359067) (lf 101160439021624) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 927848735286345744) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298439) (lf 783712103512260636) (lf 127005875298439) (lf 127005875298439)) (node (lf 62128917192721) (lf 105014367191076) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980599027) (lf 765693305882492948) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537279629) (lf 878304193596047406) (lf 10537279629) (lf 10537279629)) (node (lf 7583834129) (lf 11275272288) (lf 7583834129) (lf 7583834129)) (node (lf 1826911) (lf 1044940129259290680) (lf 1826911) (lf 1826911)) (node (lf 141304157569216) (lf 801730900873592868) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10537312389) (lf 819734300642705424) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 1135020364117311566) (lf 1515577) (lf 1515577)) (node (lf 16577781927) (lf 1099000918718709842) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 846770193803214890) (lf 3277107) (lf 3277107))) (node (node (lf 188431) (lf 837755296490422296) (lf 188431) (lf 188431)) (node (lf 9445602264933595545760) (lf 1004411577950584844) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584194641) (lf 945830694042075144) (lf 7584194641) (lf 7584194641)) (node (lf 3260771) (lf 1044938474622844988) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10134560903) (lf 113262784528408) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 8043708243428550230044) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1810643) (lf 105014501179430) (lf 1810643) (lf 1810643)) (node (lf 70926889492573) (lf 7305739396888977145876) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 13892706443) (lf 981891933365026870) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 8855301942174068244526) (lf 133602945163411) (lf 133602945163411)) (node (lf 876647) (lf 105015977803836) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 9002857874867945439268) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 8855139796094808195088) (lf 18143619751945) (lf 18143619751945)) (node (lf 67623924949035) (lf 1135039055815180400) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449976939) (lf 630578721870413832) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 6936804531906789441586) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 11275272216) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1004400583371014164) (lf 1630279) (lf 1630279)) (node (lf 8255332403) (lf 747674509326467084) (lf 8255332403) (lf 8255332403)) (node (lf 3285391) (lf 108858899480644) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3539325) (lf 1098989367538319434) (lf 155655)) (node (lf 1368227) (lf 1080977167783411736) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 122605479493652) (lf 15772278987) (lf 15772278987)) (node (lf 2007283) (lf 1044912086343876620) (lf 2007283) (lf 2007283))) (node (node (lf 1006739467) (lf 1135014318951071772) (lf 1006739467) (lf 1006739467)) (node (lf 11476967565) (lf 864791195288076342) (lf 11476967565) (lf 11476967565)) (node (lf 67626072694859) (lf 1044940128319766570) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 891794097328144404) (lf 2105591) (lf 2105591))) (node (node (lf 87970662170760) (lf 107215269593152) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443220133) (lf 1080963973644025910) (lf 16443220133) (lf 16443220133)) (node (lf 8929278100447367282850) (lf 12818677828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 9003001990056021557284) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 9297942718657935556624) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 860288693024784392) (lf 12953559227) (lf 12953559227)) (node (lf 1957999) (lf 6789203534629336137736) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 990889781804892210) (lf 3490127) (lf 3490127)))) (node (node (node (lf 872488965) (lf 92368640958480) (lf 872488965) (lf 872488965)) (node (lf 56628540137479) (lf 927833892684677148) (lf 56628540137479) (lf 56628540137479)) (node (lf 61028197556295) (lf 909832139095752740) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077753) (lf 9002749779680795328532) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624500363) (lf 131952670539811) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 1135012670488936512) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555816989) (lf 122607492759602) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 747687705345048612) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161436819) (lf 1135026965952036954) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1080969471202164800) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7449944167) (lf 1099000918181838922) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 91264834371622) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280084) (lf 927820696129224720) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 1004392886252634124) (lf 516151) (lf 516151)) (node (lf 16040714415) (lf 7748479262460251439112) (lf 16040714415) (lf 16040714415)) (node (lf 3539291) (lf 101162318069816) (lf 3539291) (lf 3539291)))) (node (node (node (lf 738671712145571973) (lf 107212048171024) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8486322021408760414342) (lf 8855256896282189807644) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513271053890756624) (lf 860280998456541222) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846315739) (lf 6789203541226405904404) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286285) (lf 927848737299611694) (lf 1286285) (lf 1286285)) (node (lf 167133284139024) (lf 138549740404856) (lf 167133284139024) (lf 167133284139024)) (node (lf 778319) (lf 1098983324787834936) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 7305739405685070168100) (lf 3252619) (lf 3252619))) (node (node (lf 1677910035) (lf 981863889643962384) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 1080983764853276758) (lf 66524816023577) (lf 66524816023577)) (node (lf 66528037642343) (lf 127556167499880) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 891806189405896746) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 85768349646872) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 1044940126306500620) (lf 565315) (lf 565315)) (node (lf 140753663541480) (lf 6051198665889813790732) (lf 140753663541480) (lf 140753663541480)) (node (lf 3211625) (lf 8117477222917199183932) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208417415) (lf 13087014936) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962452104) (lf 981870488727535644) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832787605) (lf 1044957720237375526) (lf 14832787605) (lf 14832787605)) (node (lf 68726792364093) (lf 828743702544842772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7600842263877932630150) (lf 1135014320695902262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416606373) (lf 1080959575597432878) (lf 12416606373) (lf 12416606373)) (node (lf 106994141370981130044981282) (lf 1099000917242314812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 990882084149559332) (lf 3293453) (lf 3293453))) (node (node (lf 10330428896601853558792) (lf 837761899331797008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 102816351084699) (lf 105014501302310) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449960523) (lf 6789068426640514777096) (lf 7449960523) (lf 7449960523)) (node (lf 3522881) (lf 846774591849726002) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 95663954444312) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 846758098034458644) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443662547) (lf 801717706734059532) (lf 16443662547) (lf 16443662547)) (node (lf 3228021) (lf 111057922768964) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1099005860212703312) (lf 1106053)) (node (lf 160531180961796) (lf 119854821228568) (lf 160531180961796) (lf 160531180961796)) (node (lf 8634058124478159274122) (lf 860280998322323492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 1098955282677858316) (lf 2023543) (lf 2023543))) (node (node (lf 2885804043) (lf 107214062026798) (lf 2885804043) (lf 2885804043)) (node (lf 11409850508) (lf 1080963977402253366) (lf 11409850508) (lf 11409850508)) (node (lf 104576584825608357357895706) (lf 1098983323848310826) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 81371108868116) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 1080977167783411747) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520901284) (lf 8043645209526441345082) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 7047258181) (lf 909835989198389318) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 6789167522324991524902) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025429) (lf 7084387473004291375120) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581245) (lf 105012487815176) (lf 1581245) (lf 1581245)) (node (lf 7584210991) (lf 9002812823478508863496) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 7305757431078695960632) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1409392645) (lf 819744752043212816) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 1080956280015552540) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998051014) (lf 945860936114782244) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259417144) (lf 747678906567671828) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15944059559941) (lf 11275272227) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780147877691534) (lf 113260972933198) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567305453124927516) (lf 105015709040696) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658034785) (lf 765702101975515172) (lf 8658034785) (lf 8658034785))) (node (node (lf 15944596496389) (lf 13087211616) (lf 15944596496389) (lf 15944596496389)) (node (lf 100617327796375) (lf 9298239982621621616704) (lf 100617327796375) (lf 100617327796375)) (node (lf 7449927751) (lf 127558314950736) (lf 7449927751) (lf 7449927751)) (node (lf 3326251) (lf 1098969576328691750) (lf 3326251) (lf 3326251))) (node (node (lf 103914386137229) (lf 79172891050000) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 860285394758287372) (lf 1564855) (lf 1564855)) (node (lf 62129856946257) (lf 9002857859474782650376) (lf 62129856946257) (lf 62129856946257)) (node (lf 3375457) (lf 1098979471933440056) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 1134996725959720976) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 837755299040804892) (lf 128104447402149) (lf 128104447402149)) (node (lf 12470404365078690807826) (lf 860288695038050342) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2072701) (lf 7453286327881157722132) (lf 2072701) (lf 2072701))) (node (node (lf 5301739535) (lf 1080959579020197934) (lf 5301739535) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 8855256906177794457646) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12987084341976450695248) (lf 1004411581171810364) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3318163) (lf 8560118002699601379364) (lf 3318163) (lf 3318163))) (node (node (lf 5838659591) (lf 1134986279256260624) (lf 5838659591) (lf 5838659591)) (node (lf 106115288719529) (lf 1080983764853325914) (lf 106115288719529) (lf 106115288719529)) (node (lf 1621361843598311524) (lf 134153237332076) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359035) (lf 93465736675370) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 95668786282520) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 1098983321835044876) (lf 1630403) (lf 1630403)) (node (lf 140753663541480) (lf 666609715228344332) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342697) (lf 1098981670956695612) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13745036271623) (lf 138551552344088) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 1080949680529866780) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 2007189) (lf 1099000915765919782) (lf 2007189) (lf 2007189)) (node (lf 114852675792886373586534460) (lf 846758099175309332) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1140973577) (lf 981891933633462330) (lf 1140973577) (lf 1140973577)) (node (lf 12685041813) (lf 1135002771931267118) (lf 12685041813) (lf 12685041813)) (node (lf 1876163) (lf 122609103093828) (lf 1876163) (lf 1876163)) (node (lf 3227925) (lf 891802891542118436) (lf 3227925) (lf 3227925))) (node (node (lf 3959660571) (lf 981877087407915024) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 122608834625599) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943787) (lf 9002677715489687502856) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 9002857882564526833714) (lf 3227973) (lf 3227973))) (node (node (lf 4362346513) (lf 100062001020952) (lf 4362346513) (lf 4362346513)) (node (lf 13893165191) (lf 122605479165972) (lf 13893165191) (lf 13893165191)) (node (lf 16309182643) (lf 828739302619283468) (lf 16309182643) (lf 16309182643)) (node (lf 3252619) (lf 127550328799300) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 119859854393379) (lf 1098999263142969436) (lf 1597573)) (node (lf 1384613) (lf 138546787385368) (lf 1384613) (lf 1384613)) (node (lf 14765605004) (lf 860288694903832612) (lf 14765605004) (lf 14765605004)) (node (lf 8121147447) (lf 6936714443421567451156) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 105564391891008) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 102265856458810) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 105015306387506) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 9003056024455457079316) (lf 2023663) (lf 2023663))) (node (node (lf 5570453523) (lf 1135020368882270286) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675520786580) (lf 1135009369001033786) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 7315693605) (lf 1004423676470984774) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 6936804525309719674918) (lf 3309861) (lf 3309861))) (node (node (lf 33537319477269) (lf 7600923328666862616592) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980123837) (lf 1004418174752014344) (lf 16980123837) (lf 16980123837)) (node (lf 16175194347) (lf 828737103596027912) (lf 16175194347) (lf 16175194347)) (node (lf 3359063) (lf 8117414170323392626744) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 4630683653) (lf 4630683653)) (node (lf 100616656707719) (lf 6862972507520915324956) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 1044925280483270692) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 6789167512429386874900) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206980094371930116) (lf 138549740404771) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8781505959233624260750) (lf 119858042503258) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853149) (lf 105015709139000) (lf 14832853149) (lf 14832853149)) (node (lf 8657838145) (lf 9002776810074652622884) (lf 8657838145) (lf 8657838145))) (node (node (lf 1243008891726479364) (lf 138551552344184) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651925158) (lf 981897974907617358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577798375) (lf 1004423677276291154) (lf 16577798375) (lf 16577798375)) (node (lf 3326257) (lf 9002812842170206535722) (lf 3326257) (lf 3326257))) (node (node (lf 8117414155484147122316) (lf 1134986279257047056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8657575997) (lf 860290892316508172) (lf 8657575997) (lf 8657575997)) (node (lf 62129722695761) (lf 990866690986770440) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490145) (lf 1098979471933669432) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764917767) (lf 107214061027352) (lf 4764917767) (lf 4764917767)) (node (lf 101716168319113) (lf 864776896805077020) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698569875) (lf 122606687125542) (lf 14698569875) (lf 14698569875)) (node (lf 68727732019293) (lf 801722104780570644) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5301985295) (lf 878304194132918326) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 8855274920576303972398) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450596896) (lf 1004418178241675324) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178761) (lf 7453331372673524531236) (lf 3178761) (lf 3178761))) (node (node (lf 100065692762246) (lf 7084252365015470014480) (lf 100065692762246) (lf 100065692762246)) (node (lf 33539064487979) (lf 1135026961187274842) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241449) (lf 6789032397843495747592) (lf 15638241449) (lf 15638241449)) (node (lf 3522875) (lf 1098971775352045610) (lf 3522875) (lf 3522875))) (node (node (lf 1826967) (lf 113260972589080) (lf 1826967) (lf 1826967)) (node (lf 178125514752004) (lf 860278798225293332) (lf 178125514752004) (lf 178125514752004)) (node (lf 7852679251) (lf 738667309266403340) (lf 7852679251) (lf 7852679251)) (node (lf 3260781) (lf 9003056046445689634876) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1188963496369373188) (lf 878304192388087836) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15772016811) (lf 837765199477293102) (lf 15772016811) (lf 15772016811)) (node (lf 47834326425623) (lf 860290894329774122) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975676) (lf 846758101054357524) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 44531361882121) (lf 927848738507571264) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443138197) (lf 7084387493895012302902) (lf 16443138197) (lf 16443138197)) (node (lf 1892547) (lf 115461539381316) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 8560199067492894195748) (lf 3375385) (lf 3375385))) (node (node (lf 10537361555) (lf 1134999474738790416) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 1004379691844468744) (lf 35738222026781) (lf 35738222026781)) (node (lf 1126030764498567338) (lf 7305649318299359805448) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162439) (lf 1044932977064706098) (lf 3162439) (lf 3162439))) (node (node (lf 12953329821) (lf 1080966172666970136) (lf 12953329821) (lf 12953329821)) (node (lf 15637995657) (lf 105013293219860) (lf 15637995657) (lf 15637995657)) (node (lf 68727597867109) (lf 9002857861673805905932) (lf 68727597867109) (lf 68727597867109)) (node (lf 3506553) (lf 120953527566404) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 111057922818122) (lf 286725)) (node (lf 352291) (lf 1080969471201902616) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 1044940126843371540) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1675407238955417700) (lf 1098955282677530636) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11342520453) (lf 107212853477404) (lf 11342520453) (lf 11342520453)) (node (lf 129205167055019) (lf 95668786888750) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133398278219) (lf 945860936517435434) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 81371108769812) (lf 974959) (lf 974959))) (node (node (lf 720655664502898824) (lf 1080969474624847936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443187365) (lf 100062001283126) (lf 16443187365) (lf 16443187365)) (node (lf 1990851) (lf 127556167467076) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 90167201890340) (lf 3391773) (lf 3391773))) (node (node (lf 14698111123) (lf 783705506442493968) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656064114716) (lf 1004393985495842824) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1639378441600868458) (lf 738665112927502344) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244363) (lf 97863783284786) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 734172510832263184) (lf 1597579) (lf 1597579)) (node (lf 30239724199943) (lf 819747501627588636) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028331806795) (lf 122606552907812) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781943) (lf 8117306064141126238228) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476787339) (lf 119859855032410) (lf 11476787339) (lf 11476787339)) (node (lf 7449468967) (lf 105564391342144) (lf 7449468967) (lf 7449468967)) (node (lf 9224371956382669815962) (lf 1044957721042681906) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 7305658340891777351716) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013723795) (lf 138551552344150) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 927847084408291392) (lf 30239992635415) (lf 30239992635415)) (node (lf 15638241445) (lf 1004418179181199434) (lf 15638241445) (lf 15638241445)) (node (lf 3260711) (lf 846767996659007526) (lf 3260711) (lf 3260711))) (node (node (lf 51131384569877) (lf 9298023783451228373008) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 860268902083624972) (lf 1564735) (lf 1564735)) (node (lf 16040943791) (lf 846751501300236296) (lf 16040943791) (lf 16040943791)) (node (lf 3391835) (lf 945857082321043512) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 107212048089104) (lf 10000375941) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 8855220867485170778140) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1513271053890756686) (lf 122606553235492) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980599019) (lf 8117333085738890510356) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537279629) (lf 864786796906020910) (lf 10537279629) (lf 10537279629)) (node (lf 167130062766096) (lf 138549740404832) (lf 167130062766096) (lf 167130062766096)) (node (lf 794719) (lf 1044957721445335096) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 9002812838871671652388) (lf 3162371) (lf 3162371))) (node (node (lf 1286293) (lf 837748699420622864) (lf 1286293) (lf 1286293)) (node (lf 35737953558553) (lf 1080977168320561230) (lf 35737953558553) (lf 35737953558553)) (node (lf 15503777959) (lf 1044957723861254236) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 8117414162626811232298) (lf 3309875) (lf 3309875))) (node (node (lf 86441664369572614215221262) (lf 864776894657298456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151776) (lf 945860934504169484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584161873) (lf 1098953083654373384) (lf 7584161873) (lf 7584161873)) (node (lf 3309923) (lf 103361341325372) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208302727) (lf 10939449368) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468516) (lf 927827291588378652) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 2007251) (lf 122606687223846) (lf 2007251) (lf 2007251)) (node (lf 68727329366109) (lf 828743700665794580) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222791) (lf 107214598307894) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 864786794020339758) (lf 133603213598867) (lf 133603213598867)) (node (lf 942183) (lf 103361341546556) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 891802890871013412) (lf 3178765) (lf 3178765))) (node (node (lf 31337759285257) (lf 9297861653864642740240) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 122606552866852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255283307) (lf 9002641686692668473352) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 828760192534904882) (lf 3408193) (lf 3408193))) (node (node (lf 2214830105) (lf 138549740404760) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 828743699524943892) (lf 56630687948871) (lf 56630687948871)) (node (lf 7718199347) (lf 6936777489418304241676) (lf 7718199347) (lf 7718199347)) (node (lf 3457393) (lf 1098987168514752580) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286727) (lf 3359103) (lf 120953527566416) (lf 286727)) (node (lf 1400995) (lf 131948912230424) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 1099000914557960212) (lf 13893197963) (lf 13893197963)) (node (lf 16980549861) (lf 76973062357004) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812045835) (lf 95668786282531) (lf 1812045835) (lf 1812045835)) (node (lf 12684976269) (lf 927841590071377974) (lf 12684976269) (lf 12684976269)) (node (lf 50033349713947) (lf 1044957720505810986) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105583) (lf 9002902902068126203924) (lf 2105583) (lf 2105583))) (node (node (lf 87970662154376) (lf 1135014321366990912) (lf 87970662154376) (lf 87970662154376)) (node (lf 16443220117) (lf 100063611977782) (lf 16443220117) (lf 16443220117)) (node (lf 1876069) (lf 14966161476) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 1044925280752042020) (lf 3440927) (lf 3440927))) (node (node (lf 8043618171440365453450) (lf 7084369458605781860368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 1004403881100640264) (lf 139101174472891) (lf 139101174472891)) (node (lf 7584211051) (lf 6936777487219280986120) (lf 7584211051) (lf 7584211051)) (node (lf 3211601) (lf 1044932977333436466) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 107213659176976) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 92369446420508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435743043599) (lf 1004413778584485924) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872528070710259515496) (lf 6567788569145960087572) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7453250302387237781643) (lf 131952670957680) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 981897979739455566) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605853) (lf 1099000916571226162) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 6789167521225479897124) (lf 8658067553) (lf 8658067553))) (node (node (lf 7748434236364146507923) (lf 131948912312355) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 105561170116672) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986815079) (lf 122609640030288) (lf 7986815079) (lf 7986815079)) (node (lf 3195179) (lf 990883183661187110) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736280076) (lf 9298086833846011674640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 860278797688422412) (lf 516143) (lf 516143)) (node (lf 8855513644349823500462) (lf 8117414143935113560072) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244381) (lf 945857082321141816) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1105927) (lf 1080953530431176720) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 819740902141902876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 1004396186532397094) (lf 1728595) (lf 1728595)) (node (lf 16846315707) (lf 6936777493816350752788) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 107214061355054) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 6863008546213539004462) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 1099000916973879352) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 828752496758816804) (lf 3260675) (lf 3260675))) (node (node (lf 1677910023) (lf 79171279847440) (lf 1677910023) (lf 1677910023)) (node (lf 1405158271937331224) (lf 131948912312406) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 66528037642341) (lf 127558314983528) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506487) (lf 909820588183814186) (lf 3506487) (lf 3506487))) (node (node (lf 1564833) (lf 1080949679992307736) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 1044957718492545036) (lf 581699) (lf 581699)) (node (lf 140753663541480) (lf 6567707499954620760076) (lf 140753663541480) (lf 140753663541480)) (node (lf 3228009) (lf 990895278289190972) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13356032135) (lf 131952334995480) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 1080949679992864796) (lf 1400875) (lf 1400875)) (node (lf 16443400341) (lf 105014501408806) (lf 16443400341) (lf 16443400341)) (node (lf 114852675792889672658419804) (lf 846758098370002964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1187857) (lf 878307492936286266) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 9298140893534214635566) (lf 12416606357) (lf 12416606357)) (node (lf 1892581) (lf 108864469516356) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 1044925280483311652) (lf 3326221) (lf 3326221))) (node (node (lf 10330428900450345598984) (lf 864783497096069136) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 122607895044152) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449960491) (lf 6936642379230459625480) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 7748479285549995622450) (lf 3547567) (lf 3547567))) (node (node (lf 2214797329) (lf 1080959575597105176) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 860290892853379092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662515) (lf 9002812825677532119052) (lf 16443662515) (lf 16443662515)) (node (lf 3277173) (lf 1098989367538040900) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 134148204101712) (lf 1138821)) (node (lf 160535408844834) (lf 1135026961187029016) (lf 160535408844834) (lf 160535408844834)) (node (lf 14832722061) (lf 1004396186398179364) (lf 14832722061) (lf 14832722061)) (node (lf 8121147507) (lf 6125057704176870785044) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033287691) (lf 107214598897718) (lf 5033287691) (lf 5033287691)) (node (lf 12617859212) (lf 100066833399862) (lf 12617859212) (lf 12617859212)) (node (lf 121510733439179) (lf 1099000916034355242) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 1098959680724140052) (lf 2056431) (lf 2056431))) (node (node (lf 3422724115) (lf 1080977171206242382) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520901268) (lf 864793389479493690) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 7047258149) (lf 1004413780866187334) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 801731997700866086) (lf 3195173) (lf 3195173))) (node (node (lf 51129237069845) (lf 8855274904083629555728) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559197) (lf 122604673859592) (lf 12953559197) (lf 12953559197)) (node (lf 7449927727) (lf 6936804508817045258248) (lf 7449927727) (lf 7449927727)) (node (lf 3277139) (lf 7453331383668640809016) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483134469) (lf 878301992559493136) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 92369446699036) (lf 100617059377319) (lf 100617059377319)) (node (lf 999912930287337614) (lf 1004418176631062564) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056315) (lf 747678909252026388) (lf 2056315) (lf 2056315))) (node (node (lf 1206973497100812292) (lf 11275624568) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 1135020367070330958) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1567320846287716380) (lf 122607895085112) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658034753) (lf 8117333094534983532580) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182728842672787832836) (lf 138551552344160) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 1135012667536113728) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986798663) (lf 12818677840) (lf 7986798663) (lf 7986798663)) (node (lf 3522863) (lf 8117459196424061763622) (lf 3522863) (lf 3522863))) (node (node (lf 6936696433977169445004) (lf 1134986279256850448) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 1004400582834143244) (lf 1564847) (lf 1564847)) (node (lf 62129856913489) (lf 909801896486141960) (lf 62129856913489) (lf 62129856913489)) (node (lf 3408225) (lf 990893080339775544) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764803079) (lf 1135014318145765392) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 8855274910680699322396) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512451469747699730) (lf 1004403883113906214) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727732084845) (lf 801722102901522452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301723147) (lf 1080971124630487086) (lf 5301723147) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 9297978763947629002798) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12986944728738600452128) (lf 1004413780195098684) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326211) (lf 828752498637864996) (lf 3326211) (lf 3326211))) (node (node (lf 5838921751) (lf 756690508969115664) (lf 5838921751) (lf 5838921751)) (node (lf 12953526441) (lf 119854821277786) (lf 12953526441) (lf 12953526441)) (node (lf 16175145191) (lf 134155384815724) (lf 16175145191) (lf 16175145191)) (node (lf 3391803) (lf 990885382684540970) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 100066832859160) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 1099000914021089292) (lf 1663171) (lf 1663171)) (node (lf 17181843688) (lf 666609716033650700) (lf 17181843688) (lf 17181843688)) (node (lf 3178861) (lf 8117513251714218213436) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13745036271621) (lf 107213659275292) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 9298239962830412316700) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16443482261) (lf 860285396771553322) (lf 16443482261) (lf 16443482261)) (node (lf 139105067245757) (lf 7748479269057321205780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 44531361898505) (lf 107214866743354) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443220147) (lf 1080959576134516782) (lf 16443220147) (lf 16443220147)) (node (lf 1876131) (lf 5369266239) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 8560181053094384680996) (lf 3277077) (lf 3277077))) (node (node (lf 6107144219) (lf 92368641196048) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 14965932095) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846250187) (lf 6789140484234552836104) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 909824986230325298) (lf 3260741) (lf 3260741))) (node (node (lf 6509830161) (lf 1080963973643681816) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 891817739512496148) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224480056519836713138) (lf 846753700323491852) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375481) (lf 7248412740) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 13087014947) (lf 1099005860212736104) (lf 1138823)) (node (lf 11342749829) (lf 131949449314328) (lf 11342749829) (lf 11342749829)) (node (lf 14765605004) (lf 1004403882979688484) (lf 14765605004) (lf 14765605004)) (node (lf 7986798679) (lf 738671707312914452) (lf 7986798679) (lf 7986798679))) (node (node (lf 9597722763) (lf 105564391104576) (lf 9597722763) (lf 9597722763)) (node (lf 3154468903) (lf 1080966176425508922) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029675210) (lf 122607492431922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 1098959680724369428) (lf 2023647) (lf 2023647))) (node (node (lf 10134659219) (lf 119859854393430) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9298239979323086733370) (lf 1499191) (lf 1499191)) (node (lf 7852564549) (lf 1044957722384859206) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 828753595465138214) (lf 3326245) (lf 3326245))) (node (node (lf 51129505521685) (lf 864770299064221712) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548445) (lf 1044957718224109576) (lf 1548445) (lf 1548445)) (node (lf 16175194343) (lf 8117396129536604045320) (lf 16175194343) (lf 16175194343)) (node (lf 3424599) (lf 846777892263657528) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 7084333436405832597532) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 1044940127917113380) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615675) (lf 6936741465019331723284) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940491) (lf 138549740404803) (lf 9731940491) (lf 9731940491)) (node (lf 4362461201) (lf 1080983768611553370) (lf 4362461201) (lf 4362461201)) (node (lf 2072797) (lf 122607895183416) (lf 2072797) (lf 2072797)) (node (lf 17249050865) (lf 6789203550022498926628) (lf 17249050865) (lf 17249050865))) (node (node (lf 1243008891927830532) (lf 702640708586242064) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 9076653869361651925142) (lf 8855419053356566134862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638257863) (lf 1044957723190165586) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 6936804527508742930474) (lf 3162419) (lf 3162419))) (node (node (lf 8117414157133615890572) (lf 92369445945368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288241696) (lf 1004406080392364044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584194665) (lf 1044909887320522760) (lf 7584194665) (lf 7584194665)) (node (lf 3514795) (lf 909830483788464188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 107214597963800) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160357) (lf 8855301932278463594524) (lf 128105521160357) (lf 128105521160357)) (node (lf 16309182611) (lf 1004411579695415334) (lf 16309182611) (lf 16309182611)) (node (lf 68727732019261) (lf 9002812830075578630164) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11745239183) (lf 864791194952532022) (lf 11745239183) (lf 11745239183)) (node (lf 12550824083) (lf 837765196256067630) (lf 12550824083) (lf 12550824083)) (node (lf 843877) (lf 1004423675799896124) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 846766895268331556) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 7600761199080276983824) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487963) (lf 131949449314400) (lf 33539064487963) (lf 33539064487963)) (node (lf 16175145129) (lf 6936606350433440595976) (lf 16175145129) (lf 16175145129)) (node (lf 3244349) (lf 9003001993354556440618) (lf 3244349) (lf 3244349))) (node (node (lf 1564815) (lf 119858042454040) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 1004393986301149204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852679219) (lf 738667310071709708) (lf 7852679219) (lf 7852679219)) (node (lf 3309933) (lf 1098981670956924988) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1188963496839159812) (lf 878307490923020316) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12550758539) (lf 864786797241565230) (lf 12550758539) (lf 12550758539)) (node (lf 65426781003799) (lf 105014769516586) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345000124) (lf 891794094777991188) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5435957261) (lf 107215269314624) (lf 5435957261) (lf 5435957261)) (node (lf 12685090981) (lf 8855274924974350483510) (lf 12685090981) (lf 12685090981)) (node (lf 1892515) (lf 122609640030276) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 909817291930681380) (lf 3408153) (lf 3408153))) (node (node (lf 10537361547) (lf 6715398548333900709904) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 860268901815189512) (lf 68723839311931) (lf 68723839311931)) (node (lf 68727060930661) (lf 7453223270889304653832) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211591) (lf 97863783186482) (lf 3211591) (lf 3211591))) (node (node (lf 12953329809) (lf 1135009369000722456) (lf 12953329809) (lf 12953329809)) (node (lf 1908873) (lf 122605479264276) (lf 1908873) (lf 1908873)) (node (lf 13724936103172250681444) (lf 891789696731480076) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3539321) (lf 1098999263142838340) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p28141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a367c6cf00251b1e363801286cf0eac1b3436987560da2249c4c90925120626584808907132c241440987a21022202c3d1080911661e98458a257131c26c44d5898e135226bc4c709ad441e0fc91068b17133c2c550ed84a643b2873c20d21cd43c610790f0a17f07dc85f50cd8ae24332861c1ff218542ae2fa90aaa0cf0f34833510b8a3a086a84cc3ab213142561e7909488b7133c22d5053876e414a366c3b30d990ade1db82b6857b0edc15e443d89a210f224fc4cf093d10561eb8414886f134421b443589a210d221dc4d108750cf61da833c86830ed41a04343876a0d0a1bcc3b306f10dce1d9837286e30ecc1b8424d841a0932124c20d0491093e106824e88c70f642314247841a091a19dc3b506750cfe1da833e85d308441744289841e0a221fbc3d507ed0f0e1d883c2878b0ec41e243c187620f02253c4cf094d128e26784a28943133c25044a5899e1292877c3d52215142e28590ee8b0f08342c3512982d6449e3dc87018ff61c0215cc247049a150c15c5125856a039c06f808aa24700f41f05121827a447e86383e0a23b046487a46f98f661be409d511b8e9e1e863df87a08e9b1fec3a6511984f20dc288bc605222b0f84889c7790fe1444608b90f4a21f07f41e3510da1961fc2885c06f0a8e0fda884c0e701c600a21f0c3cd07c1441e26386bd09b144160f5837d220705d40d6510183da1f040d6870b8ede1c2a26ec4c709b9167e2cf859d0a1943fe3dc87f98ff61fe287ed0fd13b60d244eb50fd869a0d2c54650fb8a82158287cc0670086022a87bc10f0ee143d61e6803d0276431c1f04a97952e2792879c6bf0cf943c61eb857b0a1943be27e802304990dd61d98374a1db0114033808aa1d715ac04884ed04ea1f2439ac7630e692a5e5558347152d007600e8023011543a6010808aa1cf019c12650e58a8a150c35350e384f20dca16ac20905a92b9e1618ae6a1c315ac103907ea1bf1f4c371c7b30dc54376106854104910dde1d98376818b07ec062810a85770edc15d50db876207f41e050d98a2a15522d5c2b70b4f16ac2d3850c87bb0f341ee50d7840e024413b50d58a2a0f82869c7850dcd434607f81031ab9433e356867087bf00e41ef50cd840e027413b43e38a3615ac1e68207012200e413b872d07c51de63d98778a0c7046401d906320ba04ea865c7b30df143261e681a520ce425c863c77b0df71d8c37d502f8a8e40ba862c6c10d01430e06f810aa1831ac41df50bf898e1ae422284daa17b07fc1e350bb879a0f7e28d83dea17300c410c50b781224212824c519209142d62e28db8a167043c37850b187aa13441fb473f813a09d2087c8010e7d042608781cd021142be85785210a3a4012857cef10a323bca856d0ad1fee147c80b50ad8a32146c7fc50ab825a118a195c3ad065542a601983df00f2429e36f8772a14b00cc1ef464d87aa13443268c66a14700a481882e5067d42860e781df020d1c1e3db864790121c1a322c6470c8a1432125c20d049540be106902e87930ec41e4509f82ee125221cc4d101d610e2326c06f07ed116e326845b094542763b587bd8f7e1ef284dc39d0cf90486023812100514266321817b06cd06fe0ff8104837b06f40e481bea0ff13b483f8588a12f045c09e50958a72017c1f850938432424603d908f8e2e1b7e40186dea11b168c2e9508b8fb61c62844c4e90c0d421e3338588a10b00b407e80b6a1071b243b850818ad641a283fc7d710021f0a83ec6670c0d085e10182168437080c10d507b8b7a41e62b48584a0ef15ac2c250758cd21382839c3df0b1241c63ba87db8fea1f6a837c6690c0d41ae2df85528e5b41ac39646d18da21fbc303506d81f602da835c8010ee1086e01b821aa0d316fc2c250678a3e00f41f15065823204f2831c521043541860f681c709b21c3440887b4a0bf04f482ec71b0def1f9437b47838f062004373505b82a6186c0b7863520b31c0c3df87fca0af16842e95055839a072c15d869d0681414e2d182baa09b0eb40a8861d065a18d42ebc74b10221fda2c5c6490945161e2a08259066201b412644e18b1613842c345d18ba21a3c2eb46cd8ca20dca2d7c50d0b5e17ac35346cb8b7e144433482cb0e721cec36586cd0fb21f3c2c1903f89ca154a003c007000a414a090c121023e078a390d04d0e4110e62d684388d0b0edc15c46838d061a2c34240098012000c81f50538bbe0b52395c4d108711b6636c872aa0a31ca43c0c7b30f0140ee81d872c8efb20043c146c98d921df2827c007000214cc119504d90021f2a759c56b0ad23aca3c2c8010e591dfe3bf8784a097001c001856b04e941263348588a08f15ac2b48f4e8f2f1b443cb504580120004821c53107dd41062aa87cd8d961f323a2c6d10e891dfe365877ea07f15a420347238e46200c3a0503d806200b46ef503b90021f5a3c4c8030e450ad61db82b48dab1b543c450398e46200c39750378d6618ca81ac8010e411cc63a187f50e6140ce2998554a063056c0ac8028878f0ec41e3502f80de0932816c755102220127ddc5c70b8a3eea813c6910d1e0f541eb843c8433080c10c48d791ae242441f82c31195235e81388d7057e21424c0c2c1058a2602815c5c50b8e3f6a814c5c50b8e3e3a813c2c1058a20ca812c06b00da078a811c2c1058a262a810c1f9077d) (q (ReplayFast.packedGroup 6 0x484e0338246a4230eac31f87c2a41f1d2c3b24e41807e00ec72045f3841e083415b45f18be617c2906c63f0ce5470601491092381482e01d8214a4131a1415d827d04761432903c68d0d3a173a902c0310a42480e03e908f0431480602a803300fa47fe85383dca3fb152c20051fb831a194c251512d8d5e44b28fcc1750c7e0d9a8fbc62302ae0cb28fac4b1035d47ce0a9861b090147c616785f90635456e1c0915aa3df1d443e051eda06200a416d833ea3d70e541e351e985be0dd2861c0c921850486051820f024118c630e834b0c61479e0f68177095a450e8a1912aa38b07b48e251dd869647728f2c34b02a2187419651e38956274a8f0c1f302dd477e30d8632a3bb05448b851a5953e2b2c8bb8a34a2e31ad40f99170968f03a42d091a496871a2c2e94a23944612ac50a49b5936a2d7c4dc8441168d26d64da844508862d0a4dac9b5087e26b28edc5ad01d610ea8e4c15723911d9e3ab8766a38b05d432184ad06d247140d751d9881610628ebc0e7047e0aea875c4c702a643ac26e51d580aa08d28e5c5ad2395474e15a81db068547468e281aca25b44ac8968670a25f1abc89751cfa2120aea8e6c3d907ae12828e5c0eb05754726311832aa38f0d541e4868d0d1e46e2406c80d035d4716384875aa2b705d431f915b035d470e28a83e0a38309ec34251bb86d246ec24a51bf87561d5436b8367029646f6167833ea3771d8c3ad44a583aa12928dbc237056e0ad434e91b6a37308dc15d91b783b60d028cec38d233944ce0759132a36b00e41f091b3816e1bbc3bd51b18ef60f82369c6d30e6546be3e68772a35b01cc112854b04d5465e1d99196a357438c04551a9a25a44aa8d3c3f5086d46961fa843aa3471c243b55165a2ca0f828d0c6bf2119467e2a58073080146768bd8279078e07240e69178a3371a5c8af46cf8f3a1ed426e414f8d8642f20a6c14f029a0b543a286cea2eb09bc0bfc17522e905f60be817f005145d61c09174a3331bbc3f044338b3210ca8cbc64f06ea17c62f886a6a32b07f48c9c6c3078d46462aa918f8f9a1c5a8c6c1510659462e34782baa3131dac8c3c7bd09b946160668296a30719441bb51818d8e1c5410c517f83d245f42cbc3810b2d45f625886af09b545ee13c868b0d1e0ddc0ea915ea2f3457c34b8376a2ef05d48bac63f06d11e363c687c6a2e71f143cf8482a2e31374893816ea2df1f343ec516d80e60894134516b8a4645a601f916787b608648b2c71f0ef544de1df913702dd458e8188340a0e7194c253462182ae120a2cbc63f02ea0eac25886af03da131c3da87b70eaa191c3f2836906ce06b40d786730ce241cc048856b0bbe045c2c287d70f0a043c389827505aa18842cb87c2a2c3043c38982d50c4216443e1513b8b2644ea8afc2790d0945762af85d0a2b719cc406c70b101945661378294818b037c062515780ce092a897d12f09b545562a0824aa2a7164c219515182ee12bc8a4c63d0929451628e910b211616220fdc1ed2289031e06381fb2291453e2058438a29b063432984a4a2970324085514981c2042a8a3c0df0d09451685f91438e0e06ba8a0c177035d44fe06f9134a27b427426d513b81aa10ca37fc6470dfd44e61a2816ea26f1c0c3b551358b461a12899c5ad0d0944c63cb8776a25f19cc896c7e50f6d44663bc870ea1d71b5c3da50e380c601940f150d5838e1f1a864c5a10875430600f808aa153147c88b50a58c7a1fd2851c6af213f12c489550938b460ada843c75d0f8141ce33885190ce5418e10390eaa0c30ed48515055898e4182826c3cd20e50ae610682b88b570edc2d55043879a42a2810c0312125136635a84d8952f146483e48198a32421a40bc34b209920561d99118902700cc86a4811876e438a407d0fd152d20261d490c0900f080c8314803879a4292400c03d21911cfe2b8873e8ff71b0c2e947f58992427a3f7c1cf20a91fa61e790428f7f148410c47b3807a425a3d5c51704310856101821484e7081c1394277840e09da13ac20704e9136e26384da87db0f3c1f643f1879e0fc2196c3ad065908d61028234846308141184233840a08ca117c205045d101e1e88406855b0ebc15642d784120b5a169c20905a51dbe1d49020877f0ea41df43db879a0f6a22bc3d308ad0fbe1e783ee88ab0f4c22a449589921252219c4cd08651c363b7870c8edb1dbc3b6475d8ede1d723a8c76f0ea11cde3b78736838f1efc0e347098f7e1c223c6c7bf0f191d8e3df87aa8e071efc38140138ec6004a39ec7630e791c7e3b1871e8ddf1d8c37746e58ec61b923a4c7630e911b4e3d986d28ddb1ecc37647998f661e623f3c7e90fcd1e7e3fd879e8fcb202440347a790121e9a3abc8090ead1f0e40887c28daf204436b47a590221e923cec8110f391e2e408878a8eab20443aa474b90221d2a3f1c7e50fdd1ec63f287b08ec31f943b047af8fea1eba3c8c7f50f211e1e3fa87868ebf1fd43af473b8fea1cea2cdc8030b351e3e401878e8ea7200c3a9473990061ce2389c8010e251b1e40086c68f2720043c9468990321a223e4c8130d111f1e40b86888f8b205434447c3901e1a222cdc7e30b3513b63e284ec8e271f0c27647118f9213b2387c7c709d9071e38881c68e1b1c4c0e346db8e1e071a36bc70d038d018636d806080271b5c00946d38da6) (ReplayFast.packedGroup 6 0x2f045f9923f18fe34a46868563189a33e62e28cf8a0df1774837523f80fe00ec6308cfd04321c6c3f1871d21961c543c987850232084c102826f053e1cfc679923f0bba41943038459095e105c680523f9a220bdc149522f8426496428082f522d22f0469482928fe748bc3f947bf807e45943df4d2987660edc9224d218c5a181268ac3bb1551320e14f8c7e903315ac40c4c4d842e2dfe845858494a734a43ea42a38b0a48bc3f0407f96fe294c03f851705463134690821924e61c643ed922d0ad615a4641923f1a2949ce03f85311a422dfc529926f8a2e086438b906b8f9a41aa933c5311a6f16f42a94d21854631346908b7f14a601fc28b82190e2e1f3469b925f8a6241a2923c07b21be154a834c5c70aa534ce04e8571084a101a694c71f042d2dfe03f8a530a2e085c529803f0e321f6c529807f0a2e3434834856b0ad2499a03fca5300fe353428e8b7f042e1c643ed8d330b092dfe2b58569191a48fc6944a5394a62dfa3bfc42500121dfc8224a538546497c61282a324be294c03f8c3f0b7e14441da83b700ce093c29592338aa645be3e9908f8ef20f6a616c4171859294e5298c4496f72dec019802d17812dee5ca803916f5294e151925f14a534ce2e28d32997b14c45fec51120d52f762988552971b2e343ef4ba18a2214c42de855322de16125c6c6ed248527ae16182c513d52dfe1518a5380fe3134200407f85460ed41db90dd04aa0964529807f183a49bc612407f94a60a8c1da83b721ba096c12a8b7f00fe148c10a8bf30546294c1da83b721ba01fc5c6851d04aa096c5bf8541049e013c38e8ba10dc6491a5c6c3b5076e437412c825b171a2f74847920a80ff0ed415183b721ba095412d8a5316fe01fc10c4b7f807648cc5bf407f94a60a8c1da83b721ba096c38e877900fe2dfc01d83e1172901fe1518a530e3a1b8c5ee83b5076e437412a92330a82093c0278c4d24a201fc0818bfc9863046409d4bdd876a0edc86e825524661504127804f04b232f403d4a53876a0a8c1db90dd04b609545298bdd0a4230c493b8b9498632f740188a530a420a8c1da83b70a82093c02782190e3a1b8c3bc807b100649ea5eeca5305460ed41db8541049e013c86e825b04aa30945c1851f24e60f843bd86e500f6040c6184a53a4ea0a8c1da83b70a82093c00f90dd04b2096c12a8c25172a32d4688803105fa327410a871d0e321bb43ed830f19a20eec93c829b14a60ecc1d880c917ba265493dc10319f12f761d983b706ba0e0463f82890ac6343428e858894a70ecc1db83b114a628fc064835d12ba31fc16182890ac62f746865279832249e40668bc0a4f303ec93480b8a4eb49d429183b505460edc86e825504b649de9399166a4eb0ed415183b721ba095462483b505460edc86e825505fa306493a830f184149d61da82a3076e437412d8255170631346148259183a0ecc35181df039e0ec41dd843b186204340818995133a0d742128c15247e30b2939c03f00662e0a938c5010511350e08c83b3076a318417485ef1a8549be1da83b721ba096c12a8c4d18522e0c5ec803302ce494c37086f7027649b608b81191832318461a526ba14e0f82934c0910126499e63f923f19e5499601983e1214e01ea65ec1031979498e3c0870ea49f00cc3bd87730dca1f3403e834b21b11cb639683e097ef00b4927407f80f601fc02b816717ed498602b924ea4bf094c90a525d8e9a1b6a92dc1a7027949661d983b502460ba292bd05902d549563f18604a49b00fc9268218a4a7015c03e52518076059c901524f81f601ea926c71724971f3490d524980ae491e0b3807ca48b028c1445243812202da920c4f9049d48fe1d983b7247b15ec0568288a47700c43d55239a31e154a91bc56b0e2548d62b88406a46700c40178bd8a30f461c3a751918a2e46443d55231899a03740e3505d928a0d244a44c6f822e4172626c3b5076e30462a3806f049d0a8e1518c1118de1474626522f8e3e0862639c5bd0b0931963a7870302d531861d983b518a304b42fa82e8989b0a8c60882170e321f6c6268c5098b302c48ac4c4d8ad631846264c558fb6160a628c5850b8a31925eec51d0b092ebe599834b16090a8e34d83b30d260874151828d052231346378c59175e315418382ed18e619f4628866906ba2a8a5d7c2a30522316410e828d189a0ecc1d883bb175e0bec628835d15352ebe62c83bb18de1a6c34983b1245e31ca151c21d175e48c45ee80352466315491a8c5907420bcc186828b073e31446398c6f189a146415185df022e2db416a8747021e432c3f5813b069a18125b6c349068e48e2151cbaf16da0ecc1d383b5076e0ec491b819303362a6c5468a7f155a0d94191832505460a8433090d4a47304ec8868604a46f0ec4515523598aa2f745d781cf03ae0ec41bd81a3077606dc5155233a4622f745d781cf03ae0bfc1838c59036e068c10e8c7318b21a6c3498c6f0cfa19a451c5231861631641828c5507760c2c62c831118e6087434d8693076231bc917c67d0cd22ab2916c51120d148ae04880ba98c30ecc1db85630ad20a240568c60a45315ac86b522786ba0b5a912c77907c1488e0d2813ca0bb04ec82e87aaa443015c1f8521f807604ec90ed05d0431486e29890d8a433179c08e8456a42f177c302511ba236120a90ac3b5076e))) (q (q (ReplayFast.packedGroup 6 0x2ede5e78ceb177e14540ee869103a21a7c5db803f007a2eb45d48d2905f22eec1e2833f19cb08744074bb7979e33ac5df851521322eec1f0877b0ee61bec38f87cd043233945d6862d17ae0c4417d8ba9176e045c09e81a708e22f2a84ccceb177e145469491671759417e37d813c9a530c1418382ed17522f5c5db803d15fb177c08b83e10ee21dec3bb810f0df62bf2680c3d9215533ae675851507c21dec3b9871f0f9a33946948bbb05fe34025dec553177a01ea694c62d17ae0c34680c21917592f165e290ef176133ae01f803d175a0c2c5d44ce58a2a134490d8bc521de40cc5d846758d5e19d266dc653031a0dda4fdc383070227ea003c51f0fd61fc40878779000e0f82666c5691397146c93a45e58bca18fc16b422b9396478c4e64155a35e154a06cc05f0465018604882070f0a435c13a83d30f261b1c22c845702aa036411583eb21321d5c0304cc1827a32c637b86ea8f332f843cc87469923068c8324c87a0be0862641c51124ce31f68c7821898c30e9414d4c4981fa02f2622c093016d046e1e9811b011e1b1a0c1c183094d30d60498c34987314c402b83ee986b15a42034c2da0de068c3f890cb20c930a6197824c9843192c33e4c158a6647525f7c6fb0275183e307867c96e709fc0c483708e4b08cc165873b0e492bf63f188c985ae1ecc1d3c3810c0d08c6118916b045d08c611785db00fe32745e08bf304620c841938329196a30546148d0d184200ec2ed8c9d022e2f041478c7f04321c74865813d0276079c38c873b0e361f8c38a810f0ad60dec5b9807f040a0e9c1db83b10bbe0b5c3038a9706c60d943308bef035e2bf4464870522c20b22614c521184130565f9920b19a232745f9811700761c74865813d034e3404238831a8463045c01d8b6d1a2208c46688215022e1c5438e810f21960b5409e85e7034e33f42358d00846300ec08b807f182a08c25b6c5210bbe086416a8723821e1c52118cb6d0e2a086427184df05aa1c8c1184b6da06a043c5b64c218606344260ac28f19051cd639a8c7e97df0b5416b832106c606bc8d1880897c304745f04be98a4600fc10c4be18bce11625ecc29f0e7d2f5691887c697a3004416b4bbd858608ca5d5c5230da700fc1f042738eda1ffa117c5db184a2eac11782730da5275e8b790d88da7308460e8c190da62f641848c490a3e177c4eb8c151a5231142b18bbc978f1f8c3ee49d7983a0c2462485df0a3e30845e38005023a30d44eb866b08da30e25e3c35d0bbe0b5c08787eb0c0e19a462246d3983204c4369831a96d3179c913471185ae1d243884afd80fe0e9c15282a721a91cd614f807e8da7308408b8c450a361b4a139c5db184a08bc60e8c1906020c0c5ec8c490bbe147c01e837b079a2eac5b4807f051e311460a856b053e2f1c54b91b1022e01fc1d386fb0e6a1d2402c813d027609cc16a817503ce054457e4bc7807a445257ec6d70e0a06ba4ebd1150c0d0166102809500b2004a3a9c56b0b1108be117851b18890d3e08b803d027642cc16a422f9832275c5ec822f0ea631241a785df00fe0c841da83b1023a0b543a3810f0f321fac22c86070c0a0d340a38473149612bc61c475380fe0c842378c35023a2f1a117cbd9045e04741a7c469186908be5ec807f06422eac117834f178e31221a7c07f0642177c57e422f80fe0c840008bc71892001c3a087890ea608bc1a7829f077630541478c20978f11bc61a85e705aa43dc1ed49d798322eac0648bab007a01fc19089d700822f1c1a2807f044a022c1ff8266978f013c0348c290a7208d45c1d2250e51275e03f8345044a0ed45c1826502ce275a5b6c23109ce0b5257ec2d5244a1d1a2edd22f24ee2db461285db18920bf417b8bd918422bf4369c03d07c21dec37d813d034e11c461c45dba45e2db4612927717561b4c92c8bd9007a0ecc1da82e90222318461a85dd190e18148338c450ef641bc37d8c21027a04ec17581e70bb63072369cc450a0234a460a8c61186a177403f856b0da600449368bd905ea308433486070fd61e1414f82748da714046948c150ad6318461a85dd0da62f6417a8c21177b19a430387ed0fb64122369cc61186a177491f87f10c0e14046948c1505c6141c108807f044a0edc3348667184230e41758c1d053e030c3698041170609940b389d48da701fc6948c15053e00f41e682050052013c616809d0da61cfa5d3d23f0fbe16225b6cbd105f249dc63082f305da2f545b68cb517d233046488cb096db2f541798bd105f60be493b8c6116da2f04668828d24fe31fa5b6cb6d174e2fbc146927f17c12db6349869b0cfa2f1c5b68c9117792db61d8828d16da31f433483bb192b08745564b6d8232177401e807f076e0ec414f8c9516da49ea64ac3b5076e087453d4c91a0de321e91f87f0978f2f1c66d828d24fe321a5eac2ed05e60bec5ea8ceb199a0a3493f8c9497a32f441768cc905e633941468c9124ff0eec03f83b707620a7c93d527da06a08ca93dc21d14fd49e60b390f4a4ef49dc28f85191a1949de91792770a36355428d82fb188949de61282fb1a2148be91785230a3a3432917d169245d49d61f09273a0e216126a1c05524052bf60888d428bb717e463082cf07660ed41d8834b069a2bf40ba8479095206bc382875506ce47e42ed8606a47f1de4833522fa45e) (ReplayFast.packedGroup 6 0x17062998055046516d62ee866921c1134e69190ef18e112d629985310967304c8778c2a8917122c5fa44538d8e114c389448b8072017428a83e10ee61f34244906917fd122626885330a622f7c22ad0ef17f1114617c8305193110b626885330a62109e62e90ef19e110762688c7521de34921f6c4cf19d50fae26885330a6231ac8778d1c87cf1bbc8d8409b81621072030c5170435017603084711a1601745e7803907ba01841f384671a7e351c604877b0df6026a1f3c47500c10e8e1ee905f0ef5026e02e8bcf1a1600e40d2906480bb34d4685806108ea302401e84711a8e0f743b887930efa119c69f8119013601746958487084a1164274840480bb342c0308475181200f42388d4707ba026c3b9878f0ee21e4c3bd83a300ba054c2338d3f02320f345bc84c51446323c103842707da139c1f583e708b2004c24580950e1a07cc0f7844887db109c68584cf1a9e146c5118c8f0ad6081c35086910b9a01842338d3f00ba11d4604803d08e2351c1ee809b08f61ddc3d887710746054c08c83cd0bf22de426284d107da1c4c2f1842d08a212d459e81e7032e035c3864451898a133c26884d30f861fdc3178b59087e2d02216c4cf09a210a422844279a16133c6a7851b1446323c2b582070d421a442e6806108ce34fc02e8475181200f42388d4707ba026c23d87730f1e1ddc3d887710f2604641e68b79098a134421383ed0e26178c21684d30f521a24228c5b5167d10b626284cf09662d5433285b50d11109e23d84e70a6a0f9c22c84890d12134c2e0844681371dec3b883a300ba054c03084711a8e119c69f84d11a3e43bc63682050136121c1f68d2b0c3e10b43d184828137134468f90ef18da08143bb87b10ee21e4c3be877b074601740a98d0b00c211d4604803d08e2351c2338d3f02320f345bc84c508b213a42f185e109061e8c3d0842d1a56101420480d7084e026c3e3870d09a6079c25a442d89a243bc6368205074601740a98d0b00c211d4604803d08ce34fc08c83cd16f213145118c8f07f601645cf816500aa1c3404c801287db017403084711a8e119c69f8d0b079a121c2288d2b1446323c6a7856b0a361c4a02ecd0b00c211d4604803d08e2351c2338d3f023217e41d18b790d421a4426784d1085a34ac0528d4f082a34d42e690bb09f22ce43b8848b09121b243c9845709ce17842f38ca700ba347c8588069173e059c1788cc680bb13141f883ed00ba016c214845516a22d3c2e0862f0f2f1fe43e2445583e61c343d4442d9a16018423a8c09007a11c46a384671a7e046424384550f2e10b23d4c42909a61a223cac05f0a720fba2b7c5dd14064192030c0611a1515b626784d1084a121c53240619aa6018401e8c0908d234fc2ee851f08e6351c1ed87770fc641f46a740619aa6147c1f087770fc61ea42ee86051aa61ea48b78131089e1e540308478886307cc35a912b055343fc31a406189520e8c2ee851f07c21dc43c9811908ae186c0a987770fc61dec38f86fb0efa043c3b983cd16f21314832860703ce05dc31e86ab086218d41a2816706960d345cf821905aa0fec6208ca71a6a347c2b68d2b092a288c20b87ad0ec6323c6a78bcf0e1a1f1c154856f0cd216d4030842b0b3515b634881d109a210942b6905516460bcc1e2456d812e016c20384eb002510c60bb87fd0fee1d8c0e387c30fea025c218856d080d45be6a987a90bba147c1f087770fc63024303916f244945de2ee90a8a2df199c6a747a98f2a354c28f83e10eee1f8c3b8810f0ef60e8c5bc84c5099e34fc1ec90ab194e45bc3aec5df0df6147c1e687b3022e181c30281e702ee179416b82d5095e124c1c081510f521eb43a6875d0e1a479402c91768f2b354c28f83e10eee1f8c3bd86fb0ee2043c1e683a316f2133c3ca8d3f07b242ac65382090bbe11946a3846918121ecc08b860503ce065c16a922f0962181a917c4c5099e13445a58b3d02ae47cc06b879f0db5489e2ef86068f2b354c28f83e10ee21e4c2ee8459023230243ca922588e6351a670c15303e61abc894912a8f2b354c28f83e10ee21e4c2ee8459023230245f08ca70eee1f8c303866b05ea33823c3c5690f2a1e5c3c387770812000c85d521d80d242c2905c51b07b5478e3688776a347045c09d49f993f204ea8b7c46918114586280846295df0b04577511586161a02886c51b2099288e26784d1142f02b42bd841493f31bdc216c77707b90e8e1d1847308ca11c460491151a15036e23e847b085e10b486a40d781ae036c36343a3942e351c26789f904560e8c0e881d914460c240dd4a23942e0c0c1d14a17942e30246a384cf13f228760a3822a942f354c6a384cf13f208ac0c883a303a2076409881bb05d60bfc6538c41022e00ec290921d026d28462678d0093f327e41d14a03a21a181a4fcc6990d221a04181867a87471a6434883a30cf6351c267822b03a207640a380cd03710e8e6a384cf074627ce308822b845627cc50884b1142d27ce25684af14390e8e6638d4703a207641d1814703750e8e0ee869f099e0e8c17b8397067e27e44f98a03069228524fcc4cf13f228144fa8349143527e62558a0913f20d2451151159a7e354c86bc1192167147c87a509997de1dea5a6c03924492ce626784d116962d3421f8b389a530a7c1194ceb824a118a5dfd2250fa5)) (q (ReplayFast.packedGroup 6 0xb5c1ae8c851446315c68b464d8a9611440988c5f083a144c1a2862d0cb60c5c5088ba907a6177430287eb0fda1f6c326465b8d4a07840ee869f05e60a2c19f82b88c9b10b466a864d190a17fc691464d9446345c69185692091137e2a5921d0c9a122450884df17522e7c32d8c2b08a20bec20e862d19e2177428a803d222d196e90e845519e1193690e8c5f00ce10b435081e103ba1a7c167864d067e0934127825318561a1428b865b083a119c5d485e718f708245118d1707a2085c38a871318af15a4691465b98be094c2a585f906320c54098809b051e2d6a326d21d18be2d6412b91570cb6315c6158307083a144c62f85df0c9a1d1c3bc912319e1315e32d8c09807610b468c8bb78a2e31f45a0465b885a1a840f0854b08a230ac28b86851a32288c5a08d231a2e1f3c3ed907a89bf4874604448989a22eda216c489085912d608c845702761164302860702a618ac31e91728913315c298853309120d1429784df09ce134425a841d18f643bc1fd8bc50cb60bc46294c7b98ae00f426f84890a6214cc25a841d07c21dc408783450a5e139c2958c5f0c9a2d645e2865b05e2328232dc03d07c21dc43c9810f022e43d416a815f065a1d3c23387a11752120c22b464d863e0cbc650811705a912d662b803d18f612d42988533091214bc29684df09ce14ac88b862b0cb6317c85883fb0c9a013c5e28c8f8206499232dc03d07c21ddc3f18607222e2dd426284d121de196c3e2874d19120bb46504c89807a0f843b8810f022e0b548f290f48cb71344877865b05fe33525bac4d116ea43bc5b54c7b89be459a62bc4df0a9611448b484b49813317c12b80671851301636f86f297b300ec09d4bcf98aa1dd25dbcca121de314a5d4c4d118d243bc68d44898a6614c45cf84df09ce2ea42448bcf176e1074316911708592ede5db8ba909122f3c26f842d22ca2f3c26f82fb043212d25e7c03d08592ede2998531173e14ac0ee869f067e2ea42448bd918be2edc01d802f096a30145cc4bb78a6614c45cf8ba909122f6462f81dd0d3e0cfc2958bb7096a2f3c602c25321cd2f3e5d484890a6214cc5cf8bd91942045c5e284df179d2f6629984df09a243bc1fd8c53170e045c5e7c16721ea10b25e2c4d1173243bc5c34ba988ea2ea25dbc4df04321c743bc842d09be0f825d4c54b0262206425a85330a622e7c26f84e7083a18b4216803f222d2e7e2688cb921de315a5adc4d117892d6612b90e6896b134425a4b51840e2f625a7cbb717852d0628b9068967b16f42c04b2b899e1344577c0a508291e362288bdb00ba2fd422ac51722d1114602e84510f1a2064244845508d630045fa8515181a105c5fd856907a60c3417d8bf117ca08242f3811d0e220d741468be288ab2064607881915de017428984890f1a11443508691082e2fec5fa8c0d0b9a2ffc1e885690b7a2cac2688205122a2f7c21284549657423c3874aef899e17742ef8a65980234045f2481988e611423d4c1e103a204323c6c451013619762398ba88bff081c288923688a31a6434885ff222a17fc22883110cba355c6a5866d14c9197632e86670cd62d0232ecd490cd20c2c66f44518bfe026c02e86a10d321a440e881d90b9e1e3432e8bcb1a920a4414685bf078e337c6458377166a2c7c1dd835d08a11e3635081e10d2207442678b5b0b7e2f4c148828d078e1a145778b2a8cbb19742df8b4e8cbb051c5cf8a768c3f2f3c53b45ff980a303404d8ba900ba1a8434c81e10d220744148828d01922fc434086850b9e0f1c33685bf166a2be415f89ba891704742f3871087d703fc921409b8136288c02e87a90a220fac2448be3040e15ac245846508e230046078bf507a61e32245c05d0f520fac04d8a2317c630142b585110916303c2338c010c3e2fd2245c81917e90fae3d48b5901360fac02e8a23182e15ac2888c2700720f843ba87db18e630ca1f5c09b0f5211cc1f54433a35e43621f5c05d0a22288c21983eb191632041e6846919120f7c3bb87e30bfe177424545ff94460c4464b448b8cce17fa1f5c20700ba1444511846907d6122c32e8cff07a630243eb8b508cbb017423483eb0916144432e83111a8a179c332c2f9195d122e245805c8cbb0f342b582070cc90fae2b582070a2219741e6881907d634f43c6c5dd0ccb44641ef465d8ad6081c2888cff085a1974681443380ba14445118469062210cc6408cff085a340c68982070ad619761e986670bba41fa219ca23080610cc64b862d18f510ce6638ca70ad6024401c8511098a133c268904d191e0f84332865d0c2e1dc43bd87750f0a1bbc3ed922904ea48ac9218c730b0a0eac25784b101a616cc59e878d0865331e01c8469103234f42ee8c8e90330f3440c907107bd329e1888d4a98f70c1463d4c8f8ad6081c28883cd07c21dc43ba87130fb615342c247a996b201746068c47191e144c3d44c8f991e00e46874725853e1c92647c05d16b230346238d0f08d235041888d570bba0c1488b862d1995310602a9020981315ac38985e70bba327c17e8d12979f2d6c5cfc4ad16c12de691c821896b3026c511821301620a525a8cd0f210232025a7c5c71a712d061858ce8967f10943ca4b3996320b0c56c4a65861633b23d8cc470f530c446ab448b8a6614c4188841c8137026c239848a8c3f0f4c2df927307bd) (ReplayFast.packedGroup 6 0x30a627984ef065e30a401082e889170f4c2454c4d8a3a3132653c5f32381325e2d3920896871a5c5a14c9183e643aa643c50720c132162898d209907144469b4c2d8a3230b2624c02d189131ce2888c7298df00ec6374c7d8a2a493263dc1ed23e91fde0f687f698db00ec10c4c6b8a2a448a633c0351921318e01c83e098bf14449334c578a2241ea629c3af2461136626384d8989f1ad440b486982b621a261cc38123f130260f6917c87bf0f341ef473f840e1cfa3b7c6bd0edd20660988818978b003c6364bbb839207540854bb18a2a200a5d4c0910ad609d25bac51f07c10cae30e832a96d709e466d4b698146027c3424b5b8d3a1a5c2fb859e945b15cc20a4869847a0d02433c5330465204e0f8816a8fef12b4895475d90ce21a428645a58b4a1432367c0e103fe452a352c1ed0359196e06a80d70dce02da2f1c349068e286a2eac6b523bd16de2ef82d489a71ad40f986cf23e5124608c81171949091e26785ed08c5065e0cb82471a1d11de01d8c86848f065c67d8197048e309c0cf854b08ee026c5e18c830efe33d45958563174111de0cb8247184e067c01d8c82848f152c2288131032e119c007819f19fe04642698b97005e0c1c65b816724921b8437b813a832f11dc24883450baa16dc28a8467001e083435081dd03b21a7c2a5819708a204c401e81190d4a0f843bd86fb048e2e4c2f18b7c88ef16dc2a58477061a17542db8515007a04641f0877b0df61c7c10c865a88ef1e3423b84208d4b00cc0cf851524d6492232dc13d08e22eb40d28c3a892311542db8491175a0c1c5dd44918baa14542a5809b006a04641f0877b0df6124460f830d1966178e0d1813c8923067c21685150a96026c01a83e10ee61f342aa85530d661dec37287710f261b242ea81190b6e17e400784c5060e2d9c32d8b8500ae30e492983f124ca164c0af816508f6477c06a87f70ffe1c343e184910bc6116232dc13103a20764268825708e230cc61d81b9034a28b421f8a328bab16dc23385d5179119363ce87f68bab152c04d80350a2a0f843bd871f0df600d410c8c37061a0bec66e8ca50346425a2dbc19f08ce16dc326803d0a2a0f843b987cd24be34ba2dbc5b7032f065c28a85d50c9b152c23a878c8bab00f41f0877b0e3e086462345b7832e14542a58451007a04641f08771021e0bec186828d195a33a45b48c928ae31c4c2b18b2a8a171ad48f344df9876069c61141978a2a10b42a5819708a200f41f0906b0ee5065e0cf851522d214541ed87730f9a499c619400f8a96003c2288c130a2e31742859166801f31c40cb8c69033e31742a5850b0a2a0f843b8857118d611c463a85dd0b6e318c36483cf085a15a4389800f09be1fa22dbc19f079e10b45118c4f0bfe31c22b8c197026212a423c819f18ba152c285851507c21dc43c9877d032e31a42b885b718c6121c22c84e909be10122dbc19718d2152c62e850b033e14541f087710ef61bec2db87750fb60f3c2168a231656313c6338c710ac617fc2de85810bce19b462982f718b516de2b892231761065e62e819f079e152c28a850b07c21ddc3f1877b0df61dc408784cf07b242ac6298209089e15c45b584c508ca119c6358c750bbe065a2b8c4cf0232045c6348d0118a5142e01e803f08a2304a26fc42518cd091e022806704a6091a269c20b089e1a840ee81d90d3e01140338253060e091e17d833f025e142c8e08246896b1c5c10c4489805e49220cfc19f0a22134a0cfc4891752119c2448ba909a215c48778427079a137c5e288130eee1f8c3bd87710a961a942598451005e067c2328c6a89131a942598427079a137c5e288130ee212d42448793021e152c22885d516b6059c32d44b58d4a12cc17d84d10ae243bc1ea8427079a137c5e288130ee61e3c3bb87e30ef61bec3b887930a961a9425984510baa00bc5ba84c5083a067c326845708b21d740b2815f222e4194315862902ee12d424187a30f3a319c38687b50b6e03dc895844c8ebb109c2a586a509662d6c2284571884e0f3426f8bc510261ddc3f1877b0ee2152c35284b308a217540178571033e34742328ba90eba122487a84df178a152c35284b308a2059c1768b9e8ebb0f3440987710f26043c93c90f50cb7057c32d419f883a1bec0878427079a17540988b75098a133c254847907b2113c855864d091208240cbc7b3222e43d430382d5032e067c3ae84b1245d15c621384df178a152c35284b308a22d6c0b3857096b7175487a44b389a212ca352c4df178a10b4269803124dd134e26884d2884f1344213465b8bce0b5422b91f70c46446a2eac119022e196c5d485f50911137e1fd8d1907f6317c26f86a10d2207442a585d50b8e1a9466a83c716b630ac12983071a2a2e7a5adc5c7085a145c91c82168d4b0fec26f830d185610b42a5830f0f1a00ec5db465b899e044408c8463175115c61838b9e89bf137c27e841d0c9a0fec2b8464d899e17742ef8ba9215612222b8c64d1856080c62f8067083a144c26f84ff09fa13ec27c842d0a96196c352809b0f1a2d6c02183ed16562ea468b83d30e2615c464280a30052048c63d84888d4b19346048c2a8cb71c542898219007e33c2326cc5f00ce1074289842d0a961144129864d173e0bb417f84890bbe045c66a8cf1079a00f432d877107c1196e104810f0e26)))) (q (q (q (ReplayFast.packedGroup 6 0x26c616c928306e9269659a82c315d11f9e30e834904e516be1d0860e8a7727bc32c869d0abe235c573853b0cb2157c4f589c30b5e0d341a58ad1175d16be2af89eb130e152c4d8453b8cb2157c4e188d713de1a74573855f130e157410e89eb134a235c29d854b0d2e16342d7899f073e4a5c3f34b2d91ae2b9e92480c3019621a24c7c98f15ce26424c9c99320ba26961a6834b131d264e4d28953068e264a568c2c315a127be2af89ee96530e7486249ef819a157412f865906a60d5c4e188d7068a14ec2a5858d0b5e27ba57bc6b70d66268a4f7c9eb130e267c4d8c9ef136116be35186970d421a3c34e83a1052619f4107860b0b4a15d42d7499f93d6267c50389a312ba263c93989a695db0afc56a4ae7858225fa570c6970d1e426a503c9b30582459c4b247e7873e1f9c14949b3931a0b044dd47e7841e49143f3850c933f260c4c4895912fe2634951861d070609ca4c2c9b1133e26124c3c9b3130d26c64d882c3057e2ca24f7c6b503e6416c30d8103055126ce4f782c5140d26c657082c515d9261e4c389b2933f267c16089b093df2cb415f8af09387270c4f78b33057e2bda4f7d02315cd270e4e189b893d727bc4f589490582250a503c2c315c527be5038951057e27ba4c3c987058226824e1d02313491d2e2e38c4e855b037415646db938e0d244e1465981124a32152c21d2279066695292a902a206645968a6f23ee2d820ccc1510c3a0eb426381f323c2416437e87010e961f0c3dc91e52256196459a8a7715f2425415281990db546a625891a8a55f0e4416c8b72a55b0874955c39f05352cc60549298962f1adc1df4a5d94ba2c5c1c08b30a4871a8c34b86a10d1e09a4149820d24853f467e985bf1fa14aa65828b13149a459c58652a781c210da952c6b50d6e2cb2139c6b704e54a8e16081f103d62702950c697051e0dd494c529f80ae40828b7c9f70692281a5d7d16f175d41ee35b907aa12300c484882149a43146c6904b098c361874584529b83f24a6a94ecb2d1a7e2c3294dc1ed03e6271a434c86923d94a662ba8288a52f15d41495295966a297c1c08b18a5270e8430590f2a52328140f38a5ca51f083c1058294a51b0324084528b852e0dd414452898c3a2c1a943c51b24c9028635186970d421a3c943409f8142027c0f1446188c2128a943d0e5049d4a160ab91faa507074c19f528188e211945ad51ad839646b293fc3ff0ba140b6816920ca4fb0d5c1e151fb895a05dc82a518987b247ec4964c7b8962462463d50ff86ae43fa92bc61b02a6495c31a527b86960d3458252798c1649de34b868f0cf91f9e17087e6a4e70cac381526f8c1617da936c34b21fd474e107820d0422474a935c1f7088213728efc33f067a056c12551ad83b6042a87fc1f323be43fc35a91aca4cf07241e35259a24e44aa195c1f3098e18740a883ad0d6612c489587b90f6a1c043a692110f8605ac19591e50c7204cc01782d700aa01ec3718746a49b0b641ba5249841a084419e5243a1ca15d4286523f8a76158291bcc39070205d48e84d2b86aa34aa2d2c5a90b4948c66c081671c4948be1708374a45308e403851c784220f642fa850c8fdf0d548e382370fdd48961ab83c8a35b446c8ee91ad0179488e1ab83990785487616e833ea41f083c10687ba89af07cc0a884d6a413130421051a9a35248328fbc383212947d62ad85d0a3e7495c31951df8d6a1372894c3450785135e89484d6a32b0e5c8ca467583ce1aac25891a90ce945b68b691dca38301cc1345101a202136a548c153152146c611b8266a35f07cc0f78976a3131c1c89551879c1a18b4708517d80d210da381c1510d6647748f085c70e061ff405e517385b20c6a8b7c34d068e2c428b3c4b1070634e289ec35304cd1dbe0a8832a8d7b1af489e876ea2cb1ad488d44838c36120a88dc1f32235452e0a8816aa26f43bc200511ba30e4792886d10d17b9446630e834b0c69445e30985289f7319b43348fb8a22b195c3e150598d6a05bc82c8632a21b1f2c875d03501b1438693e8714a1bf105c7f950b18ad2313262acc550e3142ae2b58585213b1f5c3f087850e3e412c10c40d98a72036225ac739096907060f58171870620220b6c171038205b284ac6b721290d3e19085df069d25c64bc89711f7710fc4bb4fb19f763ecc2df8fb0a12f278c5548347152942560f89136a11f1954303508180de092a83ec5330b821c842a94d3f8d6e07c469f4b25964a1104596507b83e209ce1df82730c6941ae36e807aa0c316fc7fb505fa0be171c2e28e9aa0bf3a542df8e92a09b18740a890d4a073019c03283429aa7377c07d8d809a9f1ad40f984dc9a9741c485d4d47a07208ca3c0c7290f0242526a2c033221934de0fc8d369a7f479490783be9a3b00bc6bd4d179a2e34747874d178b7e345a69ed12909b934e6883909d0edd34de35e91890edd34d686f807a9a5707fc1e44d2180ae499233dc4bf0cf50aa615484dc9a3f1bb462240bd8c3a18d205cc0bd000602e268ec5c51e091f9e0c083748f77037c15a45cb8f761f9c2e54d178b8e3c1a68ac03d0bbe42a2685c5330aa61f2c3e990350ef2413c1f04d018bbe045c16b4ceb807205560aa83e099bf14cc2a94b4d969a1f7a66dc1170b6d331e0198bbd976201543b8877b0ee640d437287cd1779183e34b868f0c1d) (ReplayFast.packedGroup 6 0x11bc5f94d31851a309467ccd0d076e0ecc91e8cf30ad233e46264d03a09e1eaa0fac1f103ea253a645c3db22263212006c533064215543e59035021e08d400682d4987747fc03d4bcb9a92340c698851b25ca2f2c2e2920b0eea1f6c9708c3b051a41dc645520ba416340a972c0b108414b8e10380910d8d32c6658813aa5c345ac68152df98c6444c79c47f38a421fcc79c52dd82324b6e2ee8458a5b3061c0974d479a8e09d2870d0e104314b3636185cea28712c40f6912c967707b48a144cb89962cea0c5c18b25994b5e0668420a5ab0c3417d8374901b20343384b4b83fe0f02265d2d5098e132c26491d916954b5626584c7099212e45a552d3831a194c1ba52d18fae41da967c34507894b2e1eb92caa59b061c01452cb881a1432252c435086e1a5c2525073831a41ca2ebd1190bae1dba964c5210cd63ce2070c0e108754b1e33384e0a58b139c2a84b3b899a132c2638b3a8f23028c01441798f221c6204cc785013209dc0bc86c6a587179c16a529789864a5a960c6c1078510262b48408a49f00b403d51d58a6601543b8924f206a475235ec1f90d794096812824ea3a305d48e8817ea57f018438c873b059112d625a82c8a57b150412652bb889a4ae63c887748bd317ac2f486a6a56f0e0c58e52b5843a0c723d7c61b0c691e0e62287831869120e0a9848289bb1ae40fb844509b912de83387af096d4ace9588a8512f20afc55452b1a5620b141608968a56329fc161896ea55317cc014910900ce0aea952caab12f60b1456442bd841a0af2951c5950f854a5e1d28682a5271a5c34585cea523155c2ad864487330e64944c611097e1a0a941c213053544161d08682832f04c4882413f832e017209cc13f000a04e293ec569245928a61bf8a28a3d302b491e91e9005129de5158aad07022a6a539c37f14ed29765398a5ca10f0ac48434b5596aa2d842578a6ea4f32b1c2578a32a4e71454631506f8a3241ba616c0351859431629190c4936707bc4d9526f8d664a92911c6c124454876312921c8edf0d2c3b750818a8e4202229c3d308a5036e26680da8cb7023432d471184121c420a6c1510299490e1eb8ae6a46b41c41ed508780ce421a3d7c7af0ee91276055849d031d47de53e8a2506fa29fa8dfc03d007e3892879c3a121e545d637787e109c1150e2a18248a2db09e446b460f8c1e2a9a2e5c6b90b96136a8acc527247d434e85b90d3175144f604e9234a237147c78850c58a361454787509f8a2e14742919000a10f150c125505d8a66464282cc033215140b63f18f398bba181a59cca9f06fa28d2307cac305822a0a305c6970d1e19f4307860b0b3d2cc602b80551e712c8601e90a895db00ec6b84a4f8a3a08624fac51b215d19ee308867a934f2bb44d346db8db6293a4d3d29b25211b6e1a686da8bc7178c4d3834d13e92c760bb84ad0d492c3e34b869d24dd2bde30d9288817f09ec05f829495db4a6c0f881eb139929ce539837f07062952539cb1d06fa29ca573c0c90835060613c818107260dda527ca4f068e274252cc27907220a4a092c1250bed27be604908702fd269e2f18b0e934b26941bf838314b1269653c837d1641267e56889a6814f1a8c350857505122cc405381e29013267c16289a481434574050432b9bea03ec6ce42a180be08d20a5d1bf0f6902f62a580bc8143052c05092ac82971a3c57480a115da19644f582a1065619644e180a106a627bc57b899f10122b9c58c8659138607bc3558ae502961d6c3de8987165b1aac84f480986a627bc0f7834d057e291c56e838310121d943aa8b3895ef0b144d28ae70cb202844e186b303de08741a989ef058a0b0c5968ad8854302841508aed843a26261d0829a854319644f5832b033219644d989c315ee0d4c4f78ad10542268c4b28989132e0d34404876702950a8632c835313de08744d989c315ee02845768b2d160a25720a5c1750c7e0eac2c6869d187205fc16782a1067e26140a590238996186c86a4b39843a45640bf4b2d930e12c489587b5052a1d548ba4aed93022652568caed12ba0e044ca432b8d1e2ba432c858d165a0dec4e189eb131e0cac1c883a1130e07bc30e84c70d6a2b4457389a5096244ac3da92111671281e816817e865719642c68b2d06f60e844c3819913d626cc4e1898f0696281c3818ad106562572596c0a1043a0a6a568c61d069609cc2a581510696425469f8073044a2cb24c7cad1131d2cb610e826895db0dfc1c1895a8143408c3478ae90cb202844c34a5b8b8e171480f49b383e2079c4ae499f934a0afc57c48d787220dda29dc4ab14b5028681180a0833326cc4d340a18d1e2ba40cc86590a761a74596821d04da099c03380a0833303340cc45af8fca19ba0ccc353133e163432c853b20ba06641a288d713d616bc568cad1058a2bb24cfc3530b1a196429d905d03320d144f588d7131e16be30e8151074208740f9927924ee16bc2fc924300e641620ccc9eb133e0d4c1a2821d2236431408184450331446e56882c52551267e1a989eb068a281c4cf898f043a171c8624a079346281c4c450c58d6a45b488d509b873a12fc862505d8d1e2ba432c89c3204714ec2e84b338d2e4a4c2d7859e85531ad430d82a8960b0b044ac4ad195a22c1229dc68f0a762ba61ca927c95cf297c51fc2c3147d27be34b869d0722)) (q (ReplayFast.packedGroup 6 0x4c8442284cd09520f5c1ec81fd106e0eb442986b50c3a46544288593087e13543da87c30c6e060c424863d0986215a26ac6b509a907f60fe8bc0a6834d0449a86b912714d0635986b512654cfe066829a97830e5c5e0533d83fa0d5c1cb83c0a6674ccc49b533b8c221a0a99cc6c321194cde9118395266e24b248cc441088a246287fc34b21fd4cde1eb83d9239a127c0e493358d160f1a94ac38125294cce256892ca663165c604532fa65e12bc2588928a65f221c2558884a343033420f49098d8e1b7403e48ff8c3623fa41fc3d7107e1062477c2d906292286058841a907f4c9c254932111fa20fc4848905088207dc43f908d23421aa448784db0f6e191c47788a0a65b0f5c20c4909921220fc450932111fa110c48281f7264e21fc994890f18121edc32388eea6573fcc8b58f0291df12c41eb88ef08354ca61eb84bf083123be0588d3119f223ba993c0cd264b0f5c20d532387024832990c5ad26412406477863d20e62402990c3d507ae03ac21e531f8b4210d298ec1f3165a47bc3b7531b872a0d4464a5319a05e472a898d13108b11d9e0bf876703814c5e2e289eea62b0b145534a078702281a95cd2b908954c4e9868ac2a25f12c40f6912ea62302ac20a48af915e2244160889c9a233444565530f85d20c4a986c97705862a0a985c15106964782984d16712ad4c1e44e882b057e2242982c9d505862502981cd3912ed4c065558aa106fe2b3297fc39f03794bf634585f6a52b1abc2588a06963f0ac414a4a73a52a29cc52b8383163d29ce1be8a7295672acc2208ac2a5f7259415f8a46a5f307343478684a5ef09ec06182948b1712ec2c552f584fa0a4a8f4c94113b60b144f150c5a47a0e448f4509fa13e431477885111ddd4bce1ca829aa5e3345c84f916920c34bc42e39060a5e33fd42e2900096970e545a552ef85fe0a5a7e8d02b1fa14bb654382c312f530863608c2096f300fc2998b788f23083c03483d500821e42433c29f0ad6219c005827498e715ac6394f319e6240046868f52a3670f7c01c91b287ef0fdc27c8414a5d713a416b52e98cd2177c9708606a5cf1f6c27052e5a46a1382970cbc709c14b4607f81a301714b0e3c292d0a55b1f5c63943e780720f9a942c51f2221413e280904ea4d3073415d522f872e436a905c045043a022a685c5151a1547fe28a853302a947de1ca8c94a24325bc1a4896aa23f0a6c051829287cf145407f83e6822b065408a813c97a3087418a4b4186ba2f4413b4a5394a62d0288dc2170e321c5c3ed87cd168213946394ed59daa45ac7d550aba10244cc8774a0d807a4482310c4411419123620186230c4212041f2848d087a16343e1400d8bbe0032836d11f027110ce2198bb0a09f09f42d5503b849a43740358684a03f054492e876e9a93162481d90cc9a6305d41c081ae9a2325f41628aac9a1b147414f85c52155341e14f8ba8845b043c10285df022e1c4c363822d0b6d287e50f915d13c933f606692ac8be317c41744cf9843a2962250c18708ba12825b5c39116d533ce5d78a1e99df0eb40a8870c8bfb17f42bf866e99a3074c1ba4cb58c4a0b741a14c9d8d6a4a1264ac6c3078531fe2208c08984b193c9174bf3873a4b025e0c35107812e561c5835707810b4e2ef835d05a52dee08e92c28e47047439192c296db145c10b4ad5823a2db239ac69506e91cbe29185171f551a6e28d85150a3e407a2edc5152235173e01c83e787ce02e227bc4f909e2158215ec4ff09ee1582114c20f0579075e16d833a836f01fc1d983b5076e06dc63f873503ae2f042ed8c9d0b9e08a41488cd106ba2b3c53e832104be32d2114c1d7036e08c414983010451173e0eb85db193a2f040db873518fe343403f83b30d461a4c1da83b71a0e173c2df8add15aa0d741908cd1196a0a44180823084533434612851d036e0a4c0eb82310bb6327463f856b0e6a01fc65a8321042e1c541878785021e344413a80110b6d075e0db8c7f1a1a1cd45d4872f0f1201fc06c8cef036e31fc686873517521e143eb856b245a341c1fe81b718fe343439a8ba90e661bb493480b1172a2dec83641b79a1a1a6c34983b71a6208a467c8c25051633440db83111a2219f4334821d151106de1bd83b3039e075c1db83b1036e08748fb4229876e0ecc91e8cf31a1a34c45e092690ad21a6c34983b104520b0c15f80fb172a2dfc612828b19a233f43ef86ed1a3e2fcc1888d110cfa19a464a4d1f806a068c05d4cfd9a1a34c45e083b7076648f4679856916fe30941458cd1039e075c1d89049245a13846888d070caa0c4413081b714ed2dfe28e8b7f221508a66988bc1076e0ecc91e8cf31a1a08a4612910b006e347c38e42299a1a34c45e0828b19a233f41148c9c99fb0ecc1da8c5105f60be467e8d11185a2fca114cd49051633441db83b3247a33cc686856907a201fc102869b0d260ed482783111a2219f42ef866920fe08741148a98a09f33441db83b3247a33cc6868d31178249a42b483d100fe08140e781d7076a0ec45f981b7006a045c0d18c450dce1bbc36387e1044e16141608a4a9a930a2c6688d31178234340e781d7076214642888d111a0e0bec64e8d4904c20c441838bf3036e32d40d183bb145535261db83b3247a33cc6988bc124d20f4403f8205172a2dec02a8c450dce1b1c08e811719fa) (ReplayFast.packedGroup 6 0x18dc31e849f1255007601383e308e21abc2fc83d707b210f424f814b003a060c94d91070f721edc3e087f90fca1db40b8888b12560e0c338417182e2216429a834d0c6505c61c181710ce20d34435401d87b20f5c24f86af0bf2131c281837b003a1a34361819510e621ac42c885d10e218f43fb8381075e16543da87c30c36187433a885e832b1b0c1bd83d907ae127c35784c703e644ac3da86390702065433788d912720b0c42987998192107a337c1f322561ee43fc868d0cde1754319861d0f0f238c33ac351136223ca337c68d068a0d2c0b0866f118a26c4461466f8d1a0ebc82a80cf01ba409c47889b111c118e64458879110a222429a83af0c7a4a8a00ec01d15d221da00ec5f90a0618bc1bd86af032a42f4574801d0c7220bc44a80d3075e415231cc16102be367c6de83070b5f45ac6c1443d8bf218dc345843d239a052c24585af10b20e0c0c1862f95d2216a2d7c5f90c6e122c1bd868b0d5e131c0f9912b0f721ed43fc85af0706060c3178ae9117518be35785f903e644ac3dc87f90c5e44a4319462f8c362ba445245af8d2e18dc4458879075e14d431987c30c5e0d342ca854b03064b3444445358c36220a21ec6970c6e1abc26383d507ae05cc0ea843d0b5e12c442c888b10f2220c44081f3075e054c30d85348b5f072434586370bf2122c2d78183220e0e0c3dc88591116220c3fc834d0ba916be1bd83c506ae42f48c9882f112a0b0c459453786e20dcc0e4868b078914d62cc8bd48a070f5c1ec848b0c6e18fc31e8639093e23d4495888510d60e2c33a81331f863f347eb878708b10f8e01384c102620f8a013c47125ae009a1f1c0cd25fd04762d787b6804f17e41ec8475004e0dec17b830307c6052c74c8e59023a122c31e87990bc9122e8a1912d03e621621f1c6af07ae0f648e6849f03a61a5431b833f2286220c43d88591116054c30d834b03e647ca013c6af07aa0f5c1ec80271ce639c45f68e771cf212c49978859239a127c0f9817303aa18dc34b843d1106036c44040278d5e17e426383d507ae0f64838814b1d323a0c7488e8b004e0d6c2458859110a07cc31e912b0f6a1edc3f283e30cdd122e1ea8e8b07ae3a4474183d91d321abc2fc84c703da44ac3da87b70fca0f8c337863d1d06229c8b5821d1c4d0f8e601865f0ad2146c8b58e2705f63964104848b0a6a14dc3e1402782963a0c35785f9004e140c866886110fa23d40f9817707061fdc01187b70512191c3f28e4703560f8c63f50cd82963a0c013850306fe008c1448e4706ba396417d916b1c4d41c635783d707b241cc8e6849f03921a2c838838106fe216444588830306054c0f9861b078a0d148f950718d5e23e4430887d11e6186c0a981f3070647cc96781829da73ea48b58ed299a3215c0fe891c91fb179c47e4c7f8cde24ee31f863d11e924661d483af0046234a487c5930b2a2436489932111a5241626084bf111924060f58177035919c631e86b10ce123fe81a82a091fb0474398c35d05ae1cc486648e781624c9246ed1e307b5232e101803701264602455c11d07ba1dc43be87930d8e101c1f492189147146c2b485850fae1f7c3be877900120f8244bc03105471474151487f8d5e31ea41fc25504991fbe3c290cc8ebb0b6419e833b0d2a334227ec51b1005129e1eb83d90d161b0424f892c891f146c2c2907110050a8629c82a0872f0eb41d788c28307060c994890e83fb0f541eb92a68307060c993887e830724140c1890d0d5623fc01188cb075e0f5c1ec84c703da12c489587b50f7a1f1c90889008307008c46583d507ae16342cc843511f9055e1ea83d7263d052e99793331119008e921883f265a052c0ab8023232a21dc3618ae8804707f42538023111221dc99088810886221c87f888a804707f4254839702a207bc1d6831f2642008c27e83d707b2436c887934106ae1a2c347824d03060aec06788ab098e246426d87b50f161b5c45988a3114a229c45d9153091e134a253c859072e436c1ab885a82af052c41f81570fde0d44917887682af21ec1cb90db06ae225a0a5c83f265a07f425493290296055c8ce9321094e247447d88ed126e03541d5817526361104493893b0d723242253d321094e23843f788a2894f129c1ca875d11ce1fbc455475d83d2110460489ef0f6e09bc32382970a0f02c469844a7a33a23743f7889882af052c8ce81fd03d24c8401184fd07ae0f6418f83ad02a20e540ab850711e223dc26680d5088230243da86d702e605dc47a84a70d161a5c57483c7049a49a2283c151075a07a4254932102ea0e0428389130d5e41540798c7a8a0f05d40a883ad03d2133406a86d7038e1c143ad8d3102fe02c427ac26f052d055e0f4891d11f624dc26680d502ea110467787c11a9e24f20a5c1fd2642052c06a886482974c8427a919d03fa07a4254815710ea217c430863f070205d41ca931b06a20f0c43688710d1a052c85f4157a64213d48ce815702ea218227ac4c7099a244a0abd32102ae1f04432887518fe21b20abc3ad03d2141c27a850309fa1c340ab875c97831a7415b483b82a624820fec84d03fa4ce442841fd90a61ae425481fd105207b49908845087e136c3de8593099a467441d83ab1782499e3e3861b108d2f061eb83d90c6e18fc321885710921b041ce9267094d13560e483c483fb))) (q (q (ReplayFast.packedGroup 6 0x1c043a687f902d61dbc319813123e1065e28f803306422e0c15041958a82096c87341838f5e1934241417380ae14e439241718ad635120b4c1ed03d607a44d04161a2be075440a4157851a09b20a7c4251df9053611b82a482971df489e41358d2e19fa099c21d04c9042636b870503510376357912a81a312a420c4097a01219a47e5402783e634f2009d3290025008e89384d8803b0e4416c83128027004c00e9327110d00760098937002621b449a801d109a008c46981fd122603742cc80968047007442686ab03ce20ec40f83cb07ae0f64990802312260e0c1a680d1099a42543b4876b0eca01cc38087090ec61d544098133026a0424499890f012e070c06b86e7029624a483988f7004e48420a5c4af214a31140d7410980460e0c0c883d707b244fc137810902fe02c447b907302964504494401d90760f5400e80970d0e243c499815712261664469802307060d3483d919f212903461a681c0812f1aac0f3883b12320f5c1ec8097125212e48e6849f02e618dc8118920812f1aac0f3883b1232132431e8177038e1f1c013c61b1241007606a80d31219004e0a78027077e007400980970046060c25886af03da44ac3da87550f721c040c884c707960344495881d11a20ebc0b08131026a05a449d88f5070230e40bf81750916177c138814d072a1b5c0df80d3109105a61c5816911ca4c74167831706ae229a0b4c38b06a20b6418b416189621abc0f6912b0f6e191c07988f502c2338448f416187160d141a588a711ca0b645e840f38702440a068c4b10d5e07b489587b70c8e0f5c1ec9073097211e48e6849f026205cc0e4868b035a0dec1c088f3078a0d14670409789621abc0f6912b0f6e191c1eb83d922ce0d344959073097223e40cb8478802712c435781ed22561edc3f287b50f4a0f2c31e8177214a05a409981350026060c1d4838322ce31ec339834d104205c432d80f30f05004e009837b0d5e07b40bb842880270ee40118169026204d409984b10c7a1abc0f6912b0f6a1e940bb8493214a1ee43cf84c707960f8c0b081ff072e065406781c5012e034c06a80d11036230c4668013263a12343cd921883ff12c435781ed22561ed43aa8351062e0c7416782d9043a30e444c419583da12c4357912b0f82131c677839707d105861dc802309621abc0f6912b0f721c043e084c702c220cc0ff81bf078233bc1a888c282c304cc25886af03da44ac3da87550f721fe438087c1098e0ebc21e905519de054c0b0819508ae1e6c3a48b7b1872211c85e868d0d161e1a21ec0dd019e0f541eb81bf086e21120dfc1c5019e07fc06481bf078201cc89c43e38772008c46c83af02e20374069891b0d9e214a0b8d05502a624920b4c17709621abc0f6912b0f6e191c3e084c7256e2c74011818306f605a446c817110a6034c1618cef12724c6c475416989621abc0f6912b0f6e191c58e837b256e060c01181770c7a1ee438083e302d210f40a8834b02d510f61cb88c301a60fa682a815311c505a635784b102ee07b489587b70c8e4adc0118b1d0c7a060c1bd83e303561ee4380931b07d2054c07d816887d3248c16188ce87c71abc89587b90e020f8c0b88851192a4c6c1a2914b106d0f8e357912b0f7a131c0b88833075e1654933417183fe1abc89587b90e020f041a2835102d633840b8414f804e0efc25886af03da44ac3db86470f6a1e943de801d098e21cc1f4886b0c7a05dc1f18493104a10f495b8b1d0046060c1bd885d03fe053c1d788710b2a0f043e383510c3a217a21ec87309621abc0f6912b0f6e1f9408c843d06f60e0c0d1818301921b3c0a7886510e210fc2fe90f51c0110f635781ed0853239c63d43e987ae0f6483984b910c211e41c08175026206b21f1c8e70d5e479c1c180230306217431782c30d8621c21dfc01d07b20f8c1df885887c700741ec83e3077e222a1f1c1f3004e1abc00e84c707aa0f5c1ec83e30dfa1c043ce87b91a9e44ac2548479028e14d49979073094a21f444092110852120c44143e3804e00741ec83e3077e07cc35783d507b214d4441815323c205ac039813108f212a489587b90ff247f431a43e3868a0d340118183245e0f8c5a5882887c721e41a28395192a0b0c44443bf828e130423c41958bc217ec319417182a2238a013d32d120a0f5c1ec802702ee05d4496907311f5009e43a81f3127a1ad499684a922561ee43cf87010f6a00740138133026a21d40ca893d03e6208c26383cb124e120c0b888db2642008c48e83a9069a0fa436b91e101aa035c8354171875e1b5c06980dd19a1009e0f986b5095244ac3db86470f721c040ca816b0d4a0d141bd88c108e64ad200ec3d7003a13048d0401d803a24f443a85f9111a11c435a81f3098e009c011818311b60ebc1df87fd02e20d2c46088ed124e054c1f187b5087a47ec06780d301ba215c48e90271a5510f61d7892d094e4734695817310ae034c36b43e38d6a1fdc99b43bf8d6a07cc1ea83d70f7a1fdc49691cd094a05cc48e8c53032b054c49340278d6a07cc1a6802702e3175449340278ffa1ffc3de876d0fee0efc8c4837d11f500762fc83d70d5e0f8c238801d2642008c013817110b214d4440834d0c661ff43de926b0f3220a20b8c3d707b20e0c8b384b109160d3431b863d093e21aa013c3d707b2222c1c184b10916) (ReplayFast.packedGroup 6 0x133c26882030082022c06084191446105434284f922ad080e254842080e309c40384105895628c2038c20300ba01c4082830905e21e3423383f70922145c8b48477034e334a138c30300e1080e1fc807108ce11d408284a903a20764178830303760fdc101916b17ea317467f8cd3193e33c467d803b09220f4c0d385e700be15b409e8cf50de2288c81a810f0d8e320406c827105ad0fde2548bdb184e30dc26f8119074700f41d143ed88d20bbc2fb40d182064082038c3f70a0a01c41fc8d2480e314141fb807107f233c2038c50507ee01c433383f91a4501c63c385210da61ddc3f1879b07ee12a42b880d108f20fe403840d1895228445f280d107da1f0c21045718a42489a282c7870f360fdc25483e50ae21ebc290807117ea11e43698a110f82177c5f2407189520ffc03884210832011c0528b2b0a0a1fde0a180288f8314848f147af8f5e1e1a2b8c3f70f0e1f04291857118ea017c1ff8ba5191e34ea2b8c7870f361f04291803f07c21dc41e782030952199c6388c0d0a7211a46a085dd084215c420c47c19a26199c68747878f360fdc0828c1317b6312c62386670f0e14643e083f918551f0e2808b2a8f831f0410287c28f370fdc082879b1896304c6238519040a199c3e0878107f230ac3e1c3cf0a7241fa3c0c5dd0bbe1e0461b47c18ad215ac6178a23182d1e6e3cd851d0a42355a3d7d16b1a251e7e25484788f3700ec098879a8f3b177c338479b895211e450891690432344c6878c9f0e36199c2ef86d08f33181c27490488f0f17642ee83ed186d1e065088c1a87ef2f1402e81050e0610b42548419144606e42e385530fa61de41ed8c271a1e343464041b999f645ac619410583c207443c0825f04ba01745e283070f3201541fb81050372344c5eb85150f3506e602e8451103212a40ec81d103721a643488b4f0f3a1e1c17f867e8f3b144c3cdc0fb24c90fde3c0825f04ba0c1c40c84a908f212a426784d108322cac052850108c600841fb84008f3320642548479142211445d28b97171600f42ef867117451e1e2678bc3034a03ec4b389610956258a3c0c69f03ba0bb41a1878106b11e0e5c58bb1193d1e0634881d105fe0f1a3b6c559094d1da602e813f23aa2ec2029c05312111d9601d91908e9301540cf4725834e3372388c05500ae067a381c5130a2e312a36dc5dd0bbe33fc1cbca11193d07c60f883270fce0544112854b23820e5a367c9fb138a0dfc4e346bd8a1218e20d6c37f1a71033e1a881ad13620cfc34580ce8bab1afc2ea85d28d4b0afc54146878bbe1464334856b0c0e1fac3c2810f168119d608c84568ce3147c33391e3217508a633881c5072a45741144671838a0e5405e829d260d01c60ee81e100e119be0c686530722493232dc0e900510d261a48b168cb3110c7dd459980ae040c69a925e87df498c1f7453f8232116227fc4ff0a8214fc0388028855b166415640dd8c7a12ac3e187b501b919363c082a08c8b414406c40138026431231cc013239d18de009904e8317004c0c5462f80264aa20bec01302f9182e00991628bc3004c94845db8026182a2eac013166516ae00988688b4b004c2d245a780264a022cfc01316b516360098ca68a6b004c64b450d802647b2090c0130241142600985a68a07004c2cf44d5802616aa260c0130c8912f600990308053004c01444a780261432252c5c51999127e01a8782891b146c821448b822e177c38842c18582106a1e5c1ed079510f60f6887e88530d2c38143e981464a821b2c50906c907e629185da83eb07e40fa41d782b2075a1f1c013053a02f488443d9875a41321ebd27b25390f560f6910087971abc8d443bf87721b6a1d4c34d20f50e5e1a6909486f3147484e43658c4a321a194c1e716590c9e1a38d3e8583108425e8414854f353c152c34b03521ee2114c229017a0afc160884e845302f441e82c3120d07fe30e8151075e13240bd81c7209a1d3c153832c83fb02f414e88ae819f072c1e240bd83fa0ca405e920f054a08a422083a9109d02f619481fd017a0844106820f241e17cc84982b510561a742c6868f0d2e213c06781d5039a474c1bc92250d7220f40fc8839106a131c0ff8327074221541b2839f104d0d9631f81f9075a131c0ba8c0909621ed435e87550dae0c8c1b34327875a0844106820f1eda3d141938f2483ff0dec0ff8396817b0d940fe820d041e17cc15a868f039a02f48f5889c817b07f41b285f30d3a474c107820d056a073434780bd244a237a05ec1fd06520d94107820d21260efc48386b9017a0834105826500e6218c8ee890a817b082c106834510c602f448543bf8be6083c10682b5039a1a3c91240bda3ba353c03987b904d21fe405e4365865207f4162820b041e0ea41b2837b05250d962f9869d23a623a469b834710dd08a6114820d041e424c48b432983fa22a41d48931041a083c90785f3056a212c34781cd058a4894481432786c60d94193832921a90ea6106820f21250a960fe822907520a9442543a983fa08a4222844312210e5e41e883906fa209a152c43f108508a607585ad045107f60fe915d112107f60fe88c711aa0b144488659106107fe105820f019a0a620fec395038b082c107829283870dc40e4933506e506fe0f38c3909621d6c3de80dc835b1a54346838b09aa0dd20d4c61d02a2)) (q (ReplayFast.packedGroup 6 0x4fc112834119ca07660ec81970f1a01740388cb70a2a091c8b48c1e848f01c42338cc302320c34038819700ba32dc635877b0df600f492d8cb283b3065c3c6805d00e232dc63587770fc61e7c6678a111932177c54b8cca8273065c09c878d03b2133c3088a1c8273065c0ec805d0272145c636921f0e3a0444865824709221c920ecc19700ba04e428b84a903b204c4637847922d20e5a0ecc1970f1a065c02e813903b2145c26791691a2618b40a389d1142a12b450d41d9832e017409c851700e232dc3df8cce827301c40cb8139083a114440c83dd09521a440e881d9196e0c341e281bb19a6069c1dd89c68273065c20e845110320f7402e8071095232dc23c8d131422327c2ef8317190a1fc48658139034a0a445e1441d984e0f761ee803d032e114402e8515083a0f6a1eec19700ba14541f083dd0866206422882030c0a41b40c884cf13e518160cb805d0a2a0f7403884a908f2284424383fb0bce444464c45e78ee61f343b89035085a15543168caf1a4a0c841504487832e01740388b8f174a2e2c316800c8407065c228881900e212a409f8479001e1bc45c7400f832e017400790ed0192080a219c19700ba14541f0841d026201c460f819700ba14541f087730f9a1dec37d842d0aaa18b462584670f0d10760388c1f0ee61f340cb805d0a2a10b43c685550c5a11d462543dd832e0f742288433184e00cc20e4433832e0f743c68031083a10cc02a920508ea344a219c427027e015c9028d12883b065c02e8487085a1da45d8843324021dec316841c890f065c02e8071196e2ec401992010ef6121c5cf441d883a121e372925287bb04c41ee84871422065c02e80710bce32dc64c85152221179e09883dd090e28440178073032e017403e86e10dca1bdc3bd91a30f0501f6017807d09121d22243c071032e1e7c661876919fd0f760cb813100e2113c3cf813f07ba480465b43dd832e01740988073089e1e7c09f8055005e01f436e90350b820f7424385e714461da414f8c808bcf065c0388cbb0ed233d21eec071032e04fc11284cf04d6277a11acccf0f12303a0cbc3ff046a11d40cb8d1308d233fc2ee8071196e133c5cb81470bce309c018852107ba086432a866b0e3608ac66987e305ea181464f834b15a9179e11a814708ea065c6898071196e12a434c81dd0d2207440ec869f099e1bcc17c830b0682317464f83c50cfe334c1ba83210cd6297458584ad14a10f7601887f2832f0ffc8b586df046a11d42f3819718962e94379803318ea0f743b8903505420c843324197a2d61b7c11a84690bce147c0cb86f3186e1e045c28033100642a43b8877b0eee043c37287e30e823ce45bd866b18360bd461146f38a820834234847500e21a8434c81e103ba1a7c293825505f20cfc2fb90dd094e09f434241978a3e45ac11a8469032e2e1c6348c1310061ddc3f1830b1e7219ac62d41978a3e45ac36f85e7032e1e045c28033100648048548771069623fa0cbc6df046a11a42f386f30cd6147c17c8197173a2e2c79c83210fd61e6e0878b7a832f147c40181970eee40b465246f38dbe08d42f382f90616326c0cb8b928dbf08d423a8071199e147c2348cc307fe2e3c40187770fc63ce43358cb3061645ac60f423587fe08d22b6d0670ee2043c08b86de846b08d40ee80710d3e12a42b6847914220cfc0f0869103a21b4c3798beb17022ffc1e4810d0206264a3a0c34b24a51bce50880710de2333c64c85df0ce2332a378ca11099e1bc4088811708c62e2c65785d902ce147c833906d0eee06443f1908f04551bc63a086f30de21dc409d90670f13059c5d24741971632bc0b390b28de7043c37986df8bbe1b7c66d46f3974a059c4fc46df8a3e419c85987770696495211ac1dd00e21a7c254856d08f2284419f8cb717ea344c64f81170bbe1b7c11a8b9702ce04ec86587f1152e343a11ac11700e232dc2f3819518ba14e402f83210b6e1d043c482348dbf2fd401d8035184e2f0c14883168adb15b41ff86d38da600f40198b808da72fd40178b968adb119c2f38071095207440ec84d10da632dc5fa8cff023215b4613830d0376334c0d3813d0de61b7c1ff8cfb172e015c0b38079139a11044e4456d8da62fd42338cff023201c465b85e707fe2e5c0b3856c8da71b4c8b5879a89232f6417b84908f37119c61b8bdb023201c460f83ff07ba2e143bd816717dd1c965ec813902321c923c3cc3718622f6a369c30d07ba1a640ec861125aa0bec0ee80710d3e0cfc25481d103b206ec34883c50ef61bec3b8879308ce1b4c3c38c0117e22f9452e8be1095612b41df8a628f0f119c248813b027a059c0d383ff17251b4e0388beb196612440d383a28bcf0fe40388cb919e21b4c23a846717f2346c01e81190bce42641fc8bf9007a0f722f3c3f902ce179a369c3f90da630ac6788071197212a4692851f0f0e11e45fc8a1120ce32843b88777022e177c08787e32166336c1a586048f0f147c1fc84691a361e1c1f087770fc60c2c79c866b19a91e1e1fc80330bcd1b4e1fc916b19e1179e1ff8b988adb2f6460284888a0b150441f44df8ba643ea23bc6a103c24acc1fbc28d0d0909c68b084148183015c068407180e212a43508691099e134406082590ba6106421084f715dd030603880c109a244da060c07100ce095c25486a103c2) (ReplayFast.packedGroup 6 0x11941f08d3b1a5e1dc43bd87770bba046436487930df61f8c22b92db027a321479c847d02ee079c0b786fd0f4a1b5c8a8805b085e1fa206dc06704b64552049c445156101c667d80711a261b6c03a83fb027233c40498cf51a1e14642b4842500ea1a8434884d107fe01742e6842d0b7a245438783ef0daa002c203409399f601d41fd813900e2344c36d8a231902343c2b583ff00ba10b42ff92ac80fb0ffc03ac075172e45ac03e407580e201d403e800f179645ac2398bf51a26059c03e916b0a42481407b8057084d01f603e800f1796024c2398bda812701f45c28075001e2f2c0b380711896119461390d7186d01d603e8075184e01f403a8b85033e2eb4102805d07f230ac02b824717b60f340168b67001e2f2c0f081d109a211c42328c4b186e147c3c08b750232447459087710ef61ddc97181650f261bec3f18c170cea11648328f39144605dc31e86ab185e30cc083809301b603f442086c6840b091c5ed83cd005a2d9c0078bcb0e2214541cb816508e211941f08c4b186e1dc43bd87770f0204643be87930df61f8c590867508b2181c09e92e30c5605dc31e8c17144630bc04986c709d6081420380db096501d68b580748277177482c407580ea04ea0dcc4730f1904ee1238bf480eb06e40cf8bc31a1e442c38e86ed21961474018800f1796119467f83d302320e9c67a88cb188a01d409d43a79446320485b8cfa837345ac5cb419f833e01f40dc4397801e2f2c6138515223a30dc2358a1118964a1460d4247801e11cc5e54235801e2f2c88e8d2f08d6284469d92851945067e0cf820300fa30bc101916b19e9080e00784171795067e03e820300ba10041f2819f213e091c8b58234848f10b403e8b85198e309a11ac42d172e48ec38b87cd1906343a101c07d07f2080c5cb8c2719e2015c0819090840701f4101916b1709080e03e87a902060fe42a5800f09a245ac6158057084a26a44d589ad0c361ad431a8c470ffa12343de81f32255077638b87cd17b907662798560832f133c5324183801e2f2c61b846d17b503de0188d4280fb01f40078465179501f60ec807d198601c40ec807d199e17745c7800f179613142398cb717d61b4c28f90a916ea04643b8877b0eee43d481a87930df61f8c0b2853f0cea04f430381770d5603dc1f28b9f0306120c02a85c1182a1e8c93280d319dd03de0078bcb00e2076403e8ccf0bba32dc28f8b8f08e61b4c5ba87770fc6181c5f581190ef61bec09e87710f2614fc85486ab02ee19d430d90f502be05943b9878f197210045b7800f098a152c31a8cbf0ffa1ef40e3912b01ee10ac224407d8406065c10e807103ba0174228807d13ca1b94316877b1762344a0eec21d03b21a840ee869103a21a7c29383c90ba6203c87d83408407003c5e58473032e01c40ec8167046a11445fa83f90a3e2fe402b926502062ffa0cbc071174a08740ec800f1796078434881d109a2119423986d3172e2e745c0851f023217741e490f5032e04345cd834d12de2a9c2208aa483b308740ec820300ba1a8434c869105fe0c1c6878cd30cfa344c33485cd19f616f456541d9840601742288247060e003c5e58465072e145401e842d07c21dcc3e681d902322ff46a041d980ba1454228803d0d220c1c17f83e10eee1f8c3bd86fb0ee2043c05883cd001e2f2c350813d082e17340ec8ce91a8217741d382d705da32b20ecc7750fb607646938cdd1a5e15a43348b3c83b31dec37d813d0eee1f8c3b88793085a177483792db03b2335c66c850b0ad216f44978712872f003c5e58ba51aae2ec43ba87db082e34ec62b8d2c848f080c02e83cd085a003c5e5847108ca091c5be8bd717a62f245d885dd0ee217fc5d98a230835091e0078bcb08ca11c41018451007a0f3402e83970ee2091c51183c50e220f746498d4102324b8a1eec20300ba0e5c3b987cd085a2ff21e2c42d174a2e745d18b890bba17fa1cbcbb107be2e8a123c20308a201740078bcb08e2119417f803d048e1c445d887710ef61bec37783970f261df428a803d085a2dc46748cd719da337461a80930ad2177408c92df20ca4b6c33a8453164204ec355865703ce064c10280db033d0e5e0d1813d0022347a123cb93173a319c8638c6a84070bfc0e882ed0a4e1a441e386a103ba1a4434f835909be0d0a0ecccd3215233b20cbcb9721522e9209fc77916e904e61e683cf19e101c600784711795003e0388475001d01c6007819710320174381846900e204e46138c3718961774645413980e2003c234819710320174381842d22d2344c67f862d0bba04e42aa4071801e065c40c805d0e0601c460f9169196d04e60cb800f1032017438187d30fa21de43f183db190a344a007c00f0272065c09f82470f3e28443c681d902ce017428a8c6b007a080c24383fb0bcd003e09c8197027e1e7c1238a110f1a07640b3805d1a262e5c64f85130c5a00340074247827e1e7c5088071063104fe09c81970f1a07640b3805d085a04fc1a58247072e0fec1e28765184d0f160cb805d0a2a31ac8b48773249630aa1cbc19700ba2e5c22a8b84827f07640cb805d027e04e43c68167048e0e5c6138b970a2e31b41fd871511fe33c21cbc24703b2065c02e813f02721e340b3851518d645a43b88b85206a0fec1508c2a848f1a440e88071061a0f1434f81dd032e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208c045862f0d3a40e20ecc4fb03b10d1e4ee8a8f068e2a9242ad2b30a12214e41180190c5e4aca3c1c6970f0520fe022883f2565214634b85f6909f4c14986842912d621361618a7a909710a45489170909329a44b2844114dd19669768ac8812725c455989710cb2024a423c5a508750aee28482ba8f771eec8a382b9243a1422422c34d1591210e8eb858c908302b4014483fa1da449215cd21500ce484c06f82b884830904253483d8bd2178a00cc01921d120de87c88369077481c2f14839872a0d6241bc8230086022c2f182ef207118e602a8c8e837300f40dc45f38be618e231bc4f10c6d14d6419853489ab20cc26a47e98c9e1fa2369c6b30da508160f690a281c7038c1024835888644ea3d9c7b3045120ce90782289063021c0418089045200a20ffc64303fd20be1d6901e8133081c04c45cf8a2a173a2fec6b30bf920ae1d68c9c90530e048e8450da49214322edc1c50bb5209e21c9080904b08a41ac85e906b2208c114804521da1c843a44823802e4302076c0ed00b50b9e0c282e69043314414091c68b3b1fec2ce8503072a464c14d829303923094922481fa47a106a0c5c18b0835207620d8415103712e421045ed8bde17b240ccf57201e3e143439010902b0cfc92484bc8dbf1b7c106833a90270a541b58288901b2f1c2c141bf953628ac0df8aac86d70a541b5829a8ffb2a9c562834d13c1182e767916b1f49178e924860a839f178c0e742e7838a0b9c1bb47f38252016a3f4c2e106e51f4693f928c8f871f0c53b838306fa2a8a3e1ca39145228aa3e0c2df06e10b9e14082e706e91efe91e8c2521e11ece064928e823b1abc08e84da8f630b3c61c43cb87020f2a2f6c5ed025d150e2d185428f5f156c25347a988ca11cc12343e587ca129a3d1c64900b91e7e6bc878da2d6369a3c4cb8d20ed1e1e28d92350b091e0e90983fb0a911e062898456815f074c05784bc8a7714ec556476986b24c3a3b2cabd095e2b1a2a8c515177e15420aec74d231901d603a815c8e9700f46e641f983f223723a4c34105da0d0a3a0d2bb18c51c9601f91fe8e4312f41ac418b882a126c21040ab8156062c20a4711a57242ea387d0f716f51c0e7ef8fc71cfa4a147b946f785e60bfc19f46f38d9e274a378c72105411b860f789628dbf17a419f46dd82a231948f246db83b6161c15d46d5953a18fc56346d38d6a1aac5b046a78a3e148c4fa8f128d43150405b469f82ee2c5234cc2b104c9187e30f84b1095629aa29dc4b10a75067e316834b161a2c4c526819f15fd103e207872a86ab0d54136469181b23cca243c269090e09b233fc06b049913ce00f84f28a8b0d041758342817b0a7405e83b700ba0aec2f48545049919d66ef916b1c0119960f681e912ed13ce00a84f2839f2c0c0e78b2e8cbb07cc4a446058a0208d224bc497142d17c687884188bd3189c31284a68aef15dc02e4287850e129a1ebca1907ae2d7a0efc74b22c9073e1a58a04821b073c0ef810c8bcf280c09e45cda30e37d22dac3c1078607348c545ab9e3a365c7cf8f991f2601540819286801b18b4006443d82ea10f229fc53f1bf1155629984de8a7f03fc07d8daa89e7008431741bb83aa07340dd44df807a05520aec15d00b513462998f22899f183418e42e785ce129a262c03f096714c40aa4491853e342a243c4590801120e76e84251db5055628a815488ef1454675445986a6304222bc0550a66491a0a5c03300f6052c36e407180e2093a229cb2716020d2c5004451824600a2224c1770c7a2032219c06322f9042e0e781df021510be346869d0ba510b6093815c88572ebc8b78cf2884f19b4335901682f3171407f910b02f2113220ec4e90ac6116424284148827171485844078b8a4b1a1fbc41300510fbe2ce85d287cb116c20a43dd872e0bfc94543d3806a330405c43c98cda13821e2c56b1a910e9e01a8cb118890e5e17582ed053506260c48285830a00a2123c159025d033e16c838b019d08d6878841a840b0a140c49178840701b4035805a83c710fc4a741e18bba19d20e8c51320650036289800c83731ecc8638b74833f18fc1c09142832f0d4c2d5418385624a6209cc51d042d048655784ab156d003e00791aa820f003c2f8409f801e027a07bc00f0bd102de00790248137003c090407d801e465a03ac00f21c501c600790e480bb003c353405b801e078a002c011000a02da007c05d001e01f404d400f820e03dc02e8071001e146c28f87b11819003e02e800f179606e403a83fd0406010402e805b00e21a8409c819501b60c7c0cb8c2b185e2f6c0c183db084a1dc4087877d16f644f460d8c170246028c317419780ea036c35081e107ed04e603a83fd00ba067c0cb8bf9027230aa0cfc05d17be04e460941978406017429c819f051a0a440e882050272303c6068be317e21a1c0cb420580ba003c5e5846b062230020e8c291051a080c02e81d105f60c445f28bfb17c623f45f841d185220a3402e8071079a04e46068be3181e16d45f8419f80b601c461783db21062cfa09cc20300ea1a8434881d1060a09842e983c915ce11da083c05d001e19745e540f7a2d601c202ec071007a03dc03e91c300b903de03e87730f9a016c038805d085a1454834405b80e201d41ff805d0a2a0fec68c8b7700e6003c5e584c508e62ffc01e823508e2) (ReplayFast.packedGroup 6 0x157c2d884bf1f4a36747d9851b100645ac3ba8ecf0fb60a3483b8f42897f16c425f8d991b46146c3c383db0ad61dec6c4871f051a2fa46bb44bf819a47dc08184bf082e16ac35f85e08b57040c06687d10b561da47cf45ab82061f442d885ab1f263ea4336897c8b5745ac28d8033139618e42b58ea1051a3c5225fc7d1083212fc2d5876992de255c1c1897c89c7138c7658fad1e3e3d046868fa489c7138c8b58ed6877f0efc52589c706962982379c03913951b3e2b589ca815f076c05746c1946e0d2c513412182420414220897c8d2b0334904468183d2253a33dc1f703da24fa317c4af16ad189e239847106391886019803f1aed041625881048bc31f4411485e10d0211c433e460f8a362f3c85d46098bd20d342be46058b46210a301c28111ad17a62f489da8afb2aac15f8a8685070294141857c809b032c02645e9857e27522d6cc550431138e8b584e30f0d15de36786f314120df44ff4067934a019a0c7c021031d1526890897a8a17165c10244f3887603a48aa432ba1a20caa271c56b1d5d10de2f48340886725044bd834d12dd0fde8c184a687d3150481d418f803e063c10143c78bd20cf215dd1df21b90ace019803d1ad907fe30484e30c05079641390ee824f05243fb40f98b4a10d2070cac5088a25ea033c06716360e0459b40bfa55e0a141b840bd872245ca045c27d0bd102061d0928880d3199c7e44043808601a44db8443168901a621f8445135d019e4d28a6080cb0db410c406387e64b2a007c3ff001d01160f184450c41010e4dd8b6108822d22020c28f0625003e02280c9001d006609387f2801f0114020808b0086006493f839500c6019c034807308e6003c2da83c30d1a1a3c159843b07ed003e02283b1001e0e540988073068a0c1499d92f115922b0c4f18a3515961b4c25884368033010c02280410116018c033806500d201cc1ca927f003216d41e186590d1a1a3c1a0843b0179006602280410116019c031804324fe0e5403480b100e60d141a8857700320c1c176828d03860ad432c8081083202fc21d840b0d1e0f1c0f280e105764c34425930481c31a0c36980e101f2171c52d905f0b8a40a480c81a70372418207cc97913c62a545428abf153e03e40ff40e1a0562b0c51a850b157d02fe03980bc81030114020808b00ce018c93f82b50cb201cc20b84330179006602280410116010c1a888230032018c93f839500d201cc1f492f10526106404080bf0392038404943f7817a19621f4c0450082022c039841708664bc4049808082db106421d931081c3476c21d85a907d20fdc3df40bf8762018c032806900b60f1c34784f308760b041ee404381c2010c05f880f008a0104045806700c604c4039927f256647a442983b7056a05b43478697001e09bc13c86fd1f621d5433d8a732349010e1ac8043240e20da007c041036206cc00740bf808a0104045806700ca208c1a0883b017d0fde178852881c30114020808b00c6019c032801901c215241a0927f25660ad4146828f04f20c7418985ef0ed1038602280410116019c03283590a9203843a4927f05e214a41fb4577819a01122a4c04500821a74903885281c3011402085d101c10e761ce829a89df4c144f144998d821e8a1a1c5730aed0b961728342886f05b40f9925883c725440f1894a814f10dc21a91db039a076c05343f78116019c032822906b232d442a436d807e18ba05fc69d10a502f6049884f057501d698c91da8087010c17780e0808b02fc03a8b4b06da01141fd83ff017e01d441190ed01160e5403183c3052e16d4346868f01790db6979807485830db415cd27105d109064f78a9a83fb09f412040bd883615ec2a4843b03160b02042c4f909e21812040c2bb159101d693f81fd017e0ffc03a8085010246b405e880f0aea106c1fb92f0817b106c05e80bf07fe01d48d68bbb0102021493f81fd07f60fdc24c82b900260b0434a87828573106c2bd82b8893302fc93f81fd00ea46b405e83ff1f62108411184a90f760a5c307837b1a722aa21fbc22307ee02b42bd85e90a190fde11187bb052e0bcc37b833b0c4e455a05ed27f00ea02fc1ff8421083646b45dd8081010a07f41fd83f70536262436280bd052a216c31b82b9815a215a05ec3fb24260ae487391db01be2c7c13e84ef142e126405e43f7a22e11cc23283f7052a0b6c420407587f649fc41192b323b616b493f841b104607f405f8045107e43b411188530af620f403a45ad88360a542bd881c87ef1b7c12383f68aeb278c4228aa88583088c14587be8567208c02190f90bc501d62ba86a31046006495982b30b5a062c03a82c104011d2e97782948e4300e43a5462f806e00ec6ea43dd90ba48f215dca95158647744f140e18c5e4aca05fc0bf05360c141118045052e0e5c1fd81c501c2106c15d808121862eec85e868b00250aee14b841b0af602b414d830704460e5c0e290ed2416018c15d923d25a6105421d868f0d2e0f1c0e483dc8577018c8ed84f30576125c34e885081c30fec1ac8045083602b42bd8721104a17a40408bbb0e9200a4843824701c2125a42ed2d3142d02fe05f82ff10b70e4442cc81f052902fe1fd885921860d64042808110660c0417582ff1776476c14a80bf0052091c24bc41b092e108242cc3fb10460bfc14a827d10af476c40e462f8032)) (q (ReplayFast.packedGroup 6 0x16f497243a5a23e20c2174c029047a0ba20dec3a50cfa033494b8311037919f60668c608b3f097c2cf45ad8a3a16b2339d22b23321d4a32ecd931b1e19a46ca45e78b7a49d2008c5dd0022000c89883e0817b1f4405e416b8bbe045c2f3402383e6008c0b5462f87620ed440742778ad609da2eac36d0e4114ee29c853a8b031ac433944ed8a321d0c3a2810f0fb613b43f585810a9a18022d7c6bf168619f22d3c7d106f60d141dd8c9512dd167e12a8261037d130e0189202837b130c0de459d98222094127459783aa0392153c6b5054d0906515824115590cce34692fc80e301741998070829f053c77b45458346381229dc29f00be351a269c6a7215d12f634d84bd2006146480044bd8a22144c802405b8d9a016a22fc519174d117628f91e2889f113c78785191e21113e28b85130a223c4a02dc7e9094d006602d801905810fb62d9911483eb07d432e412b83ea04ac0f789a081cb076c09780e487cb12bc2588abc86e721948d789e084e3079c3404247953e29f4161896c831f0a04149412b83ea197450241218b2e0ca2076cf131d8a4a1471540eb8072356205ed27f22ba174421782290baa2d0c2ad855707f20d1434a812b0b3a0d6427180bd0602013422c80c3051e12f40768545168e4324075824a81db0c04026839105d60dec1a282290baa138c4d3820106b210bc2a5874b018612f42a280ed0c0a44d484681d50d521ea4123844f08ba063c08185af045618bc090859e831f4cac31784d30eca34dc29d40bd85260fb405e87c30ffa040c3cf412b8ba210bc11485d50ab6155c1fc854b060a088417682ff04e20d6441e83450d2a08a413884e3134e08041ac842f168616c422f828d01860dcc25e87c30e9203b43029135211a075435487a9048e106422e83e50ac6063c115862f02560484081859fa0b62ae21f6c47307da17c20c7cfd90f0e3f0a095cfc10f063f4a076c3b501da063c25c84790256106222fc29708b7206c50b841a84e31fec8c985a10a06169c2cf81c908be116c20c8421018609c241ecb47219203ac0ed91550e91167699c859c903320647e74837907a2c9422288368cbb07dc32e445990aa1162229d1350cfe0ada221c42b13260b14221845285cf0094173828890e31454438446b88d604ba142c37116e60a1243dc2bf14f521e63d58517247121c60198870858302a4160465181d2469a301c6510c0512661d88498871f0e3c6104637906618da264c089251911461088450841f0f3c45541f98bf207e20d4c34b0351037626480dc8027083c0094449895e1122438c5331779218601981548b1f163c2c88712881f2184207462f8c5e29c453c84ab14d921861fa886090af0f0c97c83c09093256c52b844514a917d636089be825b04b42fa8870904743ec42b47bb90921eec222884910461eea43bc3fb10ed18be31784b1095a2d7243bc3f904d921d65628a9306962782439c02f0912429c5ba467b83e619ea0e8c62d03a1189627d862523bd21c61f185090d0909fe13f826c90df475c11f869d0bc521b6161899490d743ec0ec84d490d33b248b58f92905f034c41740e385d2038c1274865a35e19ea2d4c99f15a2266c1be896687e70fcc2d48434848b0b1451f40bf8fd202fc12284a68b4b1694395484f8472213a431c51513ad2186072843a90bf021c418885184f62142207c02901ca103a41ec83d134509fe13f82df10610226044800e831f063c125480995122b2c161897c833320240cc485d820603fc6b04857a47e0adc9594855820603fc6ad916b1ac1029e91e80a6907b20f44d04853930e270c4f5898f24de0a9a428c3e30569213e158858c8c5f18bc5b144d3937e28cc2698a2e909b2b3456284b1146d212e4268a948b5f16bc6de48458d6a18ca421cb65166e0b144de483b806600f46b44459908620ea198c459210103b6101833101d9210e07d8674908308dc13442e597820b92092c2b709aa0ad434e869707c6048c092483f87c61a12172c4d5056a076c17283e2907b10fc222899c907736048b58db8906f110c59141e383c6282c2218a18904f16543e3465b8da61abc35c8b6481cb039432d482580d610ea09ac68f0269041e00c81068fe71fcc4ab4823887e257a311cb091622188c5a947fd9dbe45ac7e0449d9dc245ac7e1412b825612723fbd16b1f011fce4be838112d91efe01c8dde8f7721244b1844314cd0a8e2b482a28f47365c07d8df08f0719144e544ff825e13fa322c03d006635ba260c4c10cf9182623984208a7f14fc07f81031abd176e35f85db0ba517de6a584e087ef01f41fb45e989c2422c09c44d18cce183a25fc53109a10d067dc8fbd0cd63eda19ec97d12de0dfc4b642e1852e48f417083dc850715ac15141bf837e174211ad2c31a0d06fe2af91f7097e1f44114880f0ffa155c2ad85d5168610bc1a0833d03b60b3c16e82d920a6140c2538235073e10cc30481bf0bd108d6407833d05ba0a0c11a82968507203c1a0815b05061786065850c854f07cc15341ad92ee25bc4be81ad12d915ee0818968897f12fc2e844e392de25dc984897c897f157c25f837b23ee1f44271832b084212a4981896e89c712fc2d88291051e138a218c61d086112fe25f829b0a4e0a5c2ab842f1686108420d80ad0af643c440e847108ca472c2fb82e1051116ae3228794897f) (ReplayFast.packedGroup 6 0xc1421e82750cd214641768e510d023a1474085bd09c21f5c3ef87e10fba043c37687e30c021a5c73f83fb1ae200b407e8c4900f21e0400281a10c8216da34bc5bd09c21f643e68c5e8d030c141ff8d7107f20c1c21e82750cd239fc02b8e8101fa00b42e284e10fbe1b8c03d407981fa00b437286ef00f2002c8424589860e0c1421e82ed0bbe39442748307060a10f428c82750cd20bb426885df1b9e2d342c443c586ba0f12268c28d09a1164e2e88aca89a30c1c2688305087a09d433482ed0d0208742c984e11c76395472b87d70f0a1df45a8873f227a38bc14e84252102394a2c9c6690bbe1a1c2c985691c851a062e28e450d0e395a268c307060a10f413a86690a320bb420b84d10d02177c34386070fda1f6c27085bd051a3912340ce510cfa395a268c307060a10f417686811cb639647288e57051a0ffc71d8d6b0b8a15ac01984d08d030c1c182843d04ea19a428c85df0d0e181c3f687db09c20a342e28e448b271464406860684eb1a0417f830504ea39cc3548307087a0bb472785df1cde1914338869689fb17144e54275860a0bfc73782ff060a1aa432286811ade087435f828d1c7e02742b484fd13961dc42d8878504ea0a7c2c98e328d7f39ec2df8e750ba2040c3904697882e39e2340c6a905fe0c146e98d6f1cde0c1c182843d01f614648da800b250d19fe30391131761190e6b98d931b9606e46e044618d2e105c2308a2c8583045c2ef873082f7190c0bd40118a3e00420fac51b20f1026e086809a830b06143e0412b83ea04aa138c1ed04e104a609482c082db07540b640e3803e038a1fbc1c507ed037635780dc825b0844096464186961b7230fc21d13b5171e2588507981227bc3db826f0c8e141c14a401d843a0d4c00e45238aba1db228bc5171e0a145477545178a2e148c7fa459384be190221ec43d0b260fe474e45939d3e3a2421e83fb050a35d221ece9f1d123a5c28d8e8f087a35d4262c0331006015c3bd86e5020601ea21ece9f1d120ffc21e8e9d1c5a16f426244cd8a361e22236c5170b7a40fc5bf443d9d123a5c74f83ff1d3a171c28a843d1bb61a0463192750ee613943e68552887b0ffc74e85c70a2a0a3472590770fae1e1481a88671c720f1e129800e86c73df48018d011d090d1e2998878867703f43c0420f900e3fc20a1c1db067e19fa09dc61f16a904d60ad833a81cf087405fc79f051a0a4411480470622003c182822305f2039c09d80cd017e0d1c0a181350f860d8c855820e868f0a44146830504460be4073813b0f3e0d1c1b1c1351a210d1e32a804704520a44146830504460be407380bf019a04ec3cf85750f8608a43cf830504460be4073834105223f421a0d0fb09ee0f1a05fc6cd017e1d7209dc6bf078213e40e586de81cf0be418283110f3e0a3414880e7245e2fcc0e1885702750c964f38a9906962b3209dc0b1101204ec2398340827704ec2fa83238702091a09dc5f5048e10f498940e785f20c1400783110f3e0a341488229008e03340a181350fd240bc89980e70f863444107813b1b6a15240818fd4827704ec1918daf0a92040c7e743238cce36cc2a481031fa504ee87e8131095211b4191865d1ed604ec7b74323a3d226cc2a49097068e0b1435684cd0b2603545468a9b14560eb419183250c7e43541b18828841f3d9479f83411f3e15ac1048d971f2a105c2368f931f2e3e6c019809d041d2096425896a8d7f0f0c42b82f90d1a477a142c0330d7d039e14280e70f411e7e10e830505f20a3402380c30f3e1744217881507d2168c86e479f801e06fa117ca5f048a2572086c0b10f3e1fdc117810d10230edc1d887e88fef45ac0db47e9843a4aca3d4c4c925650d061a08fa11f3a199c7cf47a3a4820a2234cc51714a505ee0bd91ba8c6f0334955421f84f60ac434e8699043e178a2a2c1a714190436044810c8a13147c30344c18a8a3a1a121cfb31bea3e647da8e67185a3eba0a3c2dd0c49050e0a192b304460c44025812504f20a3409a800f06160c140a387c30f46138a0a1d2b304460c1417c820b0c6e0f1c407413586224acc105830b05f2088c09a822305f20c2c025820b028617cc41f858d04fa090c34184c1094e11b419941358a1204d42368b0e8f43466c408479f8d261a8c2e9478384ae003a320c52721f5148629090b885a30eac10482d123ca187438987510c821a22027c04f0fee3b1a3b2c2cb053a0cc23a4c29d0595120602b924e86e70ffc6ca8f81009e3b1c29183f91f1203047c1411b8f42071c08d848083bb145c0ee923a86cb1bb4842404f9f02013c1b98def0a6e36547c880fb250d013e29b8d95043a0dcc6f78f910e92013c02b80551f063c6c8179081053a3e248698f3d03fb082c111822104f60d940fe4537843a003a1b9c0c900923e443a48f69043a088c14682911e7a3dd418b83bb026214dc78d8125053e29fc8fb922f17e6070c4048247144a0dcc33692368a6f0a341488749043a43b46ca8f751ed20eec29b81031f1114de4b7922f17e614dc3f947499f020c1472f82ff1eea1d246f781a31f221aa46ca851b10061dec3778c491f111d267c48f91051a3cf42b586a91b2a0c1472f802f0b8a272c7c04721899225e235fc5bf0a22218427292748d53097400746a78c7e0e0489740eb87c2200c0754681807a00e46ed467d8a36))) (q (q (ReplayFast.packedGroup 6 0x3c5a05dcf4f0d0e3dda04ec56907a208242ef84ed1a0101d6037804f00d20bfc17683071f8a12f47fd90011efa105c334820a80df01a417f806f00ea3f1401680690346380a03ac06f013a00b40d182ed1bd201d402785131c0202a62de92e8813b01bc03a804f00d21aa401682ff05da02a46d38f6b1bee045c2008fc10b7a03f419d8f2104a20cc4817829d063e16dc3a1873b059501d617f8fc7060a1302037c075005a0bb417f8f6b022e37dc0348fc51f8e1aa46d380a9009e10047e085bd01fa1e04790825100de151c126831f0b6e1d1c3768c4880eb00b435480a9060e01a425e804f05da01d46f480bb1c0901d601686a905da0c1c18280750c863dfc08b8ff701fa0f4a03ac02d0d520c1c034804f05da0c141a280751a1236fc1918ff480eb00b4354804f185a0bb4210807508ca36ea027c0690d5200b417f830704ea00bc25e804f013a3f2480190051c0e068c2008ff90b7a03f462484570dd23cd439c8764813b0c1c17f802d00d209d425e804f22461dec04e8173060e0bfc016806904ea12f402791230ef6027413b81a3050a0f9c80b4277850a385204ec6ef1fba384c0d18c492029013e1838069097a09d401682ed009e045c17f809d04ee0b4c128835d0a8a0a147ee435d89521a0c7e490031ff219b42de859285a709dc04e830700d212f40168275005e0bb4027811705fe0d748018ff91e6a16f4169435d805e15147ee8fd506c63ca213bc09d060e01a425e827504ee1dc43eb880320063ffc20b927d1fdd09de04e80690d52100418384bd005a09d4017827720063fe47ff85bd082e07941698f3484ef0d743c2809d00d20c1c176804f05fe3f7480d8417201609dc1468f6086c716f48ff435d84ea0a1404ec0690d52100418384bd04ea00b4176804f022e0bfc8028fdf0a8a407420b809d00aa3cec0f2c25103c9027608b8fdf0a8a407420b900d22461dc41e6802f04121b1c04e828d1ec50b4e081845684eb0c1c3548dc7060e1aa40348dc91b96144417f8db5005a0bb40278117068a370c13a80b105a60e8a13acdcb0a22370c89187750fb61ddc3f1804f022e09d41d141658cd24b9c37a40bb8cd205aa03ac41b005e144c334856f099619cc1ae8cf71ef23fc47a881170bbe021424b80750e8e1d0c08790cb0dda1d7c3ed87eb026e02e405d838707121384300815f02ca03c404783610d7616cc31490d480eb02b46808cdb06b60c7c144821d00e90d762de917518910c8e7be85df0cd2341428c8c490dce1bac377810f0fc61f841b18cdb0c02412427083610c3a1acc31a85650f2d09de1ae809d04ed0b4e89187710ef61ddc08786fb0fc60b4c6d98dcb01be364a169d1230eea1f6c3bb87e30ee2043c01e85bd05a6013c6da811706450b4e2de803d05a6199c32e928519b634040f3815102de1bfc698407b97621dec3728771206a14cc02a85c1182a218c900882f00f5103e2658bb10ee61e3c01e91ff088e113464480d524b90dce17f8373050a3f4a1b9c02d17621ddc3f1877b0df61dc408782ed01be0a147c3432389c20e0497585e685a742243074275834635940758d6684173fac1e2828d1ea5070e7b981a31bd904be0978d8e834b14b49084173850a3f7a097c2851ee103960d281a7015237dc6fe8dfb0f3a379a054c035025d01a61fc852704be152c354802d05fe0bb418383450152012414680cd019209d41698351038621ac03484a901ca1962034c52710d643ec8ac820b0d0601a40b98809084e20620b9c68310120c8c0b987bb1092103c08884310cd20dcc1ae8f5e88630e8c7fe4173834e19b433588491ec60d741b9406988621a0c40480691f863d1c7ec803d08b901a60b980691f8d05ce01e81731e963f7c22ec56b09f905ce0b986671b6618e479344318d063f047ea8fcf1fa61964404803d0bf619c2169c25f0a4e02a413a80c9051a208a13ac307017907fe33484e1178e07fa097c02f007a3582054c307017a02a2072c4ef262610c441240a984be039429390fb22b2076405482ed060a082c110812e831733bc3ff9118825f106c3a5923d23b61af436d8497025d039612f852703b202a417f82ed060a039421041738a32147c7e340e586e24b4c105841b142e1194423822101c902a617f817301520a5a0b9c1d50a4e097c0b984fb0a02062c21d85a10ac105ce29384210836126c0ea820b108e285c3a540ef8cb6136a075c6690a321e6206fc51f022e177c46440c5822200a203cc45d16e9016e2898078805b0c14354802d1ae63a1c019805b1d363a54183843d0a260bfc73e82ed0ba2417c081859908ae3a3471b8251205e42044bc835101be031455487a1167101e6335867e80b70c140168e87060a00b4183843d0a3e0fe41ff85270a960bfc176820b00f203ac2d887d10aae35cc72e8e7d1d1a3a546ec880300ae0a343b8877300b63924087878f02060d74169904302e61134627899881d70ffc293825f21f603ac6b98e951bb238dc146886b1c920a7c2bd40eb84be149c87d83f907fe03bc6b98b3124c901e61ff843d0a3e02c4075877b0dca35cc7468e9501fa1202016c307060a10f401682750cd2162403c81a18a32181c88983de80f30c142688307087a09d401686690a3201e427087df0ef2200c3548d5880f30c1426885c51bad00b6182802d09a23752016c589060e) (ReplayFast.packedGroup 6 0x50e0a18685012903de29280f7094d082e28f8b7521521dcc273904084131a9455342038a4a158200cc06d047a00620f5c32b03ca0fe40f58ecb1d9a348476b41eba2d63eb47d1851d253d07966cc81c5a2d635da0e1c21d052506de1fc80e5034b0ffc0df41a1896204ba0cec3952569064e134833104d904260b18167021101fe714803d1ddd01c603f8070803301fc00c410780fe041a0c5c07f068505fe03f86a082e701fc101409f80fe027a07bc07f01ed02de03f80b680bb01fc02e416f859e17e4098810a823b18a408e416b896207b460487071a6101f62d1807d0ab6155c14383f682cb079c8a54137802e04da097c7b70c8e1ed43aa812f1a6104de0128850804708143dc87f90b2a1ef43da84b1098e1acc1a5931d0c3a05440ef9119242240dc04e80230a66153c31d848a825f31640bf406380c61692085c31b005a0c5a072c5a123b613ca06fc46d231e442a034ce6f099239f406f8d6f01ca042c73d8e750b7a04bc6e9813704a603fc0344137821604dc73d412f821639ec097813788aa3872097c0df1ade0fec7388e7d1cea042c73d828d1c7e15ac5d041198a361cb439f41158b7a1c92072ce331cfa146c0858e7b0b7e03945bc8e1c81cb39f40858e7b0b7e38cc28d80e51c7e337c3e581118f0a40d443340e5821639ec71985331cfa16fc23b80e4821b071425382890c9e0b9a085c0df07fe35ba06fce751cfa45ac70e803309fa15ac71f80df01cb0a346e940df9cfa00cc27e85691ce615ac71f81030a36200c3b9878f0b8a112c21180ad0ef61bbc3b887930162001424b841d1ced035e33387528193095487d40c58bbe031416a40a9895e18f40bb81eb0ed61c243b18901035e45242498119074d02761d78826811309e41b881d50f4101fe086809d00fe02241db80d70d461a4c05440bb8c3a211204ec02d076e0ecc04e923d05360c04064409d852a00b403f8089017501fe04e854b00fe08941db83b104d606fc85092b2813b027406f810d076e0ecc40f40df821a0a5a05dc6a30d260edc054c3b1043a174c959409d836e01fc04e80a901be00b4148810b051620442d882f3022202ec18680e50a3608d205dc10b005a2ed405d8bb8822300b463b80bb18f103966058cc91aaa15b465440df846202c406bc3b3076e2162064c8a1046102ee03f83b5076e0ec4190898f0b3e2a3443d896a81530c2c180810d02160bd403f86a30d260ed41db83b10fee306460e83210ba6263a04ec09d01520c2c61f40a9813a01fc11282130602099c3178cc4813b06dc04e916b187d027660381b7013a01fc1458d4d191a341c399877920ce0c346a8409d821a2f3204ac541057501ee10685030b4618942a140798192039a037c51f15f901a62e88978805f14642ef802f00f2419c59086610cae1dc403d877280b700f41e685df022e06841ef90b3141a198432b87710eee079c0c9810f0fc6336c680921702a205fc30e87590eb61d5c3a681c70f920cb404685650459016601e8078809f015c29c8d28805b00b41838069009e01bc34d91230eee1dd43f187db00b203ac1a282ff005a1aa4034804f00de0c1c34d805900b60bb4097405ba2461ddc3f1877b0df61dc43b984cb0bbe142432b92170d56043c66d861d250a05440dc81e71a0205d406f83cd00f636c402d816f06d21bf40d285fe80f706e494281e7021e34040ba8cdb0bbe045c104803d079a016c1b4856b0e2601440c5852d07b1014602880950d8d016e30e83ad02a2045c104803d079a1d643ad87570e9a1fe40e387c91912446406b852d0b661594155859a80b301a4183806f0d3600b489187770fc61dc4087804f007a0f3435482ff05da0c1402d8ce71ee6338c6d98703022e06e42ef8d01242e079c0af85090d5601d40728059051a3d2202cc30705da0bfc01686a900de013c02d8f7303720f3401e80690d36448c3b88ce719c636cc08b810f1a020c1438181e702be1ddc3f185df0a12485c355877b19b63f6c2f283cb0c3a05d41048373081e15342c790d500b20b4203ac175241a456c503880b25c601440e3405b80d20c1c037869b005a448c3bb87e30ef61bec3b8810f009e00f435482ff05da037c08a8f8f1b2632ac02d81a7033a070c7c6807b082e3c640f2840080b7448c3bb87e30ef61bec3b8810f01be00f48328f8b00b611947c6405b87460444335805b096e1764242846280df013c03486a9005a0bfc176830700de01d425e8fc71b823dfc33581a7005e05aa03ac04f00de199c28c802d00d21aa417f82ed00ea069c04e85df02d62a5c0178db91b7e16f4970409d85da0bfc01686a900d2013c0378075080205cc7be40759f8a3dac2ef8a970fda1f6c7e085bd258d01be02780690d5200b417f806f00ea144c04e8fc71b4e3f0c017841708023f047df85690b7a040c91684570fc23c8439e8764813b02747fe82ed1ef6013c03a851301523fca04ec02d013a01bc1768f7f082e3fb402782c1051a3d5204ec06f099601a43548401082e01d4027802d05da05cc830809d051a02ea04ec6690ad2177c1e8820909da336c04e836106be0eac28983c5022e13840b287d70fc21f743be87130e7a1f8c29785330a5a41bc300862b0f8e1a243b187510e6e124c8f28409080a000c156813706fa0b220b9c5131ef23644814802f02061b2c22b829d0662)) (q (ReplayFast.packedGroup 6 0x1a542d881350806255c4be85b1012625dc20584b1060a25d209ac13501250c164b7895712fa1da431e91510f4a20142e28580826b10e495941118ad648b408887d6803b0e4416c801d255e04d402381890e6a143208dc11b1fa90ba629885331e6d0b9e01482390be50af6274867085770054437419d86ae0672072c55f01c9094e28e9076842300e426640f78baa03da106c6bb060900fe01f82e68193149c06441fd8a2a48ca0f1c2bd068106f628a85e683470844174417f8b760aea071c02501c502be01680ae828b168c22940c790661af203ecac5018e28dc0408acd109a01f455081a3028a2b240bf8175070207ec22280b113de0e5427a41458346031c51b807d1542020456688b9116a16c436181452661068e0408acd00fa2a840638a37117222d40ca85b10a1501f603e81a3032a1f442be897a83470e3403e8a87099225ec1618ac92326072445b91f50ff63094281407da33a06543e8807c83032fcc016839c828b1f444bd844120ae2ad2063c0c7032a03861cd922f005a4cfa063d1950fa225ec2be8aab018e06f45a181812602051469b40c7818e25ec070844115922ad40d181b70ba1031e3e88ac9087e031c55a41a3819a002a03ed2a5116e09e489a81d5072245b48bd807d252506565648aab058a05fe264897a82c30a742ce401b9e5a0a847f040178036005c00a812682b308dc099412f86020a6a08fc5570f5d045608a803f006e380208ac7bf1dd503de1b68ddd006a387a05fc0f71aba368c05f828d03c902fe6c480f71aba15ac6cc851b0abe16c483b87df0ef21f442d889cb17560acc05f8d7681ef16c407b8d891b3200e43678da281ef07940df855f0fa202c41958b430836255c01585410abe1f44293828b21e232546cb81a3000a0c44879921d05f216a4124854302c101d62ef8039079a200408b805920ce06e468a92850ee2066c355815f021e01d468040b7825e0812057c23f03f901760ea83e30bda0452025c005004214140ca804b065a35dc76583f91d9a182c02b81031875012e0108505032a07948b583f91f46182c060851d1f59011602281e280830a3c18e402b808200ac03685870a82012c1268159066a150412691550632149c11086050ac1012e020802b00da161c12a804b046e10b418c404b84aa01042c3802b0396074c2a0804b016d01060368041257a14940ed81d3039605fc30685348083010429283350b0e017403d90fa80bb08dc05040418672017405780410a8201b40ed82930d0a094c125855f072a1b12020c3350056161c020811f0b0e07aa057c52502b201b42c381db04aa03248aa8605226a005c024827d036e207202ec33900ba150410680f70af2062c0ac806d063600a406180ae86370ce402e8541041a03dc2bc802b06ba0c6c12d804c863708342a0833900ba03dc2bc806d03b60c6a1aec06d03b6095418d411f84b6003a025c335063100ae036835d22aa00ac1fc81db039644d404d827b04fa039440e402b86ba047c2c3806d0a82093419a835f009611a4287802b063e0d847658ed11d7e1c3c1f04361843245ac38a8f670f363e9a1afc35d00da15042c3824d041a0cd41a0411f8b0e01b408f835d0a82093419a9155041a00a41a0852725ed0d7612d8255023e01b42c3820d03d6011c0618028868700fc41d432d807a00ec68e43058d6e1ac45b2429f9852042a053d1db014d046e7e986671f9d0456171810a81fb203c8eb850c81b705d40e3875b06d1002e01692aa800b399c7318e6d0b8a00146e8800b1c7a0a3406d400b8016036e8b58e1a8017002c6b68e6d0a3615ac2c287d70f0a03f473589cb20960a7414f80db1c6103f673683c70229002e019845d1cd900160028e6b00160fe4732400b9cda002c6b6805701fa00e4058851b217613f424684210e821dc43ba84e509521b243ed922119c21382005c0051cd600e40588be71cda146c07f84cd1c7a318c4e587410e2246d43b8877b0eea139427585650ace108c005808d0d921bbc3ed83fd092e02e42708e651cd207b435783f108f609d423e811a800b00e493987750fb639b41828e6120ea272c270843d09d203fc73692730ef61c7c3778771021e173c002910b0702386c16b82fb1c990c1693987750fb631cc71e828b08aa386a08ace630b7a38c4299811508ee374208ace631c62045470d85bd051a124471e41bb86a22fca0bec0fd0a3a086c810871d00160d920a2c5d102831f4411483450abe003c0df8141065a0e7c31b8221028a168c11f860502fa07f40ac82db060a06ec3424145868a157c31b839f065a051c0a291848677403c3349010828b157c0078345037e150411190f1051a106a0a0c55f068a003c0df832d085e05140a0855f019a18141cf809505f20a6a196c345245e203a09ac23d02690c8e1d085da841308244bb431b8d0a455218bc83905250c16235810a85ff1c6c27486d085db199c3368fc885cf00c4576401980d6006209cc72302710b56201817a85a7091458242d18de2317a07cc40d01f10b063e882290a0504262658108813b132c04e402f899600ba03ac4cb00e9016e265805a8237132c08d42bb89960fb2156c4cb24210aae26587c4838f132c0e3428789961b5a142c4cb0e1909de26587c884eb132c3e342538cf219dc02e423588a22052118c173049908b670685bf1c1d) (ReplayFast.packedGroup 6 0x1c5481a84010abe3f8402b800309923f04149911f01123e9412c80631e5a006c7fc853904660c7c33480a305120d6c1c283b910a5028e28e85630b060b0c62040898a3a00c410c87190fb61c6c3b080030776018c7fc8669070a0d6c92285632091000e001802d000613247d280a3018a380406b8db901f603d418582f91f8202241dd896f245e2fcc3f940f5818a38046dc80fb1f4a132419c894081af028c00740c5801e13240738fa505223f041dd828d10ae0ce430f40a3843a000a04cc4c909123a040738bf71c01017e1478f510e7e3fa41478f51082e035c7f94003818a3bac14e8fe11fee14740018fa500be1e0c1318f2d1fea4184886405f9fc236e420090b904b21c548758f2c80073bac7fb851d018a05b48ed829d1fc2000c7e082930776085c38a871b0e3240d43f187610e76036416482c71e5a418412d8db900ae494426180f50202028c0b181ab1ff1000e1a28eeb1fee1474062816d053a3f841478f51236e15ac1bc80991b7203e412d8f2d0a72017c29d800321c103e67fb828f1ea215ac9168ff481333fdc1478f510ad60dec775851d01623f841e78cf70062015c85c92510986408438a8e8103de03d404c81b502120e541df40c582da02c47758fe1079e33dc0628fa5001e36e4018805708023fdc031851d1ff242e407c925109861c5438d80f502023a040b187e30ec206ac1bd828f036a0bd47a884691ef215ac04c8ff10272042418f86c083573a047758ff7016233dc7e083bb0cd20e241c2817508d20a1c7f88705259206aa0c5d2c721be0a8a062c18b1d02005c0078db91fee3f84775851d21721c5c3e68cbd1fea018c7fc829d0e2a40d406c8f2d021e132411481e306b20c7c197823f06023de488f80c483c7062c740829d1fc23bac0078db91fee147485c8715206a036438b87cd197a1c74371810f00620ee48ce9339096a170c7fa8f2d1dd636e40188fe100fa43ec614925308d23de440b81868317003c6dc8ff71fc23bac28e90b90e2e1f3465e8ff500c63fe414e8715206a0364796810f026229640ee818b06b1077618f832f19b63de20c5c06326720e5414f90fa82db3bac700811502da3fdc14e8fe122161c5438e90350dc60364796818b04b2095c7fa906103ba36e20c5cfe1001e49846dc416d9dd638047f0818b1b72015c07d816d2041062e0c583ff03a717440d7d06102c9062e7758fa5022a38047f0818b1fea145c3d581a78e2e1f348308bdc83170a74264816d04321c5438c90350e760364796825b046e36e407d82c70772264a0c3cb7b1fe105b628e8ff681f3408402b83f91fc102de0f680b681d306bc56c886d035e2c62063cedb090616aa055c03309f9018e29284c90452018c1fc80ab0c1a03e429140ab87fe018c05181c3043a0e841bd8cfd0156157c26482290a961b14238860d0832148c208818b0c2a031c4da883707520112063c30f06064cac305822b066a0ce2055c0a30682018a051c47107fe119c03183f9099208a4292835d0842106428085eb0bde028c14783dd082a128c06581d303aa48a405540a5865a387a031c46707f2069c2648525064a11c4101923f03b243ec27b853d0832108405680a50196018c0f18415018e061c2c54063883208a48ed840b00c6029c074816d0c96004a052c32508e210840d38419051e0a34101853d09ee149487d81d9247e0ffc264822908ea013405282f106be165c031435f815a10541ee80c70db64b62192c60d06490a8e7f482a31dd50c962ab81a70a4a43c4238841883c7105424c92b2834f183423884c90452149430881a705ee0c34181835f023e078c0b283250126182a1afc1a706060bdc238841907fe13e427b8573037e050e2178142834f0d7c17d8292814b11c42108419014a11d41ff84c90d2a01342f18325000a3b4c434860b034e1eec205809302750c9634a832502ca17d443a809309624caa1afc52508e2108420c80a508ce11d41ff84c904520d7c189804906c2129c08f886b25660f040e481cb039a13fa1b0c4f70ae606fc217881507d10d7e016829286bb15642f84341872a070a19ccdb902ce3a0219ac30f22d648c2195d2d11b390506042829480570504015431b843a4bca169c61d06962112152c95712ee12c44be422f84e219ec370416593c62b0c0408acb045e08143dc87f90e020a9403e86af116222b42858a9f019e0e2c54a861d263a0d2c0b2816f0c650a96117808115962b0c554857522cd08be34a8a3483cf1aac0f382a50651087e11782d325f506be4c08add057e265a045d1b9011646da0c4c21f236d0616878829281cb157c84080e482ef177c334850880c7018c42341658696059209ad1c923de1362086cf0722d63fda049c5b101260c140868abd088a25d2086c0810d2a04d40c28a330cca25dc2d8809304522b1c0868381153a4674986410d958e1ab41ca869514660c141f28177021a100c8a887ad0e1603fc0d7410d8d2a28cc18283e502ee106c21c86510162030c065810d024e06bc2248a9d0e0a17e43aa87b1021506162d8813501261a542228957010225f40c481850835062634a8957010225f435c82290162030c065839523ce1fcc8ce810d030b100c8a887a50f6a0812086c65107e600a40938189030a0b7c301810d0c26042a09ac31b010204d218dc44526290c1625c91d8826b)))) (q (q (q (ReplayFast.packedGroup 6 0x3b8c8b58fc480b33b8c0fe8ed8801b000c8b58003010a046c02c85d122ba025c7e9900f1e0e3a54006828d005a04e401e80b10b5e3d6c8fb8fb3215a405c2d383bb07c2033420b8aad14561dc4803866303d2456c3f740978ba2018c001808500b245742d8809701ce19a42fb803d237e00b42d791f7000a0eec55640e780b217442d88edf00d20034146803d0d9e3d1204bc5d10b623c2421e800d051a00f43678f5c810b016404b80850535025e09685d100c642b41ff80030fa2039c04b87df0fc21de438f8be90229025e02c85b103ea138402f8417012d04b600187d101ce45ac783411b800612a402c85d10b6204fc08d806300be45ac01691bf0bee3c1a08dc13f023612a402c85d122ba1f4464a813900be1a0c556897d019a032c23c8147051a149c08582bf025a2a220a3d15d00b232542d887fd22d6182c3e18f071e1223bc87e81fe827f1f4408d80e7095201642e8915d0b62018c007805f22d63c1c6c080330bed04e603185d08237021414d80598ba216c408d8059027249fc03180e51e0e3c0c6c08f09207a4b1c3ef877916ea000a09cc00322d6000c147811b22ba16c47838eb50a3641dc3ef8779001e3c1c28d81159006360202cc0e50236045402c885a822b046c0018f0724fe0a3c20b81151d69046e2e88291001904562b585b108360a442478d8081fb3c246c08e25005e3b0202fc05f023503968b5800280b30164042c00d0ba101662e883ff00c642b408a8003053a16c41f0877b0e7a45ac6a982ca801b00b400683ff00b20a2c3e88229037e021420d80e505c2047a02cc5270aae157c00683ff037e43740a382c100b20a5a006c2210aae10bc84685a326720ffc29380630abe00b40db81bf0836016414b800d21e2125c17c833280b3157c14582f30285003620d8297015a125c07e8242800f19d410e815d005a001c1e380631c22001c12a800d1bae358c6fa8e0110e63824840902f015e42aa003c00700c63842003ce01000e37d40068dd71bca0d3c6f582f31bf201642748df91c02383c334845e80b33804707866900b100360318e111c020ffc6b18033061637e417c8deb027e38040bb8e0e800f19d4016800d1bea0d2c09c86751c020c44708830b05f237e46f58e0f000e05da09ccdd7084204e42388675001a058c6fa85cd02ce09846b141639c02097412f82511ac638344388de4827319d40078d6302ce04e20aec5d1045a0592006c163001a018c0b6830702b905b600680631c1a058c7008df502da0f1c6f2853321b21f2c81a83fb1c120a8419082fb1bd505b600680631c1a377c70081150a2a058c10c8e0100c6383438b87cd243605b2006c16307fe058c00686a902b900367068e011c22058c6fa81811bbe0f1c6f281d1001a1f4c6f5877920ce0be46eb41819c0231f40b6c3fb1c11058e33a802d02c6358c6fa81671bae3804708803302d904fe09f87f082db380423491771c15058e6b1802d1bea059c1888dd682bb04546ef8e0d0f0641746f24139805a37d2084c59120c5040629885331e5503e62598ef4806f2fa410a8b6d006e380a07ad3172529035e0ba81c6818b187413a40a387be200c6ae4099890a49e408284ad147102262e88fd100c308740b2405f884e0cea027c5bf02c9006e00b84508007000c1fc85d120c2013c700801b1fea017c0b2821d0a2d017e0b2805f043a3baa02fc29d00c24afc38c871707721cec3e682cb19be154c07d8f2d0a5636e411b8b5908563e92027c01b053a3fd47fb9061009e059402f828d1dd6022412b8f2d0a662ff43e587d5206a1c7c681408980be0a3c7e0828d1dd6006c13c8ff520c205940278ff70a220a7467b8db904d2210401890b9044a12d438b83bd0f9a154c1a284e50a5e14b42d6865f06fe0aac4fe815d15fd017e7fa801b20c205940278ff70a220a747a8805f1dd60de4129405f84ba09446dc907d1e59013e8308165043a013c13681ae809f0fec001401b9fea000c0d78ff70a22006c775804f05260a6c02f826d04ce085c3c88c110e2a0b6c18f810f1ef20c541898b7b08de3fc202fc01b1dd641847fa800300be3a0401d8331068e3cb202fc01b009e3f0477590611fee17a418486691ff1013e00d885b1fee0a3c7a8856b00363bac8308c4c803708740d74003809e074c7fb804f0006132400d92b300c63fe427b83951f8219a44048bf303020e3c0dd802d248a0c5a00dc05f00c63fe47fb804f00361fec570808910723f04016866913ce2a6456382a700f9022600d835100bd006e02f83ff1b72018c8568ff9009e00b41ac8eeb063e42e438a9035021e006c0ee832f1d023de4234818680bf0ffc0df804f0006455400f842f012a36e42d88ff700c63fe402f84f10a4e3bac40980310a421c643ed818a80bf018c85681bf009e000c217809521ba15047d28db91fc2015c2d88ff7099208a416e84a70ac6225c2c28eeb00be1f7a027c04f043a0ffc7758fe11fea145c0d38b6c80bf1b8c04c404f843a3fdc7f08db900ae3bac28e804f01f64082027cff71dd614746dc803104321c5481a84011fc2015c7008089051e3d440278f2d04b23e940318ff900be199c7f9847308ca3a0419c820e80bf3fe47fb828f1ea215ac28e8db90062086438c87db0e2a1e142c190910586017a044cff71dd614746dc803104321c643ed871b0ec2) (ReplayFast.packedGroup 6 0x1ccc3bc80a2812302446d280631b4235746c48d9902b616fc108415b9b1235746cc856b00720b0c4e540919b120244002815b03c902466ae8d89012215ac6cc90670de646cc3b8878505862ea20adc2f906163634343801082b316c42df80c91b4105461458010826f003c008402f80de00ba03dc22100f501761c8805c803b0d4c00e406f807a01ba092c01f05750286050802281530e0c054412183da068202dc51900b5036e1d580da818b0d4c0ac4051840e014205fc05724a1006611c8018817b147488582ff228902ee1d680c480f70524026406b83fe0d34022401ba23e006a025c06304d9008e01185d1009501766128603034d012e02e816505860a8c3d4829f04a2008c006802d06a2427c155842903be089c9329060804701ac00687a900c613dc025802d0526447c144838f05420d44128802300ba059414f82a305560b0c0f381d080d7027c0064023801a00b4025933e801b017401182bf00960b0c0b28c9500562a9400684410411008e02e804b00d601f40f180bd077232541e192c1245e0f0405d829f054a059427b868d0d16074415181cb00460aac03d89b1016e091a05ec7a900d602f403e81c70a96012c0d2842f168643740f089b10c3609841d48162817b012c2ed406b80fa02f432a806b00ba012c0f185d1038e05941e1922f07820a7c346868b03a20a8c0e5832900461ed4155875513620cfc1238277059e47e205ec06b017704b45f981c680d70ee42e887a880bb2a0c0ee804b00fa01740358165088a0a8c6a787b50eaa009c42583510376033c1e1922f07820a84123868d144a072c31f8175070246f41b340279a9e1ee43fc874d0d6a0d2c0a8876f017605bc013406b8d6a07740fb8323232a32544ea8a89144a0ca43dc931b005a06a453d405d950607743d480bf0019012e05e8a83017a0e541d0805d04661ea4449888f03ba01ac025917f017f11040158a80817b0e54025806b017e02f415f83a1155901ae1ca839f00d5012e1ca8391009502fe1ca80bd00fa0b0c15f889f1136276c0908208817b0e541cf83a100db096c13a406b944a28ac15f81d080bb2ab454482bf0259012e54d8a7d057e06ba023c2b509aa076c02e400d801a1ea2014c55f041e00a412c813722660adc2ae84d5056a075412f82950526032c1f1846100c6049417280cd06f6098c1a2829d0a9600fc02382a703fe094c57b816904e5011e001916b1e0e3ad408c8efa80530ffc099855f041e46dc0e7812b07fe44cc2a58225019208e40f5829301860dec1eb80cb0052012c098860b054e07fc2e4804524ae1f9c583402b8ba2457404f81b6804b018c05e83ff037e0094304842f005500960238608802f005c2c680250469011e0b9855f07fe06fc2ad8557008e056c346868f08e601ac125824d16d208d2035c32300f206fc2af800d004201ac0368419030a203c12483e9017e457c147810304aa21a20c2c079008e18148ef921d05ea06120adc55f07fe06fc2ab908d049245540ad921d07de047a0b9d1f7013f018c05e402b808e15042af81b3036200ac118809f02e608d2052c2af0a6900fe1a1803f014903f607e8f0685b7293452f89cf064e29d203dc7b300f503a626480e8845f132411742a589920a92164c4c908850b1e3d982e681271324049401d8f660072045c7b30115047e3d9811e8413132410442c18f66148a155c4c91049087e264821e825713240954271899209c2123c4c9048d06b626481ac854f132441b419989920662151c4c909dd0a862648808853f1324989404589920112142c4c91085049e3d9812684ef13243f942758992138a133c4c90cf50986264833c84b713242194255899216a2021c4c90085094e26487ba84a3132432c4169899205a2121c4c923d108ce26492b0845b13244c7422b89922612114c4c913d5083e2648986832f1ecc0cb42038992270a100c4c9235d07fe26489b483df132410041e9899225420f1c4c9105900a63d9802883c313244b941dd899225a20e8c4c912ad071e264896e836b13244cb41af899225b20d5c4c9128d069e3d984a6833713244ac418b899225fa0c3c4c913190606264898282ef13244aa416d8992268a0b3c4c912ed058e264894082bb13244a141478992262a0a1c4c9129d04fe2648944827313244a9412d899225f208dc4c912c90456264893e820b13244dc40d78992264204cc4c9137502562648948811f13244a6408d81322b040828abc80f7088c064843680c30eac06b40118f1a35e4016808f00221e346bc8d97043a01842ab81bf192a10bc3e8852700f602540a1828d015e14fc2a440618f1a35e40468060811f1e346bc821d01ce02366d585c51b6500463c68d7905f21e346bc80111b660bec6da802d1b2e021431680851b5616f40348da70c8a2c8427385508023018c6d38645022a046c20b8da70c8a36d40348db31b56419c08d84030ef61bbc08a84a91722357c29f85c5236602e44e5808f011a066c2b3812d050a1eb43fa801108ca36b2096cdb31b6a01a46d58da720ce1dd43ed81150c8a1dc408d85c509c219844e585670aca357c29f91b3011e100c3c984a9172211946d681e125ba11fc24a87a704ed046e6d98dab1b4e12946d441159b4e36cc6d58daf0f1a35e432290bb0eea1f6c20382fb1b69039e2e88164812f139462640858112)) (q (ReplayFast.packedGroup 6 0x427c034808900fe3c3c04283e113961dd42b487db1dfa0f2420b8f0a811301a40448ead0aaa38aa044c0ad0112105c0d9803d1c421dfc71140ad815a12fc02c40ad8cda19f2044c2e909be389a034d09f1de23a947738eef1db22e8466f85690f9e3ba43ed841707923bb2000d09f22d60224000828f0076040434c403ba002021407384131ff6105c7f540019e6204040348bb70f960004720803b206a34a471a408986120c048b5909f042e1c6438b87db0f9a01a4801900120ea021202dc25d04ae106c097909f068a03dc02d916b0432418438e87190e2e1bb439d87db0f9a01a48008e0309c203fc0bc82cd22ce02e2034c1010aa5016e07b909f068a345c14a829b028209bc056837b0606016c3bd87d507c23a9466f8eee80b703dc36c873d00d23bbc7558c3d1dee3c447878de11c52036402d829d10263b0a034c0691df23a9c1b18ee680d312cc6ee8ef11d4a03fc1688105059a07c40b9403380060fec0198ef500d2018c7828d17096500ce0198d8100d211d48df406981120ffc68b8068811302242348f0081133c242ee84731e063c1c333808907fe3c12044c0031e12152c0fc406980063c24783806901ca00f404490670eea1f6c8b581f5258e3c0c77d8417000e055437940e58112145403491230ee61f343bb87e303b6405c07286a91f65076e034803d011206ce0aa89ca80d33a5421e81b3008e001c01c83df0d9e1dd472287db051641d403441b3a2d63892072cc850c5a4b12044c3ff1d2600f480a851f20ce1dec38f808904323c12044c3ff202a3a4c83387750fb6404c28f907520ee02241458f58809f3ec402740ab833203940ed810d015633e40d981f0840f000c8b58e251b023bd44398f0884070ffc004406b80d607820ffc68d032d0556272815483db0b140b241d182ca28cc22281d0804b009416d406b804a01aa0f5c02507ad03a601280e882cb00940b241e9804a0b220f2c0250419032601280c881df009407741e3804a087a09dc0250275078601282a6833300940cc41df804a188a022c02500890776012865a83b700941424043804a010a0ecc0250ae907560128252839f00940ec41cb804a1b4a0cfc025033d0716012842a832b00940ca41bf804a090a0dec025045906ee012822a836f009411441b5804a083a0d9c02514e506c6012926e834b009410141a1804a07fa0c2c0250d8905ce01281e882e300940da416f804a2b920b6c02515d505a60128a1882c700940b6411b804a046a0adc025141d056601289f682a300944e74105804a041206bc02501ad02660128098829700945784145804a291a08cc025142504360128a2081cb009459a40ab804a2c4a03cc02515f101261498047843a009414680232266012414880790446011c435800f226d027e0128a7314ba111412a40759fc614442118c5f0f961f54364871f208a1e5410c8f2f078e3bb2037c0250452080c320822c80bf01e4004802525e20592004c00900af01e430440098c120024239841880130024147806309a60fe420b805700be058c04f405f80c6105c34184d307f2017c037916b05da0542037c0250b8a105c1fc806309c202643ef87dd02061de43f18011175605440ac92c908d236ea02fc0250b8a1a0c269805f0fbe1de41ed8d7b028a040c04c405f89c2017c96383c91dc9017e77086691e19015e031800300be03947838d811e123c0c01982bd1a89002603180090006015c0728f071b023c2475a806f1e05015e004800300c6134c1fc841722d604346c08ef51d6a3bec019805702321b3c16192648013018c26983f900ea105c0a5800922d617148238c4c8013171475985850fae1df40048ee71d6234cc77440098b8a02ac4e58d7d1afe1094004414b89a6058c7788d871df23aec77f810300ae10940a5407580c6134c1fc807502b6058e8b58dc101823f920adc06309a60fe404fcef11b0e131477c4075852601d403184d322d60fe40318151013e05666e180c11fcd05466de80c11fc5027e20386670fc21f7438f87e3217215c417a8d9080eb00942e2806309a601d46bd8eed1de6040c3339105013101d62e283db0eea1f6c83b8ebd080e3ada037c66702e100ae0378074804b1744015802522ba106c40d8a17013e168c89a9093085e0a541f4829703b61bda0a2ced91de619a4778411f82ea1a7a012c5d107fe009204fd15d004500962e8809f037e17442a0915d004605440a2828f04fa0a3408f8025099d05468ae8023037e08fc8ae80230b462da421785e080830a3402040eb843a064a06fc0df1fc9039e33685e8817b02f47d58ecb1f5a000c397911a817b14dc00240a38cce02f2048c29d0045013e13680e6800b36646d18091009e0012048c0910009013e0e2830b009e0042048c0790389013e0f2851b01461dd43ed8005009e056483a83111b49013e28d80a30eea1f6c0278da50eee1f8c075404f80c6013a002c1e502b602440a880051b3235741ef877b0dde0caa0adc1e51b3200140ad804f00c6058a0adc1e5000a36640ad81639b4a419c3bb87750fc61f6c07582910021056e0f28d990566056c1868d9f0022056433685f682b7018c20b8d9b0ad236846cc815b00f218840de8d9c82b7018c20b8d9b0ad236846cc851b000a448c3ba87db2459013e0df8da104d6013a048cd991aba362428d80911752) (ReplayFast.packedGroup 6 0x16002801d13d90016002801d008e2bd200ec03b010201e2002c01d045e01fc0028a4480ff001403f808515e60e040ba86ad0c7e008c1ca831b043a070c065826f000e0da456981a90eb10216002814a80ff2b7c040807715b501e60028afa80ef00ec00281988077001402389f100460d5c011803b000a011c03c844524da2b5c03b8022808f488c011403b800a02040c34005800a051c0238181006a0d348b3803b0335011e01a86af0076066c011807506521ee410e8ae9072a0c6c0d4911f0d1a032c0cb818a800b001401dccfd0045007699e8022800b0014524801d028a11140fb803b0f6a01fc2df85b9008e021451e89c10026033c51d40858d5e18fc08e82ac808f051403f85b90a96007401d87b50f161ef43578023095212ac5218305148220d4201841f229a128402380c3147a20c431f8355017628ea03fc01d00761ee43fc807f0d5e008c2fc821d033a27040a49119000e28ea03fc9c10f721fe435780230c6228ec03bc21d0636032c003403b89ba051200ec2450289004e222803a800b12c40118013034a08740028345036e02dc8b3807e800b004c0d281f7003a1114081816f000a0d340db401d804608740d284b10a0e03a41c8829b003a06f401381b68027008c1ab80a115d20c6c1ca868b019600cc1e081c9039a021403b872b08760fd4009408580460d5c1ca83c103922ba410e868b096207dc357865501de141c3dc8087010a27a2043c02306ae0e541e081c915d21a3410e911f0636032c0cb868b03ee021c0d48085159d021e0118357072a0f040e48ae9043a1a2c56f8085831e0dd461282df074a020e160826c80ff008c56c821d0722079c14d801d037901de222844102d901d60fb81f3006901be0c4808a80d716d40114069853a48f202fc11b02e202643b3816280af072c0f281dd165d00260048069001e015c02f92f280d3080c004835700ae0162004c00900d2015c000820304d90026000805706020a6c0668069038601ac00482af047207bc04d400980d2015c004406b80ae0c0414d80cd134e01a41a9813100de0894004c00904d101a602b8203007a07b4007825b009e003c02b830100be0a6a02dc03d03b20b1412d403d807a2a9a029c421008e4caa024c0f1050e057c0898052807b1a5401e8033009209bc0b281c7088a0204120404984f2008a01ec39102ca071c22281f7032a227c54d83a1073e2ab451586a718121ed43db86470fca0b0c258857f007a03d4024816a80b30004136402f86060c041758f111c5200bc76140378426134c8b580371f5900d602c80690272025434a89a7006a023c08a838301520d240e081b7037e04fc1a28237018a075c42f405980b200d40478695022a12b40a1405980d6016c0bb81430d2a099c0b9806b233a05742ca83af006a023c09c80cf00b204fa035c695022a09c40d58395010205dc34a8115070200d404781730066050c1378073252a05ec41491c5087e127a01ac035060a011201ac143006a01ac0bb81b702e61a5408a826700e606ac1c68653031a0ddc1ba8c090f7a12c4356815d0b2a19bc09f802306ae087409c861d013a01d432f85cb0a9609fa03ac03500d605dc0db8695022a05cc133807303560e34011821d0d2a045425884b9093901ce60487b70fca191c3da8755096218fc1c08c3901e6433c16781310bf20e54085406b8c9212ec59481b7006b00d4034c08102ed00d60a18035229e011201ac0690d2a045460487b70c8e1ed43aa84b104ce0a748ce81ab02d61a9c4f780f318722ea43998035022e1be2034c1bf0d2a099c08a821d16d6171c0d5405b8c96426a02cc61d01b9012630c861720c500ee01d9164807b1d5435c8d310c7e30e499182ad070227bc2fe90cf0bbe042201dc61d075a42fc3db87e50f721fe43a687010f6a1ae41a5876f2616135c16991190bbe045c03b854f0b821ca439390cb0fc61d1409e860705ae05fc9914039872609e401940058002001201bcfe51d0e02fc6e0403380920a5a003c037072a447a000c3ff000e011c97883ff07f6001c023800122d600cc01c909f007600f47858417029e228c77e403da2d6011c3c383db09ca15ac3ba8eb90fb60a3c1e4805880770ffc1fd8007008e000401c878709ca07f201cd16b1e1e3be4978853103f900061ff906100020ffc03980bd0006003c00380c3019a011c041808707f600e420c803b236200dc00e923d03860e84035840b02763fec03a8ffc8077033402381c517e62ba41ca868b0d1e0a4c1e081c9039a004c21d915f008a06840cf803b1ddd00e605e8047007207141ca86268073105c05e80c3006e065c34e843500d500de0ff8ae8800f003c10e800107fe01cc01c80bd000e0fec978803d006e3bc47738ddd18be01a43ea4037a13e00dc38b87cd17ba037c6ff403da13e3bbc701821b0e321cec02d4039800e108400083fb07fe45ac29b8039007a3b547878de107be1dec034c73d00b703fc0828173069a0b3201ed16b08e603dc25981b31df100e61ff853725e1001e00783fb07fe000c0038039043a000c8b592f101f23c12019c04700650006007825d0002000c8b5803280030ffc1fd805b04ba095c04192f1018600040938069051e00f47788ea51dde0444758403d80fe00f475d84911d5900f60d9803d1c32044470b407f80fe3c3c3678eb880d3))) (q (q (ReplayFast.packedGroup 6 0x2c181860d0066001c00080130801002e0168001001600cc88f810b000e09a400a800f0102061200ac69503dd003e1a98019001e060c03a803d020d003e016805d06de0154038400b805a002c0958001007e02c403982eb051e001c1348225002a008401b8039006a00bc0118027079a003c833820b022e177c0dc815f0ee2322408780510e9e018416b4015805a0e7c1d0800704d208941a9805707220dec00a85bf036602ac00d8667004a07ac00e8b3b22ce12e408f401384d201fc03e400b805a0e5c00580310002004c013400b805a0a5414d839104de000400a85bf08b2002a00ac02d002a00ea027c001009d00160378004801f003c076407f853a03aa006c29d001901f6052800480f7003c0634079853a03a203bc29d03c501d614e87a280e30a740384073801e113a036c29d033101a60a6800480cb33e4002405fa396001202eca590009016e14e81bc80ab0a740504053853a06ea026c29d036d012e14e81b480930a740d24047a3b60012022c4d5000900f615780048077003c7774039801e38aa01bc00f1e1d00d60078ef08063003c621402f801e3aea015c00f1d45009e0078d868047003c7624021801e3c4a00ec00f1dd9006e0078ef2802f003c754864d1de90056007802d005e3612001c00f01fa000a009c00f1bc638ac7898ec500563bc2008c357000d003e0038009001e084c000801300960c62007d16b0022000c0318001001e370412c8f3300aa084c26980d08023003c0008dc10062005410a400f80120004109803f149e1c743bc8bab002e003c1098001007e293c38c87db0006006c03183031b7e00442de8c571b6e105c1e48dbc8037004c00b80011b22003c109803f149e1c6c3f18dc30bbe2a5c6de8417082636da00bc0170426000401f8a4f0e3a1de428e8802802f004c00b806302160dec109835306ae000c08185c5006a058c08281f101ad005e1098001007e293c00ac7190e7600041098401000641840c981030e91003e941916b0606084c000803f149e1c5408783570026003c6b88d91002a370a007c213000200fc5278715021e0c0c007801702fa000a00bc3570026084c7038de9002b340414a835b04de0004109800310ba1714005400f801e14747428dd504b203ec6208e34801f084c000803f149e1c743bc800f0426000401f90ba801f0054109800106060dec01f8a4f0e321f6c38a8793021e14741ab80131ae2003c6c88dc30b7e12a4680874b072241e4137800b02f6119442e92dd1b8900561098001007e293c38e87791762084c000803f149e1c5c3e680030b7a025c6414013800e006c1788213002a007412c82ef06ae0d4c2a5801314b24bd41fc82c105c633f414e82130002134c10b8715206a447c8e5804d22d60b1c00b800324ee17140f080450342027c0ef83a88037007400a80130002084c132823b003617bc29292f5034d006e1098013063a084c00980150002099411c801a803f0024031831c803b001c1098001002a09b4178852904d20bbc0098033014a0b8c026884e802b008c00a835706a60b3c00e854b036e06940de81b10bad00760008213090d00560118001003e084c13682650a8217bc29281a70026007412780e3002a00840c781a2803b084c000801f05fa0074132401f8026084c18e8123000209b41328541004e093c00f801300661574094805d0571009e0098213063a0004132823d0035007616c80130002084c026801d0186207c14c401385ea0bdc1758007002645ac147821309a621dc00180390426000401f8027006d00e60008d8b01823d32013c5c50505007619b8196802f1a447f2401385d645ac00e83f90006084c26980650e3a1b8c000803f0026005c01b401d8002084c13681d2802f05f46f98dd5091237fa009c0011b82358438c873b0e3a1bb41098003083642d41f5885d1b160b2c1b58068801f00046b08dc11b86028c6de400b868a2624005805e800f008c01c8007001e0e541a88033078616d4092827b05621a34057850d002e0132003c00700fa004c01c839501c20072009c081002600ec1bd812d02ca2b1c2228039000e0b0c002800f006601f403d827b004e2a641a883c3024a1a34286403b8102004c01d8aa302ea0eac0c88039000e00f41ca8081002600ec5518175075605940968ac7088a1ae445e88bf000e080485f81fb07aa1ed405980b5009204da01ec165025a2b1c22286b9011a0c1455b80d519222aea01dc03d0071004e0038201007205940098167007601cc0d7803da33a008a01dc09302c9004e0038201007202040b28023058601f48ce803b09621114039801315160e541a88033078604942da827b015e1a342f0829a8077008c8ce8191153a0e0401e8ab101aa00ec1378395006500ee8ce8a9d0daa0e04100803b01b500f60118305226610e40468abd04de0b5201dc153157100e601c803d010207b40364039807a020401181ed00b600e40d684a925ad007651981d1004e289a003c9e102ca06fc00e89bf006a001c8ce89d900ea1114039839913cd007607081be800f008c003803505860012003d223000a00d4069810d01c20c6c10e81510196001c0ac81690962287c0ad882b02320c1425c804500a5001600e802300762b8c002838d00660a041ab8b95043a07240008c25010500ee00e83b903690076040807700f1) (ReplayFast.packedGroup 3 0x29c22d40038022002c1ff8009005a005499f8002802b0e7c001c0070006002c031825f0ab200cc2ae810b06a6208416789a707f209641a2847909520054024805b009604d40294015934e0a6c005854b00ca105c0408057002a019c2bb809f14ba0aa42eb8016802b00ac03d87fc8007002c1bd800704b2097c031834506a60e441d082eb0006269c005854b0026017c024806d009a01dc03c804b02420ca2009c1e103aa010c0d0827322ce2bda005c00100160e540098033000e055c18d40138022002e0058013068a024410e80588027002c003821d00d24bc40e2400b8016013c007c21d000d002e004802d222e)) (q (ReplayFast.packedGroup 2 0x3240ce806a800300040078003000a007c005400580120dec005839f07220e8400380630009001e0058003043a088c064828b039e003402240058016000c003813307f215742ac854b002201040148013000a01b403b807902420812009c013008e01540b04013934e004c0f482068027004c3054011852a) (ReplayFast.packedGroup 0 0x2c03180090016000c0008395063a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28141 : (runProg 6 (evenMask 217) (s28141,get4 s28141 0) p28141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h86 h88 h90 h100 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R (R Z7766 u98 98) u118 118),(R u1 Z3 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5004 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z6148,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R Z2987 u26 26),(R (R Z6994 u98 98) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u100 Z174 100),Z4160,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u86 Z1058 86),(R Z5214 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2212 u44 44),(R Z6312 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3227 u118 118),(R (R Z7130 u98 98) u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u24 Z370 24),Z4536,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u90 Z1326 90),Z5600,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u113 Z2534 113),(R Z6554 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z7272 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z647 79),Z4801,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z5960,Z1510,Z1510⟩,⟨(R Z2774 u38 38),(R Z6757 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3649,(R Z7596 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3966 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z5055 u76 76),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118),Z6190,(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u118 118)⟩,⟨(R u63 Z3036 63),Z7044,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4212 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1132 24),(R (R Z5256 u20 20) u124 124),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2343,Z6416,Z2343,Z2343⟩,⟨(R u127 Z3260 127),Z7176,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4680 u107 107) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5707 u124 124),Z1343,Z1343⟩,⟨(R u49 Z2550 49),(R Z6594 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R Z7343 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z685,(R Z4855 u112 112),Z685,Z685⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z6022 u118 118),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 Z2840 127),Z6826,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3722,Z7642,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,Z5094,Z961,Z961⟩,⟨Z2039,Z6224,Z2039,Z2039⟩,⟨(R u63 Z3139 63),(R Z7072 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4252 u20 20),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1191 24),(R Z5306 u20 20),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6470,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3294 127),(R Z7220 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4734 u20 20) u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1392,(R Z5830 u124 124),Z1392,Z1392⟩,⟨(R u113 Z2624 113),(R Z6668 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3555,(R Z7424 u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z727 15),(R Z4906 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1653 u88 88),(R Z6062 u98 98),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2873,(R (R Z6846 u98 98) u118 118),Z2873,Z2873⟩,⟨Z3764,(R (R Z7690 u98 98) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z113,(R Z4076 u76 76),Z113,Z113⟩,⟨Z1012,(R Z5146 u124 124),Z1012,Z1012⟩,⟨Z2128,Z6262,Z2128,Z2128⟩,⟨Z3188,Z7107,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z335 79),Z4440,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1268 90),(R Z5458 u107 107),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2510 49),Z6524,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3355,Z7244,Z3355,Z3355⟩⟩,⟨⟨Z568,Z4763,Z568,Z568⟩,⟨Z1454,(R Z5870 u112 112),Z1454,Z1454⟩,⟨(R Z2695 u124 124),(R Z6721 u98 98),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3602,Z7487,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4933 u20 20) u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6110,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2926 49),Z6914,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3817,(R (R Z7734 u98 98) u104 104),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R Z7802 u104 104),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z6160,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7002 u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u100 Z186 100),Z4180,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1075,(R Z5221 u20 20),Z1075,Z1075⟩,⟨Z2301,Z6328,Z2301,Z2301⟩,⟨(R u63 Z3247 63),(R Z7136 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4544,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1330 90),(R Z5640 u107 107),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2538 113),(R Z6559 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z7277 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z658 79),Z4810,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5972,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6781,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3668,(R Z7617 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3980,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R Z5061 u20 20),Z935,Z935⟩,⟨Z1983,Z6198,Z1983,Z1983⟩,⟨Z3073,Z7050,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4238 u20 20) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1145,(R Z5265 u20 20),Z1145,Z1145⟩,⟨Z2348,(R Z6442 u118 118),Z2348,Z2348⟩,⟨Z3264,(R Z7181 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z449 65),(R Z4696 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,(R Z5740 u107 107),Z1356,Z1356⟩,⟨(R (R Z2593 u98 98) u118 118),Z6618,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3505,Z7352,Z3505,Z3505⟩⟩,⟨⟨Z692,(R Z4877 u107 107),Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6032,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2849 127),Z6831,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3737,(R Z7648 u98 98),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z965,(R Z5100 u124 124),Z965,Z965⟩,⟨(R (R Z2052 u36 36) u38 38),Z6230,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3153 127),(R Z7080 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4327,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R (R Z5310 u20 20) u124 124),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6486 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4740 u76 76),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1401,Z5836,Z1401,Z1401⟩,⟨Z2645,(R Z6696 u118 118),Z2645,Z2645⟩,⟨Z3561,(R Z7442 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z742 79),(R Z4913 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1657 u88 88),Z6080,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u24 Z2879 24),Z6882,(R u24 Z2879 24),(R u24 Z2879 24)⟩,⟨Z3774,(R Z7696 u98 98),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4100 u76 76) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1019 u88 88),Z5169,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6272,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3195,Z7112,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z344 79),Z4458,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,Z5463,Z1287,Z1287⟩,⟨(R u49 Z2518 49),(R Z6528 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3373,(R Z7249 u98 98),Z3373,Z3373⟩⟩,⟨⟨(R Z587 u44 44),(R Z4769 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1471,Z5887,Z1471,Z1471⟩,⟨(R u49 Z2706 49),Z6731,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,Z7577,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z760 15),(R Z4954 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,Z6122,Z1783,Z1783⟩,⟨(R u113 Z2940 113),(R Z6961 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,(R (R Z7741 u98 98) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7829 u104 104),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5047 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z6170,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7021 u104 104),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4194 u20 20),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1119 86),(R (R Z5241 u20 20) u107 107),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2314,(R Z6342 u118 118),Z2314,Z2314⟩,⟨(R u127 Z3251 127),Z7148,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z406,(R Z4634 u112 112),Z406,Z406⟩,⟨(R u90 Z1334 90),(R Z5650 u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2542 49),(R Z6566 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,Z7291,Z3465,Z3465⟩⟩,⟨⟨Z671,Z4835,Z671,Z671⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5985,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 Z2811 63),(R Z6808 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3691,(R Z7632 u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3990,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z939 u20 20),(R Z5068 u20 20),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1993,(R Z6206 u104 104),Z1993,Z1993⟩,⟨Z3093,Z7056,Z3093,Z3093⟩⟩,⟨⟨Z247,(R Z4243 u20 20),Z247,Z247⟩,⟨Z1168,(R (R Z5288 u20 20) u112 112),Z1168,Z1168⟩,⟨Z2364,Z6450,Z2364,Z2364⟩,⟨(R u63 Z3268 63),(R Z7192 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z459,(R Z4710 u112 112),Z459,Z459⟩,⟨Z1375,(R Z5749 u112 112),Z1375,Z1375⟩,⟨(R u49 Z2597 49),(R Z6640 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,(R Z7359 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z702,(R Z4891 u107 107),Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6040,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2859,Z6836,Z2859,Z2859⟩,⟨Z3746,(R Z7670 u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4040,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z998,Z5126,Z998,Z998⟩,⟨Z2095,Z6242,Z2095,Z2095⟩,⟨(R u127 Z3165 127),(R Z7097 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4352,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1248,Z5432,Z1248,Z1248⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6494 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z7232,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z518 15),(R Z4748 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1421 90),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2668 u36 36),Z6706,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3579,(R (R Z7446 u98 98) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4919 u76 76) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6094 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6889,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,⟨Z3797,(R Z7715 u104 104),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z139,(R Z4112 u76 76),Z139,Z139⟩,⟨Z1037,(R (R Z5188 u112 112) u124 124),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6288 u118 118),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3200,Z7119,Z3200,Z3200⟩⟩,⟨⟨Z354,Z4484,Z354,Z354⟩,⟨(R u90 Z1318 90),(R Z5503 u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2526 113),(R Z6536 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R (R Z7255 u98 98) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z591 u44 44),(R Z4776 u20 20),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1494,Z5910,Z1494,Z1494⟩,⟨(R u49 Z2719 49),(R Z6738 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3632,Z7585,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z764 15),(R Z4965 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),Z6128,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2953 113),Z6971,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3848,(R (R Z7748 u98 98) u104 104),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R Z7849 u118 118),(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5051 u76 76) u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118),Z6182,(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u118 118)⟩,⟨(R u63 Z3023 63),Z7038,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4208 u20 20),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z5246 u20 20),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2329,Z6404,Z2329,Z2329⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4640,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1338 90),Z5660,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2546 49),(R Z6576 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R Z7330 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z681,(R Z4847 u124 124),Z681,Z681⟩,⟨(R u90 Z1539 90),Z5996,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 Z2826 63),(R Z6819 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,(R Z7636 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z949,(R Z5072 u20 20),Z949,Z949⟩,⟨(R Z2027 u104 104),Z6218,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3125 63),Z7067,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4247 u20 20) u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R (R Z5299 u20 20) u107 107) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6460,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3272 63),Z7199,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4724 u124 124),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1387,(R Z5823 u107 107),Z1387,Z1387⟩,⟨(R u49 Z2610 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3546,(R Z7368 u118 118),Z3546,Z3546⟩⟩,⟨⟨Z719,(R Z4901 u124 124),Z719,Z719⟩,⟨Z1606,Z6054,Z1606,Z1606⟩,⟨(R u24 Z2866 24),(R (R Z6841 u98 98) u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3760,Z7684,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4052 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R Z5136 u124 124),Z1005,Z1005⟩,⟨(R Z2108 u42 42),Z6250,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3183,Z7103,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z317 15),(R Z4364 u124 124),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1262 90),Z5443,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2477 u44 44),(R Z6508 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,(R Z7238 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z550 79),Z4753,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5866 u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u100 Z2683 100),Z6713,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3593,(R Z7471 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4925 u20 20) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2912,(R Z6899 u118 118),Z2912,Z2912⟩,⟨Z3811,(R Z7728 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4132,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u86 Z1051 86),(R Z5192 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6302,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3216,Z7124,Z3216,Z3216⟩⟩,⟨⟨(R u24 Z363 24),(R Z4508 u124 124),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u90 Z1322 90),Z5507,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2530 113),(R (R Z6542 u98 98) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R Z7263 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z630 15),(R Z4781 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,Z5942,Z1499,Z1499⟩,⟨(R u113 Z2744 113),Z6753,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R (R Z7590 u98 98) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z768 15),(R Z4990 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6136,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2965,(R Z6985 u104 104),Z2965,Z2965⟩,⟨Z3860,(R (R Z7753 u98 98) u104 104),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R Z7767 u98 98),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5007 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z6153,Z1871,Z1871⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6998 u98 98),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4168 u107 107),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u86 Z1059 86),(R (R Z5218 u20 20) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2214 u44 44),Z6314,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3228 u118 118),(R Z7133 u98 98),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4538 u112 112),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1327 90),(R Z5604 u112 112),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u113 Z2535 113),(R Z6556 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R Z7274 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z648 79),Z4802,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5962,Z1516,Z1516⟩,⟨(R Z2775 u22 22),Z6760,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3661,Z7604,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3970,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u86 Z908 86) 90),(R (R Z5056 u76 76) u124 124),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z1977,Z6192,Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z7045,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4224 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1133 24),(R Z5257 u20 20),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2344,(R Z6424 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3261 127),Z7177,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4684 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z5728 u112 112),Z1344,Z1344⟩,⟨(R u49 Z2551 49),(R Z6596 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,Z7344,Z3500,Z3500⟩⟩,⟨⟨Z688,Z4856,Z688,Z688⟩,⟨(R u90 Z1545 90),(R Z6024 u118 118),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 Z2841 127),(R Z6827 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3724,(R Z7643 u98 98),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z962,Z5097,Z962,Z962⟩,⟨Z2040,(R Z6225 u118 118),Z2040,Z2040⟩,⟨(R u63 Z3140 63),Z7074,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4320,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u24 Z1192 24),(R (R Z5307 u20 20) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u102 Z2394 102),Z6472,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3299 127),Z7224,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4736 u76 76),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1393,(R (R Z5833 u112 112) u124 124),Z1393,Z1393⟩,⟨(R u113 Z2633 113),Z6670,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,(R Z7427 u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z732 15),(R Z4908 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),(R Z6064 u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u24 Z2874 24),(R Z6847 u98 98),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3765,(R Z7693 u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4078 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,Z5147,Z1016,Z1016⟩,⟨(R Z2135 u107 107),Z6264,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3190,(R Z7108 u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z340 79),(R Z4448 u107 107),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1271 90),(R Z5460 u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2511 49),(R Z6525 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z7245,Z3357,Z3357⟩⟩,⟨⟨Z573,(R Z4764 u112 112),Z573,Z573⟩,⟨Z1464,(R (R Z5871 u112 112) u124 124),Z1464,Z1464⟩,⟨Z2700,(R Z6724 u104 104),Z2700,Z2700⟩,⟨Z3613,(R Z7488 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4934 u20 20) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6112,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2929 49),(R Z6915 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3820,(R Z7737 u98 98),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3878,Z7816,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5032 u76 76) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1899 102),(R Z6162 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u90 Z2998 90),(R Z7016 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4184 u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1107 86),(R Z5235 u20 20),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2302,Z6336,Z2302,Z2302⟩,⟨(R u127 Z3248 127),Z7141,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4546 u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1331 90),Z5646,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u113 Z2539 113),(R Z6560 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3458,Z7287,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z659 79),(R Z4811 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1527 90),Z5980,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6783 u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3680,(R Z7621 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,(R Z3982 u20 20),Z35,Z35⟩,⟨Z936,(R Z5062 u20 20),Z936,Z936⟩,⟨Z1984,Z6200,Z1984,Z1984⟩,⟨Z3082,(R Z7051 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4240 u20 20) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1148,(R (R Z5266 u20 20) u124 124),Z1148,Z1148⟩,⟨Z2351,(R Z6443 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7185,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4704 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,Z5746,Z1364,Z1364⟩,⟨Z2594,Z6620,Z2594,Z2594⟩,⟨Z3506,(R Z7353 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z693,(R Z4879 u112 112),Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6034,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2850 127),(R Z6832 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3739,(R Z7649 u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4034 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z966,Z5116,Z966,Z966⟩,⟨(R (R Z2053 u36 36) u38 38),Z6232,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3154 127),Z7081,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4328,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R Z5311 u20 20),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6488 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,(R Z7228 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z512,(R Z4743 u76 76),Z512,Z512⟩,⟨Z1404,(R (R Z5853 u107 107) u112 112),Z1404,Z1404⟩,⟨Z2647,Z6700,Z2647,Z2647⟩,⟨Z3572,Z7443,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),(R Z4916 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,Z6088,Z1659,Z1659⟩,⟨Z2880,(R Z6883 u118 118),Z2880,Z2880⟩,⟨Z3793,(R Z7705 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4104 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1021 u88 88),Z5184,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u106 Z2168 106),Z6280,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3196,Z7115,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z346 79),(R Z4464 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1315 90),Z5485,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u49 Z2520 49),Z6530,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3376,(R (R Z7250 u98 98) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z588 u44 44),(R Z4771 u20 20),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1478,Z5890,Z1478,Z1478⟩,⟨(R u49 Z2707 49),Z6735,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R Z7578 u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z761 15),(R Z4955 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1785,Z6124,Z1785,Z1785⟩,⟨(R u113 Z2943 113),(R Z6964 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3842,(R Z7745 u98 98),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R (R Z7830 u104 104) u118 118),(R u1 Z18 1)⟩,⟨Z864,(R Z5048 u76 76),Z864,Z864⟩,⟨(R u102 Z1907 102),Z6172,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7035,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4195 u20 20),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R Z5243 u20 20) u112 112),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2318,(R Z6344 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R Z7155 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4636 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1335 90),Z5651,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u49 Z2543 49),(R Z6568 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,(R Z7292 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z676,(R Z4836 u124 124),Z676,Z676⟩,⟨(R u86 Z1534 86),Z5988,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 Z2814 63),(R Z6816 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,(R Z7633 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R (R Z5069 u20 20) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2001,(R Z6208 u104 104),Z2001,Z2001⟩,⟨(R Z3094 u44 44),Z7057,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z249,(R Z4244 u20 20),Z249,Z249⟩,⟨Z1171,(R Z5289 u20 20),Z1171,Z1171⟩,⟨(R (R Z2369 u38 38) u42 42),Z6452,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3269 63),Z7194,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z460,(R Z4712 u112 112),Z460,Z460⟩,⟨Z1376,(R Z5750 u124 124),Z1376,Z1376⟩,⟨(R u49 Z2598 49),(R Z6642 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3524,(R (R Z7360 u98 98) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z708,(R Z4898 u112 112),Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6044,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2860,(R Z6837 u118 118),Z2860,Z2860⟩,⟨Z3756,(R (R Z7671 u104 104) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4044 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z999,Z5127,Z999,Z999⟩,⟨Z2102,Z6244,Z2102,Z2102⟩,⟨(R u127 Z3166 127),Z7098,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4356 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1257 u26 26),(R Z5439 u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2468,(R Z6496 u98 98),Z2468,Z2468⟩,⟨Z3325,Z7234,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4749 u76 76) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1422 90),(R (R Z5860 u107 107) u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6708,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3582,(R Z7450 u98 98),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z747 79),(R Z4920 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6096 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6890,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,⟨Z3799,(R (R Z7716 u104 104) u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4116 u76 76) u124 124),Z141,Z141⟩,⟨(R Z1045 u22 22),(R Z5189 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6290,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3201,Z7120,Z3201,Z3201⟩⟩,⟨⟨(R u24 Z356 24),(R Z4492 u107 107),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1319 90),(R (R Z5504 u112 112) u124 124),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u113 Z2527 113),(R Z6538 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3413,(R Z7256 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z618,(R (R Z4778 u20 20) u107 107),Z618,Z618⟩,⟨Z1495,(R Z5915 u98 98),Z1495,Z1495⟩,⟨(R u113 Z2738 113),(R Z6746 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R Z7586 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z765 15),(R Z4986 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),(R Z6130 u98 98),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2956 113),(R Z6972 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3849,(R (R Z7750 u98 98) u104 104),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,Z7850,(R u65 Z22 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5052 u76 76) u112 112) u124 124),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118),Z6184,(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118),(R (R (R u102 (R Z1973 u98 98) 102) u104 104) u118 118)⟩,⟨(R u63 Z3024 63),Z7041,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4209 u20 20),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5247 u20 20),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2330,Z6408,Z2330,Z2330⟩,⟨(R u127 Z3256 127),(R Z7170 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4644 u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1339 90),(R Z5661 u124 124),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2547 49),Z6580,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7331,Z3493,Z3493⟩⟩,⟨⟨Z682,Z4848,Z682,Z682⟩,⟨(R u86 Z1540 86),(R Z6004 u104 104),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2829,Z6821,Z2829,Z2829⟩,⟨Z3706,Z7637,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z950,Z5089,Z950,Z950⟩,⟨(R Z2028 u104 104),Z6220,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3126 63),Z7069,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4248 u20 20) u124 124),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5302 u20 20) u107 107),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2382 102),Z6464,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3273 63),(R Z7200 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4728,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1388,(R (R Z5824 u107 107) u112 112),Z1388,Z1388⟩,⟨(R u113 Z2621 113),(R Z6652 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3547,(R Z7397 u118 118),Z3547,Z3547⟩⟩,⟨⟨Z720,Z4902,Z720,Z720⟩,⟨(R u24 Z1617 24),Z6056,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2870,(R Z6842 u98 98),Z2870,Z2870⟩,⟨Z3761,(R Z7685 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4056 u20 20) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1006,Z5143,Z1006,Z1006⟩,⟨(R u106 Z2115 106),Z6252,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3184,Z7104,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z318 15),Z4368,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1264 90),(R Z5450 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2478,Z6510,Z2478,Z2478⟩,⟨Z3342,Z7239,Z3342,Z3342⟩⟩,⟨⟨(R u79 Z555 79),Z4756,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z5867,Z1447,Z1447⟩,⟨(R u100 Z2685 100),Z6714,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3595,(R (R Z7472 u104 104) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4926 u20 20) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6104,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2917 49),Z6900,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3813,(R Z7730 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4140,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1052 86),(R Z5209 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2203,Z6304,Z2203,Z2203⟩,⟨(R Z3224 u118 118),Z7125,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u24 Z365 24),Z4512,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1323 90),(R Z5508 u124 124),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2531 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7265 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4782 u20 20) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z5954,Z1500,Z1500⟩,⟨(R u113 Z2745 113),(R Z6754 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R Z7593 u98 98),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z786 79),(R Z4991 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6140,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2966,(R Z6990 u118 118),Z2966,Z2966⟩,⟨Z3861,(R Z7763 u98 98),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R (R Z7768 u98 98) u118 118),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5008 u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),Z6156,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6999 u98 98) u118 118),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u100 Z180 100),Z4172,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1063,(R Z5219 u20 20),Z1063,Z1063⟩,⟨Z2295,Z6316,Z2295,Z2295⟩,⟨(R Z3229 u118 118),(R Z7134 u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4540 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1328 90),Z5605,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2536 113),(R Z6557 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R Z7275 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z656 79),(R Z4807 u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5964,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6761,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3663,(R Z7614 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5058 u20 20),Z917,Z917⟩,⟨Z1978,(R Z6194 u98 98),Z1978,Z1978⟩,⟨(R u127 Z3057 127),(R Z7046 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4232 u20 20) u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1135 24),(R Z5260 u20 20),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨(R u127 Z3262 127),(R Z7178 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4688 u107 107) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z5729,Z1345,Z1345⟩,⟨(R u113 Z2569 113),Z6600,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3501,(R Z7346 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z689,(R Z4857 u124 124),Z689,Z689⟩,⟨(R u86 Z1546 86),Z6028,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 Z2846 127),Z6828,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3733,(R (R Z7645 u98 98) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z963,(R Z5098 u112 112),Z963,Z963⟩,⟨Z2050,(R Z6226 u118 118),Z2050,Z2050⟩,⟨(R u127 Z3151 127),(R Z7075 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4324,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u24 Z1202 24),(R (R (R Z5308 u20 20) u112 112) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2401,Z6482,Z2401,Z2401⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7225 u118 118),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4738 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1394,(R Z5834 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2635 113),Z6672,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,(R Z7437 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z735 15),(R Z4909 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1655,Z6068,Z1655,Z1655⟩,⟨(R u24 Z2875 24),(R Z6863 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3771,(R Z7694 u98 98),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4092 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1017 u88 88),Z5167,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6266 u104 104),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3191,Z7109,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z341 79),Z4452,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,Z5461,Z1277,Z1277⟩,⟨(R u49 Z2514 49),(R Z6526 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z7247,Z3359,Z3359⟩⟩,⟨⟨Z576,Z4765,Z576,Z576⟩,⟨Z1465,(R Z5872 u124 124),Z1465,Z1465⟩,⟨(R u49 Z2701 49),(R Z6729 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3614,Z7567,Z3614,Z3614⟩⟩,⟨⟨Z758,(R (R (R Z4935 u20 20) u76 76) u124 124),Z758,Z758⟩,⟨Z1765,Z6120,Z1765,Z1765⟩,⟨(R u49 Z2930 49),(R Z6925 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3823,(R (R Z7739 u98 98) u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R Z7817 u118 118),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5033 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),(R Z6164 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7019 u104 104),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u1 Z195 1),Z4188,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1108 86),(R Z5236 u20 20),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2312,Z6338,Z2312,Z2312⟩,⟨(R u127 Z3249 127),(R Z7143 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4548 u124 124),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1332 90),(R Z5647 u112 112),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2540 113),(R (R Z6562 u98 98) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z7289,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),Z4812,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1528 86),Z5982,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2806,Z6806,Z2806,Z2806⟩,⟨Z3686,(R Z7628 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3983 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z937,(R Z5065 u20 20),Z937,Z937⟩,⟨Z1989,Z6202,Z1989,Z1989⟩,⟨Z3086,Z7052,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z239 65),(R Z4241 u20 20),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1155,(R Z5267 u20 20),Z1155,Z1155⟩,⟨Z2352,(R Z6444 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z7186 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4708,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R Z5747 u112 112),Z1366,Z1366⟩,⟨(R u49 Z2595 49),Z6628,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,(R (R Z7355 u98 98) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z694,(R Z4881 u124 124),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6036,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2852 127),Z6833,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3741,(R (R Z7650 u98 98) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4036 u112 112),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z967,Z5124,Z967,Z967⟩,⟨(R (R Z2056 u36 36) u38 38),Z6234,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3162 127),Z7095,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4340,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R (R Z5312 u20 20) u124 124),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6490,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,Z7229,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z513 15),(R Z4746 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1413,(R Z5854 u107 107),Z1413,Z1413⟩,⟨Z2652,(R Z6702 u118 118),Z2652,Z2652⟩,⟨Z3575,(R Z7444 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4917 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6090,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6884,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3794,Z7708,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4108 u76 76) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1022 u88 88),(R Z5185 u124 124),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u106 Z2169 106),Z6284,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3197,(R Z7116 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z349,Z4468,Z349,Z349⟩,⟨(R u90 Z1316 90),(R Z5496 u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u49 Z2524 49),Z6532,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R Z7253 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R Z589 u44 44),(R Z4772 u20 20),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1490,Z5891,Z1490,Z1490⟩,⟨(R u49 Z2712 49),Z6736,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3619,(R Z7581 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4962 u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),Z6125,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2946 113),(R Z6969 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3845,(R (R Z7746 u98 98) u118 118),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R Z7831 u104 104),(R u65 Z19 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5049 u76 76) u124 124),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1923,Z6174,Z1923,Z1923⟩,⟨Z3018,(R Z7036 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z206 1),(R Z4196 u20 20),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5244 u20 20),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2319,Z6346,Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4637,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1336 90),Z5658,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u49 Z2544 49),Z6570,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,Z7295,Z3488,Z3488⟩⟩,⟨⟨Z677,Z4838,Z677,Z677⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5990 u98 98),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 Z2815 63),Z6817,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,Z7634,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R Z5070 u20 20),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2024 u104 104),Z6210,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3096 u44 44),(R Z7058 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z258,(R (R Z4245 u20 20) u124 124),Z258,Z258⟩,⟨(R Z1176 u88 88),(R (R Z5290 u20 20) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6454 u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3270 63),(R Z7195 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z470,(R (R Z4716 u112 112) u124 124),Z470,Z470⟩,⟨Z1381,Z5751,Z1381,Z1381⟩,⟨(R u49 Z2606 49),(R Z6644 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3525,(R Z7361 u98 98),Z3525,Z3525⟩⟩,⟨⟨Z714,(R (R Z4899 u112 112) u124 124),Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6050,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2862,Z6838,Z2862,Z2862⟩,⟨Z3758,(R Z7672 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1000,(R Z5134 u112 112),Z1000,Z1000⟩,⟨(R Z2105 u42 42),Z6246,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3177,Z7099,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z309 15),Z4358,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),Z5440,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2475 u44 44),Z6500,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3326,Z7235,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z530 15),(R Z4750 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1425,(R Z5863 u112 112),Z1425,Z1425⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6710 u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3589,(R (R Z7451 u98 98) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4922 u20 20) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6098,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6891 u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3800,(R Z7717 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z146,(R Z4120 u76 76),Z146,Z146⟩,⟨(R Z1046 u22 22),(R Z5190 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6292,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3203,(R Z7121 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u24 Z359 24),Z4496,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1320 90),(R Z5505 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2528 113),(R Z6540 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3415,(R Z7258 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z621 15),(R Z4779 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z5918,Z1496,Z1496⟩,⟨(R u113 Z2739 113),Z6747,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,Z7587,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4987 u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),(R Z6132 u98 98),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2958 113),(R Z6975 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3854,(R (R Z7751 u98 98) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R Z7851 u118 118),(R u65 Z23 65)⟩,⟨(R u90 (R u86 Z901 86) 90),(R (R Z5053 u76 76) u112 112),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6186,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u63 Z3025 63),Z7042,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4210 u20 20),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z5254 u20 20) u112 112),Z1129,Z1129⟩,⟨Z2339,(R Z6410 u98 98),Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7171,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4648,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1340 90),(R Z5704 u112 112),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u49 Z2548 49),Z6588,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z7332,Z3495,Z3495⟩⟩,⟨⟨Z683,Z4851,Z683,Z683⟩,⟨(R u86 Z1541 86),Z6008,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 Z2834 127),(R Z6822 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3716,Z7639,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z951,Z5090,Z951,Z951⟩,⟨Z2029,Z6221,Z2029,Z2029⟩,⟨(R u63 Z3127 63),Z7070,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4249 u20 20),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1181,(R (R Z5303 u20 20) u112 112),Z1181,Z1181⟩,⟨(R u102 Z2383 102),(R Z6466 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3274 63),Z7201,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4732 u124 124),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1389,(R Z5828 u112 112),Z1389,Z1389⟩,⟨(R u113 Z2622 113),Z6660,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3551,Z7422,Z3551,Z3551⟩⟩,⟨⟨Z722,(R Z4903 u124 124),Z722,Z722⟩,⟨(R u24 Z1621 24),Z6058,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2871,(R Z6844 u98 98),Z2871,Z2871⟩,⟨Z3762,(R Z7687 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4064 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1010,(R Z5144 u112 112),Z1010,Z1010⟩,⟨(R u106 Z2116 106),(R Z6256 u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3185,(R Z7105 u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z320 15),Z4424,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),Z5451,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2479 u44 44),Z6512,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3351,Z7240,Z3351,Z3351⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4757,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1452,(R Z5868 u124 124),Z1452,Z1452⟩,⟨(R u100 Z2689 100),Z6719,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3596,(R Z7473 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4929 u20 20) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6106,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2920 49),(R Z6907 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3814,Z7731,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4144,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1053 86),(R Z5210 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2204,Z6306,Z2204,Z2204⟩,⟨(R Z3225 u118 118),(R Z7126 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z366,Z4524,Z366,Z366⟩,⟨(R u90 Z1324 90),Z5587,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2532 113),(R Z6546 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,Z7269,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z645 79),(R Z4783 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,Z5956,Z1503,Z1503⟩,⟨(R Z2750 u118 118),Z6755,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3642,(R Z7594 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z787 79),(R Z4999 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1854 100),(R Z6142 u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2976,Z6991,Z2976,Z2976⟩,⟨Z3863,(R (R Z7764 u98 98) u118 118),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R (R Z7801 u104 104) u118 118),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5009 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),Z6158,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7000 u98 98),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4176 u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1064,(R (R Z5220 u20 20) u124 124),Z1064,Z1064⟩,⟨Z2300,Z6326,Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R (R Z7135 u98 98) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4542,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1329 90),(R (R Z5639 u107 107) u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2537 113),(R Z6558 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R Z7276 u104 104) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z657 79),(R Z4809 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5968,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6762 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3665,(R (R Z7616 u104 104) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3978,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R Z5060 u20 20),Z934,Z934⟩,⟨Z1980,(R Z6196 u98 98),Z1980,Z1980⟩,⟨(R u127 Z3062 127),Z7049,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4236 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1136 24),(R (R Z5264 u20 20) u112 112),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2347,Z6440,Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7179,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4692 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5730 u124 124),Z1355,Z1355⟩,⟨(R u113 Z2571 113),Z6608,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3503,(R Z7351 u118 118),Z3503,Z3503⟩⟩,⟨⟨Z690,Z4858,Z690,Z690⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R u127 Z2847 127),(R Z6829 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3735,(R Z7646 u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z964,Z5099,Z964,Z964⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6228 u118 118),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3152 127),Z7078,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4326,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),(R (R Z5309 u20 20) u112 112),(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6484,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,Z7226,Z3317,Z3317⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4739 u76 76),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1400,(R Z5835 u124 124),Z1400,Z1400⟩,⟨(R u113 Z2636 113),Z6692,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,Z7440,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z741 15),(R Z4910 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1656 u88 88),Z6078,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u24 Z2878 24),(R Z6868 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3773,(R (R Z7695 u98 98) u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4098 u76 76) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1018 u88 88),(R Z5168 u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6268 u104 104),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3194,(R Z7111 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z343 79),(R Z4456 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,(R Z5462 u124 124),Z1280,Z1280⟩,⟨(R u49 Z2515 49),(R Z6527 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R Z7248 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z579,Z4767,Z579,Z579⟩,⟨Z1470,Z5886,Z1470,Z1470⟩,⟨(R u49 Z2705 49),Z6730,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3615,(R Z7568 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4936 u20 20) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1782,Z6121,Z1782,Z1782⟩,⟨(R u49 Z2932 49),Z6960,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3829,(R Z7740 u98 98),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R (R Z7828 u104 104) u118 118),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5044 u76 76) u107 107),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z6168,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u90 Z3009 90),(R (R Z7020 u104 104) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4193 u20 20),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1110 86),(R Z5239 u20 20),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2313,Z6340,Z2313,Z2313⟩,⟨(R u127 Z3250 127),Z7144,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4552,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1333 90),(R (R Z5648 u112 112) u124 124),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2541,(R (R Z6564 u98 98) u118 118),Z2541,Z2541⟩,⟨Z3463,(R Z7290 u118 118),Z3463,Z3463⟩⟩,⟨⟨Z669,Z4827,Z669,Z669⟩,⟨Z1530,Z5984,Z1530,Z1530⟩,⟨(R u63 Z2808 63),Z6807,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3690,(R Z7630 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3984 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R (R Z5067 u20 20) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1990,Z6204,Z1990,Z1990⟩,⟨(R Z3092 u44 44),Z7055,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z244,(R Z4242 u20 20),Z244,Z244⟩,⟨Z1167,(R Z5287 u20 20),Z1167,Z1167⟩,⟨Z2358,Z6448,Z2358,Z2358⟩,⟨(R u63 Z3267 63),Z7190,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z455,(R Z4709 u112 112),Z455,Z455⟩,⟨Z1369,(R (R Z5748 u112 112) u124 124),Z1369,Z1369⟩,⟨(R u49 Z2596 49),(R Z6632 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3519,(R Z7358 u98 98),Z3519,Z3519⟩⟩,⟨⟨Z695,Z4882,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6038,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2855,Z6835,Z2855,Z2855⟩,⟨Z3745,(R Z7667 u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z88,Z4038,Z88,Z88⟩,⟨Z969,(R Z5125 u124 124),Z969,Z969⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R u127 Z3163 127),Z7096,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,(R Z4348 u107 107),Z300,Z300⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6492,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,(R Z7231 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4747 u76 76) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5857 u107 107) u112 112),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2658,(R Z6704 u118 118),Z2658,Z2658⟩,⟨Z3578,(R Z7445 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z745 79),(R Z4918 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6888,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3795,(R Z7714 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4110 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R Z5187 u112 112),Z1023,Z1023⟩,⟨(R u106 Z2172 106),(R Z6286 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3198,(R Z7118 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z353,Z4472,Z353,Z353⟩,⟨(R u90 Z1317 90),Z5502,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2525 113),(R Z6534 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7254 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R Z590 u44 44),(R Z4773 u20 20),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1491,Z5906,Z1491,Z1491⟩,⟨(R u49 Z2713 49),Z6737,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3620,Z7582,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z763 15),(R Z4963 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),Z6126,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2947 113),Z6970,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3847,(R Z7747 u98 98),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R (R Z7832 u104 104) u118 118),(R u65 Z20 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5050 u76 76),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u102 Z1959 102),Z6176,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3019 63),Z7037,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4204 u20 20),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5245 u20 20) u124 124),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2326,Z6348,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R Z7157 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4638,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),(R Z5659 u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2545 49),Z6572,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,(R Z7322 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z678,Z4846,Z678,Z678⟩,⟨(R u90 Z1538 90),(R Z5992 u98 98),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 Z2824 63),Z6818,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3703,Z7635,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4000,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,(R (R Z5071 u20 20) u124 124),Z948,Z948⟩,⟨(R Z2025 u104 104),Z6212,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3124,(R Z7066 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4246 u20 20) u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z5291 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6456 u98 98),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3271 63),Z7198,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4720 u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1382,(R Z5752 u124 124),Z1382,Z1382⟩,⟨(R u49 Z2608 49),(R (R Z6646 u104 104) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3543,Z7366,Z3543,Z3543⟩⟩,⟨⟨Z718,(R Z4900 u112 112),Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6052,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2865,(R Z6840 u98 98),Z2865,Z2865⟩,⟨Z3759,(R Z7683 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,Z5135,Z1004,Z1004⟩,⟨(R Z2107 u42 42),Z6248,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3182,(R Z7100 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z315 15),Z4360,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),Z5442,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2476 u44 44),Z6504,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3327,(R Z7236 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z531 15),(R Z4751 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1431 90),(R (R Z5864 u112 112) u124 124),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u100 Z2679 100),(R Z6712 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3591,(R Z7470 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4924 u20 20) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6100,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6894 u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,⟨Z3810,Z7719,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z152,(R Z4124 u20 20),Z152,Z152⟩,⟨(R Z1048 u22 22),Z5191,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2181 106),Z6298,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3210,Z7122,Z3210,Z3210⟩⟩,⟨⟨Z360,(R Z4500 u112 112),Z360,Z360⟩,⟨(R u90 Z1321 90),(R Z5506 u124 124),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2529 113),(R (R Z6541 u98 98) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z7262,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4780 u20 20) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R Z5926 u104 104),Z1497,Z1497⟩,⟨(R u113 Z2743 113),Z6752,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R Z7589 u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z767 15),(R Z4988 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1817 u107 107),Z6134,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2961,(R Z6982 u98 98),Z2961,Z2961⟩,⟨Z3858,(R (R (R Z7752 u98 98) u104 104) u118 118),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3958 u112 112),(R Z7852 u118 118),(R u65 Z24 65)⟩,⟨(R u86 Z902 86),(R (R Z5054 u76 76) u124 124),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z6188,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u63 Z3035 63),(R Z7043 u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4211 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1130 24),(R Z5255 u20 20),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2342,(R Z6412 u98 98),Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R Z7172 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4676 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5706,Z1341,Z1341⟩,⟨(R u49 Z2549 49),Z6592,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R Z7333 u98 98),Z3496,Z3496⟩⟩,⟨⟨Z684,(R Z4853 u107 107),Z684,Z684⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6020,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 Z2837 127),Z6825,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3719,(R Z7641 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,Z5091,Z960,Z960⟩,⟨Z2038,Z6222,Z2038,Z2038⟩,⟨(R u63 Z3128 63),Z7071,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4251 u20 20),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u24 Z1190 24),(R Z5304 u20 20),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6468 u104 104),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3292 127),Z7215,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4733 u76 76),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1390,Z5829,Z1390,Z1390⟩,⟨(R u113 Z2623 113),Z6664,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7423,Z3553,Z3553⟩⟩,⟨⟨Z723,(R (R Z4904 u20 20) u76 76),Z723,Z723⟩,⟨Z1629,Z6060,Z1629,Z1629⟩,⟨(R u24 Z2872 24),(R Z6845 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3763,(R Z7689 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1011,Z5145,Z1011,Z1011⟩,⟨(R u106 Z2119 106),Z6260,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3186,Z7106,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z334 79),Z4426,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1267 90),(R Z5452 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2509 49),Z6520,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,(R Z7241 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z567,Z4760,Z567,Z567⟩,⟨Z1453,(R (R Z5869 u112 112) u124 124),Z1453,Z1453⟩,⟨(R u100 Z2692 100),Z6720,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3601,Z7485,Z3601,Z3601⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4932 u20 20) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6108,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z6910 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3816,(R Z7732 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4148,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1057 86),(R Z5211 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2205,(R Z6310 u98 98),Z2205,Z2205⟩,⟨Z3226,(R Z7128 u98 98),Z3226,Z3226⟩⟩,⟨⟨(R u24 Z369 24),(R Z4532 u107 107),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1325 90),Z5595,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u113 Z2533 113),(R Z6548 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3433,(R Z7270 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z646 79),Z4800,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,Z5958,Z1504,Z1504⟩,⟨Z2764,Z6756,Z2764,Z2764⟩,⟨Z3644,(R (R Z7595 u98 98) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z792 79),(R Z5001 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6144 u104 104),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2986 u42 42),(R Z6992 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3864,(R Z7765 u98 98),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28141 ok28141)
