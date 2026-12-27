import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s37262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 7305757404690416893960) (lf 57349)) (node (lf 352291) (lf 963886881576763476) (lf 8707854088174666743850) (lf 352291)) (node (lf 1035945575395639430) (lf 7822239234749645635624) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 1044940126843371540) (lf 16846250187) (lf 16846250187))) (node (node (lf 9195012228) (lf 3359063) (lf 8560054939110678544396) (lf 9195012228)) (node (lf 1053944579064422538) (lf 864786790262095888) (lf 127557845188664) (lf 1053944579064422538)) (node (lf 1744981) (lf 819750796135940142) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681428) (lf 1044940128856637490) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7748434236364146507923) (lf 119859854393379) (lf 7231889370199221420052) (lf 7748434236364146507923)) (node (lf 1466517) (lf 864785690750451736) (lf 9003074065242245660740) (lf 1466517)) (node (lf 104576584825608357357961242) (lf 119853210615886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1098986074036666436) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 107213658636328) (lf 9002812839971183280166) (lf 33537050976269)) (node (lf 68723570745373) (lf 9150359765465805717532) (lf 68723570745373) (lf 68723570745373)) (node (lf 1089999768121016514) (lf 860278797688422412) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1958079) (lf 6936606350433440595976) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3326259) (lf 8117459179931387346952) (lf 1204363)) (node (lf 100617059377319) (lf 1135043458626453624) (lf 9002902918560800620594) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 9150539916047970631720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 909818390569893926) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476885643) (lf 3490145) (lf 1062926485121597452) (lf 11476885643)) (node (lf 130304812884139) (lf 102261024309264) (lf 9002893916859104002108) (lf 130304812884139)) (node (lf 121510330785941) (lf 954858784957300782) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 14967046200) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474325) (lf 117660831105040) (lf 909808493555810324) (lf 14295474325)) (node (lf 93696104730989123407757334) (lf 864791188308672536) (lf 9003056051943247773766) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 105014501302310) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084829) (lf 118760813355082) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103914386137229) (lf 878307491996762156) (lf 8117459196424061763622) (lf 103914386137229)) (node (lf 139101174472861) (lf 837755297832845340) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 1004410478438940684) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 7748299118475156291592) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3522881) (lf 1098997065461956616) (lf 1155205)) (node (lf 2751782921) (lf 819740897712504848) (lf 118759872757816) (lf 2751782921)) (node (lf 1941645) (lf 819749696624312364) (lf 1941645) (lf 1941645)) (node (lf 1958121) (lf 105014769418282) (lf 1958121) (lf 1958121))) (node (node (lf 95118293049477) (lf 3260781) (lf 8560172032700990390284) (lf 95118293049477)) (node (lf 855780147877691534) (lf 119853210615824) (lf 990910677894529084) (lf 855780147877691534)) (node (lf 9002984002601856041108) (lf 9298023804341949300790) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880279) (lf 945860937725395004) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 107215269134360) (lf 7305793440084505690132) (lf 13745439023113)) (node (lf 66524816023577) (lf 138546787237912) (lf 1062977069904658536) (lf 66524816023577)) (node (lf 16980353237) (lf 122604673761288) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719069) (lf 1062972121699680338) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 188431) (lf 107214061289518) (lf 9002812842170206535722) (lf 188431)) (node (lf 4362575929) (lf 954848889352650780) (lf 4362575929) (lf 4362575929)) (node (lf 15638257831) (lf 1062954524816015372) (lf 15638257831) (lf 15638257831)) (node (lf 3195149) (lf 8707610875103090622472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 8707529812508821061644) (lf 13355835527)) (node (lf 32438747488267) (lf 92365419511824) (lf 990900775847247928) (lf 32438747488267)) (node (lf 102158438002440724053245970) (lf 94564443078700) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 1098983323848310826) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140957193) (lf 3187075) (lf 1044953870201847820) (lf 1140957193)) (node (lf 1369129474045837328) (lf 1116978477548142616) (lf 972888583340376132) (lf 1369129474045837328)) (node (lf 9076798002144061571222) (lf 1116998268757852224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 1004411581708681284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 963877533110681628) (lf 972892978165727252) (lf 10537361555)) (node (lf 138001260109995) (lf 7084306414808068325404) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 118756383383560) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 1062970465587028060) (lf 1007711) (lf 1007711))) (node (node (lf 1826959) (lf 963877535123947578) (lf 8117450191423830261802) (lf 1826959)) (node (lf 1613893) (lf 7822194198753371848744) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 1004406080929234964) (lf 15638241449) (lf 15638241449)) (node (lf 3440925) (lf 972875385174114312) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 90119) (lf 3408175) (lf 8117414143935113560072) (lf 90119)) (node (lf 1876137) (lf 1135023667417153620) (lf 891810587452309554) (lf 1876137)) (node (lf 7046995977) (lf 9297978760649094119464) (lf 7046995977) (lf 7046995977)) (node (lf 1941613) (lf 1062972117538930708) (lf 1941613) (lf 1941613))) (node (node (lf 11275411588) (lf 3539287) (lf 7305712370893166362636) (lf 11275411588)) (node (lf 7315234859) (lf 95663954444304) (lf 1062970465587003448) (lf 7315234859)) (node (lf 64327135158341) (lf 837765194645454894) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 1099000916571226162) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190542357) (lf 107212852920336) (lf 8560054943508725055508) (lf 46731190542357)) (node (lf 2007229) (lf 981879282806915096) (lf 9002920943954426413126) (lf 2007229)) (node (lf 121510733439131) (lf 981901273442500692) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 1004413780866187334) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 107213658783784) (lf 945847186716295206) (lf 85837127537679366701088780)) (node (lf 106115557187757) (lf 7084333436405832597532) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258181) (lf 765688908842614796) (lf 7047258181) (lf 7047258181)) (node (lf 8658067553) (lf 972854494452875272) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3522871) (lf 8117477194329896861704) (lf 1089541)) (node (lf 127005875314855) (lf 95660598820880) (lf 8707809056576439468082) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 6715398563727063498796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980484269) (lf 118758396649510) (lf 16980484269) (lf 16980484269))) (node (node (lf 15944059559947) (lf 3228003) (lf 7453331359479384997900) (lf 15944059559947)) (node (lf 15906218125) (lf 954868679756480528) (lf 8707755018878469062716) (lf 15906218125)) (node (lf 121510599237829) (lf 1116988373153349678) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147507) (lf 129757338239032) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910023) (lf 138546787147792) (lf 1044916484390191124) (lf 1677910023)) (node (lf 1107989974220161190) (lf 1116992771199516696) (lf 1098997069891141706) (lf 1107989974220161190)) (node (lf 53332555767837) (lf 860264503768612872) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 1004423676739420234) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8117288054694580748428) (lf 954870334929666092) (lf 990910676418134054) (lf 8117288054694580748428)) (node (lf 139100905906333) (lf 9297996768450533867548) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449944167) (lf 1004413776973873164) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 8707529810309797806088) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3227973) (lf 8707908112678497615880) (lf 1613957)) (node (lf 57727112241161) (lf 85768349646864) (lf 1098981670956531768) (lf 57727112241161)) (node (lf 15906611341) (lf 837764093925867564) (lf 15906611341) (lf 15906611341)) (node (lf 2105577) (lf 1004410480452206634) (lf 2105577) (lf 2105577))) (node (node (lf 774704907278172292) (lf 3482023) (lf 8117459182130410602508) (lf 774704907278172292)) (node (lf 3154485289) (lf 138546787385360) (lf 8560280145480326545468) (lf 3154485289)) (node (lf 65426781003847) (lf 9298276005921082507318) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 118759873044540) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330320810210796666888) (lf 119859854393368) (lf 8560172037099036901396) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 1135023662652096536) (lf 9003056064037875679324) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 882780300131205128) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104127525053) (lf 120960775348316) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319063) (lf 1116999921649516590) (lf 909820588183715882) (lf 1319063)) (node (lf 140750441922748) (lf 9298122869240100470812) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 1098955282677751820) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 6936741458422261956616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658327697637818380) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 819749693805658128) (lf 945866977925742648) (lf 102816082665643)) (node (lf 133605092925651) (lf 9150539918246993887276) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 122607492333618) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 3416479) (lf 8707854071681992327180) (lf 1204243)) (node (lf 11289920815357025861650) (lf 819747494782369816) (lf 8117513256112264724548) (lf 11289920815357025861650)) (node (lf 136354006221012) (lf 9150539929242110165056) (lf 136354006221012) (lf 136354006221012)) (node (lf 141303956283609) (lf 945863686705791044) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627475) (lf 1135014318951071772) (lf 1062968269248233492) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 756690505747988508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 1004423672310235144) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 1062977068226936936) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 1135014320964337722) (lf 8117459198623085019178) (lf 2214830097)) (node (lf 15369674949) (lf 9297933724652820332584) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 891794096455729172) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 9002812823478508863496) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 7305793433487435923464) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1135024766928781398) (lf 7231970451485188653106) (lf 1368103)) (node (lf 180326886834184) (lf 9297996775047603634216) (lf 180326886834184) (lf 180326886834184)) (node (lf 1639378441399517228) (lf 1004400584578973734) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 5033271307) (lf 3178845) (lf 846753699786588172) (lf 5033271307)) (node (lf 4094009357) (lf 864791188308672528) (lf 1099008059235991608) (lf 4094009357)) (node (lf 51132995510293) (lf 7822284274044454305838) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549875) (lf 107758515421240) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981044251920580612) (lf 107214061027344) (lf 7231925398996240449556) (lf 10182981044251920580612)) (node (lf 1499191) (lf 819750793317302296) (lf 990910678565617734) (lf 1499191)) (node (lf 8191345281055680184474) (lf 1135023662652194900) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 990900776048754758) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 1135014319756378152) (lf 1062940778772758566) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 9297942725255005323292) (lf 16980091067) (lf 16980091067)) (node (lf 13134604257418583777348) (lf 105012756152332) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 8657838145) (lf 9002641686692668473352) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 972892977360420872) (lf 1409392645)) (node (lf 127005875298439) (lf 116553869885456) (lf 1098997068280528946) (lf 127005875298439)) (node (lf 1663117) (lf 7822203208151649861676) (lf 1663117) (lf 1663117)) (node (lf 7449731119) (lf 1044926379995160614) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957888517) (lf 3424613) (lf 8560136003903971360780) (lf 24740957888517)) (node (lf 3154468903) (lf 1116998268757737488) (lf 8560199080687033729084) (lf 3154468903)) (node (lf 119311307415701) (lf 7822257256844736544822) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896983) (lf 882810542942093372) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838659603) (lf 107212852920344) (lf 7305757411287486660628) (lf 5838659603)) (node (lf 35737953558569) (lf 1116994970222805016) (lf 1062968273408983122) (lf 35737953558569)) (node (lf 12839366271999406669852) (lf 1004384089891045384) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68726792364093) (lf 1098989367538212938) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615890572) (lf 1116987273641295907) (lf 8707854085975643488294) (lf 8117414157133615890572)) (node (lf 516155) (lf 8043645193033766928412) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 118760074739724) (lf 7449927751) (lf 7449927751)) (node (lf 3326211) (lf 747672308692598792) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 6936642381429482881036) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 783718697226534928) (lf 118760409694264) (lf 10920940896786378440712)) (node (lf 12322920488879339945998) (lf 9297996777246626889772) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255348851) (lf 118760074985514) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723147) (lf 3309941) (lf 972888579582279692) (lf 5301723147)) (node (lf 3154452497) (lf 819740897712504856) (lf 9003056046445689634876) (lf 3154452497)) (node (lf 119311441748167) (lf 9150449853951027707962) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 1044940129527726140) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269787) (lf 878294296783290396) (lf 7748524305053594992660) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 1135026961187029016) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 1004411577682149384) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 127558315868264) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269911) (lf 107214598160438) (lf 1044928579018096682) (lf 1269911)) (node (lf 565315) (lf 1116978477548699676) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 860280997248581652) (lf 8121032807) (lf 8121032807)) (node (lf 3277077) (lf 7748398197666958622728) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1677795333) (lf 3457359) (lf 8560036924712169029644) (lf 1677795333)) (node (lf 129205167038635) (lf 954857684640038928) (lf 1062960569982206008) (lf 129205167038635)) (node (lf 133604958691475) (lf 9298140892434703007788) (lf 133604958691475) (lf 133604958691475)) (node (lf 2007157) (lf 882803389875388466) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 3383707) (lf 9003074034455920082956) (lf 5570453523)) (node (lf 12550824083) (lf 963862685005709336) (lf 1044953873959944260) (lf 12550824083)) (node (lf 16644776150) (lf 981890278326222912) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315284712) (lf 122610043617348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698373275) (lf 783718697226534947) (lf 8707908119275567382548) (lf 14698373275)) (node (lf 35738222026781) (lf 6715389547731715719196) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1062924286098661384) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 1099008064269221996) (lf 2056439) (lf 2056439))) (node (node (lf 4362346521) (lf 981891934036115520) (lf 8117477213021594533930) (lf 4362346521)) (node (lf 5839118407) (lf 783718699374067752) (lf 5839118407) (lf 5839118407)) (node (lf 8255266891) (lf 945837291984273428) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 909801896486043656) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 8560172030501967134728) (lf 1597573)) (node (lf 56628003266567) (lf 1135026965952036954) (lf 9002857882564526833714) (lf 56628003266567)) (node (lf 12175328519692063694914) (lf 864783493874843688) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941739) (lf 882810541465698342) (lf 1941739) (lf 1941739))) (node (node (lf 10403029131) (lf 3375457) (lf 945832893065134092) (lf 10403029131)) (node (lf 12684992683) (lf 1116992771199516688) (lf 972885284268572732) (lf 12684992683)) (node (lf 119311307530437) (lf 9150449847353957941294) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712114405) (lf 122609103093816) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525670547) (lf 107214866432016) (lf 9002812830075578630164) (lf 117108525670547)) (node (lf 31339772698647) (lf 95663954444312) (lf 8560280150977884684358) (lf 31339772698647)) (node (lf 1810525) (lf 1117012562409160794) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 1062972120894373958) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 878301994438541356) (lf 8707709970787567370278) (lf 88521223348365)) (node (lf 12953559197) (lf 8043600157037493141532) (lf 12953559197) (lf 12953559197)) (node (lf 1908965) (lf 846753702135431180) (lf 1908965) (lf 1908965)) (node (lf 2105593) (lf 6936642379230459625480) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 9002956938666584981512) (lf 10000343173)) (node (lf 1035927981128999046) (lf 138546786795536) (lf 882808885621522488) (lf 1035927981128999046)) (node (lf 1941701) (lf 9297942734051098345516) (lf 1941701) (lf 1941701)) (node (lf 16040943791) (lf 1098983323579875366) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605188) (lf 3260777) (lf 7453367388276404027404) (lf 9887652997286160605188)) (node (lf 7449468967) (lf 981901273039798288) (lf 8117513251714218213436) (lf 7449468967)) (node (lf 134704470204565) (lf 7896071254737473241142) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 1004411581171810364) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 107213926793240) (lf 8117414150532183326740) (lf 12282159239)) (node (lf 66524279136297) (lf 105559559241752) (lf 9003056058540317540434) (lf 66524279136297)) (node (lf 121510733455517) (lf 860280996443275272) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 990907373118521426) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 878301994572759086) (lf 7231925411090868355114) (lf 778273)) (node (lf 1564859) (lf 981870486714171420) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 1004423672578670604) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 7748380183268449107976) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 7748299120674179547148) (lf 10134560903)) (node (lf 15637749897) (lf 92364211552272) (lf 1098986069003108408) (lf 15637749897)) (node (lf 50033618214931) (lf 8043645201829859950636) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332435) (lf 1044940128319766570) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 3424633) (lf 8117513225325939146764) (lf 11745222791)) (node (lf 4362444817) (lf 954848888546885656) (lf 8117459212916736180292) (lf 4362444817)) (node (lf 135804116164807) (lf 9150566947541339553850) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 1098981670956818492) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107127827) (lf 878304192388087836) (lf 8707754996888236507156) (lf 6107127827)) (node (lf 103916399648939) (lf 6346436651858344083484) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337444088922204) (lf 945830694914506760) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056887) (lf 134154915668084) (lf 1056887) (lf 1056887))) (node (node (lf 1237135) (lf 1116999922186387510) (lf 7305757423382114566186) (lf 1237135)) (node (lf 1614019) (lf 6715389554328785485864) (lf 1614019) (lf 1614019)) (node (lf 16712016103) (lf 122605479067668) (lf 16712016103) (lf 16712016103)) (node (lf 3424537) (lf 6936777487219280986120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751602697) (lf 3227987) (lf 7231889365801174908940) (lf 2751602697)) (node (lf 837765199746654346) (lf 1116987273641295888) (lf 1044950569250865208) (lf 837765199746654346)) (node (lf 8043744303020015894674) (lf 6863008546213539004462) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867093) (lf 118760075051058) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 107212852977692) (lf 8560036929110215540756) (lf 14161191059)) (node (lf 133603213598867) (lf 1134999473395925016) (lf 8707854102468317904964) (lf 133603213598867)) (node (lf 67626206978123) (lf 1135012667535917120) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410180968664) (lf 1044942872669577284) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 51129237069845) (lf 878304193193394216) (lf 7231889380094826070054) (lf 51129237069845)) (node (lf 68723570860061) (lf 7822194192156302082076) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 1099000913752653832) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 6124949611188743929864) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 119859854393422) (lf 1044953872215113770) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 9297942731852075089960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 122610043224084) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 1044909887320424456) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 7453331357280361742344) (lf 90117)) (node (lf 417827) (lf 981901280086278228) (lf 9003001993354556440618) (lf 417827)) (node (lf 7047012421) (lf 7896026211044618059816) (lf 7047012421) (lf 7047012421)) (node (lf 16846250155) (lf 1044916484390510612) (lf 16846250155) (lf 16846250155))) (node (node (lf 92368171745412) (lf 3424599) (lf 8707628891700623392780) (lf 92368171745412)) (node (lf 1417261) (lf 954858784151683088) (lf 129756868476984) (lf 1417261)) (node (lf 51132995625029) (lf 9150404811357684154414) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 1062954527366152242) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 13087014947) (lf 7305676346494193844244) (lf 1220629)) (node (lf 2007219) (lf 94563234840600) (lf 972888583474593862) (lf 2007219)) (node (lf 104576584825608357357895706) (lf 1135026961187029070) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1098986069003329604) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 954870334661230632) (lf 882796790993584166) (lf 51129237020685)) (node (lf 11658630518499585654812) (lf 9297933718055750565916) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1876069) (lf 747674510333100044) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 7231754255613330292744) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3359031) (lf 8707754990291166740488) (lf 1597579)) (node (lf 96218610196615) (lf 85763786211344) (lf 9002920932959310135346) (lf 96218610196615)) (node (lf 15772377291) (lf 963862685677174824) (lf 15772377291) (lf 15772377291)) (node (lf 2072813) (lf 1004413778718703654) (lf 2072813) (lf 2072813))) (node (node (lf 13624500363) (lf 3514795) (lf 1098955282677432332) (lf 13624500363)) (node (lf 130303739125901) (lf 1116994970222805008) (lf 972886383780216892) (lf 130303739125901)) (node (lf 134704470319301) (lf 9150539919346505515054) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 122610311200824) (lf 16443547861) (lf 16443547861))) (node (node (lf 954848892909928580) (lf 119859854393360) (lf 945837291111645204) (lf 954848892909928580)) (node (lf 100617327796375) (lf 954863182198259736) (lf 9003074066341757288518) (lf 100617327796375)) (node (lf 51133398294557) (lf 12818571320) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732019261) (lf 118760812568650) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572181645) (lf 107213927071788) (lf 8117477210822571278374) (lf 121506572181645)) (node (lf 12684992669) (lf 8043618171436002656284) (lf 12684992669) (lf 12684992669)) (node (lf 2007269) (lf 891789698409218060) (lf 2007269) (lf 2007269)) (node (lf 3195139) (lf 972858892499451912) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 8560280116893024223240) (lf 13221601413)) (node (lf 7046766631) (lf 837755296490422288) (lf 990895278289027128) (lf 7046766631)) (node (lf 15906611397) (lf 9150404810258172526636) (lf 15906611397) (lf 15906611397)) (node (lf 17248919785) (lf 860290894329774122) (lf 17248919785) (lf 17248919785))) (node (node (lf 10537246853) (lf 3309933) (lf 8707745985290935238668) (lf 10537246853)) (node (lf 1071961176664260774) (lf 1117012562409111568) (lf 1044953873423073340) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 100062001217590) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 945859282216828988) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 13086867480) (lf 7748515297854340235284) (lf 31337759301653)) (node (lf 66524279021593) (lf 981901273039798296) (lf 1099005866923688040) (lf 66524279021593)) (node (lf 14832803997) (lf 860290892048072712) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527069) (lf 1098993765584724050) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778263) (lf 954870335063883822) (lf 846770192461004842) (lf 778263)) (node (lf 8657575993) (lf 9150539909450900865052) (lf 8657575993) (lf 8657575993)) (node (lf 16040911047) (lf 1062926485121916940) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 9002758780282980319240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 9002677717688710758412) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 1116985074618007568) (lf 1044943972181000248) (lf 90068884532267570048622626)) (node (lf 102158438020455122562727954) (lf 1116987273641574444) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 1098971775352168490) (lf 16443662547) (lf 16443662547))) (node (node (lf 2214731789) (lf 3219847) (lf 1062968268711362572) (lf 2214731789)) (node (lf 1466419) (lf 1134992876326060056) (lf 8117477227315245695044) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1135012667535769664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 909834889686761540) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 8117513229723985657876) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 756690504540028956) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 122610043125768) (lf 942181) (lf 942181)) (node (lf 974943) (lf 1062972122370768988) (lf 974943) (lf 974943))) (node (node (lf 8191210140627507527822) (lf 981891933633462330) (lf 8560172049193664806954) (lf 8191210140627507527822)) (node (lf 6778691653) (lf 7895981175048344272936) (lf 6778691653) (lf 6778691653)) (node (lf 136904835899561) (lf 882810540257738772) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490077) (lf 8117369107938839773192) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 8560136001704948105224) (lf 155655)) (node (lf 1417349) (lf 981902379597906006) (lf 945853783786061874) (lf 1417349)) (node (lf 180326886850628) (lf 7084387486198430908456) (lf 180326886850628) (lf 180326886850628)) (node (lf 1639378441399517284) (lf 1099000914557960212) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1138699) (lf 3359067) (lf 8117369110137863028748) (lf 1138699)) (node (lf 33538124898317) (lf 1116988373152940048) (lf 1098999263142838328) (lf 33538124898317)) (node (lf 46734814781461) (lf 9150422825756193669166) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 105015977410616) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182728842672787832836) (lf 92361661374480) (lf 8707628896098669903892) (lf 10182728842672787832836)) (node (lf 16443220117) (lf 94564442800152) (lf 972892981521170502) (lf 16443220117)) (node (lf 138003407855819) (lf 9150566961834990714964) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 1004418178912763974) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 1116985074618007587) (lf 118758396330022) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 7822203199355556839452) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 860285394758287372) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 8117197971152999383048) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3326265) (lf 8560199052099731406856) (lf 872488965)) (node (lf 100617059360903) (lf 100059182202896) (lf 9002956961756329164850) (lf 100617059360903)) (node (lf 1663173) (lf 6862972516317008347180) (lf 1663173) (lf 1663173)) (node (lf 1957999) (lf 122610043371558) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 3260771) (lf 7748479264659274694668) (lf 24740957888523)) (node (lf 130304812884109) (lf 963875879145439248) (lf 9002902924058358759484) (lf 130304812884109)) (node (lf 134705007239381) (lf 1135002771931267118) (lf 134705007239381) (lf 134705007239381)) (node (lf 8121147495) (lf 134153237332024) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 138551552344080) (lf 1062930883168108564) (lf 3691192343)) (node (lf 1107989974220161174) (lf 1135007169977434136) (lf 8560280153176907939914) (lf 1107989974220161174)) (node (lf 68725987057693) (lf 630578720997998600) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 1044946171204460618) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939732) (lf 963877534184423468) (lf 1044953871946678310) (lf 8117414157133615939732)) (node (lf 9298023808194401632412) (lf 864776895597117468) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7986815079) (lf 945860934504169484) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 9002677715489687502856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3260741) (lf 9003056017858387312648) (lf 1105927)) (node (lf 3825541129) (lf 1116978477548142608) (lf 891820483057057848) (lf 3825541129)) (node (lf 1062970471896088716) (lf 7822257251347178405932) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140753462198504) (lf 909820589593149482) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1171471) (lf 3178869) (lf 8560181039900245147660) (lf 1171471)) (node (lf 4362461229) (lf 1135043453861691408) (lf 8707854098070271393852) (lf 4362461229)) (node (lf 47834326425623) (lf 864793388271534138) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 122610043551804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598996) (lf 13087014936) (lf 8707745989688981749780) (lf 10330428900450345598996)) (node (lf 33539064487963) (lf 1135024762163740696) (lf 9003074078436385194076) (lf 33539064487963)) (node (lf 1826911) (lf 1004410478170505224) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 122610312216668) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 1135014320159031342) (lf 945849385739550762) (lf 1319055)) (node (lf 1153027620231151776) (lf 981870487116922908) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 1099000914021089292) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 7231889363602151653384) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3342667) (lf 7748380185467472363532) (lf 1122313)) (node (lf 96218878664843) (lf 837764092583575568) (lf 118760812396600) (lf 96218878664843)) (node (lf 118211795902611) (lf 9298113870836938735660) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 860290894866645042) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 3506557) (lf 9003001976861882023948) (lf 1812111379)) (node (lf 12550856883) (lf 864783491727163416) (lf 8707809066472044118084) (lf 12550856883)) (node (lf 14564376788) (lf 9298113881832055013440) (lf 14564376788) (lf 14564376788)) (node (lf 136905641238745) (lf 945863680263340100) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111123) (lf 774711497837576227) (lf 1098997066267262996) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 9150341751067296202780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1044940126038065160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 1062977062656868447) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 107215269249088) (lf 8560181056392919564330) (lf 4362346525)) (node (lf 14295801989) (lf 6715398561528040243240) (lf 14295801989) (lf 14295801989)) (node (lf 7315742795) (lf 1004411578487455764) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 846751500763332616) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 7748515291257270468616) (lf 1106053)) (node (lf 30239724216359) (lf 119859854442586) (lf 7748479285549995622450) (lf 30239724216359)) (node (lf 1663051) (lf 864783492666884136) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 105014500982822) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2885804043) (lf 3244381) (lf 882782497342423052) (lf 2885804043)) (node (lf 7315365933) (lf 954863182198259728) (lf 7305793462074738245692) (lf 7315365933)) (node (lf 64327672045589) (lf 7896071250339426730030) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662549) (lf 122608700391480) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981046450943836164) (lf 107214597963792) (lf 7305712375291212873748) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 837765192095219736) (lf 1044953874094161990) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 9298276022413756923988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 1004423676470984774) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 878297596391964716) (lf 7231970444888118886438) (lf 86322065875085)) (node (lf 103916399599773) (lf 6863008536317934354460) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906709733) (lf 122604942196748) (lf 15906709733) (lf 15906709733)) (node (lf 17249050873) (lf 6124985639985762959368) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 8117513223126915891208) (lf 4630618117)) (node (lf 819750800968704134) (lf 119852807421968) (lf 9003001997752602951730) (lf 819750800968704134)) (node (lf 15906463941) (lf 7895990184446622285868) (lf 15906463941) (lf 15906463941)) (node (lf 1958123) (lf 1062954526560845862) (lf 1958123) (lf 1958123))) (node (node (lf 9887652990688889487364) (lf 3178857) (lf 8707709956493916209164) (lf 9887652990688889487364)) (node (lf 3154468879) (lf 1135012667535654928) (lf 8707773033276978577468) (lf 3154468879)) (node (lf 134704738771093) (lf 9150422830154240180278) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798679) (lf 882808887433527356) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 107213658325016) (lf 7453331363877431509012) (lf 5838921751)) (node (lf 35737953558553) (lf 1135009369000722456) (lf 1098997070428012626) (lf 35737953558553)) (node (lf 12839492374438441861148) (lf 860278797419986952) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658419804) (lf 1099000918181838922) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 1116987273641484332) (lf 9003001991155533185062) (lf 270363)) (node (lf 516151) (lf 864776896805077020) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 118756651819020) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 6936723444023752441864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 7231790286609372577804) (lf 2617368583)) (node (lf 11342766217) (lf 819747494782369808) (lf 990899676335603768) (lf 11342766217)) (node (lf 12322920488879339913230) (lf 864785691690139692) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 122610043404330) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 3342709) (lf 8117477196528920117260) (lf 5301723143)) (node (lf 4362461201) (lf 837755296490422296) (lf 9003074060844199149628) (lf 4362461201)) (node (lf 135804250415315) (lf 9298023806540972556346) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926621122665) (lf 1062954528037240892) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1946378259) (lf 878296495806578716) (lf 972886381095862292) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 136347495694360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 909832137216704520) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 129756869156972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269903) (lf 954870335600754742) (lf 1062942977796014122) (lf 1269903)) (node (lf 581699) (lf 1134992876326617116) (lf 581699) (lf 581699)) (node (lf 8121032805) (lf 1004400583371014164) (lf 8121032805) (lf 8121032805)) (node (lf 3293461) (lf 8560054936911655288840) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2751537157) (lf 3490127) (lf 9002758782482003574796) (lf 2751537157)) (node (lf 102816082649227) (lf 963864884028997648) (lf 1098989367538040888) (lf 102816082649227)) (node (lf 133605361377491) (lf 1116987273641721900) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867123) (lf 1004410480989077554) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 3408255) (lf 747678905762365460) (lf 10134659219)) (node (lf 16308986035) (lf 981877083783626776) (lf 1062968272469459012) (lf 16308986035)) (node (lf 16644776148) (lf 9150566950839874437184) (lf 16644776148) (lf 16644776148)) (node (lf 1153058410315284696) (lf 990899676537126980) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286173) (lf 783718698635870248) (lf 9003056024455457079316) (lf 1286173)) (node (lf 68723839311931) (lf 6862963500321660567580) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1062972116733624328) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 1099008059235991647) (lf 2056431) (lf 2056431))) (node (node (lf 6509830169) (lf 107215269396544) (lf 8117513241818613563434) (lf 6509830169)) (node (lf 6912860231) (lf 7822203205952626606120) (lf 6912860231) (lf 6912860231)) (node (lf 7181262891) (lf 1004418175557320724) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 945830694041878536) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 8707745983091911983112) (lf 1138823)) (node (lf 56628540137479) (lf 136352529055840) (lf 9002893911361545863218) (lf 56628540137479)) (node (lf 12175256455500754599946) (lf 9150449844055423057960) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726061) (lf 882796792805621798) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 3408225) (lf 118756651499532) (lf 11476770955)) (node (lf 11611234445) (lf 1135007169977434128) (lf 8117450201319434911804) (lf 11611234445)) (node (lf 134704738771155) (lf 9298023799943902789678) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712114389) (lf 115461539381304) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295408787) (lf 107215269134352) (lf 846758097833099284) (lf 14295408787)) (node (lf 65424767508519) (lf 1116988373152940056) (lf 8707854103567829532742) (lf 65424767508519)) (node (lf 53332555817045) (lf 1135026961187078234) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 1098987168514957382) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682645) (lf 878304193461829676) (lf 972885282792177702) (lf 121506840682645)) (node (lf 16980123837) (lf 819740900531290140) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 1004406080392364044) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 7231790284410349322248) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122437) (lf 3408193) (lf 990910674404868104) (lf 1122437)) (node (lf 1035927981531652230) (lf 756690501989793808) (lf 891816085010481208) (lf 1035927981531652230)) (node (lf 1613965) (lf 6863008545114027376684) (lf 1613965) (lf 1613965)) (node (lf 16040911023) (lf 1098969576328912934) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049483) (lf 3178861) (lf 7748515293456293724172) (lf 95118293049483)) (node (lf 61026049777679) (lf 116554675683344) (lf 8560235109484052758588) (lf 61026049777679)) (node (lf 9003002018649834406084) (lf 8043645207327418089526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 909832140706365500) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 107214061027352) (lf 8560136008302017871892) (lf 14429642887)) (node (lf 66524279136281) (lf 1116998268757737496) (lf 1044956074325377116) (lf 66524279136281)) (node (lf 16980353243) (lf 1004396184519131144) (lf 16980353243) (lf 16980353243)) (node (lf 114852565098911132447113276) (lf 1004423677276291154) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221207) (lf 864786790262095907) (lf 7305712387385840779306) (lf 221207)) (node (lf 1564855) (lf 85768350056476) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1044940126306500620) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 972868788104249352) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 972858892767887372) (lf 11208302727)) (node (lf 127554691580040) (lf 954855485616750608) (lf 909835981346619448) (lf 127554691580040)) (node (lf 63228026183699) (lf 864785692898099244) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332403) (lf 1062954526829281322) (lf 8255332403) (lf 8255332403))) (node (node (lf 95667109314694) (lf 3449251) (lf 8560235083095773691916) (lf 95667109314694)) (node (lf 4362412049) (lf 963856087935844376) (lf 8560181070686570725444) (lf 4362412049)) (node (lf 135804116066455) (lf 1135009369001033786) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 1099000917242314812) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644171) (lf 878307490923020316) (lf 9002902902068126203924) (lf 3959644171)) (node (lf 138001394393267) (lf 6420223628153316507676) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585320401457348640) (lf 1004418174752014344) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056879) (lf 134154915053663) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 1135014320695902262) (lf 8560136020396645777450) (lf 1564823)) (node (lf 1630403) (lf 6862963506918730334248) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 846758098034458644) (lf 15638257833) (lf 15638257833)) (node (lf 3490073) (lf 7231925392399170682888) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2751668233) (lf 3277139) (lf 7305676342096147333132) (lf 2751668233)) (node (lf 1053944579064430763) (lf 1135001672419213328) (lf 1062964968028782648) (lf 1053944579064430763)) (node (lf 8929188018558074372242) (lf 7084369475098456277038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306045013) (lf 122610043469874) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161207443) (lf 107213926793251) (lf 9002758786880050085908) (lf 14161207443)) (node (lf 1089973376620322962) (lf 783720896249823256) (lf 9003002007648207601732) (lf 1089973376620322962)) (node (lf 51133398212635) (lf 9298276011418640646208) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 1062957277017636932) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069837) (lf 864783491727163427) (lf 7305676356389798494246) (lf 51129237069837)) (node (lf 35738221912093) (lf 7895981168451274506268) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 860268902083624972) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 6272523563778688778248) (lf 2023647) (lf 2023647))) (node (node (lf 12953329821) (lf 13087014990) (lf 1062968270724628522) (lf 12953329821)) (node (lf 126458200121538) (lf 6863008542915004121128) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726059) (lf 990873288056496148) (lf 15906726059) (lf 15906726059)) (node (lf 3424553) (lf 1062924286098341896) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 7748479262460251439112) (lf 155653)) (node (lf 1417385) (lf 116561319559252) (lf 9003056036550084984874) (lf 1417385)) (node (lf 4765294601) (lf 819747497601056808) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 1062954525352886292) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368171745412) (lf 3473751) (lf 9002776796880513089548) (lf 92368171745412)) (node (lf 4094009387) (lf 963865983540641808) (lf 134154915053624) (lf 4094009387)) (node (lf 64327672045651) (lf 9297978763947629002798) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 1062972119552196658) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944596496403) (lf 136352529055779) (lf 972870987932844052) (lf 15944596496403)) (node (lf 16443138197) (lf 954857684640038936) (lf 8117477228414757322822) (lf 16443138197)) (node (lf 104576584825607806998102042) (lf 136347495694414) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255332443) (lf 1099000917779185732) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569877) (lf 963877533915988008) (lf 891803990382542886) (lf 51131384569877)) (node (lf 11658900736126696652828) (lf 6715398554930970476572) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7315726437) (lf 1004393985764278284) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 7305541231908302716936) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3424567) (lf 9002902895471056437256) (lf 1597587)) (node (lf 127005338443943) (lf 92361661284368) (lf 972892980178993202) (lf 127005338443943)) (node (lf 14698504331) (lf 1116985074618466344) (lf 14698504331) (lf 14698504331)) (node (lf 16980484269) (lf 945847187588923430) (lf 16980484269) (lf 16980484269))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7231970430594467725324) (lf 7453250302387237781643)) (node (lf 12684992653) (lf 1135009369000722448) (lf 8117459208518689669180) (lf 12684992653)) (node (lf 117112149942421) (lf 981880382721572910) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 127556167467064) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 13087014928) (lf 118757188370452) (lf 1237015)) (node (lf 135801968418983) (lf 981884780365135896) (lf 8117513259410799607882) (lf 135801968418983)) (node (lf 68725718605853) (lf 14967046207) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 122610043666506) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730829) (lf 954857684640038947) (lf 8117513239619590307878) (lf 121508719730829)) (node (lf 16980091053) (lf 837755299040804892) (lf 16980091053) (lf 16980091053)) (node (lf 1876165) (lf 1004411577950584844) (lf 1876165) (lf 1876165)) (node (lf 3219847) (lf 8117233999950018412552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220741) (lf 3178821) (lf 8707854069482969071624) (lf 1220741)) (node (lf 31338833174537) (lf 864776894657298448) (lf 1044938474622779448) (lf 31338833174537)) (node (lf 14832672909) (lf 9297978762848117375020) (lf 14832672909) (lf 14832672909)) (node (lf 1941737) (lf 882810541734133802) (lf 1941737) (lf 1941737))) (node (node (lf 11610988677) (lf 3342701) (lf 9002893890470824935436) (lf 11610988677)) (node (lf 1071961176664260750) (lf 1135026961187029008) (lf 1062968271932588092) (lf 1071961176664260750)) (node (lf 9003002018649834291348) (lf 9298140897932261146678) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 1004418178241675324) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188949) (lf 116561319460888) (lf 972885281584218132) (lf 31338296188949)) (node (lf 11511308769138242289688) (lf 116554675683352) (lf 1099008065946943596) (lf 11511308769138242289688)) (node (lf 139103053717661) (lf 1004406080123928584) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 1099000918718709842) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614215221262) (lf 981891932828155950) (lf 882798990016839722) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 9298113862040845713436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 1062972117002059788) (lf 16040911015) (lf 16040911015)) (node (lf 3260685) (lf 6567806576947399835656) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 6936723446222775697420) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 1134999473395925008) (lf 1062958370958917688) (lf 90068884478223274941366282)) (node (lf 102158438020456222074355730) (lf 8043735273822407524396) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 1099000916034355242) (lf 16577880275) (lf 16577880275))) (node (node (lf 2214731785) (lf 3375485) (lf 1098997065730392076) (lf 2214731785)) (node (lf 11289668611578869858322) (lf 774711497837576216) (lf 8560199085085080240196) (lf 11289668611578869858322)) (node (lf 9076798001593970114710) (lf 8043735284817523802176) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 909834883244310596) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550643867) (lf 107212853477404) (lf 9002956945263654748180) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 7895963154052764991516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 990896930509520904) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 1098999263142862940) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1318945) (lf 107214866743354) (lf 8707746001783609655338) (lf 1318945)) (node (lf 5704818693) (lf 774711501327269928) (lf 5704818693) (lf 5704818693)) (node (lf 16712016041) (lf 882786897200971796) (lf 16712016041) (lf 16712016041)) (node (lf 3522845) (lf 8560090965708674318344) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 8707709954294892953608) (lf 155659)) (node (lf 1876141) (lf 117660831187030) (lf 1062947375842525234) (lf 1876141)) (node (lf 180324605132808) (lf 8043618178033072422952) (lf 180324605132808) (lf 180324605132808)) (node (lf 13429788191944845590572) (lf 860280998456541222) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1006739467) (lf 3391835) (lf 8560090967907697573900) (lf 1006739467)) (node (lf 59927477723179) (lf 1135002771930857488) (lf 1062977062656868408) (lf 59927477723179)) (node (lf 64327135158293) (lf 9297996778346138517550) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114419) (lf 122608163455032) (lf 16712114419) (lf 16712114419))) (node (node (lf 83418980732527781374738436) (lf 107213658325008) (lf 9002776801278559600660) (lf 83418980732527781374738436)) (node (lf 2007189) (lf 1116987273641295896) (lf 8117513257211776352326) (lf 2007189)) (node (lf 138003407855771) (lf 9298140914424935563348) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 118760544919622) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 1116985074618228776) (lf 990883183661088806) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 783712103512260636) (lf 12685107373) (lf 12685107373)) (node (lf 7315693637) (lf 801717705861644300) (lf 7315693637) (lf 7315693637)) (node (lf 8658034785) (lf 8559919828922833928200) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 8707773004689676255240) (lf 1409359877)) (node (lf 127005875364007) (lf 102258473893904) (lf 990910677223440434) (lf 127005875364007)) (node (lf 1810635) (lf 7084333445201925619756) (lf 1810635) (lf 1810635)) (node (lf 7449960495) (lf 1004423674323501094) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944059559941) (lf 3309923) (lf 972880883000770572) (lf 15944059559941)) (node (lf 1062952877763674252) (lf 981890277923356688) (lf 972888582803505212) (lf 1062952877763674252)) (node (lf 121510599237781) (lf 9298276001523035996206) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147479) (lf 134148203995192) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 85764256006168) (lf 1098959680723943444) (lf 5838675991)) (node (lf 1107989974220062870) (lf 864793387331960856) (lf 9003002010946742485066) (lf 1107989974220062870)) (node (lf 68725718556701) (lf 1004379691844468744) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 1062960569982378058) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939724) (lf 981891932693938220) (lf 1062968270456193062) (lf 8117414157133615939724)) (node (lf 1564735) (lf 7822284264148849655836) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 945832893937762316) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 6272640657369000624136) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 9003074032256896827400) (lf 1006706695)) (node (lf 7046897705) (lf 1134992876326060048) (lf 909834881834975288) (lf 7046897705)) (node (lf 61028197556295) (lf 837764095133827116) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 945860936517435434) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 3195253) (lf 8707754992490189996044) (lf 3154255887)) (node (lf 3154485265) (lf 774704900767711256) (lf 9003002003250161090620) (lf 3154485265)) (node (lf 12618104422856248672278) (lf 7896071256936496496698) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 990895278490615868) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598984) (lf 136352529055768) (lf 9002893894868871446548) (lf 10330428900450345598984)) (node (lf 32439015923739) (lf 119853210615832) (lf 9003074085033454960744) (lf 32439015923739)) (node (lf 794719) (lf 891817738707189768) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 127557845901416) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564833) (lf 878304194132918326) (lf 118758664765482) (lf 1564833)) (node (lf 140750441922720) (lf 9150566931048665137180) (lf 140750441922720) (lf 140750441922720)) (node (lf 9076870068535266164902) (lf 860278798225293332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 7305676339897124077576) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1140924423) (lf 3359055) (lf 972868788372684812) (lf 1140924423)) (node (lf 129204361732267) (lf 864785690750451728) (lf 990902974870536248) (lf 129204361732267)) (node (lf 133605361361107) (lf 963864884700430380) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 1004406082942500914) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 3539325) (lf 8707908114877520871436) (lf 3422724115)) (node (lf 12282388627) (lf 92364211552280) (lf 9002956971651933814852) (lf 12282388627)) (node (lf 136354006221012) (lf 9150548936441364922432) (lf 136354006221012) (lf 136354006221012)) (node (lf 141303956185305) (lf 1004418178778546244) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627467) (lf 774711499381112872) (lf 8707854076080038838292) (lf 12550627467)) (node (lf 1548349) (lf 9297915703657241051164) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1044909887320743944) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 1099005865245966440) (lf 2105567) (lf 2105567))) (node (node (lf 6509830173) (lf 954870336271843392) (lf 8707755008982864412714) (lf 6509830173)) (node (lf 1026937276495052932) (lf 6862972514117985091624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742763) (lf 909808494965243924) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 882780298319167496) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 972885280778911752) (lf 1138821)) (node (lf 30239724199943) (lf 1117012562409111587) (lf 972880885550907442) (lf 30239724199943)) (node (lf 58829979639883) (lf 7822284270745919422504) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441399468076) (lf 122606687027238) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 5033517067) (lf 3277149) (lf 891789696731381772) (lf 5033517067)) (node (lf 7315234829) (lf 981884780365135888) (lf 7453367414664683094076) (lf 7315234829)) (node (lf 64327135043605) (lf 8043645202929371578414) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 122608834625592) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981046451145187332) (lf 102258473984016) (lf 8117369114535909539860) (lf 10182981046451145187332)) (node (lf 31339772796951) (lf 864786790262095896) (lf 1062968272603676742) (lf 31339772796951)) (node (lf 9224371956933029609626) (lf 9298140915524447191126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1044943978019749958) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 819749693805658147) (lf 8117414160427787976742) (lf 121506572230805)) (node (lf 139100906021037) (lf 7084369465202851627036) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443580645) (lf 846753699987947532) (lf 16443580645) (lf 16443580645)) (node (lf 2105597) (lf 6272559592575707807752) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4630683653) (lf 3244349) (lf 8560235080896750436360) (lf 4630683653)) (node (lf 1035927981531660455) (lf 6442647568) (lf 9003056040948131495986) (lf 1035927981531660455)) (node (lf 13624713357) (lf 783720899605282860) (lf 13624713357) (lf 13624713357)) (node (lf 1958119) (lf 1062940778773078054) (lf 1958119) (lf 1958119))) (node (node (lf 9887652997286160605194) (lf 3211625) (lf 9002857861673805905932) (lf 9887652997286160605194)) (node (lf 7449468971) (lf 6443089936) (lf 9002920938456868274236) (lf 7449468971)) (node (lf 134705007206597) (lf 9297996782744185028662) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986798647) (lf 1004410481660166204) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 94560953065496) (lf 7748479269057321205780) (lf 12282159251)) (node (lf 66524816023607) (lf 954868679756480536) (lf 8707854110164899299410) (lf 66524816023607)) (node (lf 14832853205) (lf 747672311309844488) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658419772) (lf 118761350226002) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270359) (lf 1116999921515298860) (lf 8707908129171172032550) (lf 270359)) (node (lf 516143) (lf 9150449837458353291292) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 122610043158540) (lf 7986798663) (lf 7986798663)) (node (lf 3211529) (lf 7231871349203642138632) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 7305577262904345001996) (lf 4765048839)) (node (lf 15637749927) (lf 837761893560287248) (lf 1044942872669356088) (lf 15637749927)) (node (lf 1728595) (lf 7822284272944942678060) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 990885382885965866) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3252619) (lf 8560199054298754662412) (lf 5301985295)) (node (lf 4362444841) (lf 864776894657298456) (lf 7748524331441874059332) (lf 4362444841)) (node (lf 135804250415303) (lf 954865382027067450) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 1062972120223285308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 878297595318222876) (lf 8117459186528457113620) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 138546787385368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 909801897895477256) (lf 1827035) (lf 1827035)) (node (lf 9445872510601273245884) (lf 129756868477023) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1564827) (lf 981891933365026870) (lf 1098971775351849002) (lf 1564827)) (node (lf 614467) (lf 9298275991627431346204) (lf 614467) (lf 614467)) (node (lf 8121032745) (lf 81368088772628) (lf 8121032745) (lf 8121032745)) (node (lf 3326229) (lf 8707628889501600137224) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 765688906225369100) (lf 22541666230281)) (node (lf 129205167055019) (lf 981879282806915088) (lf 118761349333048) (lf 129205167055019)) (node (lf 120410953375891) (lf 1135001672419639340) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329415253) (lf 1004411580500721714) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403094675) (lf 3441023) (lf 7231871355800711905300) (lf 10403094675)) (node (lf 133603213631667) (lf 92365419511832) (lf 1098997069488488516) (lf 133603213631667)) (node (lf 1794139) (lf 9298140903429819285568) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933528) (lf 1004423676336767044) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15944730714125) (lf 878297596123529256) (lf 9003074038853966594068) (lf 15944730714125)) (node (lf 33539064438813) (lf 7084324429206577840156) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 1098983321566609416) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 1099008066416705644) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 1116999922857476160) (lf 9002956957358282653738) (lf 4362346513)) (node (lf 5302181895) (lf 783718700582027304) (lf 5302181895) (lf 5302181895)) (node (lf 16040960235) (lf 118760074805268) (lf 16040960235) (lf 16040960235)) (node (lf 3227943) (lf 118756383064072) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 9002893888271801679880) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 138551552344160) (lf 972886383109128242) (lf 88859811084653856798556166)) (node (lf 12175328513094792527882) (lf 9298023796645367906344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 1004410480183771174) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3440993) (lf 990868890009927692) (lf 13624254603)) (node (lf 15906218155) (lf 864793387331960848) (lf 8560172059089269456956) (lf 15906218155)) (node (lf 119311307530389) (lf 95663954706478) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 122609640030264) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537312389) (lf 13086867472) (lf 882786895388934164) (lf 10537312389)) (node (lf 30239992635415) (lf 1135002771930857496) (lf 9003002008747719229510) (lf 30239992635415)) (node (lf 68725987057755) (lf 9298276025712291807322) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 1099000917913403462) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 864785690750451747) (lf 8117450189224807006246) (lf 103914654638221)) (node (lf 106115557073053) (lf 9297978754052024352796) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906676933) (lf 882810539720867852) (lf 15906676933) (lf 15906676933)) (node (lf 2105537) (lf 7305577260705321746440) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 1044953869933412360) (lf 13221568645)) (node (lf 1384489) (lf 774704900767711248) (lf 909830483788398648) (lf 1384489)) (node (lf 1941725) (lf 7084369473998944649260) (lf 1941725) (lf 1941725)) (node (lf 16040960233) (lf 1099000915765919782) (lf 16040960233) (lf 16040960233))) (node (node (lf 10537246859) (lf 3195245) (lf 972885281047347212) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 1117009263874179088) (lf 8707809062073997606972) (lf 91277957943849737030778894)) (node (lf 8117540287063797563540) (lf 864791190456238134) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130775) (lf 909830485197799484) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 107214597963800) (lf 8707709960891962720276) (lf 14429905047)) (node (lf 35737953443865) (lf 1135012667535654936) (lf 1062970472834891868) (lf 35737953443865)) (node (lf 14832853149) (lf 1004400582565707784) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 1044950569250971730) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221199) (lf 864786790463569966) (lf 7748434245155675324458) (lf 221199)) (node (lf 1564847) (lf 1134992876326469660) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 1044912086343999500) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 8117315064743311228936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 8117234002149041668108) (lf 13355786375)) (node (lf 1400875) (lf 963862685005709328) (lf 945864778902454328) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 9150449846254446313516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 1062942977796333610) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973581) (lf 3506553) (lf 9002956940865608237068) (lf 1140973581)) (node (lf 1369129474180087848) (lf 981870486713761816) (lf 8707755023276515573828) (lf 1369129474180087848)) (node (lf 9076798002144061571270) (lf 9298276008120105762874) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259417144) (lf 891820491177246788) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107127819) (lf 107212853329948) (lf 8117477200926966628372) (lf 6107127819)) (node (lf 103916399583387) (lf 6715371533333206204444) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 118756383121416) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056863) (lf 134155385634932) (lf 1056863) (lf 1056863))) (node (node (lf 1826967) (lf 878307492936286266) (lf 8707709972986590625834) (lf 1826967)) (node (lf 1663171) (lf 7084324435803647606824) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 860290892853379092) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522841) (lf 7305712368694143107080) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79790579942186610048679940) (lf 3293523) (lf 7748398199865981878284) (lf 79790579942186610048679940)) (node (lf 1053937981860438154) (lf 819750793317302288) (lf 1098993765584617528) (lf 1053937981860438154)) (node (lf 8929206032956583854226) (lf 7822239238048180518958) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389332) (lf 990889780932476978) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 107214597963811) (lf 765693304271880212) (lf 14161240211)) (node (lf 1548467) (lf 819749693805658136) (lf 8707908145663846449220) (lf 1548467)) (node (lf 67626072694859) (lf 116554675683406) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 1062957271447494724) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143888187405) (lf 864783491928686632) (lf 6936777503711955402790) (lf 18143888187405)) (node (lf 68723839311917) (lf 8043555121041219354652) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 666609717040283660) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 6567671468958578475016) (lf 2023615) (lf 2023615))) (node (node (lf 12886220956) (lf 136352529055822) (lf 1098997067743658026) (lf 12886220956)) (node (lf 117661100425350) (lf 7084369471799921393704) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040943819) (lf 990873288258060308) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 1098953083654176776) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 972880882732335112) (lf 286725)) (node (lf 1384581) (lf 1117009268907638868) (lf 882803388063350834) (lf 1384581)) (node (lf 7047012361) (lf 9150404808059149271080) (lf 7047012361) (lf 7047012361)) (node (lf 9224444023324234301610) (lf 1062930883168428052) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11275411590) (lf 3490135) (lf 7231925394598193938444) (lf 11275411590)) (node (lf 3020251149) (lf 981880382318559248) (lf 1044956066809086008) (lf 3020251149)) (node (lf 51132995624981) (lf 7084387489496965791790) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 1098983324385181746) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 15944596496389) (lf 13086425104) (lf 8117333085738890510356) (lf 15944596496389)) (node (lf 1548437) (lf 963864884028997656) (lf 8560199086184591867974) (lf 1548437)) (node (lf 138003542139091) (lf 138546787385422) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 909835982755938374) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 981891932425502760) (lf 909818389160460326) (lf 51131384569869)) (node (lf 12953559227) (lf 6862972507520915324956) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 860280996711710732) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 7748263089678137262088) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 873778601320824964) (lf 3506487) (lf 972888579313844232) (lf 873778601320824964)) (node (lf 100616656707719) (lf 94560952975376) (lf 8560235103986494619698) (lf 100616656707719)) (node (lf 15772246155) (lf 9298275998224501112872) (lf 15772246155) (lf 15772246155)) (node (lf 1941677) (lf 1004418176765280294) (lf 1941677) (lf 1941677))) (node (node (lf 1155085) (lf 3162467) (lf 7305757406889440149516) (lf 1155085)) (node (lf 15906349229) (lf 105558351282192) (lf 8560181066288524214332) (lf 15906349229)) (node (lf 134704470319253) (lf 9150566940944269787182) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 129755190755384) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 136352529055760) (lf 990873288056438804) (lf 1677910035)) (node (lf 855784546461073558) (lf 100062001020952) (lf 1044953874362597450) (lf 855784546461073558)) (node (lf 68725987057749) (lf 14497079391) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558109) (lf 990902975072010314) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6936696433977169445004) (lf 954857684640227372) (lf 9002956955159259398182) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 9150422815860589019164) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 909804096918732812) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8559955857719852957704) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 9003001974662858768392) (lf 13221666949)) (node (lf 57728185999399) (lf 981870486713761808) (lf 1062952873400696888) (lf 57728185999399)) (node (lf 15906414733) (lf 7084387488397454164012) (lf 15906414733) (lf 15906414733)) (node (lf 2105581) (lf 882798991828877354) (lf 2105581) (lf 2105581))) (node (node (lf 11611119757) (lf 3285391) (lf 972886380558991372) (lf 11611119757)) (node (lf 1071961176664227982) (lf 136347495694352) (lf 1098997068951617596) (lf 1071961176664227982)) (node (lf 1761367) (lf 1116992771199860790) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 118760075132988) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 117660831105048) (lf 8117450179329202356244) (lf 31337759285257)) (node (lf 1531963) (lf 1117009263874179096) (lf 8707908158857985982556) (lf 1531963)) (node (lf 16980353181) (lf 882810539452432392) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 120960776134748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 107214061436974) (lf 891806189405798442) (lf 1319067)) (node (lf 106115624304800) (lf 8043744272225569259548) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577781959) (lf 1098983321835044876) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 765686707202113544) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 7231871351402665394188) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 783720896249823248) (lf 1098987168514752568) (lf 90068884532266470469812234)) (node (lf 120410953392339) (lf 954857685445673004) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 105015306289202) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 3391869) (lf 8560280119092047478796) (lf 10035172900632860393480)) (node (lf 11289920813158002606098) (lf 783718697226534936) (lf 972892981386952772) (lf 11289920813158002606098)) (node (lf 136903762043093) (lf 954868680561950784) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956283625) (lf 1004413780731969604) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 1116999920441557020) (lf 990910675210174484) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 8043537106642709839900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 990866691188293640) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 1099000919389798492) (lf 2105595) (lf 2105595))) (node (node (lf 2214830105) (lf 1116999922454822970) (lf 9002893906963499352106) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 9150359772062875484200) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425576) (lf 1004410478975811604) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359007) (lf 8707664918298619166728) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 9002857859474782650376) (lf 286739)) (node (lf 125355869667460) (lf 1117010368419266646) (lf 1098976173398360114) (lf 125355869667460)) (node (lf 180326886850568) (lf 9150422822457658785832) (lf 180326886850568) (lf 180326886850568)) (node (lf 1639370194860933164) (lf 860285396503117862) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 2885787659) (lf 3490139) (lf 9002812825677532119052) (lf 2885787659)) (node (lf 59926403964941) (lf 837769590141796368) (lf 1099005860212703288) (lf 59926403964941)) (node (lf 64327672045637) (lf 864786791201767470) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 107764957872184) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981046451145187346) (lf 107213926793232) (lf 801722101290909716) (lf 10182981046451145187346)) (node (lf 134153036513428) (lf 1135001672419213336) (lf 9002956972751445442630) (lf 134153036513428)) (node (lf 9224371956933029675210) (lf 1117009263874277460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 122610043633734) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663780156267462668) (lf 1116999921246863400) (lf 1044926379994841126) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 9150368772665060474908) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 1004400582834143244) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 8707493781512778776584) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 9002920909869565952008) (lf 4630585349)) (node (lf 127005338427527) (lf 105557411430416) (lf 1044953872751984690) (lf 127005338427527)) (node (lf 1941707) (lf 783720898397323308) (lf 1941707) (lf 1941707)) (node (lf 7449927727) (lf 1044940128051331110) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957921293) (lf 3342691) (lf 8117414146134136815628) (lf 24740957921293)) (node (lf 1433647) (lf 105559559241744) (lf 8117477222917199183932) (lf 1433647)) (node (lf 134704738771141) (lf 7084387493895012302902) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147447) (lf 134155384815672) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 85766403489816) (lf 7231970434992514236436) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 954865381221548056) (lf 990910679370924114) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 666607518017028104) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329235005) (lf 1062972121162809418) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414155484147122316) (lf 107213927219244) (lf 8560280133385698639910) (lf 8117414155484147122316)) (node (lf 532543) (lf 7896071240443822080028) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1004418175020449804) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 6567788562548890320904) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 666609714423037964) (lf 2617319431)) (node (lf 7046766601) (lf 774711497837576208) (lf 945863679390810168) (lf 7046766601)) (node (lf 43435743043599) (lf 9150422824656682041388) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986913395) (lf 1004418177033715754) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301739535) (lf 3277173) (lf 9002902897670079692812) (lf 5301739535)) (node (lf 4362461225) (lf 783712100156669976) (lf 8707908141265799938108) (lf 4362461225)) (node (lf 12618104422856248573974) (lf 864793389479493690) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393833) (lf 1004423675799896124) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345582600) (lf 138551552344088) (lf 7453376399873705295892) (lf 10330428900450345582600)) (node (lf 67623924949035) (lf 1117012562409111576) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 891787499385962504) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 127557845188703) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826977) (lf 878307492667850806) (lf 990885382684344362) (lf 1826977)) (node (lf 1597507) (lf 9298140883638609985564) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1004393986301149204) (lf 1908841) (lf 1908841)) (node (lf 3227925) (lf 7453250292487068925960) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1677795335) (lf 3440975) (lf 8117315066942334484492) (lf 1677795335)) (node (lf 102815948431499) (lf 94563234840592) (lf 1044946171204288568) (lf 102815948431499)) (node (lf 120410819158163) (lf 981879283209945132) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 882810542271004722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 3359103) (lf 9003056020057410568204) (lf 5570207763)) (node (lf 16308953267) (lf 954855485616750616) (lf 990910678431400004) (lf 16308953267)) (node (lf 136354006221012) (lf 9298122889031309770816) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445854497302812360920) (lf 118760409915460) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111115) (lf 878296496611885096) (lf 9003001981259928535060) (lf 14698111115)) (node (lf 35738222026797) (lf 6420241642551826022428) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 1062954524547579912) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 1099005860212703327) (lf 2105535) (lf 2105535))) (node (node (lf 2214797329) (lf 963877535526600768) (lf 9002902914162754109482) (lf 2214797329)) (node (lf 1630279) (lf 7084333443002902364200) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1004413777510744084) (lf 7449960523) (lf 7449960523)) (node (lf 3522847) (lf 891787497708126216) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 8117450172732132589576) (lf 1204357)) (node (lf 56628540203047) (lf 1117012567442522202) (lf 8560136024794692288562) (lf 56628540203047)) (node (lf 50033081278475) (lf 8043645199630836695080) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484331) (lf 860290894061338662) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 3318163) (lf 909804095509299212) (lf 9597722763)) (node (lf 59927477723149) (lf 100062001020944) (lf 7748515319844572790844) (lf 59927477723149)) (node (lf 121510599237843) (lf 864786792409727022) (lf 121510599237843) (lf 121510599237843)) (node (lf 16980582645) (lf 111063492804664) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 102259078152208) (lf 8560090972305744085012) (lf 10537312403)) (node (lf 65424767508531) (lf 954858784151683096) (lf 1098997069622706246) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 1135024762163822678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1062958370959122502) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 819749694678155308) (lf 8560136018197622521894) (lf 103914386186381)) (node (lf 12953559213) (lf 7822239228152575868956) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 860290892316508172) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 666607515399782408) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9463472261) (lf 3326269) (lf 8707809033486695284744) (lf 9463472261)) (node (lf 1035923583082487942) (lf 136347495104528) (lf 9003074055346641010738) (lf 1035923583082487942)) (node (lf 1810629) (lf 9150368781461153497132) (lf 1810629) (lf 1810629)) (node (lf 1958063) (lf 1062972118746890278) (lf 1958063) (lf 1958063))) (node (node (lf 9887652997285959254020) (lf 3228009) (lf 7305793435686459179020) (lf 9887652997285959254020)) (node (lf 3154436111) (lf 138546787237904) (lf 972892980850081852) (lf 3154436111)) (node (lf 121510330671253) (lf 7822284278442500816950) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 891816086688284732) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 94562496643096) (lf 972880883537641492) (lf 14429642899)) (node (lf 31339772715033) (lf 981890277923356696) (lf 9003002015344788996178) (lf 31339772715033)) (node (lf 139103053766869) (lf 1004393985495842824) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 122610043732050) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 1135014320024813612) (lf 6936777505910978658346) (lf 270351)) (node (lf 1581247) (lf 9298023790048298139676) (lf 1581247) (lf 1581247)) (node (lf 7986798631) (lf 990868890211549196) (lf 7986798631) (lf 7986798631)) (node (lf 3227913) (lf 7305658325498614562824) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 7453151215494289850380) (lf 9597689991)) (node (lf 128104447402121) (lf 864783491727163408) (lf 1062957271447273528) (lf 128104447402121)) (node (lf 50033618231379) (lf 7896071249239915102252) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896979) (lf 1004423674591936554) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 3375481) (lf 9002920912068589207564) (lf 11745222795)) (node (lf 3020234769) (lf 85767141687320) (lf 972886384317087812) (lf 3020234769)) (node (lf 119311441649815) (lf 9150539925943575281722) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259515496) (lf 1098983325056270396) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107144219) (lf 878301993364799516) (lf 8560181044298291658772) (lf 6107144219)) (node (lf 94905178124557991190806554) (lf 1135043453861691416) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 1004413776705437704) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 129757339123820) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 107214598307894) (lf 7231970447087142141994) (lf 1826971)) (node (lf 680003) (lf 6420241649148895789096) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 105013293023252) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375385) (lf 801715504221143048) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677860873) (lf 3195219) (lf 6936741460621285212172) (lf 1677860873)) (node (lf 129205167022219) (lf 94564442800144) (lf 990907372917112888) (lf 129205167022219)) (node (lf 8929206034056162730178) (lf 9298276000423524368428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867109) (lf 945853783786119218) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013707411) (lf 3506559) (lf 7305658332095684329492) (lf 12013707411)) (node (lf 133602945163411) (lf 1116985074618007576) (lf 8560280149878373056580) (lf 133602945163411)) (node (lf 51133398278219) (lf 1116998268757999680) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186392) (lf 1044942878508122180) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 33537051025429) (lf 878301994170105896) (lf 765703199876530214) (lf 33537051025429)) (node (lf 68723570860077) (lf 774704903049543708) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 1098953083654496264) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 5460866824533992112136) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 1135014321366990912) (lf 990910676686569514) (lf 6509830161)) (node (lf 47834057990151) (lf 9150368779262130241576) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 118757188689940) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 990866690986672136) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3309875) (lf 972886380290555912) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1135043453861691459) (lf 8560181060790966075442) (lf 88859811120682653817520134)) (node (lf 12175328519691862294538) (lf 92365419823144) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941733) (lf 1004411579695415334) (lf 1941733) (lf 1941733))) (node (node (lf 11476787339) (lf 3473761) (lf 1044912086343680012) (lf 11476787339)) (node (lf 103915460059277) (lf 102259816349712) (lf 8707746011679214305340) (lf 103915460059277)) (node (lf 134705007206611) (lf 8043735274921919152174) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549861) (lf 14497079352) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525670533) (lf 116561319460880) (lf 891794094777892884) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 837769590141796376) (lf 8707908146763358076998) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 1135043453861691488) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 945866978798223434) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506840682637) (lf 864785690951942188) (lf 972886382303821862) (lf 121506840682637)) (node (lf 139101174472877) (lf 7084387479601361141788) (lf 139101174472877) (lf 139101174472877)) (node (lf 1941733) (lf 882782499154460684) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 7453151213295266594824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 1062968268442927112) (lf 10000375941)) (node (lf 3825541159) (lf 783712100156669968) (lf 945859281344233528) (lf 3825541159)) (node (lf 1810573) (lf 7822239236948668891180) (lf 1810573) (lf 1810573)) (node (lf 1958125) (lf 860285396771553322) (lf 1958125) (lf 1958125))) (node (node (lf 11610988683) (lf 3244397) (lf 8117450174931155845132) (lf 11610988683)) (node (lf 96218744414351) (lf 1135023662652096528) (lf 9002956967253887303740) (lf 96218744414351)) (node (lf 9003002018649834406036) (lf 9150449851752004452406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130743) (lf 1004413780195098684) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 107214866432024) (lf 9002857866071852417044) (lf 963870385950048390)) (node (lf 66524816023593) (lf 6443089944) (lf 1098999269853921372) (lf 66524816023593)) (node (lf 139103053766813) (lf 105012487716872) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 1062964968028889170) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778267) (lf 878307492130979886) (lf 8560090984400371990570) (lf 778267)) (node (lf 1581121) (lf 8043735265026314502172) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1044957718492545036) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 8560036922513145774088) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3539273) (lf 8559955859918876213260) (lf 11208351879)) (node (lf 32438747504683) (lf 981877083783626768) (lf 118760543928376) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 9298023798844391161900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 1062972119015325738) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973577) (lf 3539321) (lf 990910674673303564) (lf 1140973577)) (node (lf 1369119578441187344) (lf 85768349646872) (lf 9002902928456405270596) (lf 1369119578441187344)) (node (lf 8191327264458147414166) (lf 105559559356480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710125199416) (lf 891820484734795844) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 954870333855924252) (lf 9002920916466635718676) (lf 6107389979)) (node (lf 138001394393259) (lf 6862945485923151052828) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585337444088922144) (lf 118760074706952) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007735) (lf 1044956066809110620) (lf 1007735) (lf 1007735))) (node (node (lf 1564815) (lf 954870335869190202) (lf 7305793452179133595690) (lf 1564815)) (node (lf 1728707) (lf 774711500119310376) (lf 1728707) (lf 1728707)) (node (lf 16712016101) (lf 846758100181942292) (lf 16712016101) (lf 16712016101)) (node (lf 3391773) (lf 7748434226463977652232) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92368171745412) (lf 3342675) (lf 972870987395973132) (lf 92368171745412)) (node (lf 1053944578930204810) (lf 837765192095219728) (lf 120960775323704) (lf 1053944578930204810)) (node (lf 8929206034056095482002) (lf 8043600166933097791534) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 1004423675128807474) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 107215269134371) (lf 6936741465019331723284) (lf 14161436819)) (node (lf 16443220147) (lf 837764092583575576) (lf 9003056050843736145988) (lf 16443220147)) (node (lf 50033349713947) (lf 117654187327566) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 1062972120760156228) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129505521677) (lf 878307491728326696) (lf 7748434242956652068902) (lf 51129505521677)) (node (lf 68723839311901) (lf 774704904257503260) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 1004384090159480844) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 630578718380752904) (lf 1958111) (lf 1958111))) (node (node (lf 319523) (lf 138551552344142) (lf 8560280135584721895466) (lf 319523)) (node (lf 126457193447558) (lf 819747496393097256) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943787) (lf 1004423673115541524) (lf 16040943787) (lf 16040943787)) (node (lf 3195179) (lf 7231970428395444469768) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p37262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137e2ab84de87930edc1e443c7876e0f1a28bc5550a2d144e2aa85128a23155428845158aaa1452a39c3db28e550de2cf9436a84f0f7ca1343a183f60e829d0c3bb2741522e4658682a913052ca43c89d0fb3236c3ec47e98fd207123fdc8db0ff5221e4518886904b236c4125485a8fe1a0aa41c6370c9552061348362a8ff2134468547d83f60f2aa3dc7d311a151e602f9471046d51de2e485c10de151d630b861d0b0151ce03385cb080151c606c80d7004d51be00c8573041d51b62bc801f046d51ae2a687910ab951a63c885290212513c9ef9460a2c345842468489228945868b0849525cd519e386853f0e9d11ee1ef847aa8cb00eca14856d041d518e2e093e9002608e2a30c1eb06e2517e0aa818aa5d31234974545d8f1a14a4a2781ed28b722940c587e590861f92a2cc15f0e0e115c28054578e1e0d922afc54d0abd0fb601e83eca8ab17042f354538c6a18cc2c05451913a236646d88d8a89f15340f685290ab95136a26944f15d60cd4574544f86820cec5fe544d86860ce419f8b20a897512c499834112fd512e1a1833f128151268058f8d03023e9a9fdd3fb289206140c38f76a8933e940c08f8aa7f73e647c0818320114cde2d293fa980f45bc97d848b266d11ee336847a9653301c594544787be0f64260543ba876259aa22cce9176a2e9c1b78b80a887058c05d81a6a8831e54312874ca87f382c7a2848b1e0911ee07f847aa87b2cec598836f1619263e4c789f5067a2532a1dc9f506e2279aa1cc3dd0c0a1602674cce918ba0dc4627543780820aa410754358af2007c11c436787720d9aa19c03b197f016c03f48079072201a603ccbf067a0ccc6034cbf98360cdc65f4b2996522bdc1988b3aa86303e423e542f8032007c03f542d803a01faa15c55709d950a602d8238a84f15542ab8476a84b17242e28782a84709a41b242e784060b9aa10c48b202933a61ba837b19a1335e5e18cd706e233a2a0fc3df01f211eaa0ec70f06cd4f363ca93cca8370f7c23d47bb912e1eea4a1c98112860cf44f5541980720212a0bc3db0b7e0ffaa0ac5c104690da61dc8368a8270ee43878368a8231814051827e858f0ef41635083876e07ec1e35077a10641dc14490b2a1070a4c1429082a6b70a449ad540f858618ee31d86390b015036100808f04cd4bc6a0692f1080e4b5a3fec28f0ff9503620484052625502e5708a37015e2c32a04d09b028e416aa03c7710ece1bdaa02c0332801500e100809504cd50062c683e68ffb16342f683d10402023c01982670ffa0f9a426c89710991f4e44b87d2a7ff0d0c34153fd87a2060c9cb93a7109e1f5641c87d4a7f7012410753f9a066411c2449016a7ef15d42bb871aa6bf172c9af43a187421e5c1e553f58f160f1245ac58b11694fce40b87cca7e34f743c98782a7df0f6c2ab8400a7db0254132481791c2205a9f5c0ff08fd0c7e1d9831ea7d3166410742f7804e4d8417b832aa7cf16649f2c29b27c7010410753e18aae04dc013816103c54f7e44d87df91d21f7a9eec70b0e1216021e6c3b70f360f329edc3b707994f660ab8502a7af1c442368512a7ab20fc450c8a311414f4e01f80f3004d4f46383815f06a54f3e1dc8717279b18cc3c141b18aaa0ee438c8782835f06bc0e381b0a77315ac9dc8612a74f125407681128f6b238c3da539fa74e4e7a9e5c5eb24d54f269e08ff4a74f4e9c7fa85a527811be638787828deb1be43b486f4a78f1e543a553c5885649429e1c88111e21f5a9e0c40924a14efe3958612a77b183c9ddc56b277322ec47088a6a76f1cac2498684a76b17ac30753b38bda0a3c30753a7a74e4ec601d8080a75f03240c9819903c54eb62019250a757212445fc8d5117d4ea60ce80c8a74f017492f84030b4a49429cec72d0d091ff69ce87fca74b22ec30753a3885a49fa3d5c7ab119e1a129d0c6c9027a0caa9cfc59925012186430939d91c221129cdc0e11fe94e6600d801501014e5e2c78035092a0f9a9cac6430c7a1e0a9c9c48d01de044a9c8c1ed038a15743f388f111314e3e1eb865301de118a3e8c8c70fa14e3643088e10f7d4e2e37086e70f054e260c180b8a70f04b43569385829a4e0e36e93818fb6228c46e537f83960724163877906594df631b82c6a6f70ecc09586af06421b7441188f111ad022604d80c8810f022400980868ddb1b9437687828c2b018c11c46118c2a158430853798bd6184a9bbd11b061244b23fcc30905fa446207ac007000a1fe2079c0f501e6078a9b9c28926e51d5640b88e111950b161de82c48ea71d4c3b387548ff3195417347b38f661fe242cc7f7112e21629b4d3690ff9214647088608f431e84428537591c21ff29b9c007000617b413248b58e5a184a415c7b3105521ee3d5887a8f4b1e9445a481d8f562072429c7a510a54dc643288d510f14dbe3d78804a6db184c9b5c86126d3238445d47f391c61fca434c5990b4a167c97e42c1877a0b023d7c7af10d14d9e3f988e30ffd4d96258881a8fe323843f8481b87b20fb2400c81b11aa20029b1c89f0f9723243e54137826e04ec0135361827204d401343cb876e0f2a9afc06704710e2e1c581fb07954d7641688f111c94d6e14a828723b94d6684e80e11fed4d5e0e481d103594d560e581d303594d4e2018409203d4d463b7876702ca0d9a9a7c1f90789) (ReplayFast.packedGroup 6 0x52b2aa2c5fb04f9550e383815f105a0d52aa0c5470ea154fe06c822b058d54f623384e0aa771534096940f0abd11be23784bcaa730764197553780ee0532a9ac60304fd54ce3808738aa6300e4040552f826a0c9aa96c4512a5721c444f55298a4e07cca265527827a138a404c8c710115136a48944d0e6d549623f84c2a8b31e24a2c5523a8e20b1aa90c3df07ba1442a8fc42502de1452a5ed4bd10dd3366381870119b153469ed87690ed65342a8ec7e50319546e01f8088aa3300fc064551784d60b12a8ac3b1105a1ec41a9812505c60caaa89c4130a29534611082c703b20cb21c4c38929a154463e4884e8f4f21943d3550f80d608442e7825aa9db0ee4a76550d80724ff4013550ba89a5242a84c5c70801053e0f68109029e513aa83c4b910355416441889ca9ab223444d54d1a9aa09a41e581c703965342476c77311d9540e44095019132157a094c129024e0b9ca7fc81d0f51532e0aa94caa9fb05840b18026a9f7084412d54cb86f2532aa7cc12b029953de2af814fa90e053aa7ac7690ee21d42a79c7c9118953c63608782a9df18c422854ed8e260d9c333c6670f0553ae41f88a10abd534e0b294d2a9d300cc05b54e7818e0ab2a72c05d0101538e3018280a9c31c5c1b4541384d223b40e99412a9bf216c20754dd83d24f34a6dc3790c5d53662f0864aa9af1e24a4854d584d21d9c3b5836903a623b2a69c26929a323b4a67c77306d153360aa94cb8e060d52a64c5fb04f5531e2d0881a9077231c41d483990721402a62c85d113d530e110832d298307649be54bf84be0d52456c8ad297b220c26754bb83ee01dca5cc55f290e0532a5bc2c1058e18e413f47db878a1f6c0a654b5a6c20cb2a59c0d508a552c638c8516a95f04240a546218c42160235ac3f10d6e04cc267462f8e0605541d8852b0f1207b42a68899113620b43ef88c706aa0d4c0c5818d0e721cdc9d3808f0bda1954076860f11764dd440b88a704ca0b9c35a862f11550be6389816905f20daa476c26905891f963f288eca95b057c3838354a957170411b54a982ce1452281c7010a05529e0b887190a2952969ef818ca94716542f354a182aa06323edc7db107d527e1f8840ea93b4ff4041549b82ae1c0422b8500a93318dc16246758cea4eeaa4bc5970b7e179aa4ac59928a9524e43d884aa91721d4a4554818e021402a2cd4910e725136463889aa89721343f64807900e1fbaa11c8ab1131503e3d88898a80307ec9ed53fd80ae01640f147ad8f5a1fb29fac1c5115d4fb601b80c900ff006c03f53d98e02233a9e6c789277f14aca4853b7825a4e229d7c0890192035c16053a98c6e0b0a419c83311494e9e39b858b0e714e4601f93ae85ef0eec17b53898a9a4e429bfc3bd281d4dee8b092f48abb1e342ae534f80624e22594c33b26f5263e2c593b691ef162c9df48f587725202479c54f28b123c638593cc91df512c4c748e9877a508a473d44d1651238e1d793f491c30f44a0048db806a4ff246ac5f327d9233e2a793d8919307349bf48a3806e4ea244bc035274d223e01b80828ff30c1c3fc42e584060b92131c20104c5099e100826684cb0804132442187aa1082190c3b30641087e0ff821e843b07fc10e441d87aa107215ec3b505790ba610182e890870ebc9a743c5875e0f121f3c3d107cd11861eb846087f30f4c1fc445d87ae1172232c3d708c9117e1eb845e8a07153c28144518aa611423f3c8430fcd210642188409067210c4194829908620a23eec8430fb9071645181c48fc7228c3f14873914621ca41cc8a3111d1f6e45187da802320e40084837907220da40ac83910291f2641c87c88f7b20e43de4821907220823d6c8970f591f1e44b87c690fb225c43e4871919221c242ec8c910b9202e464880a8b23236c2c8488391b6220a42dc8db10b5231e47488e6911b23a4446482f91d220ba455c8f111551ec647887b0911723c4445488191e22202436c8f110d920b6478882c904723c441148b1918e233a44ac8c71129224e46a889290cb2354432483591aa20d2408c8d510211f0e46a87c2901f238c40748a791c2229a3cfc8e10f3d21d647088748ecb23cc3b248af91ee1d92456c8f50ec922ae47787648b2322c42c8456b915615aa454c8a90ad5229e453856a8fdf22bc2b547ed915a15aa0e2c7ed03891fae3f581c48fcf1fbc0e247b18fce0712008c7b100211eb63d680108f531ea400847a78f4e00423d1c7a300211e7e3cf801086af0ec41ab435187620d421a9c3b106a50d561d883548a0b153c28245018a9e1402266c5510999133e2a884ce88a7154c229441b87aa106a20fc3d5083d10661ea841888c70f5c23154918a9a15722acc54d0ab1156e2a6855aa8d707e4a35546584a65192a31c25528c5515e1dc945687db0f641f6548f84a650caa0ec3b9283950c61ef9430a80717cca0153eb8cda4faa9cbc3d1272d4f461d893d0a7af15549eb537d877a4df2a46c59726c90b0e1de82c28a1f1554287442987ba10a2194c3bb06510cb61dd832c865f0eec197447787be11da1b5c3b906d50d961dc836486c70ee41b1447f87be11fa23cc3df08f113962ab84e489c7155c27144e18aae1382193c3bb064d0cae1dd832a87170ee41c5440187b610021ffc3db07fd0fee1ed83fa87fb0f6c1fe447d87be11f226ec55709b9)) (q (ReplayFast.packedGroup 6 0x1742004e19812a17cc20f4e17812202da709c4d109d51d263a481a50755383e458867e9c1b111c0d44dcd874a0e9c5ba4d818cc61a92699c3b9077632ce07f866d05f505d60ba8cc0862b011ca46417586762cf207ac3b9076e05d46c080412b5e383407a93e904b20c54add8dcd06020c1c7078e1706920a14623431581ea3604020817527d209646998e130782385c17e8307061256e47078dcd1c7200b4adf831481eb05d46c095af1c1a384c1dc876f07761df41db8e2f01ea37341868301060e38e43788e0f1c2e1b541a48cb319a20ccca1e40f59c2656b407a83090782385a07ad5ad1c5e384c3b7877d1c721bc42c386d51c3208246c080411c2605d41de95a90782385c17e8e0f0caa0c5434188cb102e03d458dc333161a0b2c58d4e199c7205d46c095af1c1a384c3bb876f266e50dc70c8e33006a125418a8e0f05fa385c3a6828d0e5a31daad6c1751b0256bc70695b52b8605d46c095af1c1a384c1dc876f07761df41db8c47187a0cec62e86f106060c24ad68e0eab93110432555c39c5e05d46c095af1c1a384c3b7877d077a0edc1428e17061238e437886d515620b3464c55b587720ef41db95b4ab7705d46c095af1c1a384c1dc83bd076e34cc0a395b5965a2c5412f8b00ab5f0ee41de95a09b03384c0ba83b90ede1df41de83b71b0256bc1848e392b6a56ecae18e2f0de21b546688c9904be383469082951c65570eadd8d812b5e0c1c6e68031061238e417e8e0f1c2605d41db95b92b864cdc9f48e190076163c69993ff028e2baaae1d5bb2b5e0c1c6e68d811c260edc12c8d33028e038451755bbab6a3604ad783071b9a00c41848e3905fa383c70981752b7638bcadc83150b1638cc69082871c1956e62cc83092b7156ee6c095af060e373401883091c720bf470795c91c2556d66c095af060e373401883091c720bf47078e132b76570cada8e2f2b93161c18a8481092a3864ae3c0492b8b169440d55b5ab5e56ecae18d81060e373401883091c720bf47078e130b3256fcada8314ab87384c0ba83bb076e570662e8c3d06762c02addcd812b5e0c1c6e6803105fa383c07683091c72195470981750ede1df41db86cd0de256ecadf8683062a4ffc4688bdd0fa6096408881471a6556fe1848e390b1e162c70c84391c6556f60a38a26ab770c243b7877d0de21664adcce39060e3734adac481092a3864024881aab5f36047098175077207340ea83bb076e385cad795b5061a37340d3818116e22dcc5ba833506e6511434b8b82ab6b05d46c08e172b5e384c0e681d5076e56d46e681a703020f045ba55b59c7205d46c095af1c261dbc3be80452b7238bc37886d52b6956e60ba8d812b5e384c1db93e904b234cc1e080e114d956d6ada8b0cab5f0a5c14595aeab6b0eec1db95b398ba0ccc62155af9c663834690c3b9077a53220bace1302ea0a9470b820d040a4f94706943707720ef41db83c11a420c0c7078349190e302c1688a9c9a43385c1e08e330eee1dbc1de83b71c721d343968317993630741688ab282eb082c106820505063604ad78dcd0062384cad98e17074a0bf418482a705320e8c7078e391c6638342c581752b520c5632a80ed05660b9c40f88170fa6232c08883410d050ace19a83332b6d05d62c580ed1b0200c469083b9075a0eec1de83b72b6a05d40be95a927fe302c5fe8bef183a0d3c18a8317056a0acc39293f4a7ff195407695b905ce207c40b87d311964ffc08855b9866e0ce4adbc11128f61a0aad4c4812b5156d601883bb076e568c5b08b950f8a0cdc3e8810aab67384c6e68d81039a07541de83b706da06041e081a716c22e24ad8c2d1148956be1838e170602383c709830d07720eec1db83c12b5e56c414e8e0d069232bc19b8b2cab63385c7098e390eee1dbc1dd83b71c661d343968cc1066e2cf2ad7c3071c2e0c04707830d1c7208143bb83b90ede0edc60583491c1a0a74719874d0e5a3072ad6c3491c2d56ae2c2860eab53125440d8e18ab4f23dcad2d4f3016d568e04780b6a81b0d242f6940caa0f011ca8355a1813609e2acfc4d1283d567632e80f108c1566e2d084af07d9541e2d09506ab33011c40d55978b420fb2acac6550d0550c63319430ab270eec1de805b046556461d887031155563e3cc85e50c95199e3358666ab1b1c0c39c5517804e51c4a8b54ef81aa53baac5c7690ef2192aa96c1f7019e54b42af475b819e221444088711132114c3ad957eab1305c438c8512a89b1e24a26558782aa1c0c1a955858f121474a4855838f2255faac0c1e91132227c3d887cb02ea039aabfc1f70abd55f635b8133064153361c0825f299955ee295818c899b04b435684ccaaef07ccabb557990665242abbc55f2ada20a641488a4aaeb4d8401382ed065555ce1788366a7a7026c9e955718a4a148c688556f83da055c28f94a5a94a5242aacc33b2ab155b619d812b0d5e0c82ab5c185030e416aab4d2a32532100c9615567aace31c428f8b82aacf14742958b7caacb00ec04253ada5024eb492f5563827a1392ab0c51d15c5557e3809458aabb07cc0a6555b8d5a1b62aacc12b2aa903f60b081a681f703f407d81e2aaaf119c26e55558f1a52e60f994b8aaa71e749ed555180820322aa7c39b079155361dc816503c5552e0b28368aa93059c2118514aa8f01dca7c54ad84be) (q (ReplayFast.packedGroup 6 0x37bcb3e8de110ea12041818dd32cf637cc24d8df89bc302443df83091bc2061c05b80331bce12bc6fc567d861a0c241488de0acf713dc76b56738e620a5c9bc5645851e568ca8888e09ea359ccb228f512cf3155c34d84f0acef061408956758a8e06aa5e3c65316a24e4a5dcc4f717720fc45e347a990f61ea29f7c479284e00742bb93eeace73d44b38c76d0aae1decb21566f83e61e34a48966da8a21b72a42d48507cd59ae24e8dbeacd304b40f9878929125242b33c6832ccb1b34278566390c22382b30c5eb10f221ec432884b083e000c470565f809e1e7ab2ec72b1a19596e2f584f70831596623c9427002e15c440d5657894658dab2ac5572c611eae3d5884aaca703b40885651816e1f143e88114ac9f12946df564d89320fb2af8c28f2be12f162aa8bc51a1a147c688564ba75622d2b24c5552c13028c30284288e8f1d1c2a444cb806a58249cb44c989961324227844d27e9591e00d80c8ac8b3d44069c55709d5034606880d30f3d20ee458867c8e6b20ec39a4b438aaa2d0aa3dc5570aaa58ca5aac5570aaa0fec1fe8575003610a25a8d47b0d092d36311874a95bb2b745aa8b4d0a562d425aac51f0a4a2d525a1cb43168a147c56c56438de213c2b04d609109d5906311864a8f6f1f0c3db563f836a157ab1ec2b1043958ee07c847eac7322c445c4dbf8aae1554b1a4da59b4a36fab1bc663284d58d607c8478ac670f7c9f5563180ba0ff26d2c5570806369420483fd00ba34b2b17c7890e7958b65e28bbf8a3a2efab15c71902e20da2b14c37f06f22cb2b13c5eb2bff1634aff55618cb61c0c174455d8a9a149c33c855d28a21b62a0ec39128392b7656e956115bd589625183ecac471e6437b46f98f2a1be29f9c0ed0caa04449f982e8ac43015410e561f8ad2118a32cc6590cba0d4ab0eced7103f21f440f561b86b209fab0cc1812725585e386850eac2b1cbc5e25613812202cab08c4f32c221e643c1561189e61af4275441d812217ac20e560fa73a060446887d32725583610f87a38fe61e8ab05c87f2c131f5408856058d3e1d32b01c6c92ac54db604885eb26da1072afec26f02da0d8a408c21d05be20443fa55b586263642a46c78f078a1d266eb86d885570aac1dc83b70e9132c614f95ae98fb0ee41dd83bd196231f412f8c3e9daf03c432e84629d8352344574e9bab5e391272dc00d05d139362f686129baf210446f4dd1916223026e3c03729c9370617488210fdd36ae1bf8c508127044c3e8884b07cd014e0ff809300a600426cbc0f9024532d61dc83bb076e32bc65a837f172535ee27b8462963703b401a811127e60b9a159cb1b0602580c69982fd1b820acc7478dd71d36371c74542b39b820bf458d83030602580c69982b31b3a3ac46c38ce91c890ace1598d7b1bba361c6748dd085671dbc30487770e9a36ac1598dc71b2d0ace07a83b71b0e0acc721872d047e0f041498c5f1a73081460e42b381de194c24a803501ea0ef41db823f05120ac472682b31a7230b2726c3bb077a2fac1028c289b8f4e74afe88d09b5736ac7608d8719d239326e0c2fd0606371c76b8eab1b0e33a47304b1b86065814b048b1b1b823a9c17e8ed31b0e33a472d4d87853656ba674c3c101ea08fc1de83b7056234e4afc4b1bac062c6c6c882fd2baa361c07a83bd076e365c674823f05620f0469cc20517dd33a6aea95f91b0d2c6eaea86711a660ee43b7877d076e50dc154830105fa2c6c6e88e4d1c82390c01a849501de56d49c98111028e34e412c86f11cb21b5467455b58fa2212c9cb4b1b855219c407a83b9077a0edc58d8dd71d16125414282b1186230b461584c306e60dc461c854516dd2c6e15494372c1637747608035092a194c0778ddd01ea0eec1de82b11636350c0a395b505662c4258dc6710ede0eec3be83bd076e09643788ed10daa326458d8c82ac170aa4afc56099b3a3becaea82a91c8a0bf475896079d1e57e607a83bd076e57e2b01c0f5077a0edcb01858f0b16367477d82fd2baa0aa47588e8f2bf23912b01d6030b1a0c0cb02c0f5077a0edc6e38f7105fa57541548ed71d563984afcc2852bf1580e1818f00ac0317b430755ff87ce4eac30755fd909a4e5aafdc04f028e01f29cec48d0ca64e72afcc2b1078230b2afbc4890d0557d636a8682abe7193434155f18bda23daaf7c09109ee107aaf6c02105f557662929378ab27126c37b4d299a5200bc0158d9c9a53351c0198d2881eb03d43c0876f2bda192aa1ed43d1185353602d953081eb3534af680f508723bda07ac4392bb203d2a1ec7c72b7d3c563138d6b8f021dbc3254d4d81ea564c07a95ed287a3c546a68d6a9e2b57b407a943d0812101478a55ed81ea0eec1de8255282957ae331941aabd31654257881aabcf1cac9bc55e5866629a2af1c7310709578625584f2abbf023c0488e452b763b8aaeec3c10e5e0e12aedc5f3100e500aaecd43d1dba564c2038d46abaf0cec1a08c3c9a9b100c2048d4c9c670ee41dd83bd04f638cc13c55d5853a3482ac9c2532b25574e5eb82d317b957464388884ab9f1e942eb55cd825a556cae5d3810295570e4588682ab7f023c05955bb87720ef4adcc60501460a02ad6c887115d56a62f9841ca91b154c06a81c4945728ac19a8a2ea87b0eec1de8e398b96019c11d4e338aea006c11d4e2f89a2) (ReplayFast.packedGroup 6 0x59fe19a833316a558b63c6955a9ccb3cccb248e64aa0719541734e1f8f1a07cca8184cc9773160c0e781d70b9e387cb1696572cfe36d479b8131020610dc0d485cf02623d2c0c185570aaa10ac5dc8f24acff10ecb164d7b81de35eab16ce1f143e160ab0fc87508c14faeacc8e529c3f389c2e787af0206387cb4a800f0b063bb4b4193ea8f731ee43e881109c6f58b45e04e27895e034a711c88111ad36163c6956e801f160cb3f85cf001e04c421d8d84801f160c007967e9c2313dcb0f95ee801f5a2c7138e111c565a1cb4e84af095238f471685870ca610ec6c2842b0872388c71b85eb001d5a760698e2aad1738ac2c187ed2cff100c70e53eb880e352a70fc4030b05384670f85cf27d61204b3f8e111de159fe24084951c223d729f5d67f0902040c2c1877f03ba075c3bd96371c4e168c9f584071ab559fe70f8481091659fab41c5a308aa1dfc0ee81d70ef64fae01d805b04a60c0c107832b020250d4a8b82329c3f4fac2408571284e168421b8e1ea7d712041f693eaace30cac1e588e6a7d7160c240840701a6358a70fce1f1ece123479d4e1f8926121c7a24e15890e3cda708c76d0aae1dec37884ec8b571204ae345839c2216242d580490b06206c70885872d061624b4585aa9c23387cb3885cf0f5e38440a38e149c235a74b4f83d92d425a0c9f584810b9e1ebc7088e1f2ce200b408887d311a21a0c36a8e14ad435a7cb4e968b895e5a2ab4fce1f2ce210242d553ef8aae15549f7569d8aae13acb4545ab8aae16aab4ac49b2c6d384607780ed2d3a5a543368e10ad3b155c2aa80e901de11fcb4a569b8342546270fd6551c3d4fae2ab85550ca61954b4a93eb1c21387ea478e1ead2f12343414e118aae39d4a398e10ad0f5a1c2d685af2d155a562ab8e2728e63c2ab43c76d0aae1dec2e796430aae13c4b3ec69b09d559c62ab8d5128e634da70ac5571d2a51cc70a566584020a1415888d4acb3026c13e5639878225fa729cf51026235fcb2c843b1bcd393e6f996331ba5369634196390bad287e2018ef0915b3dd47b387311db520ee79784f71e811ebe45681310882369421c8da088b303c432e8dc0826304c421784588e43061c05b44599ea2116409896590856379a22cc459026210b42158f510b0a59243d787211cae39241e88e532cd6393c2419405109622c441d86530cf920eeb24830d1cc919f6395867c8e4310ac7a896650e421934b1d969b2d2d1c86b3287af08563d442c287750eda1dec186874b0dde1c8450f883b2d0d287eb4e8f4a8e4317b414782010b0a1c8477a8f050e56287c9dc5665851e08042158f510b0a5924b35969b2cca5a5477683d72cfa22ecb3856959ea210acb35969b2cca1614b4a969d061a3d1432e83011d115996b328f50ad3b00cc1e885ed051e080445488a727721f0c42295a30a5a5012b4dc5ed04021614b4d83d12d325a1c79d84890ca6512ca02569b8bda0a3c10085851dda1c84b4e8ef48f5f10ac3d7969aad3b0f5c395865327715a6eb2496971ca63bc47a5969987a2123caf893ab28095a5e1868f5cad2b0c347b356938562204222ccf51026238245aa8f1908063d5c22c8efeacb359642018deaacfb17b4453865d0ca639cc1828f04ace33bfcb008e48915b1dfc3b6864a826304c445696712cfa3d5cb46c4ad01a559f621e8130acf70f9ca8880b6ace31dfc3b686090c9559962d785ad061a5a0ab2ec71d0a9137862fd827e9a4b12846df48ad826222b421b8de708063d4222dc79f08b6229a456c1311ea237acb2a8d31086e10246f341319ea237840988dff1bde22b46f38d251bd65966b2a84091a6134962018de6942b285468548ad9c163d444568df8942b343c28f8bc2915b161c3f68df30ca6121450a8deb0b5a22b250ac55707f6169c456c00f087217ac70447ed8aae155424c965889f7005c40d41319bc259f427d87ed115a1164b278f510eda1dec377854b0aaa34947ae8f3709ee2854b328130915b59f46f084fb0fda593c7a888ad2cba3d742c38f370ca612047a885d1001e59962f584391ead59767ae87750eda155479b848509ee10e43a5965d1ead57ceb468f5c915b1b342ab84b109d11fb679284598962034a1fbc45907ee1e7a27dcde12ce213ea3d7c5572cc9003e27b83d52bde219c3d7887b0fda003c23147218aae16bc2d685ab9c3a51cc7704131890a13dc329858707aa57bc43387af116221ec3f6867d08ba118c2d485ab0b5a1c84393813111591ea61ea967b01e21ea227dd5f31de113e627d84f927e957ce3bd8de10eda1bbcb3e8f511eba57ccb46c6d51d415a2e2ab8e2b28e63c3a41dc0330b1215542b385af0b5a5a0cb45848f09760f9c6858d0f1096147441d568b806636fc2409484ad07155c71e94731e3957ceaf98f5cac77155c2aa963aabe700cc2c48555091e0f9c42588b12be612ec6858d0f0a3a1a1aaf9c48f0b12155c2aa80f92be611fab3ed67d1e7659ac7a5567d9bc25a0c7a88f672d1a5a2c77a858709020f9c42387a52d261b34b3e8ef52d0e175c201823d1e260174a0c56939bc25a0cb45845509765a462ab84f0ad1f5954789568d80663bd4b45c4b11e955a261808e7ead0f155c2d785ad2d0b38b4a398f12acfb10246b44de19bc20c34b3e568381a63d2ab40c4832cff034c778567d81a637e26f0c30d1bfe)))) (q (q (ReplayFast.packedGroup 6 0x574c16c82cd17dd06de31b81b72f4e5d241f482c914522a2c1a1807b0baa18dcbd38a8b0c3e5e9454697a3147e2a243c3838103ce5b4c29595552cda226c0dd875f0fbe516414a957a87d306dcba48a2514b218dc52897a714c65e8c51d862b0c3e5e94bd08a610a561e1c06a81e72da60fa444c96c72ab220b41f8979887d31e1c1c080d503ce5b4c29583e9113a2264b63814711b220b41f8840701725e66a668a5d14a62954bc2c2eb27415d26bd181b70c6e0b3416b8ae717e22d6c0f78077019e02bc07387cb113e18dcbd18b5b0c3e5e94bd096d317e921a609e832e87d31e2429597492d8e0a54202840710d106de31b97a72f325e8c043862b0c3e5e94bd5979b2f2e5e541a181b714de299c06a971d2f3e079cbc28a730f0e14ac0a796c714e255641f797a914d106de1a186370c3e5e94bca97a32f2e0b4403a8c2f2f3e18ac0db8c33019e1e1c0f387790a565d5ca9696c7014e104c1f783e8af4f177cbd343e9a972053c0928c3109c613941f4849708955eae5f497a316b225b44b5876b17ca5b4c1e4836d070e18bc5ed57a9ac06549c24b8ff6af4f1a64bc357a587365812bd1c39921055e865fc82cd14c95e7e53b82d118695e760f387870a56542cb17579b944e0b4457d579997ce29e41688c36af2f28f41688b6eaf2b29ec1688c38ae1f5c3ca5b579382561f6446c814d049e02e2bc8c0752ab15e3e639833b1881300e095812d18055e360f981ef14c15e2e9ef9490af134f7cb4157878ed61de437854bda97a114a442c12b2ee521c60969772836f0fc4bbb9785110a06dc4388452af0b04b4bbb93c3a7860532bc1c52b06fe4f52bc0c12b29715dde0969776aeff0baca0e577d82560c7abbdc2e3063d52860f6837529415de63c69576aeef0fc49a9c6ad099d4bc60e08452827f4bc49a940f381e604fabbac6af06761b72bb9c79129714e16357812b27094e069c0814caee31cc4396928aaedf13cc23384f0aedb30b41a08afaaed7131c2785367856258849b388d4aed316e41fc576782e205a423e57658f1a5d8e0a693810db15d8609e832caebf3dec83d84072101433620290ccaebb43b47c7840721995d6e3c69756aeb3412497e8405263d5d5e0fb855f26c74d8c07356218b725882baac38704f55d4e4118320aea307aca8ec37f11c54c560ab951d2a6506ce81f92f3080a4c520c7c18f03660642ba7c62f2da55d361f784e2ae9706ec0c557498a565b4c9ef8190ae8f13cc278849709c95d1614491ce8fb71e3c3ed574385fa0caaba0d0a3052a4a42b9fd6f1052a5cf67bf909f0812424ab9dd73b1ff2090c7d8573b849e09048c756f1ade24a32b9cc5d51ff11f6e0f887da832f02640cb57378d5e5cd63c6966cae67019c11b53838d5e4e0caa3570f81ae5c3ab98c1f12e5f0f146eb86dcae5b1abc2ae5353a07a4d4c80a435d83a60d741605025a04a412c201901c89af019426b8400ae5714ac3179490ae531e1cb93c6af02564fd2b92c05b00b20cbab91c78d2e4307cc2af56478026591a0cbc19701914eae9d588e0ae3f5444a02571d80ee01ec527571b949e01ec51354dfa9be21bab8cc33515f95c5eb8b8bdea98b53142af435d86ba0284a5b571787e22f8aa75c1f129d55c5619d834317b15c4e0fc966cae2307b4b36570f81360b02b86c1a509895c2ea44855eae130fc4267570783f253aa96ec40708124b729ead46b27aa210aa75c79129d6210ab82cffb01c24282b81c6d526895c0601080c8adff15043a5566dacda157ab7ec221065902e635786dc816b02e400180b4a897512c9cb56fb80ba505ab7cd4510abd5bde0b28366adeb0d0c58056f394f60dcc53556f1a4ae10247fd56ef97ba2fa41b98bdaaddb02443d456eb825a52e2b74c05d07fd5b9e32a80ed05d15b960199626adc730741c08b60adc306145b656df8812430ab6ec113001a02dab6dc0ed2a055b6651e8a6b06f229eab02c7730ed6581222cc3d708b11ea610187a8978f12345e355db87aa576aa7bc1f329ed54ee0f9953a85ef15fc17b55f58b0e57d2b4ac51b2d2959ce2c696728cfb162c33e55fb848a57ea2aec7870ab9583e2c5960eaabf1474aaf557b83da55eaa94c7892a51551e0f79546ad4f07b4b53569d8a3e5a726bdc4871af51be61dc86f8ac3300c4b0c56d780660f9ab6ac58d26f137361cd8dcca81b0a34a0655718a3e55c2a69c39329a5526e291949aada30a3cb6856cd84ae5b32b57c1392d5d558e3649562ac4b1684b12558786f2561aacfc49d2b3d552629e9548ada707b49e6540587a2501246ac20111a9210e3c88842ad8700ecb61543182061eba253c4a728615b4604785ed04c95b3ea5b8278aa4f1b24a9356cd8b2a1baca2a45bb8b7616f43c156c58a725b1218fc6af063d5b2e2cc825aad93026c04b82c4ad8f5244a958452ad8b119cb6056c384b24fa2b60c1670a255afe01e8080ad7b01ec19b955cad771de43b9866f28a55ad638896b4ad7301941fe56b783a207240d456b582ce11cc29e8512ad67170c1ff56b180c2078ab57c22706595ab62d7821cad570e8c9f456a983e2052aab1d563027a126c27156a78a3e52424a3c9470b015a964498878ad47026c13f56a18ed61dcc3a5569f98ce19e4639569d82ae5a0ab4ac8f329aa156ab45c1ed03155a0e0f6818c81a3033c06887bf0165) (ReplayFast.packedGroup 6 0x1bfa619ca7317c60b446194c3b82561abcae54a6f836e514a4d9c5470c465a824d8c13d2fd126be1b997c4934f0cac1948139046d26960b2838f189523ee625836502da09f2270c7730ed61382317c52b2f262274a4844e18c465bfa0bbc637036e18bc1f497a5132a265c2708a6d068205dc53482f583e6574ca28950e82ef299c53780d50682243ca2983b50ee61dac3bc970706da05dc51e82f52de65fa417786910e9e519c09e81352d76151423c4177868205dc09297e889c318dc3178995132e5e940f983e92ba6227446c84e12aee23eca8782d31879138631b89972f4a07ccbd595d311321e34315952d0826033c2a681b70ee61de44d28341185a26841da94532fd204940e8813d0f62315c70f845509fe13824d2c7790c6e265cbd281f32ba62274412878d036e1dcc4d282d32e0e264cbd68c3906da514cbf482ef0d22049418781032e1526963bc81f32ba6227446c87731342514cbf482ef027a315c70f962d08aa5fda4cbd7a7144d2656bed8c5c82ef1e340f9854d2ba65c1cb85889902ee1ec247dc1f32ba622743ec954718510bd6319877302ca552c1b3827d05ea269a317c637036e1dac47d89b3136229e463981f727b60f240fd836d170260341cd8c4f18ee18bcba448fb8c6e06dc3b5862b0ef223ec53b8c35135e2c2c0f783b528a631842a993db079207240fd8b7f301a0e6c6268c7502aa1e1c38197e9188204ac3578ec091f718dc0db876b0f1a4f6c1e481e503f60db447d8935126e2b34c06839b15fe5cac58748fb8ed60f241b693db03f607943c6854d0c6e06dc3bc88fb14ce28f41da980d073629bc5358a7b01aa0554381852b29224e2444c812b2a2a29a247dc9a50ed60f241b693db03f607240f28637036e5a7c19d88fb16e226544cb980d073630ecc098c4491f70db43bc832b302a0e1c1779453079e23ec4a9899b302718bcae9569f8ed64f6c0f281fb039206dc3bc969f3026254ca2995d3113a2364a8797e916e1604e3b583c927b607940e4854d0c6e06dcc099815070e0e6c6288c39188a0ec40aa80cd0256503cae958158ef20cac1cd82ef136e514ac09c78d0ed60f249ed81e506da072431b81b70a56524444e889911b220b4c09980d2a1e265cc0a550f8f1a543ac0acc3b132a18bac09c77906560b8cac3838713360bbca29569f8ed64f6c0fd81c90c6e06dc3bc97972aaa5a7cbcad7e928a55a7e0db8637301a1dcc3b595552d3e514cbca86930736188c3a6580d8ed60e1c625974f838e0f2ab4fc78d03e614aca48889d2e9e2f6c1bc969eae9f0b44bc98c28ad3f25ac5ed896d0c5d55564c982d112dd312e319877306ce0da4179827d134f008ca2949a58ed650043b593db079207941b689a5161a31a46398b8102120e1caaa49a58ed60f241b693db03ca26945858c6716fe04241c3839b189a31d40aa87030f0e5a7c3f2c52d0fc926963b583c906da1e344d28935126e2c14566944f070e0e6c57f862f161d26963b583c906da0efc4d28b791b9a0e1c5c18b730cf260324d2c78d0ed60f241b693db039207943bc89a50a520424a27945d2e96227444d81bb02aa0cec3ec87df0292063c0708a6914d60bac19549a586da26944d383870736312cba78c6aafab5f54618579baf362b92aa0c7730ed65502c08d4872921603e0f9855cb01b1c0ca94580b82ca0e3c1758366b013150c0d758078bfe5962c02d4510db55d2e0f39491113a226c3ec87df2e96052aa80c69b0de51d6609680cf07e21d6c22984cf10da1d64a80580385e60d9ac00c7870cf21b62bffc5290212156ca43814888db11b4b6057fd82ca507209dc4e702755fee3b9877908d21a4c33757f987be0f6c4d5960313315fd611097f4afef19c433757f585de0ca2270c51718b113764d08580827711a427084dd02760ffaad9c3df07b61372abbd5d72b6553461ef866d0b012326a6882211191543eabb95592a1e02e2bf9c9390b015fc64da8580afdf268c2c057ed935e1602bf5c9a90b015fa6177832aafcf0cd405c57e58ed61de434686f0a91307cc0849489289d5f8e0968e1f2ab61234b8557e18e0e057c28054bd819e52f236fc13709c51b6e36f87590db55f7e4878580afbb0e1c1e457db94f20b4c61b57a5af4a29dabecd7b3059a325aaedd5db05795f5ebeb82d705922a2abebcbf7059a298abcfd79f17c95c463c69710af2f5e5c5ac57d594e20b445f05795af2a2fa2bc4d7890ab5516e0f6852928b55f4e0e884e4afa304acb5e57cf8fbe5a2abe6c0d5297b04cca5e47e58e6e1f940c557cb86fa5c1abe4c37d0682238aa85d50b2b195f1e1be97c5868253aaa5ec3f10d6e52f2bddc4f12f7613cabe1c4552c055f060958dc18f1252e237fc6ff042e3702bdfc49909c95ef62ea8410af77119cb0157b982aa5c9abdbc15502564e22bdac1f30aba19e43af9528af672abcbd8c2cb15115ebe51482cb145d5eb6616834129d60db41b9837f18562dbc0b2836705c60bacbbe8c288a7f14fca5457ab98a60b4c61757a998720b4c62f57a795f60b4c58057a598b65e661698c34ab97572c36c41b7841206daba4d5d318ee5b4c5c055d38f1a157aaaacc69189e14a40aa945ba8b6156a0dbc637036e0fa61f495552ba60b541648a80aba729b41678a66aaab0fa45278a510596295a1f4c3e905ae0b6c1688c2c87d3)) (q (ReplayFast.packedGroup 6 0x4bc696192990812401a8fec5c307f5470e5db851f19e93256988933b080e40ea617c3a50d22510236fd5b30dbd2e362d7919e953f2ce40f38bb28d3b1a74b504a87a5f64d24201931c94df4c6420292f690df1ab41f8845310de21b444188992c7e5c224d8d0e5050e47f2030c06107fd133e35683f125e2133a4d2c5ff04f9245e17e836a91f70baca0e883183a20caa3f1c4091f111b46010812289c3442488686d521f90bd633c870306ee54a20c7c63702761dac0c781912a9e0bd40c7813b059a18dc0c88a392f46288c51a818f02760bd41668a370f0e06dc31b819108da6034516446d8a5653343688831052a1f8ca5042f58c6e063c58c81b7027628a40c8876b2a9e2c7417a97a3159d0bd6057852b2da6226c3ef94a1301a2c4a0c8d7af059a0b6458a418f89c218dc0c782f502760644166846d2f46292a236c4e10c6e063c17a813b03220b342368aca8da30e04a66935d2b1911b609d81b7059a2b1cb698899105a5334c068aa2832318dc270818f05ea2a2c31b81b7195a04ec65481912f462e3a0c8c0af0a565b4c44d980d0fbe5284645418f827624540c882cd05962abc0db813b059a0b2c48d945315660ed43b981f3031e29149ad846d1552149c33c944d0e06269454e446d8ee604ec0db891b28a64d6c3c38aa70aa618ac2a1846d155a1c0428e944d2922226444d88ab118e269436895332a565d120c7c1f30f0e0b2c16683810a56524444c889b105a1f7c46394cd171a2a7455691c31552042433c818f052a58ba0c8c13b122a06dc3b9819112222a04546945306fa2a241a097832f6a4f5451f8a830a3a11b4543419182760b6464b813b122a18ac09d82d9191e326c3c3957f1132226c3ef952d082606dc4df94530aa61dcc3bc81911712269464395910d5a1abc64989b118f506460f78381015e14acabd956f0322054464a81090a2a14d464844e18c6e04ec0db950f122a138448b82d9137e514cbec878d2afe226c3ef869111f6321c31189b32d422e2428c80af2941245e270813b0c6e543c48a81b70ee61dac4888a8128a60d04bd9869111f629fc1b7951489c304ec31b950f122a0b3416584e1155d1a2e00d83fe89c306dc09d82cb059a246ca29869111f62a7427089b3148913860aa83750d1613845544915922a2a2c16c8c98922b0b341658ab08dff0714418835085eb543c17a86370dfe04ec16683b5036e1dac31587791592249455a878728a6154ca00980d14924f6c55081c9299a1c0cbf4882f152e1abc3b246ff82760bd416682c9036e1bfc3b594010ef228ec484945327b60724bf484dd14811bfe17a86370f1a07cc09d82cd036e1dacc0686ff06764f6c0e4891515362a3c2959579299924563bc97e90656514c171892b1232561c29595788dff06dcc06878d02760b341da876b0c5629bcb5e86ff157e24ac55b8aa51536514c06a815502564f6c64e9389038e30bc56246ff8f1a07cc2a683b50a56524444e8899104a236441694cd122a245c5478a9f0d5e5df406a88ab0db2196c33b86fea38705c48e14c9d8a3e055c9c44c898a6a56225c6c52b0f1a361414a95328c5f0f7cac48a1885eb1dacaa78637036e1dac3bc82f506764f6c0e481fb0c5e2e144aa97948c5f1dac1e4836d27b607240e381e5027606dc3178c8114fa32143c680af301a5bfc0aa8c788c5f18cc1b687810ee61dfc3b5877906560cb4a1294d12fd2514c1ee89110a2e02bc4e28d85138d0bd631b813b2d7a18bc17a97a317190bd6bd18b8505ea5a7a5f8c51d18fd18beb5e813b036e1dac31581e7301a18bc5448cab193a320464487870e06154c06783b32f7118be0f3854d0f1a18bc1e4836d17e22a3453e8a7f0a561c0c1d986af284652425f8c78d03ce02bc5f881552dfe0bd464256ff8a565e2cabd4bf185ea31e2317c78d03ce2fc45288a8d0c5e29f25f8c2d717f22fc45f58bed0a56033c1d997b6ad7b1dac3bc93db07920724ba1569f947e0b5c5ad4a6f8f1a29baa95c5ff04f5543e3b5954e94df07cc2948a6f0212513ca448291113606ec3ef8188a8bb006c06c94b6a6b70ddc4408a9ca38714d49eb507780820222619cc3305260a148e94c33a3860a249234c2f8a324f5a5ebd35b20ed22061c7888094df52240dd868a91030bccb7b446d8a7211b2345c10928b9137619d82f482ef250419d89ce827706dc0bb813b0d161794bf284dc8eb3555461e44dd8c6a18cc0db950f09b91a2e2f286350c661dac3158779079a5e1c0f286f714de1a2c27397f32fbe5fb4bf78759110129be3b583c906da0f340fd97e52fd65fb4bf997df0b0254ac4a948819356514a09dc6372f3e29bc31b979b0c6a05dc31587792dfe5a7c095972b2faa04ec6198bd70d6e5af419b87d71046220419086b5042630bab95c6372d3e04ac0f983e90ed65c74bff94012f2d5bfe31b8a6f0c6a1de417789a697bf0fc45ef855eade70c0c378552b8a5204240f780770ab65ffc44d81bb2f9d2f7ea9594b297af2f5cbe68bdead3f30a45ec82d114d1555661482d314d154569ea85191699375e0f5837f11c6375cc0048fb872223eaa87c6350c6618dc0db97df28a6519e16989929863315461882d314e1312ebd48a7a91f718cc3b982f311f529be0db86330c6a5f7c31b955514dd1bfe357812b076a1e1c0f388230f6222acab6831f02a6) (q (ReplayFast.packedGroup 6 0x631ec5d98af3179631600e8122b173154c2a798b8b18736b46be8da32b3e36cac5ec54f0a9a62f2c60c54f0aa2194c22e56a58a9e1544329848531825a9422e58c18a9e153439584850a5d62fe04d8026a927153c2a884890ca6524c47058bd8e5614baa49d49308b962ee2a9854f0bd61062c5cc091083562de9b898b2b16b060c29858b38a9e1544077845eb163106cc57c851112162b632e82e6b0df151cc3758ab8f2e0f22c54c29d2a89629e2f5841e900f0804403462187761afc3c1461b8c361882c51c067314562961d38752ad7f177c2ec8580a3bf1af43784fcba3be478c2038fcaa17f439c864840708063e2cb5f90beb147172c1ff58a187be11aca38589f86be54d2c4cc63726fa6264161589d8aea15bc2f3589b8036035c11c937c977b0fc45de46658cd219943c152eb8d821e0c33484e4a297452c97c848725d5625ec4b80b2b133035c13f5897901e1f02c4ad4170b7e0184033937cb127170411c58918cc2197c3c1588f83d20e04057818cb11b19540789503103e118208fc7010a421cca08cc119023e51c2c45c117023a51c2750c37f302d3a7e7508e9f03c5622635d86b90b01621e3cd9400b10b1e64a3a86b90d121bc2377c6bd09ce1bbac41d613271a10729a9c12d26a554de0f79536816b1844a7980b4b103163c44b865516a161fe1c7954ab0fb15d42bd847d003a0ffac3dc5f9085161e62e38782ae574bd4b959040af175e2c9335877a8e647f4163587587ba0f642255297a52e4aec2049004b0e715dc0305871898a12f4349847eb0df0ea43148752b0db07a41c080af262961ae3b987670c9561a635098678a821d4ac32c0c7035d618e1d28752a8c3040ca3058618bbe17649ee4bb98bb617849ee411597723d42087c115000a043ac2fd55303964df2c2ed343080e4c5ac2dc37316bd5fd65d58ccb06f2338aa94cb61183a0de46054cdb99b654a25d8c5290a362ec2afdc02d2bf54e762c5939cac1f00c4b074cf98f1a33e2617c709185d553e3cb954eafd31b0cbf4577d8d865fd2bb0c33b2ef952ce31894b291031c4c440453f8e1a14fab99c6c92ec155262e5973289f31c54aa444c98a9e13e222dc3d708b503462a984c8811b023406843f787a60fda094c12b0251616684f90950806424ac2bc4e509e161563c69490b0a7005ca1658518076610a5d6cce7175a147c672584f87ce6136297984b91262122c24c48d2175611e5f68b5b06e22fbac22d339091645cac21c59f041d61061d29440b07f0cfc5a94c0d82ae055460645c58b8a08d2403c5f3100e23529e4d3c9250160f65fd837116b9515e1759456a39317ac2f691c8b07715a433f583997ba2f9c19a8bd8b06f2f74572834117cd2ece5ec8be515ca55645f34ba5974a2ecac1ac1f930692da660c81eb16d160d60f68b60829b01ec0a6583397ba5c1c5f25831891e0f9a7c2cf8508063e32990c409080a4c82c17c6a10d2e13caad4c0952b5153461a48b728f5b01543d65189848246448799183230e53448c4582da23a44b42449122b0570cfc19c8c3c9b2f12746cb5829b0521254245927cb0534964246924eb04f194c32a8fdeb04b60947cd8fa109123eaac12d825092a122c81c5825a03a12348095823916260863298684b03f1224b13581dac0613c2348c69f0d2158163b9876b0e9a5814348c69128a54cc6979934509124cc2c0dc6530cfd03fe33680fe999f4b3c204929e9767333c5d958018bca605254fd801153d57f60f695fc999f333c1ba8c5aae33081c013567faaee5c645864cdd89e6331ebdf84f0953f4d7454f4b27acfe331c1a08b2682ef05dc66e5819a2c612248a3581782ae147cb45557b89e204fa0bbd57b068205da626c40521952e966268ba506de2dfac0ac76b0ef2604e34b86f0989b0dec1b88c4cb01b12b42795801a6ba07c40f58ade99b7336c1b9837f1749336e66d837117a55fde279846b09e10e4e134816507260da2bf7c0f90cdd20ceb698833299555e64208842998f59fc66348118b72204266ed57912992e9e66e837306fe2e9a66ecbd506e23372bf5cffd01c2428ab7cc78d2df258b2befca4315655f5620290bcaf9f19e4293944caf7313944f757b782ae54eabdac055043d05060a087b0a70304b49c0955aaf6704840d757af824260229dfc787277d5eb62a886ad27e9290e5218a4506f22a72bd5c925138e0b4c4f94cf98f1e33e2521c37306fe290abd4c51d17615e7e0fc855eaf37231c3995797887e1d429b1d36329215d263b98c2f0c4a5d24a2957958f1a1ab4b3640ff81fe11f2bc5cffd080a4962bb4c397079120c6175883106cd543e35783352a1d5d261d29604ae8b0154bb44a99806e0202515ca9914565cde1a0833b15212a665588a3706662a62b63c7892d8d5cc60fb9734ae271e3cb89572f83ee5cda0e0c78d00ee52ec0e09756ae57101498b506da0da0ac483f56bda00e0384856569fa18e101c870563fa7b60724196562f95aa0cd456855fd82aa5e2258fcb2d066a2c7aabdc177066a24f267cc78719f155e64fa833313b1204602a8810aa1714aca85552d871a0bacafe54c5a98a103aa94cbb3199e0de467c5515840a063aa87c78f2e5d5346017848b2c4d5336015802d20b5508e3c79730a6bb07e40f681f315a94d6eb579574a5f74bbc81d8405262146b68d682b123f5) (ReplayFast.packedGroup 6 0x17762ee85e30b0103ce07981e29d1f0cec65b8679198139be75195c09c8b16342c4858f2699378e98b92d69b3b1afc1954d4785da0c9a641c77306cd2beea29864a8f471e8c10e4215842a1e7a253c0f507720eec5af82131725085e07a83b907760ef474d82171c8a3b3c2538d9d056639bc1528c831d61129e07a84a7042e391457d8efb1d9e5b443ff87f301ea588476e82171c8a2bec77d8ecf2da24dd445d8e9b0bda0a0cad58ef72df6085c7228afb1df63b3cb6888050f8e577c0538e9b0506351c6948d3981c202ca10bce9b15f63bec3bb876f077a3ca410b8d3905323ac46f1830d1e021d34396820517f1378e1b683b9039a07541de83b7034e0814c234d3981ea129e11f8e8e842f03d41dd83b7042e0b4416782131521085e57d8efb1e523674aef8e9b05061ddc3b783b7042e0b4c0708d4705323ac425388c30f8e3b8c6f1830d1e021d343968d389dc700c40c080b6894f2bec77d8f291d360a0c1de83b92b723b8c2f582991d6207340ea83b7116a56ac3088f011dee1c741868259034e54a210bcafb1df63ca46ce8e9b05323ac425382171cdd129e1dc83bb19660c0c1808ee91e02583c6f14217894e3a6c14c8eb1077a0ee4adc8ee315f63bec2f583d5050603d40ff87770ede0eec7a5830d1e021d3432a872d2772081410b8c089e970ef41dc95b91dc62bec77d8f291b3a17ac74d82831bc600c479dd6130f92231430744a79d360a647588f291b3a2bec77d81cd03aa0edc2c585851e023bdc1818e6f094e09641868de3034e3a3c0c083c116c1129e1de83b92b723b8c57d8efb1e523674aef83d51d360a0c07a81ff1a8e34a402796130f7e21443cf98a701e203b427a8ee9094e378a794c29b1d372bec77d8f29052a0a2474d8d9c9e533a3c7a58afb1e521e04ac78f3a9e9703d41dc83bb077a0edc6168c3d1d9e0c4c13d82791cde15ecaf64f3b87760ef4bed83352aa93ca61de83b707d12bee57d8f291a42581c7224f2995f60db40e681d5077a0edc14e82a91c8a3b3c6ce8f291cde0c046f181a703022e241e08e8e9e5303d41dc83bb077a320e1a48c7906263a3a57dceb1054e320c6a38eb11e523b3c72280f507760ef457d8287056639bc1838de31d1e051c1898b1095f70eec1de8eb11e523b3c61483b715f630b2641ceb119063bd615396c295f73a3c1998afa99073ac41538eb11e523b3c72280f507760ef4641828718523a3c17e8ef499070acc7378ef701ea1dbc1dd877d077a0c2474786f11e020c4c36a8c829e530a846904ef5862639ba767c0f505623912751c3bf2cfd39fe37594a29c5b07c40fa8a3491af18c4be641b58f1a175419c8213017259b446b81b52ea536e602293e89ad338b477a8db91ea263c4b478d689caf0a74c2142018402023c3cf4dff8dd613a26dcce2d1dea571479d8ea31e5259242188e571b72023c2178f630b1a501414785ed1cfe21246ff88bf061a0c1c3098f670e5a3b3a751ce2d1dea3cecae285572c9636e40488e7f1bfe0c347b3858f31de5b5c42588b10d061b342788f4a9cff3cec1e898ed2cd63d9c2c798ef272e2114427884b102e1f54458811102261a0c0c08ecf05fa39fc751833b2a0559aec768303061239fc76782030302044c3e687cf0f3e1f0cb4280b71ad2593e14196c29e771204b358f67061a58dc6ff848b1e75592e7168ef52c9e37fcb2596890902122cb1b8f3aad1357147168ef531e638b477a96c305060aa4b138f62ac9757147168ef52c960a94b6198f2ac9738b4b258ef4ac9f57147168ef5061a0c1cb25cf671d9e163cb3584411ec617ac149964b07cd57167168ef5005e35a4789c259010d38b621d842b087236e47948f6307aa02442f598f71ea238b40188dff062a3d2a716c0491c5a3d9caf48f4a9c5b63d4789858b31de571471685b90f5a63b46ff964f1e7603c4b4455c58b160124ae284810b4a0954a2a820f0d9a0a0c3418dd10c1d63de21c8f6308563ca42f5843b1b7202441ea80490b9e5a1c2c287af31da00c4c7b8d692caa3c4cc7c8f6731de1eb471698fb84a632fa3d6c1ff0f5963e6acd8f4ab1ef10ec6dc85cf0f5e00c4c7684391ec61614b43842b1e5217ac04883d50aae1554b4284071e26160c0ff83fb07fa00442bb801d0fde11fcc778f3b1ece19741818e7eb1eb155cc6f58f3b1e235a2b47c4032d1d59ae24a84891e9637fcb358f3aad0b155c02780512d0963c62ab8409080a3d44c6f8f12a8ff1224b6b947f304163b607780ed31d963be32a865331db39fca3d8f3ab1d710e43255317a62e122498558e98ca6118ac73c79d0c95639629581ed289923ce29088f2b1c707249ed54a583da5292c70c2ff2741637e2df83fab1ab198c25186a49d9b14ec680416f82de63521cec39d078d377e7668eb30922377ac6ec30906060d9a592d8dd06820cd459258dd966e0cec65d4dd7866a375ac6dc6610cc65b020b8c1710e320d9ac6cc8bb2c01635e77e959b1ae163560b58026a7070cec9c154b182e252c2c69c53b0a1d1c4638887150b012d363ca8b4cb1a3120427946d1802a1b42360c5bd0d821602023c047094a206ac67c48f1e91633601c94e4b197060c43398c3912a14c2021c043103538be43e88d08be736b4c618da31a5615dc71744218aa6153c04a85f3084138be7178db2b19317acc5d936b0c15))))) (q (q (q (ReplayFast.packedGroup 6 0x177cc4443f78472505402f82c4869f0ac43d142e584420b1a0c6c15506f20632155c5252629098e19994f883bf0ac4b68415983be39e40ac83011be905661318ec702b23d1c0ef8e791a663cd43bb876f039a07540818185090e06ac1818f590e9e12fcb0a4215840a39ba0acc159086e085a0efc159042e03d40ed877703be1dbc0e681d507761df41db82631d8e08541868f591d3e1bcc18982ab088a110c6d88f530e9a0a5c3968cc9188a330419f820518110aae07a81cd03aa076c0ef82151d3e0c4c3be876f061a1bcc7ac82631d8e1ddc1dd83b71e8e1d3c3978cc919820d04595421584c63b1c07a81ff0eee0ee43b781cd03aa0eec1de8df501da0aac7a381ab030a0b9472895b92baa361c7908f530ea236c41ea8091052e1cc4018828b173a2e4410a87be85cb03d41dc83bd05c90aae0ac8217088a0aaa172c34905622e1a155cdf504c63b1c6d88181039a07540d38159042e03d40ed83b903be0eec1db8e9f08860c4c5688f53172a0cf414b983d040a2dc2145c0910e41098e0ac821703b6077c3b781cd03aa0eec3be83b706123a7c37988e7040a39bc1318db11962394414484471ea5098e1438e511a420a547a9415983b6077c3b781cd03aa0eec3be83b702b23d4caea8e5104c60a2c15383091d3e1bcc1438e6e85170b9473c82ab1bea098c05381591ea6575472883b9039a07541de8ec7034e0a2c0c0834916e62e1c10284a685cb0aac6fa8263014e05647a995d51ca20f840ed83b903be1dbc0e681d507761df41db83031a660bf47ac84c122c23a7c3798ec7034e239c66b828b03020814aeb962e855705647a995d51ca20c1c76381db03be07340ea8ce91d3d098e0ac8f532baa39441318ec71b620aa40ed81df039a0754afc8e9e84c70f841598e7902b23d4c6d882a92baa394407a81db03be07340ea8309060e0aac7ac8df5098a3a7c24a831318f9086e24796d684330d04747415982b23d6410c83031cf108660ac8f590432394410d8803103a0c24763834901ea076c0ef81cd03aa0c346fa8e9f01da0c4c172421b843239440ac8f5904360c24763421b8bda03d414683490562098a10cc1591eb207340ea8219069e086c6c3830d034d0d3e0198d871b61086e0ac8f59061a086476383bd077256e47908df501da361c2f58db1052e02440c080b70f7e1f143e488510fa2231420f81132daa59cc27a84810e3a15247a3421982b20c247ac415982b2122479a8d331cf212546fa848f1e8e19c430480f503b61ddc0ef876f039a0754183874d1d8e08646d88d87034639441a48e9f062632d210cc159092a37d42448f35060e3b1c3968d331cf2163414b82191e4256ec7288e4d26d2503210cc159092a37d42448f35060e3b1c14b80330e5a1ddc304876f0ce21d346998e790caa16341e880f503fe076c0ef81cd03aa0eec2f580912daa4ee446185a70b721f1c74f8f0d2dd202cc1898d5f00ee2caa0acc58d07a20ee41de82191ca256e479085eb1b0e36c4019940501222114427884b10a21f54458841f083a05646fa88750bd603d40ff8d27075a086c73c8d331e6a194c0778461304213f41fb88a70d06044435693530e4a16ccad6421b902e07fc32a80ed114e1e7c10d950282b303d40ff8d27075a0c0473c8655114e16e42d785b70b663c347a696fb1abe013c00880f102b21a0c34287870e3e1cac41c88ae843330bc2f6858d1a4e03d41d68df5112e50141a782191cf1225e6fa85ed0b1a0f8469380f5075a0acc73c9397069f03b432a803507a207fc422884f1096205c45387d500a622c4a8182e90b66225c08886830d0a05541a781e72e5130be2c680f51e960f9c158937326ea22ec6174f4b909222fc617c5ed051222d41838ec6843317b42c683e107a203d40ff83011a660acc6fa8f350066023ca0280ef0ca621143cf9375114e0864b684b3b8aae53c2598cb31167630bc58682d9146d2cc6aa78b30985f2cc43ca8625290630bc2e0820d1ecd30be59883a5185e2bdc9be8f4b146d3d9e5988c2f0f2a18942f394829e970b6c0e583c716753c062bb85710bcd30be598894d0c6e1e5431294830bb63d2c1368c2f1e012cc65988b3b146e0b6c57b82d9040a2c32598cb5716a61e247b3838916624c5c44c889b105a1f7c463839d15c214ac1bc815529965634b41825d0c12029c1cb82aca62f3d9c5a99317073a2b8298bd6d316ad3d9e5a98f672f462b827b3cb5702e65b4c9ef8b57161a2b84295940b0f3a5284bee8b309913119c6444f638cce0bea7a5c25505853c062c0861b29b12d2632980ef2b6d1f9e1d9812b0fcd2d160e88366962f11043a84ad98c6e5902518ca3115b22bbc5a282d716092b6656c8b470f360f241cb8b051462251456c8b4716920b3458b4b49879a073c2f2879b076e18dca41985f0c3e186411298890b0262443784b45872e2b645a38b2f8f360f2256cc79d14625e8c56c81e9168a574c44d87df1e022c1451897a315b20f24aa7838716922cbc2958155311d3ca612282490db93c067808ee916913c065a2820515de0a0c3668a312f462b64295808709e601e42ea903b207a10dc322842d087e405481f90272dca3e2277dc79d07913bde38998029dd30e7cc55439d83f60e7276ec54731493b3e28384769d6360a4c164ea381fe580a74dc0f13159178e87686d521e1) (ReplayFast.packedGroup 6 0x19e427a9331314e4ca2206c51911fe120429a83e713e210340ab870127b2105428083f508b550d62a988ff079e0f6c1ef840f293e0fd44f7879f2c06054c4e787e7128150764f98283003e15cc1ec857900320f6c1ee897f010650644fa85e70baa5ef409f902b20926344b13541993d60f6c1ef87992906173ca4f89ef2c06273cbe88940a67f14642ad532fa63a27ac48d89f303ee033c102897f00f2039c3e5889f0ab54c764ad89eb123627cc0fb80cf00460f6400c83db07ba0f7c4d080c9015e4c74ac789f50f1a5d5ca48889b0fbe52844ee94b113e25a7414990cd21854c7648d82d712fd4c4695d92c909064a72543c20512fd281eb0b89f0940b08144d04a0180ee25024efc3dd07be1c34c6949c393ba1c04a5889f08eb727c44e9895a8d6b0fc43ad86b492eb07440e481aa911f246c4a0807512fd20f641e82db059e244241ec90d05a625d21c9c39313be420c5008a05107a15fc00f857307b200641ed83df09d64cbc98892ef25f612242018085267e4cec2f286a4907b20f45028a0107b60f7cb018a070d7a56cc27281d103924d5c0d5888f0dd628244e18a09014e4c34543891b13d627dc4a081f7019e1e2403b9362a61b4a1c2048ff6950f0f044c14a09803e0064040488f803e0f641ed83df111e282498e8a87080a1794a0c93f8911f0f641ef929b111e4fe44e185e5286a494c8ce82452c71223e3cc801f111e4a962f286f09413007c1ed83df09124c3420295312065281e500857f0ae60f641ef86a509e64cbc9778489267d20f65028a0113a615fc2b98a13143a281c506883d0d4a286c33c84f3267d20f61ed83df2c06275c4f9857f0ae615f42bc86bd129613940f88333025607440e481d90356040cb5487d9107a238c1b9837d13ca5fb4a6997aa940f0f6c1ef8457261a0fc44fd4a058c461e543a88a010ee6281432583d907b651bcb61958f09e64bea502c0c730e928064e9857f0ae615f41ec857907ba28045098521143a188c22580c7124a5fb41d082d913e528064e983d907ba149c28d8a190c46112c0638923135a0b641d089f093bf0e4c0128019024624c400f83d900322424040807713be280480b848b1f49280624384831f35277e1ec83df1f4240cc248901293a7059ca9049c387b20f6c97b90171353101c96c498387b20f6c94d92a5080a40224afc91b13420b344df491f923e243c1658910923f0b64a33439392be28141c981c7123e0f1c4f6491f8726247c4c1987502ce280c0b289df1352581c3148a08935307e41b9960e9307420c4c189ec87270e4c5024843a83a1c3c182874e8727210c1c983a113d90e4e1c98983818e26a416c891e90872514a908a031412147450089df1086281cc4389ed06e6247c9ea8333067a0b4c4e9898313861afca6148439402277ca908a03141214744a281f330aa229442097a313da0dcc1a08842940354845018a090a3a25140f98a0113da621c5039855113a2094a3f935128f951fe17182eb2ec2274a500ca09128a5484501851d0726280406389a906fa4f52500c3930afa0d04199833d140e274c4c186bf05d60ca41b18221018e59621c9d52114064d5c0d781ad020607940fd894513da247c50295ed13be51fcafc8a090a3a0df44d4839306820ccc50394df13a50e4e1ed83df2cd22804272877107260b4c4e155f9a83a1c3c18287950e9d51fea908a0307b20f7cb078a092efe57e44e98333249248e491f90910b1e51fab07c3d907ba5852af6c1ad140a0794a908a0307b20f74af6960f1412585622586092abd583eaf681ad140a07ec4f6891f128a548450195f930de581e16c89a8abf30f741ef8697140e0d049ea923f09ee48f2af6c1ad140a07ec4f68791035e25140f2810307b60f7c1b7837313522824c3786710d2e281c1a08c3b2b9a274cb018a00abbf44cc89c84f72269574e35f832b03920f32ae2c56d0aee176457d55c18d7e0ca4a3b89a682c3058408b81aa9c471ab41a084cd1c461b62adbc1fb073206aa414c1f3277e20a4bb055ad872e3beaac6d8352abd3cd6c1b8f34aacb2dd416d8a3caaab0dccbe754f98a82130aa78d6b3058d142e3c1850b29b1537e1758d9ca9b3199423e54a389a2130aa06d4df296506d635781b4a8171754a6253c380ba55929b9c52b03da51629b4c60306be0a0298bc309055917d62fa85f70f054c56095833b2ab93d9ebc18a3a9eb30dec5264f539836303c1b98c269e9b18ec2c085fb05893d2e1d181ae9e8f2ac453182d514f13cd65f28bdd16b25e0c5f44f21ac024da446a4f0d8cc611f2763c7790ed61bda747d703268139e63b383689cb70c24b864e51853609f2132c28904c937d618486f49b6301741ed8037317d099615885ed2d5a00241324d87a6ea6362541ca8305a20b3c5544a8399220b6c54148978bf6225a150c2a12a891c862bd87209abf462c15891cc9a67094c1074d278b1e16249474d218caa0ba266bca57066a294a664c29b2cb132d665a916b060e4b1a65ac30d061244da63ec5fb053a09ea617c2911dc52cd65188b3495a30d2472d8266912f378413d809f058d21a69af93a128e520e609693c326a50a8e2fd82a32d4520760fb95d28fff188c3ca94828fa304ec32547a3ae3601e403b8ae48e4b1b24434472184da4dfa38fc303274116de3ff880f05bd16ce2d1820e894f)) (q (ReplayFast.packedGroup 6 0x19140d9858d0bd61fbc1f3860f0ca650841498cb48b230f741ef9031204e607c82043118b220c441ed83d9027e1adc1ed880d080a487492f8313233d20367f08ff506263eea35bc01f0af219ee12a82388b230c442bf802507b20f6c1ee83df05f652c427f84052062409c17e83030602401ca2398251fea0f04501801109ee5e8cc55854925f513fe1ed901f07b20f7c1818301288e378c92f915309fb051c4a2445385d60ca41938771168911463b887670de5105e27b8e1887eb16e4bda43e3a2d6122c999439386120c340d742ddac06283a0d0c9db2c062842097c5190a561474484401182a626fc48d80cd05ba27dc1da88ff079e0f6c1ef8795276e13fc4f683930a32151c29d895b13e227cc0f481570a9e1adc4f5933f113a226444f88a110da1ec43e5845308a204941f983f507e2105c20a89ef0aae580c27289cf0d4e1dc43bc81a1025e27d43c688af0e0a13f440680af015a004446287ef0c22174c33d83e30b2120361ec83df01ce101485d46b7887e0e4e27f89ed05ba27dc31193b702a626fc48d80cd076a0f6c1ef8a0130ea27c405389f30a9e07dc28d89eb0726256c2ad81572f1222641b6886d0f6253d4229812507e25ee227fc2dd13ee188c48d8541140261d44f880a713e607dc1c9895b02ae147cbc4836d08b71a843a9439382a6116a16ec39305ba27cc3c4891b03ee524444e8899114a1f6427f42dd93e60b744ad85190a3a203227fc86d13e6246c0fb8153137e03343c4854d05ba256c4e183b5003e15e400c83db07be4edc29e88ab13e227ac2288bdf13de580c11d89cf12820204aa387e700ee0c6c27f8fb887270e4c30482dd12b6054cc3a845b818e257a1c9c9f30f120b744ad89c308b6274c4f8851d072623ac3994393872627b422d82dd12b60f641ef8671111d0e4e24089f305ba256c22d89d313e214743c489c30ab2226c463873906da0e4a22dd3b713e61e242a682dd12b6270c0a989bf076a0f6c1ef85190a7a150c4f889ed265e116c39989f50ce21e64a3f889d11321f6444588ab0d6e27bcb0189cf12825f444bf85e523bd1ade353879902a61adc47989cf13ba0bac37885e52b8151fe28c89f30f1252440fb891aa65f14644f9878911d723ac450855885bb0b744f949c387ba0f7c38189c285bb4edc99789f50f0e0b740a989bf076a0f741ef854d03da14aca488899114222bcac889c2a76f054c4df863113d54cbea4d89f30f1251fc9db89f1265e27bc0a989bf076a32740968940a937054c4df80cd12354edea3f932f13de27cc295878902a626fc1da83dd07be52c44ee815513d603549db8940a8ff27cc1ee83df13da51fca5889dd06f20f7c1ee94b113ba05544a0945b8212516aa3fc9ed13e614ac0f681730e3a00941ec801907b60f7c4f8854928fe27bcb0189cf1282048c095810922aa451c20297fea8ff14ac0f6878929365354a484a078eb6281c4b4415382a62816011857d0c6e3becad69553070e072c5025467af46255aa1ac3db07be04ac096941d93ae5066b018a0ca81f0e1c77d53319226580c49049099212274c491532f89ce1032994c3d907be048425e4a07940e287298ec9870a3e262297cc79b2ed1452e4ab960312c12a1e0e387670795281e28f8a18940b09fc1624a0187ba0f7cb0b49a1aaa6260e0e594989027536cb69475b8eb614942958a128eb7259428e89628ba343ac070904682a718dc0a9440d8d7a56ca16ec3db07be1abc35689cf2c0627ba0d0c6210d7a273c4f78133281e156a0a9c91b13d6033c15783d907ba27cc0fb81530ba2112c05381a11342031c4ad82dd13ee1e24295840d26c50b761ee83df0e3a0b7428f8a0685bb07dc067855b113e1f2c07380790eb60b74308880f117906864f983dd07b2054c48d89eb0ba2112c053802300320f7c14180c902e6274c4f8881313ee28044f683930a3606844c1914b22da122c99a4a01814e27ac06783d907be2804bad89f50d2a1d4c0d084c2930707dc067855b113e1f2c073829300d60e9c4c1481393a627c405389eb03ee033c1ec83df0f121474380936300d601e44bf958f13ea1d6c1498983289a5f3c0d08671098627b23adc3d907b64c6c20292f88ba307dc30486270c4626844fb87890eb6226c46385d112b6274c4f8851d2a660db4409488f8242130a409c95b08825ecc1c945d18a5617423add6d32b0a1d6a406c9d313e1054e21e81528ba307dc3c4949111361f7c1ee83df0702623cc36937302a227c437d851688b714f42a189f113da19e408f41538a3227ac48d89f303ee033c1ed83df02a6151c29e854313ee27c44f687892b0a1c0444e87d910b6116c9b180a70ba227d4be7836d05222684156826913ba5a544f79603040a273c4bf83392e591746a0c85d088b7054c48d845b00f21746ac7897e88b7151c4fb89f3123607dc29e89f12b0a226c46387010f12150c4f689f50cf25f3c08f888f052628120a9c519263a246c0a9840d80f22a1a0a9c9f3123607dc4f5895b267e227442d87d90a324cbc05680a9263a0a0c06788ff055e0f3c1ed83df283a08f4ac782dd13ea2034409878d109a1034a4185cf081e527c1fa89ef0f3e580c0a989cf076604bc9c4440d90a227d44f9895b267e2264445889d10b622942bf857307b20f741ef879513ee50d42e885d3081a27b42a486a509e6) (q (ReplayFast.packedGroup 6 0x276cb018a11025a5c8c44c862f193a0334495462f876a2864a908151125603343d8414191425c8a097c78d07b60f7c09740e78f1a07cc1ed83df0682039c097c6d92c5a1abc0d040e791ba237c45088412d4e0f14317837113d10346338878901ce11640688153025e0504498875b06821b6446e88a12f3d05061ee83df06fe5e0c29585b106821bec380850f129104be1ee83df12ce0dfc29585b10df61c042878a1681a3120406880e708b204bc3c4867107ba0f7c36b850f140e0504008935d28d6227444d88a511b2231c420896312ce285c1bf890892c7258c498875b06821b624b1c37f2a3a24241a08948828312043ce812f02825da44a94141825e19c40a0836d004615f41bc9769079609f44cd81c706d11d26bb489388daf19c437d87670e92548450385b10dae24c449c837f0e675da400846d78ce21bec2d8836d0ece1e240f99491113a226c46c88c70e66182436b837f12c30f2400847cb87b60f7c4c2960312ed1b5e3b989670eb61b6436b83410b9e639c008475b87b60f7c35686af22951d2637d87710f1215341ed83df02a2074427287490a5624c44b3895512c225740f983b5025a1ab4174474987b61dc41ef81d109ca071c3b386fb0ce216c437e801128d60dfc44e893112ce258446c83412c591bf61b683ca825f19c4011857d05061bf4097815300220c24181827d028227741b18a8706c91bf63c4854d07b60f741ef852b0eb624c44b394b12a42143c0f9895902a207443b886fb076213944ae8961025a1ab4174895502a65f241a0874885d318c4760414187b20f741ef85b10df61c0c38086fd0a1e278c50b896312920e1cbce810525364abc95c966108c504be1ee83df03f20df4a35944d1136229437d8701118e210428787cb1291039e06886710a86040c4e980e70a3a27b450b89492f8e27b44e9851d02a62714166812e81cf040c3c4814101ce0ba4a4881f703e6241a174c9d30f12226c45288c710820ba40f987cb0ffb5e8c00847cb86fa5f244848a1685d3274c4a487010e6e0ddc1be893f00220594adb4141820627aa073c9d302061e242bf85730afa15e4bf989b5135a07cc3809491289a226444f836d0f9606bc05381f30a9a243c07383410381039e08181530022264cadb83b5019a05440a080e681a31164068812105d227843fe89ed93a614744d689eb818e3d2a4f0c9d30f1219c4011857d05061ff428e8a17129207cc4f0834102a600444e283992b6e05944f1825f04fa43fa4f0c3db07be573461d89bf9416580c4ea47fd861244e2174c9d30f1219c4011857d05d20a0c1bb837d02a6004413e95b702ca278c49f87010a3a07cc8839491051a16d6bcd889a85d30c0c1b681af13a615fc2b980230afa15e41ee83df0b6a5fcc4da89ad0a3a458c8ae9115224e19741748341220e054c72845b586da619222cc4ab09f90346338848107be13f425980d106da0bfc22c8a0722c6445407885b10e025874ab045b1b1ca51340f9893088b31e241ed83dd07be548428781d10ee21bec272832b31ca25844ab893112ce04b4356833b03e6572a068c78907b60f741ef8459226644c46ed9135227214ac3ad89312a42143c0f9815103a21dc437d84e512c203444ae44598f1219c42a683d907b60f741ef89e1140e458c8a3915d22aa1ff41a385b11262258c0f987012922226444d88c708b21cca2d8c3db22aa0f748ae83d9228e0f7c8b187890ce215340f69491113a226444d88d9118e1164399875f0e02285c20186d688b337ec39185eb0b1a0c0c88a820308b216c42da88aa8ffb0f6450391470f1219c4011857d13d624fc4ac89e303e6055c1bf96a702a6226c14087df118e441c0c487fd137d27ae50380230afa0dcc0a98281220e0d24181911493c30f741ef94b12a42143c0e3876713d60dcc4f049eb92b20dfc4f0c3cb002127761c0837712b1273e3c8878b1439270e32e82e8937f1ccc4bfc7030e02278a4afc3af076a054c4e3495b87e252ca4a2c5430a8225a24a0c1531371246e4f094b114152426380878b0e6d23fe0eb878291df23ac47748d38b1e195474d882111a657da475c6bf0651200618988011d3520363f883f4900320643f983f48fdf189cb6142e981e20d24174880128051646c1188c089fb282418844658aa2153c232440d8f7e2144af7431186220f641ed813f0c8a4bcc206829309f910361ec83dd06224b841ed813f0c8a4bcc2f5840d07be4b9c96b83cf04aa466c0ff85b90b224bd4329858b277916462c8840d07b20c4480a857f0ae615f42bc8205061a5fcc0a391448b230f64188925089fb4a641ec831124a240541ef8307061245149bd84c109f910361ec8311202a10341259250881b0f641ed831125ae15cc2bc813f0bce10343fa44ff8f125bfa188c3d907b60f741ef813f0b2210140179303261619140d9831125460a4cb138de309160c348a9431187b60f641ef8591080a4c2c188830709fe0c248a9921d1bc6497c0a3865d16351ade1b683c1165e00422c8c591006a3e8c1838ff5200e3bec1e080108b230f7481383df20620f6c1ec813f0d6e08f4a378645050606cc2c89627061a50847d146b787b6407c1ec813f07be1fbc12a86b72c061fd64c283f113011fbe1ee902707be40c41ed901f06220f6409f83cf1f7607fc1fa85b90fee1fd43d9884d117e) (ReplayFast.packedGroup 6 0xe7e422939685d30ed417441418d5e0502130c70f072a51020bbc6af066a1b620a0c33b301d039e38181f92aa903460fc878d06825f8a026c04d09e613f2037d0172042100c821404d80de03440a989c9124e013416689b4809b01342a080d100220e7c314845a81a301bc02680e704c21c3c2be85730afe15e406897f106da1a84a2040e780de27f40378927019e286c1d783bf00de25340268141142e0f6c1ef87912e0e05dcb0180e7141e5edc4b34261877e01bc02680e728750346037804d06f6039c4b3406f80de013413080d1078e5c8c44e88d907b60f7cb01878d07b20f3c095833b05ba040c35786d90ce253e21e7c07712250f1e026806f07b60f7c130960301a25564489878d07b20f744e885410c46112c06780a72ead0346026806f07b60f7c1309603120e034449e833912660f1c2e797312a9e05da19cc5d506725cc21e3c04d0f2a188c1e3431f87361d3a16ec1f32e15087620292e480df0b740268a0d12960f6c1ef960313ae0cec0958141142624940f7806f0fae551a037c92500de153c4af88230f62087418f815f05c65ff44f243c7aa2a192a16ec4c704c30134350804d07b20f7c2a084f1097508764b2895f124a055c03787b082bb521cc2a4151aa9e00420a0c5371401039e2a283d907be1a8444740d18afe15cc2be857907b60f7c35686af128e580c49e408d8c622f7a026c04d143602344b28121143a1e1c1ec83df0a864ca42618671143603444a5943507b60f7c49284f103de01dcb0197630676275a068c3db07be1ab4357941c815b15442a78a0a811b013450e804d1296286c492943500de02344fd8631138e054c1bf834100ee1f6a046c78703ce50d44af83db07ba0f7c0468a130a6a5484287815103a21dc437d84e52f5a2832046c78703ce50d44af83db07be153c3808157038a5c9c45789d70d5a5062037c0cf13f5013603780e7009a034404680ad02a60044295878903da524444c882d02e615341e78141142e24044e283b502ba040c083821d12fe278c1bc9587299605542d8865504c204a43d880cd124508761c3821d13aa20a4171830e843b0e1c175830e82bb14ac3c481ed2922226c3ef889d0fb20f6c1ef815d13c608740a59669025626fa10ec387004615f41a18987040a0f1c1e4827d038e39e20aec37928bd0506295878903da524444d87df07b20f741ef853509865484287810302a2071c3b386fd031502b6295878903da524444d87df07b20f741ef97830682285ca58853513ce5184261408d8a561e240f694911136231c44c888b079e1c040ab93d90282041408380ad00220ebc1bf97832dfe1ce41a08295120a057404680dd310502b60ab87010a561e240f694911136231c05683812dfe0a5439c40ad877e054c295878902ae02b410e42bb819a033c4e0421d877e054c488852b0f1207b4a4888a50a9a0ed40d093890fce04b41ed83df2661068606a891c82bb07b4a4888a50a9a0f6c1ef93890fce04b416e89d882831e2429581ed2922226c3ef8ea1302e00441b68efa815b56b40f69491114a15344c983b5019a4e243f3812d2ff101be073804d0a561e240f6949111361f7c0688481015a25240378906815b0f641ee83df296214d449f84c306f20554081818a80df14ac3c481ed2922226c3ef889911161c040ab93d9311e140403780ad02823a84c0b801102ba0de449f415d9272056e1c68efa828314ac3c481ed2922226c46380ef0302044439c93a70f9e22fc9da406f8a561e240f6949111361f7c0ab988f2ade0dfc008879d0e91013606883d907be01340a08930809b03441ec83df009a05044b3404d809a1f6444e9722809b039c068804d07b60f7cb0184f109f90136026833b28ce05da026c1f30f120f641ef806f09861464a48889d11b2013498a854312ad01be0818121029604ac4ab404d83e61e242a683cf07b20f7c412804d00de056c09586af2ec25dd4ab6814b0db2080c0768587049216bc0278103005a4e4c26187cd0a321fc440b88a729225ab40d088990c5a56420adc3d907be255c0a0c1210a86130a037c6570ce61b62026c82503e60f641ed83df009a052c09589570242450c2029150809b07cc3c4854d09020f3c1ec83df020600b4261851929222264452804d01d6044c3e6881702b605040af815d034223f4037879e83431abcbb08d210db1056e1e783dd07be52c429c895911f2255c0ad965f2ad901364458519005a12041ee83df29020504a58853912b21d6c4ab95910dba5d843f3956d057616a4076804d0492087408987d30fed05061ec83db07be2754bba840708124b52073c14101ce2512097c02d0b0e2f1a073c3dd07be039c0ab8155143252c44f440e7929e07cc510878d02821464a48889d11b220943ec80d109020f641ed83df01ce040c082944709e2131cb0189db06765d8498a97750ba604bc32a840708121a1496a961f1195039e0f9878d0a32524444d87df113a1f64073814b02925a2c1a1833b00d60db44c889db062212b4187820505d626dc1ba89e88283253c0738a2103e603441ec83db07be12ec26181032e4622743ec814b067660744ed40e787b60f7c096812b0341034633880d1129e28840739723113a236409783410ff9039e0688a21129e19c44b484590f1a07cc2a683db07be039c0a989cb076a050446e812f0676)))) (q (q (ReplayFast.packedGroup 6 0x551a2bec78f2fcd0cbe3b8832e8af31abc09583b50a9e057c0e29727104e0ae4190457383920f2a29bc12d0f120d0c35697652aba1cbcc08452386520c9c3b498e289fb1cf43ab873a87c71dc43b483872e9e0d9a05cc78d01710f7e2e0825728510f7601a858f27fd0f6e1b383630c0659621ecc6e30dd21e0a1e7c0510b720904b4943c38c7e191cc484311a2c20f8c9bd421380221c4c38b96be82a7609c7f4865d2071020e2dc87ac809b148c29685291a3500960f681eb03d22aba011c13d0d925d1ca93401f803e3ffc203929c803f1014201900a8033101c92540118046081401280830426174c02683cf0afe15cc2be85790032004418882d91272266444297ec8033020c01183cf003e15e400c8a0502a50c461e78025124a244c3c49781120d054e11d81518102096a026c04d02a60c440a8869713960b34495415182a6020c02683cf02a2272c4ed879923be27fc46b8a1082a305440a9891e8623054c041804d079e26644c989b70f321a5c8ef89ab11ae268a0a9c083009a054c1e189b682a7084c041804d0046009436683df02a60c441ec927907ba349c94783db30350f76026802501060f741ec926f07be49e427e86e90d2e2864a4184f7087a4a1a1edc2af047a009446587f12c42463c12985d31ff10f66188840304250f0e3cc8ad88623084c041804d004608f401286cd07b60f7c931925d0b120c4434b92670ca619fc46687a508123fbc2eb83db004a16bc129918486230f6c01283df009a49741ee925b010628643cc948309ee10f4930415382a6277c16c892a84270f6401283db2496020c92a840714123fb2041c04d0bca008e01183cf078614dc00f85790472244c0418025120e04acbb98924810700940a98911042650bc7d840238a6e0f3c01182d105b62502011c3c30032007c04183110a6e0f3c2bc8239004a013401183d907b60f7469f8fb11fda35047f78ff10426100c7fc86eb0c821914bc586ed1ff6163c16b82db1e42054c0088fc726d23bea29bc3c3079e25dc4868025126604aca9b81ef0fb222744c480251b825dcc2ad8991002214641d08a01263a25421e1c3c30cae24ca1e1c07b07850f3e29b862f079d195e03c89068c5f0f6c1ef9603285e00941ed862f126624343fa86568c5f00941ed82db1242241c317891c8ce710146a0429f853e627a317c07b0c5d195e03b8fee8c5f0fc47f74537879e081429b462d9fde100c7fc45d3804a0f6c2d4c4050812498a29bc04d0d7e530c48f43cf809a00443cd8153079e51b4c718544879f013400883cf2ba60044026879b0d7e5bca0d0c7933002192a012c0250afe15cc2be85790a6e054c008890712760b340d097f28a6f16a429b802505b624ca2d4c025120d14de29b804d0f321794a418627004a24e416c89068a6f009449d802505a6241a22dc799254911663c99812815b1e6c1e482fd2ba5009601280ad28dd0f0e03b890c83434be402640ad809a1e643998025107a009400f8019010202b402683db02a60efc1d78333067a250c4bc87cb121a033c1f8807703421adc1e19001074625440aa953b1311068616c896e804b02b401281530666054c02681a1009a008c110854503b20814a5b4025804a0f3e2f2804c85f716e407787ac804b013401286bf003e0064040820505f6247c378879b00210bee188804d0dd20814184891f12c10aee20491ea804b008c056857d0502007c00c8081009a15fc01283d90af20f6c17d823b057600443cd83cf08b624644889769121e097c22c8537062645e4202917a8a6f0f641ed91bb080a46e222dc0ad057600441e7804d0f36007c2bc823b004a15fc17d80190102008c22d98872ed201dc4aa80c90a6e264a22dc0ad057600441e7801f0af208ec012857f05f600640408077004615f4140845b08b114de0578f7906263df222dc04d07b20f6c1588fb71f6a100c2f28fbe88b33f141898fac879f01343cd801f004615f41408019010227341e7891313725e8c4ab97690192266412f80af1ef50aee1998459122502b629b8333015a244c19e89770576116616989b8857701340d0c7990bca520c489862705b22662056c459009a1afc0d08537067a0ebc1ef83dd2962537c17588fb024a0744475890d044202b44e782bb13f227ec64e895c815b116429b833d0342243402682eb11d6088435f88fb07b60f7cb0181f107ba52c41a389cf015a2714509808d08b502b602686bf11f6273c17588eb04420844a6f81d1024a0f7c1ee94b107b6580c05681f1075e0d1c2d48a0d138e240c50e86310e020aec4b28a0702ae0dfc3d887e90fd60ba416588e5111a202c35886b3274e576c9ec42bb804615f415d45a9809a1afc47d89cf29be04941d78c9d009a0bac475822129be074410280230afa09f41b1838f12aa0b2c4a94459809a1afc0d08537067a1164a6f82eb11f604940e888eb044226444c4878b07be0f74a588987075e327416c895112de0e3c47a44598a6e0cf41df834708b20b4c16c85a885770e3c1b1820504f9068629b833d066601340d082bb019e27444c0822105d623aa15dc2bb0a6e0ccc48942bb8a6e0cf40d0804d05d623ac110890c83430aec0d045b1acfa1bc20d0c1a1122116a610289928a8b1afc196453780220e1c597804c88b70f741ef891a88b351b44bc82eb11dd0f1e33b86732895) (q (ReplayFast.packedGroup 6 0x1dd40eb89771d3e358c47382051cde25e44a5812106020c1c765836700ee5cdca2249798eda073c9ed819092ef1db4061877b2a0125be1e08eca8977095425d80c30eda1deca809454929707840ee81cf03ae252a4b4cd63080a3bc225dc595018614642b885970975259e6bc872b1ae5259621d81a892c710ec6da494d8aae2ef45e448ad8a3225344564961880a34da4afc51d16cd257616b82c915192566c53800d31d1255e77396491c91255621d8dca92a7155c2aa8e852c663d024a8c6850ad222d24a2c77f0eda57224a1c4091e09210e5268a470a3a29223f6c589006a0f9a061c7ed0186250c2ab869709d1030e2aa884301861db40e793db175a25440f081dd039e075c4a9894506823a7a4a9c8430186155450a49518fda1a5c4a1494f802663124a5cd631bf2051c74f49459086030c5a148438fda155c4218487128a252c6ff85a12b3237e24a5c7ed128a1684421848727d52516b4088438eea250c3b6851910861d443f69637128a3bb4248830b1be5251e2048f50928b1fb4b1b85a1128a56646f949458fda58dc7138e1490871fb4b1b8945128e250c3f687452c6e25147628629018614643b681cf03ae12446f983cb108615545d2851b0a522ec45be836f1745251621c96808fdb1db43ba851912861fb43a54943818625144a18bc4928b155402689450a3614845e949458aaa01345e7852717951fb64a28951129636fc4a784930fd9253e7058491129d25462428483129f10e4782494b9e8a123c4a3c4391dd9251606189430c462f124a1c0c30aaa250c5df8bc09287155429585251a1120eeb198e9c8fdb1fb46fc40c3928a030cb1b80d3107638546fc483b90760e641d389430aaa252c4a78d0919ca0b644a3494b90760e641d3894312962afa4a7c83b0732250c28e8abb05b2339a061c0d3018525262ab855501d203bc23c8f448fdb382c242848f1be61fb46f340c390760e3c1cc83a70a32075c0e789450352030c4a181e103ba1db43bd85550de63d7474f8df909260bf41958a2b12923d44af98d0f1a1614746894949850607849f482552e1e0b641668c90928b0c1c41d49439076250c4a289490a420e8c1d38c749293251441d8555074631ba4a2c943107615541d183a71291250e41d855512860e8c63249439076250c4a283a318d525161d3883a928720ec28e83a318cd20ee28c81cf03ae15540d680c7128a20ec4a1894918d6147463249498a4e146c6384943928a20ec3b685551286149c28d894728fa0b6467a494383ae14640e781ad0356251441d89431292147455f876d28fa252e16c8cea92931db42aa8d0d06fa500467249439b7e1554762843b0862110475a8ebf1daa120c27b96611a1a3b5c3958e6d060a3b6a41dc1d70a32073c0d680c70aaa20ec4a58949087610c475a89431d7d252e2ab855518da31bc22b8c669293251441d89490eea0df41bb894f09ee14844a58cd52c9261fa4a7c76d0aaa253a41dc9450a32073c0eb81ab1b7e06b40638ec512a210ec21884411dda20ec3988d11091e0c347a249518eda15546378d1b06fa253ea008cf0929b1cac3978ed49297075c28c81cf035a031c633876d1d7e0ddc1be8cd50716339a4a4c5570aaa345c68d84571a21251e55c85271589251628c81cf03ae06b43ba876d162d250e27b84831a11250679284f71e6d24fe09095b6927b04b416e493b8eda073c9ed44bb898a58ec25d49398cde1602499c6530caa3bb4a3d8e7292631a34379492b8f1252ea493d62915a60dcc56a492584425df410382090dba248e31d88f88ae70dcc9ea43e387c620c419587670ae5248630c861f0b011a6601b949c8d1b1a643468580923f0edc3ce8664923b0b4c16d8bf49237522cace491981de122c23047ab8b1e123c39587ab11c1244e35e86f28d430194b58431f8f2e1a8418f49118146181413e432fb0160bac3ad832e921f51549be490d8002002c08845b7850e16dcb68487d90fa230a483cb89172a2eac46b8bae920b5e1c32549038e021474455889929ad240647885808dcf17042ca86e72716624447fc6030b01170e2e1987890b316e402a82b107f22164b1048fd8f1a07cc03d940a802300447a648fb8022571247cc0112a45129e00884a68e43004439045dd80221772388c0110e211b0600886c091eb004457d416f802205ba08cc011023123be00894fc91cb00445dc48df8022618246ec011310923360089888914b0044c45488f802252d2446c0112d7d186e008861a8d230044348488580225812420c0112e3120f60089748905300449ad482380225aea405c0112a2d1ff600895748fef00449e9463b802218ea3fac0112a191fae00894788fd30044a3a47e78022514a3edc01126fd1f5e00893f08f9700449f047ad80224f723adc01126c104de0088136804f00440134581802216023abc6690a0e11fa3a4c72b0c211cf69a7872b0f8a1f2445888c50d0a15a447b467dabe2374433e473ba9fe540a39cc1d511fd195e0f6865689ff07b427f43398d5e0ce21cac39528251cce3c8979e8dfb19a476742e58c6e0b9210dc58f04351b8e0fc8e2c8dbb04d46a346d98722515a14fc09b053d1b5e00894708d6f092c8c446b3866e5e4a358c1f726c5195e3c4950a8253080c094462f8682508a236c78908d90bde36182f68ba7079c9df457f8676) (ReplayFast.packedGroup 6 0x1d2c56e464facaa05143d794310a321dd43b681cf03ae3abc74a843b1b2606a40c184390e963aa4395894c8a9705143d788d10fa61944327854b0876364a2a5c0c30902155c2aa8183006204342a580ef107639a2328c8d10fa605143d780c30902155c2aa843b1b96060c018810d0a9603bc74496331e89193e46887d31196205c06181450f5e12040878183030a10ec119c1450f5e3d443bf81e103ba1dec6cd82fd0656363cb6d8313001e519402d825305320b1411944bb828a12ec01a87ae89770514a1880c307c214643b685570ef612ec37884f10989152e06184812ca512ee0a287af1ea21624061848107ce213c3ea810f030a0c0cb2983091cd90ba60618519097a51ec73d42ab86260fd2124c1450f5e0514061876d0ef6040c12482ab05d2564c37842e982060924155947b039e077401681451ea2030c24081e10aae075c2788e7b1d3e03b408884090fa63bc446896571eba1954afa42ab828a030c15189471dda12bc79b424980d6040c0a28f5101861154151811504920aac27b82e90d3605147a8855709e22d542038f0e85d3051406189471dce12bc4a042ab828a0454108855504b62bca151c145018614643b685570ef61bc427884be828b051421c82a30976030c0a284b105d20aac2a58d7285570aac25d80c3028a12bc25882a305d219cc328864f0cfa1c9c2158dee8cfb0aac32984bb018605142ab82a309e21b342408d572c9210d469d867d1a591c9e0a3842b1d3119ce75789911c15194617482a30976030c0a284b1095e259c2a5872b1d5e051c705454b9c12051c75442e98976030c0a284af0eda1dd428c874b039e12c40eb855512ca2b72155c4bb0186051425882a3093212bcc7a85190eea1db42ab8f0b1be63a746ad814705560ba43a58b4107e22d2a155c4bb0186051425884991be63a741518d5b028e12bc7a281cf0a32075c2aa871d0e562b747068f40854712ec0618145093212bc1518f4508723d0439585190976030c0a28499054612c4b6189eb1be663d478584af0eea1db43a5843b129a060c6d742a385460aac2a5864f8976030c0a284af0eda1dd428c86090e9612c4c7a85570aaa13dc6818d1507e23c746f586531af638bc4c7454b8976030c0a284af0eda1dd428c82ab0c121d2c15184b131ea5b0c4f5843b085636a46f78f0903062532155c14508720aaa174c43902890aae15184bb018605142588e0931ea3c64257876d0eea14643a596c313d625340c181851b8a0a9476a42a385561cac3978653028a0a8c174854b09ee35ec43c88651c3210e425d80c3028a12bc4568e5f05325b0a2a5cf2f1dea3afa174c42b02890aae25d80c3028a12c425784811c160aac07796c31b960a0c0c1803102261f343e781790f86568c73242ab88760512151c4bb0186051425884391c1105e642888751c2105160618145024212ec25981791e0a3a4c28c877503ba1db40e781d70ef615541518301060e0cb470e8e7307961d3c75a836706261cbc66d8cc50a3e2e720bccf130976030c0a284b312f21fcc0a281790547170406184bb093a12cc3bf877503c207743bd8599008a095418093e9065619bca0a858104da0b120bcc97912c205e406184bb028a12744bc82a30e5e163c0618481060210146ad8d3d30420c4c46588171d350a8e0a28979060e10146a2417992f23c4c339414592f2030c28c8981098651ec1518819130e00d40a28eaf1cd2195446d87ab1b2611047544145930e00d40ee877b28f60cac1ef80c3090205147448e3d062605e44708f752d860a9c187417981da155c2aa88450fe2205c1fa82e7047a1934c29847e828b00d40ee877b28f60cac1ef84bb018612042ab85550f3e0514074847f0c9a1eac3f78e84828b030c2409397109622c442787d50b1e00d43bf81e10aae152c2aa84cb0226050c0a2818302f2061427886cd0d061a1c16386510c9e1c9c39584ff055632941748d008f3f4e5c422881701da1e7a4c3c1dd0ef651ec19583df018612046ec8e0b1ba6373c2c783131312086c4c38d7e931319542ab8555108a212c3f8881711620fd4a818683047a03a43668f0108fd206615180c30a3226042618979130a20642028d30903319cca3d881901da101469e48199312206406184810f9a211408893971323051c6bc49898186120469e8e89028e132a40cc817018612043f9879f8caa1e7cb6d47f3880a35e23cfc58f272e132c425833b2b850a8e0ee877b018614644c084c328f60cac4bc83d3090215547498de71e0a39cc10180ed0caa26243f98d4b00a2051c9f98111068e1f343e9879f11a2022c4c78eff30f63b9c04880951b420a8c72447f381da3a4c4bc83df1c3a16e402a83132a0620643f9823f043d26266f38985006236844c3d6c3054a0c3a4c2c985006a00bc69849859bce00b46a54981897625fe375969092f312ec4bc86eb2d2212ea4bcd8f51dc23a5406184810a323c742c78979098637aca3d93971cea211442580ed0caa205c45884cb2db60cec34149798b1e12ecc7a80c309021274785897907ce212c458830730421cbc75c4979b1ea00bc7898d5092ef0c4c74d467b8b8219ea25dc1e103ba073c0eb897709763a7a4bbc9770bca021a25dc97709761db40e793db0ef60774196825911cd25de25d81e10efe0b1c3b681cf27b61dec0ee832d0186))) (q (ReplayFast.packedGroup 6 0x10b46d441318c9e05142f581311afe364c6e580830f3e4e5c6c7884905fa22fc45a8d9a8263020cb8f8130828b193c0418dc51c123dd40989511272d04c604180910066003c6b4843d2c4e38247ba8ea90f3e30bc74282fd1da9034e04280c3022a25fc32785572c62020c1f280d31e3a12546f540d38902020c1f083d1018607742ab877b0aaa034c757943f1b96382c4a4947b284e11e4744832b0af6008410183df085238f479985b900aa08fc18980912c19034e240808307a2030c0ee85570ef6155424a84891bb235fc6f980d328f6509c23c8203065615ec074802107be10a46e78def00aa0c4c048873a810b02147ae80830c9e36d401983e10aae030cb188f0f143e3d440078d690eda1dec37981311e0219147ab8295028a589c2168f24828b020c2ab85550902122423b8f36826309640614085810a0c346fc40858206020c1f08557018658c47878a1f1ea2193c6da81e103ba1db40e781d70ef600ec12c8e9f010a32fc18183092e4a38ac73d8ecb034e0f2c18983c103022e5202dc05b04ae52aa041c23301050456007968d1ad1020e3278da10492030cb2a8ee105d204547828933001e35a4a47842d087a38747738eff03fe16e42c585eb114e22ec9da8283052e5b0c75a813105fa00c473980ed010504560a28557022a19f2124c091011e255a0a2c00f1ad2051406140d38aae155472740c3896a034c0618d41001e35a43b685570ef6092427884a90de23a4cc7a84051d29030e22b824b09da12d43bd876d0b061bc4c7a80d30d9a152c0078d69095a12a44c28497054612042ab8af115da030c1f88deb1e163b842c78b488b075a44276454b81a6003c6b484ed095a12a422b81470b061eba276c2a3096a1db43bd86f30a9613b44a5454b8ef61db425a86f308ae0a8c0ee876d039e1dec9ed88e704960cac57582fd12dd13b60ee876d039e1dec18083072ce1115e2ab8d6309e212d46bc800f1ad2034c24b8d5b0ca612a46a5858f095a261424086cd29090a8e15184571ac50a8e15180d3001e35a4276854b095212b42c1d8f51bd610146f3454b8546034c0078d690b06252c25b854a8b0724ec102877b03ba0a8c12a832d0eda12d43798e6f03c21dfc163819089db0a8c12a81e10efe0b1c3bd81dd065a24ec10284b50eda051c22b86f3032239ba22bc55709e212d43bd845a8547034c25a800f1ad23d4415195f30daa12a422b42a385463d4420394fb0b050a8e7a89687096a08f406984811af2161c1518d3d0caa3692151c2a31ea2160c25a877b0eda1bc449d855705fa35141e08ce107e233b2151cf51096a35e42c396870f5e08f4069848109760a8c3298da48977195418996db0eaa57d222bc9431af1034e25a85570976034c22b84ed1bf2252c7ae8d630ce63d44af98407168e3c3c24693ef1e6d19ce2ab84ed1eba37e40ee877b0dee0bf41958e7b0e4e19cc4738f37091a28c2393c77f03c21db40e78255040a38ac16393db1cde0c4c58882cb16411bde2ab84ed1eba37e42aa830f1d9658cc79b848d07822cd222bc0d30976003c6b481dd0eda155c0e7877b0aaa3494a188301060e0cac1e5942b11ce3cdc73d8ecb04aa38ac18983c1197232dc22b8cba81a712d43bd876d01a61bca339c00f1ad2155c2aa947b08f20c3c00b96ab27d20e942a444bb8aae13ac12444b58ce63d444bf84b531ea571c25d44b58ce63d440078d69095612d42a546738ce6045433985572b8e19f62758ef08ce7155c33e84090ce519f60078d69095610246b1467389d6358a328c1e710710d3e77b8580812b0f540ff8095069d193e007843f1ad1152ec7a84bb92d23c3a174c3d107a63b82173c4a92b8d0aae007843d1ad10a8e2ab85551a7a58cc6ad4233801e10dc6b44145896a565a08ac00f1ad212ac25a8ef0818735e478284051e39003e0a29431046605147a880c30902146472982ab022a0a8ca3d82e9098a3d744a58e7b07d603b432a95f51196205c173831331f6003a174c1450ef61db408a86f12d2104560619679055605147a88115048e394c11980c30902155c4a584bb1de20ba43f68313108a1fc41fa96311e1d12ee0a2877b03ba0454108832d2cae05143b6877b0dee394c11982ab0a32073c0eb8555087610ac0d48db51282060c5e6833b17310aae0a28e53018614642ab8555055612ec262987101d20c242a544bb8aae12ec278454b828a030c2408f5105563a4c3f6884f0faa00d4b3b8e8c89770514061876d0ef61a6c37842ab828a030c3b685570ef60aac124c1e103ba073c0eb8e9e846709240a280c30eda155c3bd84bb0466352c6b182ab895e590a119c145046604547a884bb28621ebc2a581830a32075c0e780a70352193c74982470186120408787cd0fe259541818ee1055639ca327c5572caa566c56d8ad707e23c3a2a5c2330a96566c4b1454b828a12ec4a28da0846705143d7943109763d4406184810a3207743bd82331d26130c782947b065639cc32a830f2bea232c46888170fa65b6c08783130306003c6d082a528c908ce0a2877b0eda1bc47a880c3090215542a5864f0ca208cc4aa85870daa1a1c292852b1a3108ce328864f0a96255406181450f5e3d4424085870daa57d408786870ca619543e6872f0e56205c119844712a5194628c81d7028a50c40e780a703521db43ba85550872) (q (ReplayFast.packedGroup 6 0x26aa4e6d6c9040e0894111894510820b140648449839611240b049cb8512476a07ec0fd022e23e24e0d6590c0627024e4ca9d06ee2aca4e3c2d9059a321c1bb8c9a81fb0b1c47c81cb01f9271613b834e93832104ab98278937f476c14492ce9373055427f49b7a01a0a247e449b5a3ae0a2494f49ada01a0a547c049ab80824eba4d1c9610ee211624cdd065052a46624ccc09b07b609e24c9c099019126467e482871f012626bc3958e8107190c0418b30930f0a4c1489061028e3e3a4c2c1d3039622940d3498185b20b5c0578b608d131e5432581b7031e1f9c344978692ff0a54070900c910b1e54442864a8e4f1c9c4a9884092f30f2c16c82cd19360e045c4494592f221021e5c9450795178e14982910bc51b9e37392c492cb259414982912141190e32190b092f337844a9c16912a525be0a3916892d328ac1a0833b12cf0b3463d4325842203d41f283250bea16024b2d091052a491a041c083028e41424b1c209105216043b887790c0d258634b87930e9925660db8957831e5f9431d4955867658bc1ba8b1e92a709d41a7c209069d253611c88ef0eb604524a5d89d04fd25260e581aa928f1dc43b386f08493092416a82d7079525161be8f5880c7026c0319518879729141c08ab284935b8c1bd837d16d9018e04d82490332018c1e54943a5561b5491d4941a54e1024800493b8812429231ed0a51f02102485842ab8c7a0aaa499d3992a89190e36a90b48b371a34bc341d78f321c3c30e88cd0262075c31a88dc8b27588c37a859b11990aae2ed85930c860aac2c0492985063bec1f4486f8f1a21ba48fc7ad0e952406388873891ff4e6406446678b02180c33348f194da29a419a8a7891b709c430347f38e22143a1e9c5b907a6162c39587f2919f00c43e987c72db91dfe0ff877e915b2a241678aae91531ddc28a483ba4ee060c84c4839806202442f595a690435824a1c958927ae56e40e9937c90330a8c04044638ad217a423184f508511fde27b85610ac657bc9b8845c8feb214443a98a7001a117a3f9c65527710806adf82010f7d1fbe2dc877e8e731804214450d8a1a1ce23ebc7310c211f0e0488183006259423d7c7110a2916462c5872b0b221d223c1c2d105b6324a3bfc5eb07aa162c32993bb27691dee39587491ba21a1a3bac3b9042604c217dc3d305f51db60778755830600c40bc87cd02251cee2f595ee8e0f1cac2c5818300622f1a2b5c58b0bd60f5427b8653115215ac432887b12b10bee329858b012200c42f582fa8cb70edc3ce84b4884b1094288465982d2009a26dc02b1a710f8e26d950886a7401c20292a286a31e642f2948285ff4c54203977485cb1e340fb8079281502ae51c879d01562b2c77d836d04be0f340fd8a4d2fba2a940aa869b28b62afa12fc5e508b65e1c35d86b91242563a058d5d305fe19f2055ca390156137454d40abaf4629343ce97dd154a05541d8955303960f241b6976914f61e3451c81f312520d4c1729855294a2a3444c80b10156097c416835106aa196c094938901aa2ada1a9c8c9151a05543c685190a3e2b142af8899105a21b4aa98efb2b5a071c1b68a7b156e52fca7786fb2a25055e1028a7a820b0bac1c383e280a71c1c0f698551132222c46783d502ae140444d87df105a227441283b10f1a5a74b45835506a619640488107020a04a4ace938910fe014c410956d1d351c9e139816d299e0b12373c0490b4a1b9c9b2913c8dcf1b9c92346f780c6017c08a46ed8ca62462373c5a50dce40341f6959b0902126425492d3257a4b2c077872721661bdc3e681790dd91c9e373900d2b364b4c2d283ed09324af432984a92596120421a92b309ee35ec43c887510ca232c70c95f523ba4b3c14d96c28def00c40c193928dcf1bdc37346f9895e571a37bc7cd10ea571c257849909524b4c95e92cb0ca635ec376c42b25651b9e01681472b8e120424c811101de4af22d9c03b0b651a860c981148d331a643509165091e450a350c483090a453234cd81922dd19f635f86f08ce70edcae984ed07ca23fa32fc6a50cbe198432086678c9204c2007c00f123d199600786988ca3003c37345c3801e170a327c00f12010f0e00783c287b3003c1ec45f5801e17d2285c00f0a15188600794d881e7003c07945bb801e1bb22c1c00f1ec5155e00792ea8aab003c332454b801e6242276c00f0c4112d600785ba88f3003c37c4457801e58421f2c00f0ccd0f7e007954c8797003c3fb40fb801e03ea174c00f0fe90aae00794ec8547003c9fe4249801e4e42119c00f11e1078e007942483c3003c3eb41dd801e4e2a0ebc00f2729051600793ce8263003c3c14115801e078a069c2cf05a22aaa061c8cd0de5021600786a107fd020e83282531f01003e061800f2c9e034a007c0850aae13ac0418f510aae030cb1884030b1204547298035010a01ac0078d69090212ac24b87ed1e3a3c2c422884f1096194c07788750faa22c4afa84cb12324e4c3288682822b045404240d3810a003c6b4811512fe034c1558131028a10b47974145810a04544bf80d3055604c432780830b1a0514a028849117e075cb008e6483af020c069864f010a04544bf8557055604c40a29405109622c42c681d70ad2599a0ebc08301a6193c042811512fe0aac0988145039f501442488bf0b1a183a0a2c00f1ad2) (ReplayFast.packedGroup 6 0x610c022802900266144a1b933703564bc400f863d0c8e628c161889707fe0ff421785c309a20d8494b843d0106400c7cc90091ffe122c3b641ab8c460a0c0319843008a50dc124843d035d03f6149829112e9020e0418409232e4b2495892172622013cb764083a3264a54897929b2422013c04884870f51018e14180632d8609541f185e51df6176c04180fd122a06ac4d6819105062f5c4b28341067601dc548973308a62aac13c801b08021b9c1f88aa6835703f403183e3010625945eb85db1df60a0cb61820906320b2c4bc888102ca16043018367060206aa18cc06307c63bec141808301fa5b0c324896511ca1d3418681ab930e064207ec3e301062f5c12e806312ca0a0c2f2818f0bb63bec12a96c3040e4df447c80fd01961b744a98a2b05b206ac4d6899b12fe01dc0728d991b2a2cc4590962f163e0c4c18c81550dfd06ae16c828305260a44a2289551f1e01dc590408385060f8c03185db04aa17940d580830c5e5b0c4db8efb087626d4202899118660fecb99819100ee28aa345c68b019118be03182550bca06ac04186491df624542e782830136596413c8453028a0644353862f2fb213744a1cc7b059a2a42041c28300c617940c78255040e020a0d5c28300c617940c785db1df60f8c12a96c3040e0a141498083035630cc7ea89c123f6135c0c88077028e28ac8858301064d086647287508357018c324843b0bca3bec141820704aa0f8c0c78083122a0a4c2ed96c301360224b2c8279087e05942bd860308a605140c887511332250cc6e86cb060204dc0d581cb00d2274c9a284c504324a0a041c08326f9271e19d8b38938b1014373463b8f5a2582041c8f90396020a31cc6390c76220413f49c185065b0c142829323da3f54202843b23c926464e491d88fc7160c18746e7a5520a5485345e3a53e0a5485243e38c8a018a0cfcfeb2472101491d40999efe424c2029094810b0c4cc46406580ca0f8a031c063010a1f8c04c819f1df6178c4b289910dce566c14a89890c8624524c8c28317ae244422593b10036016402e89a52b1e192c3b497468bc742b414a92c487bf5ccc278419f810a02644b2806304123bec44289790596059444088f50ece1e64c6e85e3122902663f18085132227040cf843907be100c4df8098938302143f18991050a0a44840843920f2100c83d89bf80ba4ec24c8c7e300c64e64c54493ba4824b0c36a92c68fc7021403182830fc62f5c4888efb132226b449d95c70dce10dc4df4991910a0a4c14889791f1e274487647e3810a018c3f18991315202844e049919322067c204843907bd27063f18063050662a42fd827b138a10e44eb801e8fc70214031828505222704c5480a10fc527067bd9081081210e483c47e380c63bec1488085040e082414198a90bf609ec4e2862312f25ebc40d843d0c8e0e4c12d947709e61f8a4dfc481052a42bc85890a9080e429c85698a3093212bc4cd90ab216a07fc2d7856a92af26440cf840907bd20667bd9079081242021efd0a5050e475a0cfd0b1050e476a04cd0a7050e4762042c063040e0a0c4ab8441010a10ec0cf81c703a2074c4c9809911de0f7c02e8279137d067e2208207010a35ac0cf88189287026c4e0419f88820a0c10380850876255c9cc8a99019201740cf8943137f26fc4da89c70806272614492a89287021454c805d00c60a0c10389c903224e64220843b110a094c4ab980704f22664ac78453060624544ec894324721b5495049d9a48a4b3c96492d106821cac0ba49438806250a4e4d7a311fd0216220895700c6081c141843b25e2007c4e489cb300e026cb2c82790112563c32585750c0605949a898dd010a0c044e949cb936e26d466784091395275e2e5825a9393085c4e48d4293a7067c27894a309e527262048ed0938f476c8eb840323b1255e031820905060a4c4ab8efb087611044428979059622040b287e711ea0f6cac7876706060c0417882eb122a552c12d96591b6217a44e392fd24ae1b5498049c787a2271c946931f236a4d348b883c10b7207fc1e38174938f100c99186d524c90b2e4e389c905960dbc53f49ab96a2044a4abc29304a6110421d83cbb1460aeebac92dd2036100c81141619f96058415d8fcc82c3100c2028fd280c7018c141820912ae0b1c06c8151840e0542041c1611355018e1e5806304a6274c4d689650422275cae386e7052a42c420390a7215a51cc25784b109ce020a4ebc3cb00c6094c4e989d5935a24ee6678295127642c24e9c3cb00c6094c149829131465d724e8c4092186273ebd795c692eb3e3cb6f90ec80c7088c12983cb050608244ab82072d922104ac7864b08761da403196c92932072c0648161887e0582031c3bd05060afc03180c9087e25d4c518449827e5fdcc2b43cb850608244ab820707960b1c06c808104b60f2e141844904a608941e5949900c2273c21c801e939f0a14148975e8797089410485fb128a10e41e549458f321a34393c8cd0de10f2e1048225057e00441418223128a1c9c11082530892255c1de83cb04a62736c51801e8797008432383c30b060c3c1e581211283628c212c4f3027d0f2e32385551df60a0ca2282910142188c21e842531460f2c5d282d92fea033cbad807715ba42fa00fc01f12824a4a3f1d0e10fc642f2224c20712b2273416388f90892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96c10898a30ece178e2f1801106be0a0c0c798e727420644278896f12fd1f2e044809b071e09e22f1c9ed122a00a41b681912f8a5de44b389d486bf188c014830900220a0c1af83e90bc61e74373c61f0c321c9a2f1c02906120044141835f07d21e74beb80290c3211042178439087a5d543e5830730861384009838705fa4f6c0e383b707fe178c1fe85770e361444bb784670dce18f24f8ca7d15121374514435f8c3e0d7a4f7c55528350d7e12d8441087218fc323821101ea004401482830c32628c3e5954504f6006c1af81e302620f2c11d49edafb20b64bd849058f3224124f3d0e10daa4392270c4e10c7526b6125823f1f7526866508b8b1946361464f496f9382051c14a903e8ecf26b43b382951f52101c8ac4767a0aa101c7bb40b18d5e375a008c011010e02c49d498a300220a0c3b39337286e1f2e0b082870c5d1d9e05880110506628c99b89ca8e4b0f2c098435b8ee20d6c195405f877a0b0c162805f13890a4602f82388163004404387250f9600a414182910ece1e6c05842918e4a0a443e5801100520a0c4b793371342279c317c62f1f0a102462649a1a6be0e1ca2e83cd039653c24b7c2830ecf063cc7347258022021c31b89ed2a7e00443e594830f2a2684148802905061d9cc5183ff07fa0b1c2ba872501ae586a3b3c6372a7e520c3cc876700220ef414189e7266e5d7409f845709e2558c011896f0e5642fa4d0c9a105aa0b5c55949ed80221f2ca41879905220a0c47393372e7d0a460088283005241dc9f1838f052127a635f845893cf0a0c14a9337057527963c984ec93c71a343784981930228924e4c637077a1e64466813093030ccc5294959866630223e5c5fb0c1200441de802906da0a0c2cf9337286e610cc288015313e37841c38391071e18dc21e842f0c8e529c09883cb119a2a7c473973d13021f2c16a8958938b078c11c49a1983a0b64532495994ca2984ac68a5e914b5414266462fa16e43042038f82802318bc00889a08c5f00441418959002252641418029138a18bca4187950756229431b958f2752017c06b81d903a60bf418488410202272421d98a313952786248869893bf1a6424a8c068c5f188c0089499050600a44e283ab114a072c0e984410c5d2716008949903a62714a41876706d60bf401449c580224ea4112949900be035c0e980290b3e0bf44e2884093bb472c143909893b717dc4ecc7130b0125d659d86c50b0124e666c94588fff5d6c358851d19e5067655f8aa915760674be547cb95662ab4aaf8aae802300441298637007625d237ac4d30985109624a90e48787417c829840320a905d627991df09d503ee0ba8cfa802300a407d863731ce0c1c2cf879d077a10e421e955330be07240e582253146004400783c30aae130c12f84e9027d03ee3ff80fa833b109455440fb8052067407d4425957a0cd4549419d8c6e563c2cf85fb119a0c2422d40fb8052096c15f8223044a0c24183842529061d9c3b48637077a0a0cc5180fb28220eac0ce87cb12fe1bd414a969f1f111f2e22b84f10a86112cb5b97be833b00a412d82bf0446081c31b83bd2d92067421d87cb2af503ee184820905fa09d407d8938884b167c01483070c6e0ef4184825b044a0afc0088647087210f42aa98a30986109207dc3bd071e09cc0fe80fb1081271e65e89c719ed275e35c892093ab2abc5488ab12ef228ba4e9c1f3145d27462aa84c29397058414482ba92b3094c4ac82c293935fdc4bf86f5052a0a2483f49c585f20dac38b858092df433c86284051f211bd637a8e8f166225bc81f49c1a8123e224dbc79f209926d6860879f211926b682f829522e1266e34c9825028e3ac24ccc48b092a43724c8c0fb2835261e2a0844a92f325e4a048f7e92ff426c4bcc295250525d647c8965803a4ec24aac95512af255c248849324b1255e9298495251525569bb911d12a7123c89344e189c224a6884828720bd246e829828722012206849828723892066823879f1fc51ea66878d130a562f0a270c4e10daa0a1c83146ffa3a20a1c84f46e793621b1c5188147202a1e7c7f046c7892a124c977466ba20a0a1c82d463da39a0a1c84d463ba09e0a1c87e462f887a06a22f1c5c307fd145628a91491f4e10148ab45158a2a10242018f9c8a2b3e6c203914087c745548a384051f490f2e36386c30b010c665258aa3158e20cc56542cb8e2205be0b7851485471804098429391460a8c54c42918ade5a8a142c43f0985092632a891a8357225c161406395962b1c9b98a4a8053018c0148928810733242b793e2805300a41418063266e020c2cc96c327d24f8c00994170356178c4e289ac83570a0c03180830b324f8c01493e90026505cb61933705260a4486190cd1f1d03f69f480450b325154a3185c10ca21e6435f84ed0c760c3c3ba86030e2219ac38d40838506018c07e81ab010600a499b89d50506018c07e81ab01064cdc9f1856d036e0b1c030801e81fb018ca19808300520a0c03193371396007c033935f28e61b244ea804101361ff2041c28300c6020c07e81ab8076083c0db942d11f103f6041829300520a0c031933701fa0aec9f1856d036e0184163408380c650cc01482930506018c99b83ca80531914141806330860054c289437266e00a4c548957050a0a4440c40299df618dc1de80630506) (ReplayFast.packedGroup 6 0x1b7412e829f282252a4143843b0506063cb6480292aa20694184969b014e396c0319125250a255c7fa9251033a01dc265406380520db451582d901f6271c3c487ff2afe01dc44c8b31163e550c59b405385060044b618053015600a418397a30322137cbd182f480a700442f285e10bb600a412a82892aa607940e384d909e613c4b998579095210ac1c3839b0f5e145c01480110bc20c1c14485e50f3a095426c84f12e6615e41c3839b2aa6072417e81c709e6126408085db085612a43d784af07c2131c24081cb03ca0edc055806300d2331c42086a7014a097418c83e3059a01dc0a98053067619ac4b343e38022173c205973507c62b043808ac88817014c19d8a951482147c54b40638506063c00885cf07de1354205813110be217437d87dd113e018cb9183e3059a15fc6404579850600a400885e1060e0a242f2818f09b20c2405585db0af213cc3ce83b708961bd42618131001e18042c0457980520044144839b070e09542f284d909e25ccc279955303ca14d431d85178af2145c5198a390e021a2a28bc02906da0b3428b468b87c627c45118a3908da28b231dc283005200442f083070512179426c84f30a6a125c0c7879d085a1464184839b070e09542789733098e1204aa981cb039207941db80ab0c765d1c31e87710d82181c12e805306330c6416689d480a700a41b6805306761a2c1668c790e063212345ca9514821a2c54b463bae66131c141818f0022505c26a801b02625b3c37d806300a65d0431d8881272e211443a86ed13b9014e014836d06761b1c1668c7918fe2e1402989668d8f0f8c54a8a410d17014c54744d9802200a42f083070512554c0e380ab0bb6137c26c843708560e6c3d78add267a0a5486f44df8dfe25e226cc02906120a0c00885e1060e0a242f2818f0156176c26c84c512fe0dac37f89d7001e1604225842330f9136601480110bc20c1c144825507360e1c2f2879d2aa6071c1db80ab0bb610b4345836b0506063c1fd84d900520db44bf86c709be28a428bcb19159e02bc3d444d98e22145c26c81308d170a0c00882790036505c1b5457980c62d5c3808b4e86d7272c14a81b2851302ac14482f5832200442f2891504aa00a41b689ed09e21374be2973312850a260c88767005102ae14180112d8602aa0cbc6070b0102ae00882830bca063c1b5879d08760edc05385e10bb600a4184825500820c1c17e852327b60e641c3839b032e1f2c064868b03ca10fc010809d0f5e0bd427986f5090204c437d80ab00c700a41b68063059a27546568ca7051232a428e893880c700a41b6806305120c62055c79d27b6079400885cf01560f8c1668c8119562c643c3938287c727c45648aa1146a2a5c5608ab50f0e0cec06a8578815700a41b680ab059a1ea41f181c08f532b3c56e95fd16250f8e26e83e30cd72fc464240ab8f3a4f6c0f2878d0abe2264416802906da27c4055866b09ba29044dc8a8e8cd700a41b68a2d295a28ca17ac3b70506063c014836d098a18844b489d913ae266c3d482f513420cecab882cd15290dae00885e5122a06440538283031e1784014836d04aa010417e87cb10320dac4f697c509ba070454844df80220a0cb61866a88d711ac26f49f5850625be2cc93e28cd725bc33549d789820c4451842f593ae0cec5ce8b9305ea2e5a4b3c967163127668fb82892679275e56f833b1735272e7c497d5218d206619383290eb61dc41e5809d0c0d1d9e3b3897e87c70f8c0a38819202d27061dc8131136b05144ec49b18c0e1b02494c09d0652246e3b889b482a73fec7cb8ff702a63fcc7f88ffd131e13dc3fa88ca8ecf0c1c37fc9c112de0a548b446c7a35a0a54836463d81320a54150d2571ff61014932429385fa0c1c4208287afee04020dbc645002306dc04381b700520a0c00882931ad60a1a149c44100210a1e01b819727320a4a008c01105061a243118011802200a414186ff050e0c246fa897f031e639c4e58914850f00a414181b705fa1bfc6fa83070612094c008843905425e8c1c394c9136218f43358287087a1b1c26287a912510a1e4d882870c791bfe37f81b7002200a4141825300760c244c4818f0c96639c3b4891513da06dc035801100520db49cc8191111e5f14aac89428dff00a414181b705fa0c1c18482530022191c21c82a1070e4ec40ba94c900ba120437f876712350a860db843900520bf412989d7036e0044014939927620a8402c805d0dfe0c9c1b549d780520c2422d86bb13ad27ce3ca964093cf14acbd4435f86be0eaa11dd4770de21afc11d49d599522e3c65688331915272e747829513cd26d630383ca92d34734144928292cf0cec64042878daa47e414390e0925346a499d84bb2459246e48d8929080643bc14392049253479c14390c49237433c14391ee8ecf1d9c49489b5050e478c3cf91be8ecf1d9c48d8967050e46e425d917892cf421c25d90668ecf100c3b3879f23760a1c8444767a2060a1c82a46ff91021bfc2019095050e471a37ac4f10dea13ca2f1c7950c95138601b81970cc90dae0c8896912290d7e17e836b02da05a442041b786be0a0c270879911f6192c0db8633128913863b3802906120044141835f031e639c1f4830705fa096c10889153146272c21d85e309c11d9e141802900220d7c0c798e707d2081c3e5830705fa)) (q (ReplayFast.packedGroup 6 0x1a1e01780351f2d17fe2ff860303b91a0634385630d0128862928ac0943f214420b8ff2943b10e47fd46599fee1cac7fd43658f3651f2139c36506ce09cc32c4381809a149c1c04a17942e33441bc8cfa943718dc30c8921079608b42e64a19874a285250bcba7176927e60e889f8942b18a4c3449d18d36131248dc7791235228eb8a833718851e5e9be83e88d33228c34c849313a11bc63be876f0de11b1621684c28bfb1e5c36242a38bfa0a8a237c53508dd1cf6249873c938b13b44e24a1387761afc2fa4a1185fa0ab2392c3bb0e490cc619e83311655283e86f818122cd282e5058c1c9287250c2364a0d892a1e7a505c833181527f613689fc8ecf1afc3fe457f8ece15fa05ac731030e02d23b3c767187a0cdc5804a0980ba5aca502ca052b71281e41b88c4940b05c4b04493995da2ffc1998c128e271c4cbb3836287c70f8c49c8cb7066e2cd2500ca0116b1280e659830e94032f945f4865717b527fea9f880a83c74fdc0f1480d901a21124fec22d0b0127ee1e5888e88e3120423848d591aa4dbc70c49f98392069a3bac7990ee926262f2898882ef1e3c0bb43dd892a0f724fbc78f1c451f4600887d08e4315bc39049f5892a62024bac0332c8925a600895aa85c3004417042df80220b7a47dc97512d11c4e38988fa93e30a6c83b40838536020a0f1c21103c51ade00886b6879f00441e749ed8b1a3c82403c3d5100d278624d8d808277004409d49df98aa2f8416d8a7093bb0b4c5b049d986862ac22cdc59b306d19be337819693ab2a0c60a8a5b05a62fca235c91508d5207e76b881f1d3526e63ad832a85af0b5c4dc49d1890e278497649c7984230541a08aee85af0b5c19e834319ed26e660c8c2506822bd24d8c4f12fee580a4d1c3cb0659204640891c49343494c93084051fed20469258811230516de6af85b7239925664ac93cb2505266e59389c692ff0e944b04979a31609047fa4975847e03d24b4c0f5048234fa4b3cff7048246321f1c3e315dd2576b0994f327692566928909b250649ac2c680331e7524c62ec8799094e24c249cc33d06622c8a48bc7990de1241e922824f1fd511aebfa846b120e0de43c481ed190e023466649159272245a487c915121d11b62368b3c9287256457c4939859e0dfc1b88c8c922f0b3c5c3837317212456a94837f06e23042487cb6d30b62d8247dc2f306c9238e15885b691bb5fec3f347358f161cd447148a991ca1d420cbc7e7032d028605082809147301c4ef92e90d310a5614a84c49103239409847518f2a1d44af081528fd318743ca87e90f5a2cea0d0c5e508b2068242fd8a30b7e5ccc1fd4819961631cc1a08c5a90230ac440847ff85de1f9a07dc795042203d407d47dd92ea04c23e5c79911f51bd62e7864511ca1bd436d47a98f522c2a333c6671601195e1bc86568f532c0458797831599171631b85c48edb067c396978a8ecf0cf41988afc8eaf0de462346ff86e236aa37ac67102a51bb646f81530d971bac0ac81dc8d8f1c3c0a946c58e1a04c2345c459134519ae0f394ae8ccf2c3c1b98afe8cb71e3c3c58c768c7b50f49d9463b8ee226c231ad82b18ba0cc4621460189e21b2466e459b8b36317419e8b0c8b370cfcb7a457f97ba2b941998bd888b3237435d84588af318cc31a859a8a37084411a81e381ea078a28bc1d51151138689b92c1256e42b495684df890e1db226cd83516d1132e0e880a50eb511c623d831088db307419b8cc088d7338c6608cef11ae326a205caf518320ccc60243e3982a0ccc600439b8d8a17321c0c51b179d0dae01184f086bb15b42bb86a484f7505c1fd801309ce206a0dbc60304f5063e0c781b7173e0ddc5db4319a4ae424c14791c485eb180c09842d7b07e2ce216ac79911f6562c32586f1059b18cc34642c98c5e058414782ba853f09ec13c856f002a083a14ac75709810a4ec4d827a836f0dbc1be8ba8833b249c571418f86f60e041ba8cd281f708a407d41538f2a1d3207dc6170c3a1eb4392407faac6008cb50406186860cec5294053922e0eaa007c3b7001e152c2614029806e01fc0a94011836e014c008802905060a4c03080fb0f364fa49ed8387015a00540e59463296d03ee030829300a600442cc95530396243a030c18f05260a0c029863701f60ef40ce801100524fa403082fd002a018c2dd9463313e36740ec9498831f00a4141805300220bf4b618599266e0a4c0ce85e728aa16f42df818f11ce18f2149c05300520db414183e90f3a50041c3839b05260b5c164895d147e29fc544865702aa1e24295829529490a4e014836d2f420a4c1668bf516b62fb429580af2bf90a4e5288a3b14aa11b45304289b13a179c36085bf0cb64fdcbb784e4833b014c4fa8010832301dc531418faa724df20a9c8a309c103ee07d82d905ae2baa07dca2f05aa2892065c4992b8d018e1de82c7058616ec06b989e80c3004401482832d861d9a029c0112c9e0044030805304aa617a030c0110bca01840298029050609549be835d03b2035c06c829280c3018c02983bd050600442f2818f0bc2176c0148255060e4df41ae93a903b2035c06c806106d60124ae3802705fa1b74235810108e21b2c33340ab8a962742031c283005200442f2818f00a65b24b4d8255008255449be835d11f24ea417e838f074e069406581d901d2) (q (ReplayFast.packedGroup 6 0x1dec150819f1342199c3988c7518ee1374622477b89021dec3208649282e291c268801d0242160c4aa8a1f238a481c91c924f1386493250fc687151d2556938920d23a649ec4e192468ef7085c753877b1a7d0bd6ad782f52d45244635384d50542067c4d0873118be31d4b898c7690233fd49289283005e0044218843f24d649fcb138491091e44941869284801f56b4007879d0fa11fbe2db87ef1fda460c55e91c48fdf50140e788490bda22fc8e7874923a916de7bf909320ea00bc55f41dd9fea4a0c0ee909b01c20a642db400fab5a003a3bdc02f151d003e4aa84f109e61204320879d27b6072c9be8efb076e1dec0088a1f047a5b2c2ed83070fde2444216800f0b0217a415184d501320a840e78fed01c220423f7c79d09e61204278864127b6072c9be81c91df60edc22595e1092e2aec04c974705425e2c36085e9039e460c925924f249a07fc3f74abba82e1354025801b02624da455d8fed24ae460c8e29093157b03844714abb87a21a1c5148a8f225649ec8e9970501de0802547d1c92bfd28a68509627212d287e3ce93db03964df477d87a31fda3fec7bf803315762a3c7e3477b8f3a2554279848127b607ec77d836d014e591c21f8431282e00444b796cb0bb6010418482cb2a9e2684150978b0b161cac3bd8c7518e236145c149558f3a4f6c0e5937d1df63fd40089251005e4a0c4aa909b01c2256453389111abd2556183925106da10fc218830924d62554b13432f8082026c4f8832f2b411dfe2d7877e80e347242408a29157a4c34aff860f0d0e01c445d849d143e3fc200cd25500323fb2567cabd158300cc55fc5ed2bfd2af68e884091f8d2aee14785ed0f4657fc7f64ab98f462eca2fcc329064e0f2c0ec85f909952ade0ec84ca946f29b453c8341144d04660e58119035127661f2854b061d27462928d1892ff535c44c882d12be2d9c9e88b5e92bf303427f49018c0a028c48087dc86fb14ac4af437786fa2cf41bb8b2c81b7036c4bf8991b14604fa4bfc0db2b16588c4b6899112fe5ccc19696b9027d264606d93c892ff56b44734979818202ec44749438f5a6102498caa71449234e553834115451cde03b8aa68ddb1bb419e89d88ddb28bc19f8a36833b250c1a1819c8983165ca2a44a78c6e27fa238c31311a50a5615889ec83bb26b44bc40db92da0a543e580db042203d432084a70bfe1b841fb820b06062a644d340db8dda0a544b689ad01b6177c3e5879912624be4319843b03ba114437984ed12fe0cc4ae3843708561ae414c82712f5e243c96392c10e564b120eec69b2b8d036e37689ad02b20a542ef87cb0f3225b449892f90af618cc39081dd08a21bcc276897f0d7a0cc423883e309821ae421882ad07460c1c0fe831113de2644010801d01b5130614c98df03660d4c396972a88e30a543cc896d0dda26b40ee86f308a225fc498863309da4be42ef87cb08e21ae421882ad060e10b44e84471890217a44b68283053209c4260890f200e4a64962802f2bfd07763cc89310c664be40ac87cb0ce21b8434d86970bfe07743ba86fb08e20cc420583e30f12149c2ac889b118e1cdc1b694e7121d2aae11f824b1f691bb614a87cb12da1bb410880f50c82129c32883f70d361c7cae394731543497c7fa840524a1129e3cc84510de613b42538aa104691bb614a87cb12da0a0c49892f90c661c840ac8ff52506462c1208aab24a210ec84d80e114ae298452897071abe0db42ff86ed250a1cb45324aab8f32101492f8aab0de61af41fd4aab82b21b842ff82a3239a357c4f6926a88e31afc47583030de50a56780989d12da56b423888e70b32082ca2a87e7079627ec4d69733146a1b7419683292a5a29040e483010606510c3248725052a571c21d9867121e5af21a9c35325312aa6066975a954f2bac1698ae6938f5254b99447192da56b4141939f1fea4a0c2f394550b7e462c92f8241080a494421d909b086e038493f8a5714c2289405a94ea852b11c414a89c69547306c1698bf6953318dca9f8a98954309b41fb4a9ba30e09047f84a998ffa00844054a958c6e23e2549cffb0482464250bcfed0482460a501d247247e490c2c89248924f40fc818903b2082164624285908983048450184c0833b249c0ce8b3d06e22cca4a1cba7142d18d6022984288db18d4c1c433188da0cc44a14a8f870e0a7a38dc6030e35171ec5185c68d731dc435c81969513335c531496d9512004454987991d8e501c2768a8f12da15fa549c01112da166c547c7a31fe925b654480112f463becaa7838712d61e8c7fa824d207925ae4b58be512da2d645f4881317b52a263228a8894035e8c77d954f070e2802544c15900221e8c81f813b266e25bc9f48db9202a3e2400b8fa30b1a2a2449887990bd2183c461884d280a4e5c24084912842410481d903103ba141c3104a898b3200443d18ff50b9e51544d68be515ca5e345448be707de1e34a624a8992d62f944b68ae5149e5e345f3881d0f1a227446c977517b2549c5f197950b365e8caa7810516b22fa4a6d8bda950f27bc8184a8389ee235253ec7990de5171eb9983fb2d72171c1964a49865201941934a47ac8e0ffa520ca2514c60d0452b43f78b820fda1bec37d06de2cca51ac59905fa28ce1e583288bff17fc3464a31934e5052516c5a327c528a62c4858d2519) (ReplayFast.packedGroup 6 0x784375820b05364ea4142830f018e4ea400386410bca191406d86e50eea1bac6cb843f12aa280c4878cdb2ee2259c48a91c2850b001c32085e50c8a036c37287750dd632cc1808eb1050a27521efc6d109ce03ca1eec37d12fd0f4e03b8aea865f092c11f8fc11f661cb47e14065800e17943cc8efb25f24f6cc43954f070e25b40e586e50dd64df43208645026206dc1978db905fa019400887a312d62aac1a5c23f1f263ebc1ee8fc280cb001c2f28db912da1bac03280110f4625ac7bf8ffb1ffa3e5c24a8240865f001c18cc5e512dd0a260ec820b09950a1e6a18d750e5a35ba0f2c76d2f1618442c58e0f118102ae9f48db9002e1f8a034c4e701565492032cfed06321e8a003c0650c4e001c034825b00ca56b4473973309e2036a034c065040a01a20d9cd8703bd01a6034800711ce5ccc278864501b5039606287fc80d356b4032c00700ca096c4b684f12e66239caa797a31df60e1c00880e503ca228c1ef4065800e01a403284f12e6601c60088e6e80cb01a403880070022206432282071cde1b7454a8a372d961904143830705fa0c2451a8327065217a43ad806503660a244e584e5084a073a144c32f12510a1e73782070dba2a54b998a370bb65b2c229828710be272c0d983530512038406e83c1060235745808c5d18ae311c7f0878d069654ea144c6410c9205644ec85810bd2139407081cf1f4612042458a86850f28dc05383fb06a60f045808c2d18ba01dc55440698c8a01a20f2ca79144e0cec53441c79ef20ac47bd406987a60a24278973309e600440389553039607240e381e52d963bec18397a330be176c2e780072a9e0e1c17e8309050e25641ef807711ba131c240879d076e0ffc03485571082160421385e90896125c31d90131f6a40740428fda8c77130c0e786c11f51130e7bb8f7d0f3e3e421ffc3ef09a2103c261885d0a32227c2ad8c61281a30d21efcb0b126e2c3449a8acd161e2bfca6d881c87a70a24278973309e6120400880712aa60724b658efb060e0db4bd1879d076e176c00380a72aa20c24b2389f12a9e0bf404e813b0c760ffc098974712b2155c38885810bd21adc1ef80771f6a404480b901b203a3f6c0ff83d287bf0f7c14a80352bfe1b064db8fe6852b3ea47cf8f93052a3e5235bcb0b161a2b346c28b0887bf00bc03b84052bfe2b7498d4289802201c477d8307000e0bf4184852305122564272842507be1ada212c42501c23e8c24a9040884b109482d46b7987e31a419d8b0487bf139424084c5085a0f7a272d01501c242f21efc3df1f463f843cf904087bf0384a6690e32c4e4342144c0711df60bf42918309040e0044b6583072f461e741db85db2aa2591c010809d0276256421f82cb098a18844eb8077124d01c6003896d09e25ccc473954f1df61e749ed83870392166414484f0800f001c038825b2e76004431380e592da0f7c55c40718c8a001a007ca6114ae29942b98a54800f001c12d80db2e76003c27984f109025ccc0088ab900e203941b696f12e7a07740708fed05322b3a0eeca572e0e2982072c071000e096cb9d80db09e25ccc0078011157213cc240986b0ea20ab4072973d033e0384b048feb19125b1448740e5af5e0262038c00704b65cec06d84f12e66004455c82a5000e096cb9d80db09e25ccc00780111572031c21f843109e661ac3a8809905364ea455396f100ee01c47f6409994ae29847b38a64800f039410280e505061adc00381dd09e6120414c859909e25ccc1b685cf001e179c2df80990542090427280e11fda2b047e34241942e2b0412044e594ae1b8c27246b7800e0a9407244e594ae298ca878a5284833f1c1209176800f0394003877b09e213cc32086490b320ab435b80a32b76181421489010d825dbc64485bf0502530427246b781ca0a0c003877b09e612042cc844b130e5784c068497040a01cc0cf85e70b7e0a84408876d0d6e29920cfd70501c22042039d0930d0e28a2003c0e5040a03943f784f309e210c421f8007018a02fc09b80c7313a120414185990536179c3608a150b7e0a840cf84e5134212743988a1f2dc24472003c4810506285c5498a9b12ce166414d96270bce287c00380730b4e0c3424e8ffd0ad63fca3f7c28324a24a0c14d91cd1abe27b4218926a8b6f6284272446994ae28ec1bf8a6485eb255c88e8953225903962e7800f05ea192432085b706da004423496cb0bb61fbc27984f109025ccc4ac970501ca3fb469f8f7f102200ccaff89010bda3f1a072c0e500ee2bf4586950f16011fbe7fa925121361014070925f10be25622dbc2f5002211a42ed96cb047a190432485cf001e1dec45484f309e21204b9989c3089624444e0941112b25c143f785b7061a0c0c07081af1fae3fac9fd94d11f8d25664ac8a269387120421685430f52256403b88112e09256653c8a7709ba29a2408cfed1efe5b947f8477b80223fd4941909b248203844ac80b5274511a617a800f01b613cc278989d0f461204b998fed1ff63dfc55c803307d21e5cb13989901ae2a6c644842885eb25bcb6585db05ea0c1c18482fd102213cc2788481087e130c26884690b0217a400882a113425e2c395858b0c1a230445886850caa48247eb8405240d0bd64b796cb001e20442789733002222a427884f30c8219242ed85cf086210fc48889c105ea)))) (q (q (ReplayFast.packedGroup 6 0x9f413c86032ded227e301827c86f70decab58a0e86f744dc856818325810dd622384450ea50bc601082f11bc10dbe44f837517420dbc5d5437586ea0dec66540ab87ca02ac09847578eae317a475c5ad0b7246aa472c5af043d170e2e1840091bb214404898a6919b3a8c9d042958032007c1f182bb0782004414a48a3914614a42938b829153582c9c748a398ea14b45bf489f98a62ddc1b88c4890bf391442f92ff0b164bf242fc5850b0e4c0242ed473003d2106150978b0e562682410c72d05752076ac4941104fe1c54287479f97ea308c60288d7183d1cf62c5873c8a4b559c29246e38dc61e7a408c6e3102207bc5574195832a2b1a408c6e30f3e2ce23fecaad155e147455947ef93ce470a3f1d4db0ba51f76bcc8a768fb700444ca479f83ee274a3bdc01118611de6530852714c91dcea4c82910585039e5358a7714da29ec0738a788ed330e45b78c2b0cae30d23adc54d0aa2154c67f475185a2326239bc9dd16b51aee35f86ba8e3708c43fe449f893e0402389c0d315091bb65298a5b14c2295c5328a6315121abc0fc855c8dcf0b4c5f546dda076038486f45cd826217343884265919a245a121c24304c917f61db85fc8daf165441040fd9c6603f2339c79b0ce51b162c38da48cbf153c48143c787a20f1a13dc5bf04f518e635f89e28ad718e44d242ff8f1a0bfa29bc4850ad5102e2ca865e870307cc29b42f39c6e0e04205427385e609ca264c6af0991149663a8c6f0a4a2dfa340c8b10d0114862908571283d16a62d48bd117aa14745e641d1956e268a09bc1d103b204da1e5c3cb0d751b0e3608187030a413a2d4c5a90a56147c68e46c1a236490c0c190908d772adc19546b98aee1b0c4d346b795ce2fdc1a08bee8d073ff47f684891fe5058ebef8a43154a0dc452640a582c6029233ac22f10151486b1a81670a411936c2e90408c771274c0e42c184d60b02316d2e32656100c98244cb89e25dbc26545b588063f7206cd87701b20ff217cc7db05f20b0224fc49f1b010b0636b82c08b53274468f4557984e30942958b6a8a231444aa445459f4a038482e4115822a253a290d41f2c6a15dc3d74511b1461f6cc3982c08a17074c0e581a681ef0b0c3ed82c10ef21dcc36b80f72fdd13e636b82c483372d5c2958ae0832b14ac56541158336065408a4137814a04da213c427258113960c090e689975f4c28841e383c608da261d009253610249644427a58e123c94c43ff8ed20ffa212d62b01fe1c4a205cbd30a422f2a1ffc7710ef21f721f1d02526424b7c20392fe87bf0b4c5fc43dd933261248624361985a52cc629434b8036378219acab30a562912197c4f92d6a1602151c0e131050a563968c5e84331e5410c4289985a0cd46144287a7561842142c0172e010a069cd909a803300642d4862c84eb1bb452041d791ca4f1a039c4d30a15018e00897a6800f01cc313806305aa001a039c06304b60044003879902761f4414083e90f2e0ef49d481ab03b209d40eb85450afe5cec03942818f321f44304825b00220a04500824b047e09347df428184b60044b9d8a0083cb0c2437341e1959a0ccc5b840a18142289a0cfd77125221cbc94440e58f1216d4a6b40db94ca295c1b98a5481570d8438d40a1abca29b204fc6bb0d7101ce5ec87a315ca2f94be08be880c7001c031854503b24df41dd87990d7e58fc47585df0bca0bbc44687e7054613b430183e902720a2405f80e480c7001c2f285cf00c60edc1de877701ea23ec0ac86eb00e60db404f840b048207dc00883e9154e610403b83311aea1e24a6285b90c8a085c2c783b706620f4407a81ff1ade1cac6b2843f1a5210b46a996270bd619d49da409f91f60ef41db8d3f0e6e0772039c8fb076e179403982410c8a1ddc1de83b712c20cc439b828680e723ec3bb83bd076e34fc7558e8b07d261043228ea70e5a0196532807715f1018e00385df0bb217942e787990d9a0194320864501b61b9437585bb03c21bec388828500e60cc404f836d00c60a0c1d182fd153e0c1c14c93a90142102c120837d0f1255fca2c8aa7289a22742c5807710b61044055888d0c9a1554c12868311a22134a0284c2815717a41518295006a1254aff40a19556092c1a5409f80ca001c2f285df0c82176432280db0dca07840398331050a1dd42dd86eb0f3202ac10582ad0c0622342aa89d9020607940508281013e067c09083e3065e102c29387890ab222743ec824103ee2a9c03b814927f204940cd81148483260452b419f83fa067a0f2d37d312a2a540ec8557023613aa0cfc0a10502006c04f83de80e70a1400385df0bb219042f2864501b616ec38886e503c21bac032879903ca0db4031828307460c1c14c93a900e60a8c44685551d621b144ea40738bca036c22585490902139c03998df033e0a8412081dc80c7018c1f441e5850a001c2ef85d90c82179432280db0b761c4437281e10eea1bac3cc86cd002202ac10582ad0c06223432689d907ba045c54a82810036505c0f282a087bb001c2f280db0633582422584ad0a910a160038319054a019400385e5050a191406d86e50bbe176432085bb0e220c6405381e10eea1bac063843f153e0cc4197890f0816257c1be83dd16ba0c4c8ca4285800e0c6415280070bca191406d86e50bbe176432085bb0e2210c403283190506) (ReplayFast.packedGroup 6 0x39ba19bd20f0056038405987c1101e0b841e092192b7a1fe2139c23d055e2a541298fe900560384c4b82de844b0a746f098a9241e004419682070bf6167c0798253044a088411182551fd216044ed894501c209cc1c388f0865b0a742fd859f1cae18d400a830f31523784c4f83871392166a17fc43b24350be62048fe885e31594ae742dd8c121cc43a98c508557410497a84092685099e4bc9357065907f6102808683cf6014b9141e18752031cc37830d126906c6a2a81ab810e001a0b4c8df30d5057631894bc829b11040d7412fb0960f9a096c5c72c050496ad194f31c99047e3ce9482820b06bc1bd80ac82034acc39592b481f704ecac740f381e604ec0d540f381e6012401d800681e718dc2cf82f930860ef447c82c702d20bc40ec80fb060e040407989210c8e1552079c8f93086176c07940fb8b3e0be42fd88f902d20aac079c96504b503962d9896c815b02b456640d1908a0f9a056cb7f01a22e0c3c48a3d01e62e0407280fb16b201d4bc080ad122d03ee0798b8101ca03ec5bd8a3d01a22e0c5bf813b020a2dc4095892a820b563c35e879909da5ccc22d866104522482072c0f3170203ec5bd86bd0f322dfc0688b830f1207cc09d97211136231c08285e508b6588c33884e716f2228cac7860901ca047c3818b7d03622dca082c0f3170228f45ac82db020903ee0798b81147a2dfc0688b83025a03ec5ac807505b63704082cb75066e02b60568b7081f703cc5c085e5098e1e6407d86a70b62588a07dc12d16fe03445c1878903e6157c44e88832e122dda079ca3d16fe03445c1878903e615340798b7b025a1ab42af889901f62d64092834106762dd45b888c9020a2dbc5b995910c622dda092c78903e6157c0a6889c81f701d41a18dc081e728f40688b8316fe03cc3648b7102560cec49540f38d9a28f40798b75124e0b4c48b813d2dfa2dba079c13b076e1e7409886fb16fe1b3451e80d117061e240f9855f113220b40798b5909ba3becaa98b7106da0724b5793a12e665f3c1ad82e307ca08a45bc8b7312424f44c738b7d282e5eeca9e40f396fe03445c1878903e6157c44c888b00ea0d0cbc88dc116e206ec36680d117062dfc17283ef2c06549c22a976f16fa559ca4040d196fe07cc09d871d01e62d6403d8a3d05b62dd40688b81124e1e341a182e50baa03ecb9a9723297253dc1f78b7b0d4e1d7c35586a9113a22640dd96030bfa11e442d88d9105a222c22a8b7d16e65ef436d82d10a0a27d42c7880706ad03460798b59147a0b6c5ba83b70f2a034409d8695024a2dec35e86ef11be04c2092cb7f01e62d6451e82db16ea034409781f3024a1f6444e855b0a32373418f88df0d1504be0798b5902760cdc5b889e911be279207dc0f316b20d0c5bf878d2dd601d451e40f381e6553c5ba40f396fe03cc0ae8b8101f61cccb83889d06da236437a40fb82ba2e040798b7f0f220344240871d0e66227441288d9025e2dec07d8b71025615f4aac81772ec20b74016858703bb195407689aa81f704ecb9980fb0d1104be3c881f31c3e5be4bca8871025e24f20aec0f301a21e4c34a85e50dde2dec0ae867d16e105765bf873310e22274035882529f655f2079c13b068203ca068ca3d2a9e2dd416d80d116b103ce0f08b8102ba2792068c0d103422e02068cb7f16f2553c5ba8733113a236451e813b06825f1406882d306da2dec5b783bd03ba185c30e87e907fe089407941dd8f2a1bd43e8415d8e121c2c2ee89e8829b1f640969536826757444ad4125825a0532079c4793131036e3c6878918ed03560f9815d029502e62f68266811b5e3c585407f83fa03ca030c08712d9003e00782d514c5003e3668a25001e192cc73879504ea2984b91889d104a077404c836d01b64d4417182eb2ec2294a007ca61144a5c8c44c886d113a23643ec978d010e003c52d878d0d9a023452e958b121618ac31b8a5914a252cc1da80d529de0fbc03082ff07e6294c09e956300fe18ec1b597bb0c02299428a8a5f07c6147432f84150d9e0f1c97b406187de1e3452e84e32a4e555c0928a5300c2132452f400f810e02e409984810d9a61ac0f381dd06da22143bc86ed001e602c04c41e7810e02e40998a610f1a2894b90889910da22743ec808d14ba562cc7397a30c6e28ec52c8a510cd652cc092974c82671b3413a95ad12d902e624086cd09e501863c68559113a236452980612ab2101c05c408d83ce298c530878d026629943ca89612906295c52881f9011a2962099c1e70e3a04ccc73864b12ae28920f3c7990c962964a418a510f96079c46b8a5283cf18cc3cc8638826718dc52883b50ed618ac532986b06ce04cc51d8a2503ce257a1b3c4cf14c504ce53186ad0f0e154441388af0e0629541c5816514c6602c1c78a5315120d9c099977a899f2964315888710e6133a4b0d8e7098e021c512978d12be3ba4c0a84f112d9257e530863714a2296453287890119255e52b81f10f32298453182750e665e54438889d1106101c9a9495586da0f0477d8a5692a704ec27c83e8926f095412c80068c271cc4309440b8dd6102a49ac547035d24a63ed97a50eb255644cb439b89a20e6a475c8eb171a4c4a48bc011122d249e5668b7f16e22e0403b9558922f55945ac491594162d82488c36b0895240e2a38752920312b4258844a84fb)) (q (ReplayFast.packedGroup 6 0x88605091750022064c83181a31f5600ac0708221229a08ec8868937052a293c14c913f12aa44b214ac1a31f56092c896423b8b1a18f2110c23b03463eac0c9906301c200ac00880a122ea10dc215916f22be628cc4a80b5012217acb0990fb227e08843df87c10f92238c428880f118a443420f82e10c220a6428e87dc8477068c7d5819320c603840158011014245d48ad95c722d610ac21b84810196457c8b791652c26620c27b87bf07e21fd2113c7b72c2508861259376832710ec0c98599014245d4218915f008200440d18fab229a24dc2c693b5041e4f9445d82a5221a4dd4202913f22b65994c5190fa8327068c7d5819322e5028605081a31f56093c32291728143028483181a31f56111c8a68645081245ca050c62703463eac322801101c2293c14a912d0022182411d82270442028211dd40f2f46553c53b8a6b015a195c53d4227a25a45cc0d18fab044e38e4203915a844f089c11d8a36852b004452781a304b50a462dd896c83473c4c8b980872762017402c915b080645ac8a684392b16262466e4193881210ec8a640fba1b2134486f409dab8e24da04bc1af015902060ec832b052101fe2958a20807f0d9c01f8375061a03ec4f882852a32591c04e8081024612c40c9939900fe11040d1407f86ea03ec142803f06ce0204091819309ce546404b964713260c041838db90dca0954597832900fd068ebc389470c0e001c1328799041227120c9c19306ea03ecb23803f01020a1409184b106020c1c186800709e2628c9d0844130ce001c33d8efb0529064e1ba80fb007e23fa040c37501f6591c01f808106ea03ec183830d0326068c21d80071df624dcc51844130ce0a520d1d3ed12d9064e1ba80fb0da2546207dc19306ea0c04183838b07b60d9c0cc82e9078e068c1868441314a048408183a92b8e420c00880fb0fb61dec0038937084e01acbd28cf92b160ddca7b83292bad0f1e332896c875300fc0c9811703320d9c37b83a885d30dd41748db9062a24da174d7a3007e045c05e802706ce064c0cc86f706ea0ba41c5825b07d104e609c832684771e6411d42e98326045c0cc8367017a0ba21bbc3770ccd0e2e1ba819906ce064c08b8301060e00fc1c583a9817a009a1c5c6f728ba320c47c4375818e0c0414d82a9061a0834102838b05aa10c43cc8087007e027c3798d97062a208c00383f706ea5b24ae0438b840a083415283010552021c77d803f017e0e2c43494552b1610ec4dc88e700310e2e04383878876001a1bdc4b12b8d0dd648d89b886d71bc473743678f021dbcae4833708760d7e07a821103550cde21d8936833f067c92492430e56491a196c0332cf50bfe2488093806a024a17cd3b50122569217bc2ef0d710b0e47688e884af241c126824b201509163299696844b189c99b40438b4212bc02141a5a72e1a0442540f7a8aa001a01cc0391b2d02e612b8086805306947f480b9034a3fa4907824b01ee091490d933705060894014908f034a3fa4015920f0586446418781470532470407095bf0f6e01f2161c315246109161229221034a10147f44245834a03dc161824505bb4cdc00340b9a46a102490d95c7086e48cc05c9119096248c2122c029211e03dc0d28fe9241e0b0c8c0824505ba56b4070824085bb2924161c0f710d108960d28fe901ee0892144c20d041609ac17b89fc844b012c028804f244246049af85cb274210020d2c08701ef00a48478225246e483c10280f724323bec14b81a52d86094c4c4958b065239ba0d2c029211e089491b80f724320a5c1028289086e48cc3a98731030e273c5c140f7840a089490780f7126e0a2412989892b16004409d832931ce39ba07bc4370ff20c1c1028029211e089490792330306262400880ad2d6e5e8c07b8fe904a60c9c21595c72aee488c24087c281ef004416140b98052423cae3842b2446137c9158499246100a6020920f00520814106829b054a470490c830f078202e48c080f7047e0ac4ad68bee817300a410288692442523c7f4843b080a486a014c22501720c3c0d289f12c8e00a416e96c330d604ec34498e706bd0b7621d82899fd2486c49b82888053010499b93e9243648d417c8e870051069605c830f2232089491b81a5071e48cc16e9223086a504490d91c1006a12442f680112bfd0b7605c830f034a48cc88c82ff044a48dc01a84910022589a05cc0411d0e02e40c98199022e048405e802705d21bdcae3800681730c1c77d8225246e0c1c90c951b23820a340569519011601044c98363050a254c1129237060e486414680b9088a0dd4919873105ba0dc462f40b9844a48dc90c828d0bda486c49b858d0c1e22ec9ba80b906f20dc44428c5e8513102491a4225844a110484742258022189c11280a70b3e0a24196803b30a2094c2fc432d865a483c7f480e114da0f0490c82c30ff10cb6144920f1df6148c3fc948f05863fa2144c2252382182490782890f3a5e8c056954f1df61fe41618fe9010e094c8c0825f2fba02349d482b11872195c61542c381c256f2144c289044a167c16183e90bca186413242c38276483c16194651fd203840504289844a4704907846d11e203847f4825323020ac4079827385121f6a112c59f241e17ec14e8011065a081c112808b004209cca64940f047a483c19b8fe92d86094c519835b84ca) (q (ReplayFast.packedGroup 6 0x15442a68f131aee10147818f5b2b8e10dc21584b1093212047b28f310c5702847a181830fea2244298462588623cc2310c1c100c5187e2a1853d119a13aa2ffc5e513a917d661f83331609173600880ac8b87162cc1045bb8c52618a2c1c0e1269d102e05681eb03d229b2071c0e30815155607185c28157038c055454b81c6173208ac0e3022901ce071807280d3038c034451781c62762267c0e313dd12d607185fe88db038c4e2445781c625321ecc0e30ca10f36071864e878b038c1ec43bd81c617d21ddc0e30c410ee607185ba876f038c2c143ad81c615521b8c0e30a950dbe07184b486d7038c22b423381c608ca098c0e302610bce0b298dc809b0bccab8804d1a1a14ac68441b3892206ca1b1c4af298d063e0c7836281e7094c079436785b629ea131c1f104c50d8e05686ff0ead0d7e1f18821003d0d36125823f1f790d262e4871a8523038c14842c18ee226d2010c015004105debb0817705c619c4187402180420b0217fc4e711990b0e31b83cd0ce6260a15bc6252b16038c31287951102192a159c3330e6909ce07682fe84d3125c07f4217847a021c10b82691f7e08fcb9d4269849a5cea10bc24b2e75069e0ea912f042e44ec7898f990022069c89e843b086e414421595c72272038401591330bd6133cb0980a10f7e128c42895ef2269090e25180a0842f075489782170876414210bc2171f32069c89e858500220754897802b0856064c8994217834e44f42c2801103aa44bc2d2842b087610dc89990510bd64ed404888bb10a2107caef964d226d076e9ba87f1048507560ea8f9903b644ec20189bf2261076e0ea8f131f3107561f0806b080a44c40e6d8a3000d0716363894a8367123c05041ad8056064a0d3c43d0872189c311813b225e44e40088645088210bc89d9051035e44cc2c484030a4a228cb6b913109ea529c42298a310a2225c70c90fe82b309a41b181d3058503d60a38183021d038e07187810ede03d478998ea81eb056407a821104b60564008878107760ef41db85cf034e06b4322958f2f4a1f6c737972f12b1069e102815982b2038c1de83b707d23c5478988fb0c4e571c4988a190856069c2d280490eee0ee43be83152bd2032c4f5847903661f2c0e282fd053219ba0e2cd431d16051c6ee41b381c6076c3be949719b9069e21b80e2824b060c09240e381c6069c2e787810ede57220d6c01107760ef41db875881c7038caea87810ede069c2e7864a81c70d7c0d385cf01ea0ef41db8205035a0db418482fd0de21f6c07182b11c821b5473040e3877a0edc3ed801101ea0ee41d683bb185a30ac6148a6704e61e3c1b580dd01c639046918e67078a0d340e241ad86be081400881a70b9e03d41dd83bd076e06b47218e8b056209cc61486f106260c0c73541ad834e085c20185cf0f021dbc3258609002203d41dc81cd03aa0ef41db8623087a10bc0d685172f4a1da41b796d90a4a07dc62582b705725b1a0d3c1a7036639643c0876f2baa192a0d9c0f5042224dc0d541a7856606cc07a83b9039a07541de83b700220ac41a481a7185630b41b88373015a59d461c41a78692069c3138ce91d4d0d260d381b31da23b4c313861e856706cc18082b31da239ac3198e8a856703d40d982b100221ddc1dc876f077a0edc1a4830d18560acc616874f0a8e11b21a4c0f503660ac4180836704ba0ee41de83b7055a19147408349190e0f0475241a784ba06cc3bb876f0c12069c1b382ad00220c343a682b3836603d41dc83bd076e0ac46168c2b18720dcc15941a78c1209740d980f50562069c07a82b10022085c4f684311d7633a474b41a7802206cc1dc81cd03aa0ef41db82ad034e30b461580ad06e20ace30f8ed08367085c07a82b3060e0044315861f054e0a6417e863d0cbe0c2431d858d0365197e6c586331b2118f671f86331c8118ee7028ea71ee22834741461f877a0edc30f463381ea0eec1de83b7047e0c4c49b8bfd0dce294a315c2b3077a0edc152861f926e0fa21b5c0f52b6a362a159c3071c02085c15980f506d60a9c14c8f691cb2077c402884d272e0c247b6436b80220eec1db8ea506120daa159c01101ea0eec1de82b31b763a046588e59054a0ac461483131d491876076810a838b20fc18e81c48c2f1704518460f8fce18dc35c85c48bfb1344af545b38b6641122fcd51531cd16ce07090e8898b131433f45b1852e17ac04888b529e63b8a272c4e5030a060c85844e589ca4b222c9c8cf118515f607788a888d7243c2358cda8ab35824225452385a2326463d8339192d141654a89d489c71cb42c5895089bb1cb42c585ed1c9a22ec9ba88170caa2b42267c5eb2c261f2446288f7086e44e2099c1332eed13262c5895c898b159c2eb4479840a243a236c3710159116e3228592888b12443f644358b1a4ed210cc645043109ee2cb827a884f1b8c408419983320d9c350406980d2131207ec25501f91056103896287ff0efc469407380e627ba1f2c61f14350f6e3c4865e816b0a5c05a43c7a2724ae4245929b00864b021d4c5c72a4d0e2e2f2857886eb61ac3ca874b0d1e23d2195c1cf2c4e17b47e742e98d861b0484e8181224d0a5605688a318d614ac63342218022277a0d1c011032703844ae40a183463eac05091750022064c831802b01c208848b9858508124534215895d22bd) (ReplayFast.packedGroup 6 0x127423e803f1bee381cb528df1080610046f4449d88e63c4c01f8d2e88fb00fc7014473816e03e404580031b8636dc695848f2d4a62f41518891006a1e84a478d8307f617ca211c4311e4d04be2c7812e883702dc2c783e710962254c5e8f391e2210047a442a3816e163c04580031b8636dc097c12f3179062eb3198ba81f3022c00180b7087e10b46e18d9f1b4e17acc5d8851108a22ec9cb8d7d060e366400888b4811702dc151858b01f2022c019949307ce193c4258895317a062c78f842d1e7109f67898d54831703e416385530a9e1534680408b8316022c13e842b01963c8a13ec08b031603e415180b704fa3c7cc608879112662f421b8f2684fb10ac045c18b016e0a8c772808b03163b9407c82a3016e09f477998bd112a2304af88e472c120b1e2a9854d0eb6119c67e427d83160b1a045ceeb2d4a022a0c5c0f9016e0a8c2a9841d10ce2254c5e818b1de6153c2a6827d0a6a340213ec5530a9a33f20c5c553083a219c44a98bd10f663040c5843701963ce20c5c4370aa610744338895317a3d2207cc0b7090203e40c5827d319e571c779427d83160a8c13e80b6858f10b4772427d84fa10dc777427d8b16154c24a8df7058e10b4791936d0e5a09f2163c29704fb0c1c764418b83160b1c13e43fb8aa61544ba242c78aa6153c2a68ecd1a0d09f60c585ab01f202dc1518ef30c5600cca498f3904fa359c01c8087000662942a68205002231d213ec40508023c420c5c5ab01f202dc15180a7000619e40c58ef30066524c79c8ef30896070e2008f110aa6153c2a6875b1a0a340423984050806108c6b38f5f0bba021a0c5c0b705461cb407c85530a9e06fc0dc81c30a9a2cfc680853d177604240c587e10fb2052403b8ab481f3120405b848f090a124c13e80f92b8e3baa13ec48f0902571c77740f9854602dc07c95c708023b7a07cc72b0a32029c2a9854f0a9a571c6f286610a66224444a8851118257c472380f9083a3b9207cc0f907f6352401c80a3060e0c0404381fd26aa09f412982090ad60b1a1fdc4071df2190432480728547000c1518efd0b560fea1acc0910aa6153cc58835887f7000c1518efd08563cb42d2809100060a8c77e80b70aa6153c20d886710f62254c608f3f008e381c1ac84371ec10a8e0018f5500060a8c78b83fb1e7e1006268875a87f7000c05b858f0912193cc608f2d10f610b4425821b1ec10a8e00184031ed610147898d70811710b47794055885a00ac77285530545002621798b91dc9000e21c8003016e18f4217865f0cca11046cf808b1bca10f477998b910ce218c43d885300123bac24298c08013167c1fd8edf0012015424e80f908fa0fec76f87112952191401c836b9df2101c6a440558aa615442d383f900a201546a48e1b010e08a4a324009893a19a431f836a8007199432f842f0c7a02dc2c780030c9e1204244848f087a18ac79c80091e22567c2688577080214844a74009880610147af96c31acd000e332865f011618f422080b71afa000c247843d1b6d000e2a680031b6e12b40088c668007154c2a78551000621143d0885110ea106c20c98c1001215946d683f907f6368a001c58f0aa6153c1f38003060e106c6cc88670e5e225429746658cbe10e422080b7087a3bbc2c798cf0c9e36ca330c187060e3aca32fc08b087210bc22080b71b4e3b946f6865f087a3c9a32fc65f0e5e0c1c75e43fbab3e13442bb83fa811710e4217863d088202dc2a7854d0116198477284950cc9198605b84410c7a10bc21c808b0cd6161c330866f0cd6161c04586610ccd0d662a7854d3169022e2a9854f0a9a367c6d38495087a4e5c6db88451096205c42888950842106c20c85311b12022c2f4818504fe36641a383592dce3632335c66b0c8a36f2335c6730a9e15343358ee50ccb10f49cb8f270cca212a339c4950cdf124c21e8ef28cd7199c2c7864e8ccf153c2a6843d3172632c77946658306630a330c4950c9d197e2a7854d0436123cc26463d887218f2328c09131724e3426d464fb1722184b6b463d8c9e02dc31e8e91087a10bc7798ee5317221ac32882a71d6518f6327863d016e153c2a6865e8ca31cbc0c386508cbf163c019843d085e0f9c422884b10a22254c5c8f270a620a9c0c38ebc8c9f02dc220863d053a0a9c6c48d99087a10bc6db8da70e5e1084c57852e8c7b110405b863d0c9e367a328c283106e0a9c759838587820e12327c283085e3b9404898b910d61f2426d81fd1a9118f6141848f091210f43158f491b6e3ce4019842f1e4e18f414e8e548c7b154c04795a910d61f2470b84db02e600e46b3452f8a9e1534297462b891e12546fe4625923a30641688c96816f18947b984391e0600443128f73087a11042178f651b923cc40488033317221ac3e480b70516060c76c8307014118962a986251e2635dc3158f03087610ac6e48f310c7700ac151462b8c56189478983e103990a8e00882a28c4b18ec21d8f0300221894319c633317518ee7b786090aa6372431d8d7708123d6c781842b0196571c7988f430902240420e98b7014118ee4df862a8c674dac21a462b8a9e15442a68f1b0c663dbc2018f031eb610acae3843b05ce12c424c8f31090237243158f648c673c6c2a985510c66372421d8f03080a35dcb6180b9053638ec7568e63047e2162319cf1b0a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc6a68d48837f000c20380b71df106e600183051ce106a621f8ef2833310ec000412f800202c621d8de4800b0014241848b016203c443b8853025d02c600080b1087e000c1828e7c8163000421f8dfc800b001442287a110ea62cc09740058a9e1544058845f08ba00142b183e6816321dc42980b1025f100c1fd812f1e26380c6a68e30825f101407c8d2e816321dc42983fb080a0f840018403005e02c46b68d350b2a1bac49b9454816300d4201887710a60fec05880b9a91e38c2058c3fb017201544708e3480ab1104000402f9ac238a405c8f4e8003153c2a680010aa63402000c5530a9a02c429a8cfd016214ec29a843d085a03e40178003000237b470398b90bd637dc42880e3117625a4701400180aa04bc000802f0006060424583091d85015602a85530a9a2eea097c0550aa615345dd82c70162141c28480030cc614ec29a805501f200042a6812f0b460c24c6e86a503aa2cbc66d412f8aa615340848b3e8163015407c8001005e154c2a785510a9a2eec55a80af18c2189c09780b1033250140e788450ad221d422e8df103063ce20ccc0b10aa6153402a8bbb005e2ad4057819901f200041f080030ce21d840df81b90eba377c0d48d070fca14b42458f388353154c2a683a518c102c600083e10aa6153402a8bbb005e2ad40578c610c4e112c0cc80f9058e377c1cb8cdf01620e9468340b18aa6153402a8bbb033203e400083e11bbe1d6c001852d1e9263840e180b11985066607c802f0302061c6fe412f81f200bc70381831ec1048e2018f6a80ab048c2a7854d0aa634040b3875b01f200041f080030ce21d8c0dc842d035e06a41b68b3f03f6337c02a8467097a139c6828341291901562a685530a9e340407c8123085a06bc3ad8001000633f40978dfd090637c46fb84750bfa37a41d3805501c6380a097c54d0aa633f42a78d0101f206bc3ad8001000612442458f391e9211d42fe83a71e22038c02a8f5e8247153c2a685531a02059c3ad80f900020f8400186710ec206e429f8d070a7a112c0d781a90c120db459f81fb31c2337c1598cc2811f628cb01405588060002004c6fd0aa9000601780010856000ca8380090df237da004c003086e16ac02483631e460d647a4400180023be402a802f011e002444a8ef3085e3bf40cc828b1d65023e02a80011df2191422540098f8a215c43398b91dca0024723808f0b82000c77782551cfd023e30280a30022000c2ca8ef31c360fec76f94172df616fc009801d1a9250e421480e10cc6636c9a786d702463792004c86731723b9440180091c36077c0974009811e1f1400880b909b63522000c055005e00041518efd0616219c004430b912a120477980030a9e1534298818707990a8e000848100aa3bcc01780030a9e15341518895033214c4759818306163792151c8c100aa3bcc00180110c221cc41e6400180aa3bcc01780011dfa0a2c7598731052e066444a88c10c210a2e1848002800300bc0008d49085e3b94008865080033bbc02a8ef3005e0a8c76f85ad0aa6154421780091dca21ac43187c910a60fe4000800300220a2c1e6c3091d650a8e02e82a31c263baa151c00910ce21ec15195311bc90a8e24398b280ab0154151439f8b2a1924365836f0bcd0156017855300aa35242168ee5083a17ac42888bb1e2625a477c42a3887a3bf20ccc54f0a9a061c3988532825f10bc77e40f18cba03c423240f9861a000a017c003005e0c346be402f8006154c2a7802f090203e46cf8035025e370c2178da71b66126c6d698b310f221ec432884b083215841f3412f81f2367c01a802f0902000c470884510ea62cc6d6849b1b6503e601784810006128c6d698b310f221942158da7317610e46e1402f800636cc0178dbd016f1bac279408b8a9e153424880350b1a613a017c02f1b46022c2018d9e8117000cacb84071a5500de42a8865317500be0178d2b0812571c6cf402f9b6600bc6db80032b2e367c24887ed108a21d4c598dad09a258c2017c02f086e367a017c02f0006122c6d68db30cc600dc6de859501c61bac39f874109d20dbc26983cc806f000c20484031a56368c50484d10dfa0f14274402f886e367c01a842d1b4e10f40c58dc28007022c0178037000610dc6db4003811600dc07c8d7d0006370c01780b70926631c2158da681f300dc04580f91b5a000c6e1802f016e10dcb528db681f300bc25295c7005d00de21d802f811602dc07c802f006e367c7798493007e3792068d8bb1dc900de01780f9011602dc247862b007e36da017c0f9033200dc01782a3007e03e40cc8037005e0a8c00180b70a9e153409780d1080a214443a98c10862106c9cb8f2d1ec2212c21088951cba14c40b989f081a3066401b802f016e163c068412f800602dc6fe812f1c0d066607c808b000602dc6cf8efd073e3bca01bc0f90116000c05b80371b3e3bf47798199073f631c2188ee4833300dc6a480f91de6022c6cf80b7092612147778de503323baa01bc0f9016e11cc01b848f091218acc678d671e720666a98803900b2015c0cc403788e603e401b839f007e37f21cfc00301f23d8401a818b084500de2398003016e11f401a812f1ae2000c05b8035025e14847b580b91c6a00dca728f1707f61e841cf4521806e02dc01a812f0006100c24ed4e51e2d11f62398003016e) (ReplayFast.packedGroup 6 0x2840088749117610ac428873b1f3d05e60bc87bf1c2d066e07780310306137c08987d311a2066c39585c2833710ac81741959f22004406585911f0d055e25781a880ff066c28c83150bc2179432285db0b9e571c12a84af03ae055c0ca81c70a3210ec21587f300fe1ff442181af2d6e0db417e8427064e543c5159707152d071e28c97a308561fcc0e1c07f1085065628c8195158e292c28e8ac30e225b020dcc7b92bf5055e32285192b8e12bc0eb801102ad06a62f284f2833714642f085db002f126440d80170c921904039c073099e0eec3d784d30a1901fe03f8ac50a3e2b220ccc485090e02820c5c0e121b105de8c6909d2512238c8e7416796a62d5c0cd851d065e2d3a0a6c6eb0b2a06c207dc58f3061035655182db0ea1034607d81e101a20c3451680d481f7034407d87430e8a0c340a6400180024fd2098c0012b0104be00087b0824b00043b24123800222aa07dc54701f6178c1d3821881f70e9caa040d18a8e034207cc05d04b50346068879501f226ccb2040f98c8a075a079c2bf08ad017e28d85c904720d2c02f40e394ee0b6c5f240db82d213b2068c1e101b60484043896d01a23b7422c84f281a303441d38db91269036e06880d5874e24d2068c3a7286e240a05cc0f330a102c62788060810b1e3451381f302560cec04280b1113a615428c80b914f60e8405694890a3e29c453a870d063d02e6c2a85190d5e1574b69851d14e202b453a8167127d02c6357833b02561e343ec882511b2557419097751e5201ac10885cf04b6293a042c33b025607cc536808514f602c406887d90172052c05681852f890346536889d0e6502e619d812b0fb2209446c814b02060e9c0bb40b1867604ac9ea946b01aa0db444e810301610216357833b03e61574bc18a71015a04840428a750a3a4f54a35836d113a02c641288d902ed021619d9783015a07cc357855d14e2059c29c80b10a265b14042845514e62294a3540b18e3226bc5354085af0602b429c81670a265b1422a8a7313ee13343979579111100de36689588007000c01b80559e26012e49b80438b3203da01bc5bf0c8219243048597062a10ec7899497047a505cc6f98a3312a004c025801b003a131c26884d506c6206c09889c1123e1204a71803700aa02140588011008502c604885eb01161efc3e49375118a02c4af896d10562469a058d1f5002223da045c01109b5021604290dd20d641f439582b1151a01dc58e408589ee1fd445d80110e9241cc84282b111a9015600880551ef6071c5418f8680ab010c81c8fa11fa2162c39580310249010e2f584f70fee1fd49d2403789aa1344263888f076e010c01b90471fee3f8c7de80852065010e26380fb21d641bc84e8085211500de01b91f3157a469201bc02b0022038401b895d01de162c050403780560f5400880e112ba08042c59202805f16541b88580800716fcb7498a3070e19043248609282e004c001844b0b2e0d8ca4b823d040a16fcc6f84d502621c443d6941700366254c5196e90b9e227c2e38011000a00bc292872b2f4639bc939402fa052434c8d18abd23e100166228c7514f631dc58780db2705000e21596fb039900060028001006e10040dc80028003000407181b9000a1004001c043000a16fc00185950002154c2a7854d08621fcc680400580060014000843b1dbe015478b830901f23adc6f4808b005d026e24d85fc8087000c184809b017200dc0218eb31d2202c40dc8ef3030a048c068886b002201541e088372bc6635a091c00100060c2401b80431d6602c40dc8ef3030a3a440a38011078203c414d82a91c8e3bf42f685850e621834503838481e302b48418b008137026c20480f10001022e398808a8137000404d80f181f210c47018f2b006a015421f8f6b1ebe12440c540e388623c8c09780e28137001404d80f11a9e628c69a40f181360154a4780011c6a10c40978e208137000422082110006168c0008309008203c404d829b27ca0c0c12d8199025e048ca08860502e210a20ccc005093904be008863282470014a728f0681e3000400880f11cba10c43198e4a81e30044000854f056203c421888d51e5903c6008858903b66362021c00300860002058c0b1000102e6000843b1df102c607c80b0805f10fc7884005817200bc00284031e9d038e2208f548173001401bc1991ddd00be00281991dde00042188055000a00bc42a88651eaa62ec791402f8b9e001420283fb005d001601b80051e2604ba002c0b9080a000c002849b006e038c38e80f10b1a048c0d483fb10aa2194c5d827c83533c4c69a412380065b34c648d548173000c01b86eb0b2a0664068886310a60fec0df8e1a806f000401b84410332048a01bc0f1033202e47728037035102e60e180f108063cacc5d886310a60fec05c41c38386100c2028d6c838706641b5412f833204bc02a8efc825f101402a8d708247048c77e40058332001400080031dd6100c2028f3d1ab20154b668f3f1c4a0fec42a8865317610c478f40d18002110421880d11df903c62188000800b000421d800500063bbc0978de5096603c2097c12f000a3bbcc59887710a60fec70d81a90006165437581bf84aa51520d4c3fb1c363be4203948f1a9104be0028001090203c40978487035106e621f800081e3001477781b901e221dc42983fb1c36)) (q (ReplayFast.packedGroup 6 0x1c025958b266e0e8c21b8266802b01a40ca80872f4600541f482f72a92012c068861b04160d2411882252a5a04fc32397bb03c5005600a8083266e10ec0dc4083802a020c218804b00d25524bd1808703720b242cd4083809601a4aa48195010e0214025986b002a5e8c0ca806905ee0fa4020820d01760d240cb401580960654034801530d6602c14f83a32b72020caa489cf002a020c0438085922204fa00ad8a9002a395a034c1952f46034403480110b3501a61d1822b0c6e08341058289094e23bc1628135022e0bb404289488097000c03480870336012a060c003292901a600180870336001c2e0806900c21b9408e85df0006021c0cd800701821f9c177860e8183000c03480870336001c2e080c1046e004c9f440c18006021c0cd80070b82177c3cc84ed0e2201a403086e501a2030405582c5009a0bf44c240c1800601a403086e50eea1e642768115010e066c00385c11b3a020416286032d4604b2034c0690bbe1e6408a8003010e066c00385c101a206a435f864109da1c440ea822b038e09ac07980ab0182367414c89f8838f1e6435f85df0b82000c1628081064a071a0eac6bf0006075430b40698bbe000c043819b000e03440e48069035236743ff81d58d7e177c3cc85c109da0c9438880ab038f01340dcc3a3055906a62ef8799022a000c043819b000e170411a85c507ee09b41d185170b0101a600180870336001c2e080610dca01a408ec2350b8a0fdcc4d82910eea54d2034c00300c21bac0e485df0f320454043819b000e17046ce811d09d60bb4bf487e709da1c442a18068823b0bbc2ef87990b82000c3f3888d09da1c44301851105fd045600180870336001ca4a8003010e066c00385c10bbe048408b811d0fd606a411a85c5312618541fb989b022a36e4063826d13921c4472b8739089506a600180870336001c35f8db9023a045c00184a70602185a0cdc59703360484acc419b800610ec21b8f4b266d0666c4f8290832b5e8c473418b8006188c2f1869d06e905de46f83b882cf5b0c4b641458c4a22b453040598b161cac2eb88b9116e22c445f983b0c15015e02b8059022904e60088582825b5adc26b861e817f02ac187404d817e013409c40bf809a1104482404d809a027e001896e809b10fc21d812d08821e6406380c5017e1f2c0b380030c82027c375802f096a1b841cf83710466051438a86df02ee1a6c97c8477009a0c0c184803f0c2e26e400398530a0a11ac1e341778f961c840bb8772813f059c218818b14fa177c001844127ce027a0c5c43f02ce190405f80c5087604b4789800708821f2c2ef83b90e221e6400195ad27ce00fc15283f7061e0bfc0bb82ed2c6601a434c85fe82ef08ac3b341678882241409cc4410f961e64166864a813b5bbcc1940678f32001c04e80670ee211b2096d8a30876371c00340f9852609fa04ec5df00061e6400386f3011b0f642884005b146000c07c81508007023419b8003000a09542f086450bca24dc78980492b8e129425b84b903ae081404e40b58502426c941927f016a490204ec301060e208c08d812111f2004405697a5189614ac0cf86dd146d02363ce8005060e0f22002c9370bc2176c2f295150c9210dc001809d025a12fc1d68645123e10ac78983eb087600442e78255040a041417e813912b2001436e82811cde0234bd1852b015904e6b9981392a5e0b2c23f4157a6b205da096c43708760044001810d840a0c2408240df840a01c204ac5590559021624f830e809f29e4534808514ed000e0018936802f15a43d54003802e09642f085e50bb6013c21b86490c8210ec215800300e60c5411e95c704aa1204257807f0022025482e854522ba028401584c8812b004401680950ba243ac94591b3265a089cafd4095805a02548699325234649b407080ef028e06e204ac58b005a00449da88c30fa61eec04a8147121a044403e80ef03150256008909d26b2257203fcfa51f1640a482390331f7a0bec810404f802e0c5412c85e50c8a10ec03f809501be013c24c84f281bf10dc2d94095a2da12a4279407f802e179432284f3095e12a49a5404f8876005c12c85e50c8a08f412a801109e613c424084a9098e43a48229335236200ac1eb865301de013c230820110fe48043ea87bd102a5864afd82e125964f5414c8a76802f10ec04a8017032a191428c867103ae01fc2f085e50bb61924320842b00e61fcc06f810d028e13c456e812d2f46266c102815702ce14745924157967a0b64587410d81c2426206fc5e52ed6005c07780950ca601fc0ca802d0926118443f87d500ee0442039c49909f601ca00bc5190bc2176c00b843b0352120404a819500fe10ac2ed85e10a321fcc322867103ae0c542f2801101c2037c830905920ae000c395874909ee415445d8d1d1a06346c3fa844d10dd025618a809502ae028204ac1a9032a00b403f851904b217842f286450bb608f424084af0932075c21587f30876095400880e12fd643c486e90d720e6051c00180ef009e433c2dc8095210a04340b981850a4a0a6485a410d89ee03bc016810d0f9a1f3c3f888510fea224c1fa965b0d6a14c20cac43b062a096432281951f523e3c215902d0196137c81b419582ae0c5412c81950332571c065848120723e8400887490306164a0ccc315038e0c540cc819a838f) (q (ReplayFast.packedGroup 6 0xba40568629053a36042128b2f08f1027603a911d006644ac8948253007600442019125223e0174504809d085a5ba489383fd0736131c891848327325014aff8027108a15a4074961e813b01d488e9129225600cc1298403223e282402e912500224484b1384812dd20ff42f1958f07360d747584075a25244ac21584372242449c2f595c712d222ec42895ef224612648924071800639fa017c82f0249004e017801100e2004cbd1940f12d501c6aa78012805f00bca078012805f004401780ad2f46004a017c01300e200440178b0d144e2bfc585878d160655fc44e889910b6222c5858a27161a1e8c17283390baa527c1f78afd160e549cb0197bb08aa2c2428f97e0805f0044009808700e204ec017834300ea29ac53b81550f1a029477d954f06da29ec2e9852b0cae1c0c27f88992e961824018882d31ce0d54260823b0f463fb203ac02f068601d4009808700e20294a4a9738805f004c3ce8071002229e46278c7305a230dc9ed81cb29320974419954f18ed004e09d83e9013a1e5407180bb313a004c017839f0b821c3cc4c401381c602ecc4e80e70c8a02741f4801331261e5c9d4989901ae03e2009c0e301766274322809d07d204ec009801b003a13e413f80f987220712073c0e30176525407180bb313a1e5c0e983e9013a5dfcc4c40e3813a03663ca813b2c8102ee04e8795027602ec22c864a817705dc030409d80c24cdc05d809d04420fa427380d9010e04ec00880e30afe03e400c40e3817604ec3cc84ed07d2027411084e701b2038c325894706e20f92071c3e9017602741108087000e08b409d879909da038c27380d900221e8c213804d0b9e177c37582130e22039c5ee8be92e2e2f943c594c481cf1914003811701ce0a84420876d0c3e0eaa073c6450276004400a818f075614947c0900d201203f4019842d0655038e1f480bb013a088427380d900221e8c043879902764044b8b80e309da3fb400a824d2032084c0c783ab1ffd038e00887a3010e15fc7f6409d8022045407181150f2207e4008855f113a1f64073809d023a041a07cc7990bbe176414887730582180c07c411d823a2b9204ec481010e00444b684eb2f0a027400a896a81cf04543c881f90abe22743ec80bb0f3204ec008811705b6149c073812114d213b45138213067a15cc5354121afa2289a073c0110f2207e42af82db113a1f640738107144e04763d18262822b02ec0088c5f17ba29b462d878903ee149ca48889d0fb2045461e97d1160104560088a6d17ba01e40fb87890a4e524444c888b0f3204ec27686fb01ce173c2ef85d9042653143888c4707de3164479815f0a025f0c62b40e782761e641f482170c9608b45098638817700440738b010022039c62e80bb18be19e45ee834318b617540f340e78176004432d80e7149e2f9c5f481f50cf204542cd8ae527022f8c071801117d2050404e978517b1045600880e715ca0044b8e40e780220b6c08a80bb022e04843568a730cb619e408e978501cd048600882db144e07c419f855d01c5047600882db144e07c40438115067e041c052812b0d5e0844bb1824f1651041e0088bd905b629a205dc011010e166c05d80ad0816047462f8b0100222f74536807518ba1e1c4ce899f0baa4e0c9c38c3d18ae316cb8888fd297253dc0e094dd0a561aa41f781070152311c011812905d63f8a08ec011015a166c08e8a7b2f06038a08ec01105b63cd205dc0110b3608843d180bb17ba293c5f38ae50cb6038cb8394f703820db408180a7301102ee00887a302e6166c11081150baa045c3c3811d14da2c0405d8c5b0abe52e4a7b81e7113a049c33b885b01265ef208ec7870baa004416d8a2703e24e14534812101c65c1c0f3867106da0dcc18782eb14d5045e008836718bd04560088f4705b63172079d33701ed0216549823f04963f02038c0710f36021497c87d0810b1e6c9ed83c90392021497c823d010e04ec1488771014a5d0ca0a40a5847a0b72042c79b27b6072c1e485df00e21f2c11e8087058618dca4c989b25f20662038c79b079219140f24063831e05b477b858104ee538202fcc6316060d046294015802a081400897a300be005403889250fb628dc03183412eda021462b813318a5021602f801500e25e8c49287db002228dc03188192e4622644368341010a549c1f78360810b01c402f801500965e8c04289250fb6004451b806301e62064b918899111620b4c358341188e5db406684f327420bbc1719733045203441a08c5f0e060484b628c5900ee5d6c0af93d10a3a140c053835706da104c12e850b014a1052079c64700225e8c02f801500e224943ed8a3700c60d04bb6951518a604cc62b9733274208a41048324817707d40f78b00810b01c4025808530d6602a042c16500e200541c7980b08a617dc114834e80e35e8c02f807081071a4c35187e680bf012c02f85770af615c44a2405f80be11040258799010610f42ba856d07261c9a041c92100bf012c16a40158096005416a8627002a1e6402580830af2021450983bd0bee17ecc3f805e810b00540258799010a167c3934085802a020cbd1868d00220fa4116857e8107021c034c439000d00560438195002a001c034859d010618644d14083832a0054043800700d2189c4b6973309de048425484472d6d01a60ca8015010e) (ReplayFast.packedGroup 6 0x303c175838d02b1046e103803b12d904162209796820304ecb649550808b18d4001842f020200fc09d80110b3e0c0418680450c4618641e582650c8e256402381752f5e046c3d484f900ee24a2080c42f007e004431a859f06020c3402280030c320f2c1ad4097980a30244198bfa80b3040c28c8183012d00f6ae380590962069c24c84a92b363c4c21c8481087600f400881010c86041436a92cf2576164496441058062004496692bf030603bc0bc842b2569040621c8f1300b2566cae384b1095210ec4828011035e069c3a984990902041496692bf216a03bc018818317aa05e42158100820b571c02c84b11e2610e4c35959b120a12a421d81af0ea61264240948f0856085c28785a925924ae4090919480b30414a98948f1e26571c08284b9127612dc21c805d010e08f496192c525824b1c4758058820b021c21b843b0022081408241218ca616bc362411d8dd21d044f04119902e1fc418982472a06002c47241158b2a038a02bc4ad00ad04362798046816b06ec0a1968a80eb08ac1444047a73e01d47fa80b5008e02fe01d8d32808f01d47fa8047087249449cf80b50076083cb6192810806497c02e815081770c34086404780ea3fd405a96c3231607fc94085af2506011c9cf93ad00ba00ec0a8820e808f01d47fa939f008d02d603a81fd1fe9011e215803d086e49aca83804724fe4a1429b9274810b0c340004075810a01d4940806b000625b2042c06b040a019a03ac075250616140088409010a4944935843b035a426a03ac60900ea4f02042c409278901d621c928280cf019c21c9283085649ac21b8ff500ea426c015896d050602d4140895d0b160c2494240679fea4e7c92884050812497c940864100ce03da03acff5273e10ec928840900ea4a0203fc5750ade038a039c5970c92190421b8439022a1f2c03981070e2209ec375821311be1dc40018f13062a10ac21d95c70092083c2738f4b2b5a02fc14c82fd0d760fdc05d8773010a051403f8c0d022f1cdc51d40bf817e0ab2042ca9f028a01fc0388c03010a070c3f7837d07bd02160ab855b048224e444c80cf025d01fe0428117069a4d64930807f231a0f3c8e7411783860b6c3f741158b2e190432481070ee2000c215843701c6525cae38049041e12bc50c80d7071a132c9fb410787720dbc07140fdaeda30da07cc3b901c5039e018802d1f01038e00185e681af10ec2cb80e30006525c780945501ce3c4c2f387e7055a16f402495c72b5a5ebcc338649086e10ac06b8315099602fa06bc5bd0006008407c888f01ad03e6c3382ad04ba09bc05a827505ae26b41ff891481cf189c071c003266d00860018645010e059c2cc80b3313a515407b95ad04164ea401089fb087610dc14c80d791ce02d205dc3b3075e0ec465740b38166176400180bb0d7e29f425a949927520c0c04040bb8166177c2ec80030c6e1dcc25a8451139209b403040b38f32520c30c845a814b074c08c409d8022265a038caed15ce2bc446b8ae8807b10e401e8001013a01c421b83632b2e589421d84810856426c01880b300220292059c001016649b400881830b2618443988309247902ce00080311e2658942f580b3250e00444b488c30f8e385c18482e8816717ac01881830166137c4b492788167230c3e380111c2d0296850927124f64a2407780a4813b19c4008842b087610e403880b3086e02740659282816710dc038843b0872000404e80b3019649fa059c0b3019649aa059c72b0b164de446187c70166060c0188e168167032c84d409d8002027484c927b24ee20ec93480111071027600080ef091a027494490a10eaa49c2052c18302f1027600080111e260274943926d291e1dfc8c6409d8b16194c3958707212e4de443e8d7a80e301c47fe8001086e4a2c21c929108763c4c21590a3251e49cc01881830bd6004470b87c9118a25a2038c4372516000421d90a3027210dc21c843b2b8e10ac939928b21464a442f587bf10a257bc93e8499250900060008071086e4472038c00100e210f48954075809a03da038c00100e210fc82740718c1201c40528075013a3e5a03ac07100e902960389129081202947cb407180e200cc2c683e10002000c3208649002210b4890809112ba4ed4b1380e11176230c2408f9710a21f1cc2998a71c2e13d40b983bb0e8e3ac203ac409225101c688d829700661634000842d224201c40c98f9680e31824043825901390006038904f224e004400080b3225610ac89080910bd601d478995c71f2e136c3df87c910a22314af788f70486448a059c4390003447405980011f2e10243229128816744740598f97223a10140e6911e816702cc038904f0b9e10247cb809d014b4f0c201911e80e31104892843b223a449c89580110862448405280710bd644742c693790c261cac9bb40a186120282038c8c3109a3c4c7cb868711c210140d98071223d029689484091f2e100c6e3911e80e316fc03840018872021c11e911d014a0004059cf1322510006008859f0882413c2179121012200cc21e912707a237542c483e7065a2114427884b05d205fc0bd87c911620a9c18480b30026028406e825305fa43cc88781ff0b5e1954aca88a70d0a1b4c36785e90bde17c4295800114660c7462040a58022167c21e912708824474240848305ea448c184911b035e)))) (q (q (ReplayFast.packedGroup 6 0x21c11e86270882011421c864500d2182405c948f126600a43168011008202849309319219245548d091e9002a162404482b1015a2354403817d0302188c3828c3928b230d2050c011080646bc9b391fe8083004496c91e126ce4672014c62702a202e4499859f085e110402280870872191c322806900520044000861930b2523c01d813100d6060c02c80ad06120e64393812a8053523c11e84390c8a01a400a804101f600a405090d5219641c4840801126cd03eea478011015a060c83390b720f24d9c85c402980d2191421c823d291e005402080290143060c2e6402988061244a479069002202b40c2813306120bf401484bb2111010600880ad0786061c0d380a105fa01048a4911722ae43e401980fb06262032020c5870082123cb6b8403108a444c08c90f680831b542c390f5222216bc02041518c4e01a40098003006e10e43178019002210f400a80ad00de060c0c38515060e007a037c06f029329bc20489a882634e644fd4069b14626fc03440dd8006096a05ad49111361f7c44e87d900ee02d40a8814901ba04c20a8c6b1037a5a0a0a7c4e9008d040e7fd8fed02063dfa0a6c5eb081a584a0a5c011042a239a0a1d28d049e3fea0a0c597037d04ee9e19549000d04e61e98a56826b161401581a28267429c20190b0825f1cc45db40b7800602da087c303146502de05b814c821756c45b0410392ea3f1a046c10302162a8400185950b7e038c320808d000d042e08185950dd6000c07b41038df2011a078c1871fd6060c183800081831afca0a40558006015403981ab01b6030202ac0db00aa000c789896d1432571a06dc6450c821e54001816901b605dc0598f130d961d2ca0a8437000d03ae008881281d328ec530852b14c90346a2a94150f320bdc3f384ec805f2644003401b8036021a014d0cf080643ba00dc0350faa042c074800b001a043c24584950c3a1f243d98103047a000c0978133003600a4017984504a6469c2d7963d23ea0044245849507c203449878db129d20f72068c4950206100cc22402f890211ec336825300760824102892331a203c404e401b826604bc001823d006a1f5408580eb01d2002c087848b0902187441b87b304a60c0c01783091e1a094c181823d02e2006c068917d242e46dc2d7963c81a33c340b8813501a208142e641358b462784597820506ed006eaf584d30b4600ec12986631246026c78682052b7254ac13c81b70a96006c08e816e805f489c73b917f241600442d788e52d5a58f418d82af057246f41849213078200bc1c19229068e31f2017c01107820e141c187230e5200bc1ab4133825e00d43ea810b01d2043c24584950c3a20dc415810307c204cc11e8481026a0c0c91241358022011c2d1866306060c2490a83c1070a0d1438e86cd0d4904ce01483110cda094c01d80110412081449180ad2f460272097c003006a1f5408784950c3a0f8409982ab026a10240974135860648ba099c7d5021e00d430e810b000604cc074848b060604d404d81390b6a3f9209cc4050812487a09acfdf0812489a099c48b092a1204081802902666114204903882670f8423d84d107c504be1818fe0815f07a4b6993df015d0416311888480af015ca9840f18f36477a063c5a50092031c82f936521c1031e87080f1211a427c2d28105061243bc32a80c71f1a0fb4b2682e7291e120486d90e720e225dc1898817103e232c27b812e818f03c48468105061243bc32a80ed213e00b40a395c705ce032c24090e721b6044406387d309ee2344097d0d5131e10cc876410581e2040c0248363061d03c617e90e1020a42c484f8011078204bc7c68147086e1394078412f820616941f6980905ce13940564105840a021c141830321de438417e90b1213e3e3401681470196436c24680ef02221f3c3e9883511a24e74876844321ce1394aee410189e2011a064cfa701c2417a05fca3b16b62d945ae815d16c502f60019515056d02be2958813015e063204fc8e7008d02262d685af2341014eaad945130a9010608c88b30bad00de02980130022013409d809f0082029c05e84412b16639c05f8089024a1f6c4148037002a188205fc01d013e004c0a88013013e014c104843b017e628c00a80188113009c11188f880a7004421d813b013e010404480c9132610fc2208101020a61acc7381252a3e014cab38369031e4e642614105813e61ac3ca85e3020a0c2421f96a081e716640794059814e0162096c71711b504a60198128816f12bc05b40a1860e0282095c011125104a6147823a824f12540d2412580225e92090c7830e250116183804503fa0482022c0871df608140224121a73202e4aa24109833a243a063c48d0af9029661280a500222f9a052c0c7184e042460780a516d60a0c4c6898b29ba298a084c10902b603545314109814a0e2409240c78026298c3ca80a516d62bdc0638c1b02423084a348c0f04c21c3c41e869f0212239c36c82710e4904263c8944f021214a40f6814f01c204a2090ca190025031e7748012814b004c063839d1836298c06880d5024e150c09080a529a63d4a094c89d11361f643ef814b03760622090c013184a0efcb83801514320482093c4f315ee021c00a81911fe904960098637072a048653180d5002600446138c1b16d60dfc4c6898b184a155c9ea94dd11ce) (q (ReplayFast.packedGroup 6 0x177c06d86411e26010405986e500e60ee4003871100950106009804d008a19040308f1301b6177c01487cb0f32016437280730772010400387110156505415683232e850166009804500b2013432080611e26036c2ef879900521144061891309da5054003842b025a181c3cf807104ba019c00a80bf012e0cccad6891480c300a43e584b5262d0166014805905a9017651782d1162901663cc864100ba02cc06d85df00521f2c1dc87110dca01347898073000e012e03980b70c8200a40098059010252641358299061e1ce422584ad0096152202ecf130c82177c3cc801300ba041c2769415135a019a02ec04d1e26190406d85df00521f2c3cc87710e22016402e800700e6571c34d845080b302ac508404f91ce0db441881088043013c04e8077025500760d080bc803700a4ac7400980123ffc00d84392019006e010800b002216140048fff00c23e0421b842b2012400c7f58257276a230c46088bd0f8e22c43d2801d201e0c3400d401d8b0a1b5439584c48037069c9fd80e71c2d00260308021001616247f580090902006c00e86d5201e12cc255849b034e4fec80280ef012500760048481002201847c080330042002c2c4825700524034a0295ff05e2211a004c009003700841f092f0801301640088021001616240308f8100120c0418181a7201e125400d93fb01260034196401b8042002c216900300da1fb2004c01d041a082c02c8fd900d6006c8028d970036401401083e1034e0c3c24880092011006e244848b0036403a035c05900223fac0308f81006601ac807830d034e03b4044884f0faa044c9fd806d085a400a036c0611f02024405c806c81130084005858900c25b5c7c0406b80c23e04010800b0b121b54aca88d1109a5b5a02cc0151fd500760088feb0042002c03581a70112007480786d5092a31a402c83650ef6315400989250be9016653880611f0201648048021001602b4054843d085a1fb480680b920050076803808900d6069c00880a10b4601847c08059201200841f0848b200a002608e801f0136134400e8008817317ac422884910a222fc20f96d509ea5972050c06b034e0224008900700420f8405090051c26007a050c0611f0201648048c6714e207dc2ad889b118e0c0c7ec86710cba60bc275842d18d6131c80184fd289a24643809660811301847c0801100d6069c02c900900420f8404484ab25e1022624080611f02004403581a700b240247f580210016162480786d5087a4034a02884b116209148028497200d01b621e900c80d70c040308f8100660c348078feb1fb200a480686550f5640240369005094200841f0806b1c264bc2036c02100161b542c483e10912092423884c710ba3eca035c02107c2007a034c4912bfd018603080691f9217b4010800b007e069c21f843b20123ffc2228849117e25a2034cfeb007e069c010800b087627c421f84411ffe05cc804900d0b1209cc7ec8303201e1b54395812680c31104806402180c21664010800700e6401a010cfeb0006004c00a80290c8219242e08943037e0134156802100e603e43018711111a0c6428b40218006008422880d080c302dc803405d8182185a01ec06100ba571c00385c1007a16644a1403d80c2571c01e4061805261a202ec061005260bc0a9805530d5015e4a08006807b1a7c34b81b0807315040c5400f8052003a01ac0292b1500b614684dc80370c340d3400ba48a4b0c016929d0072163400d81a7006a00f4858805725921394248827311c2485c42787d501ea402c005830325a1015e01e90b10072006c0d3802d253a00d421692b10122015c4708845109e21443ea98a709ea0174088801b034e051c01d900a80bb03bc07692bb04d2485a02bc01b034e00b494e849525a2168c24592bb023a198c01c860911e900f621f92c9007200b494e801b034e00d424888e1109222fc422885108624ac4053858d00d24b44035808923b6105c70c92bb09ea126c07f8f0d242e0a1413982832bb100e601492ce805b006c0d3803d2016051c0168439259e10ecae390b1086e10acc0492c909ca4ac4496892f144617ac03680392576128c96887530e562b8a01cc09101de1e9caf7401b8072017400d92cf201600fc858802b04b60044070805725920284958842b1399028601f90b10bd6584c3e488c5061a23dc968405780ae10dc94e405787c2273200dc0392016006c01f90b108724a7421792b10122022c3e4884f0436015a02ec03904ae00fc85880290072402c070800e8073021c00a8253232e08f405095310072017495d8301254e200490b40a1807a6334ab44057861a4b4200dc43d2591002e92281a7007a4a749cb88450fe2213c24a858f006a015c96480690142060c967801b01261eac395800b0ace049ca4783430676087c8cb4057807a4a740348057034e028405c405780ae4b0a05cd2cf002200f494e849500d200cc21696272561028624a80a101ee003400880a701720cb207bc0a7012602e621e84e48143163c2c5929d08724b3a044c9f100d705cc1818273242d01a6858803f034e163c9cb8849117e004421f843108824b2495895e7259d00ee043800300520b540148087000617e401480870006562c9cc803b291e223c4b28a9500d60814095404580520b52020c003000e03dca0a87992b8100a60a8843d085e) (ReplayFast.packedGroup 6 0x3ec421b8066801300b47f88071000200c4304800d1fda162c2d88009086e3fdc32c8183092607740364071801a3fb41bd8046807f10ec7bf402d801a10ac7f64017886e3fda006c00d00523fea006c02d00e200440068ff7091e00fc7bf8033001a3fdc4708849117e005c47b403f807e00b2006c43f00e60f840064073805a16341e884a1087e3dfc0398ffd085a011c7f885eb06020c1c7eb80090406195414b872d26da4ee41f98e131fdd01ce186802c80e30c347fe402d87c2001c039802d00e2002414c801300ef0954037407387c201da038c0011fda16347bf8071280a060414b8849065a22fc0488ff10fae01ca03bc0011fda01dc7fe8495272e212c42488b1117e01e400482a5006d01e600884e280ef3fb43438001087e0c247fb800909220044398828680e33fb42408495091612440238ffd1fe63fdc046801909a2053c37e91fd078900b67f68f7f1f8e0a3c2c698d91f8e3dfc9ba802d1ffa023403781df1f6100b67e38071005a0002038cf7f1f8e17b41478fed092a073a016c301060e3f5c0168008801b18240088f7f1fda00cc7f980712c4e0a1c7f8800d1ffa10b432c400d801a01ce2168ff680e33fb47f9868309160212037d8a3003100367bf808d1ff203c47f68f7f0906501442488bf108a21d428c86090896161408180a3002225a4196800d08c5019e2d18f7f1fee18242e7830d0cc600040c180671fda1244081844b2872172c00c40679efe0c3400081830062161400882f900cd01aeae3843709023dfc03580010b0a3fdc2158ff100de3ff425184df1fe501be7fb81830062182432c85b103ba0024036c2fd1fad01ae2d781ff086e3fdcae384b9094a3ff47f9853700cf10ac7f84063807603ca030c0290bf101762d098d480b700a432540598416046a02ac02906a1014e014986a80970db403140458052156201eca3900f22be2012c03b04b5007e014811e801f00f400782d1004a3bec0298105009600a401d801f00aa004c01e800f05a20114106820b004a3bec02981050096010405282d317fa1abc01483b5103610dc21d97af08560ab40a284d91826097448a8631294e0f6c60b401f8026011401d820b004a3bec020801f06c6027a00fc03d001e0b440128efb00a60114082804b0052010409d8007027e0aec00f82350e620d74255806e808b00a40298025110a00f400782d1004a3bec022804a80ab04ec1af4045807a003c16880251df600a4029958b30d620c402282d312f625f402080a5019a00ec0a280eb022e04e402d80152eb63fec00484f1014e1cb438f97ea80a7009402085991df601fc01d945500aa02dc1818a33013d003e0128efb0082003c0128053016e3c4c02ac0d70085014e007805500a600ec02d846900b211a4012843701d24b0202cc02502760d4a029c00f007a0b3c029805900aa2aca02cc053005200f4167800f004a016401d8015145e016c05b807b1ffa3fec396800880b70054023405980a60514029804104ea00f41678a2f0e3a2ac400785cf066a59bc35686af01a6271c5484053804a3bea007c025008201640078efb1561003e00780251df6016401e8053152206d40a24053804a016c38e80290076095cac5986b0f0e016401e883102c600540a28427028628bc396873103ce014c12780d30e3e3ff202dc059004a3bec0828ab280b300f4167800e807b00f4012802900b62214546986b00822a2c02c8efb15020cfc043825702860dcc1bf872d14fe28fc179928f049e3ff202dc041007a2a2c02c802500263bec540833f00520154546803b00b655242e08141054204543b6405b95163bec540833f0076001c2cc820b01ae206c2578046807b009477d808700b200f410b82db004a0104003859900fe035c0878522807b016403c805905b6004c01280612b5a016c01e83170052002402e8b89002a3fec046872d1ff90176012806100b6002402c82db00260104a0a95ad007a0c5c06a805d06f2321cbc2812107022c52030c0251df6084402e805905b6009402080d50f1a323c067852300f21754172975b07e255fc0538121113a1fec01d8251002a4e845c48301289101760128efb028901660128efb00ba2d6c02c804b00522fd4020806130d62fbc0528a5115ce1adc03b97c12f8a2fac1b9980b17d9018602c804b17de2fd402080a514a2560c44e885b0052173c0438ae70d6e01dcbe281e70822103c39683e107de0a8202ec05900962fbc5fa80410d6e5e0a02cc029004a01544424025804a01645fa8025002601641cb83a5009625cc4b88a5100ce02bc030405980260e5c030806700ba01641698013074a0c5a033c02500260e5c1d1811680c3004c1cb802500260e34022405d80260e5c02c8041004a0294169801112fa25ec57587e302890166020802500260e5c1d183a504ea0262012c013072e004c1d1838d074a009402c82db17120c5c6438145137a26ec0574059804a004c1d283a3008228fc5408a8d15160cfcba881eb107e22849e68144804b004c1d2838d0746010416782d1062e042c54e8ab10f0e017406986ad00b222640128145066a615202ec01307460b3c08582d1074a0c5c02e8145004a010455887870ba6227417e86b327422a4202cc703076a20b409182b52995012e60e8bf905a62992022cc0b17da0b4c52a404180521e643e5804d008a))) (q (ReplayFast.packedGroup 5 0x138200ec017000a00a42258007008a2814a1c846f0ce9006e34985a306060c2401d8005005212bc24d844b000e01140518a052872144c40e822f02d6082c0134017800a000c01482ad0025005601d80092b8e015a008c009086e001cc5195e1027d003634889f28017000c198800100f600f2004c003008100160018087009a0014001843b00850016002843b000e628c001800f003e18dc0098019018a239c4d889fe800b10ec0174003801a0044001801f00aa24940a5803b01ba01dc01d80110006249402a801f000a052c02340058012001421b842b009200a41b1837b002a000420392650016425200ac0110006007c02a892501bd0046008838b003500460018017007603740378029002e007422585190006018401d8205084e0274092820704120374a8a805b0f0a27cc00880351cde03f451b8015045220a41da80ad009602d200ec00300c20814213951500b61e14092855f113221b40088413003a03f4a77805e803b000c01d80dd3146006400bc0110076000c00480dd086e628c00b8061003a081401080bb0c9900863ed86d5008d0076ae38011093213c404782050041005e001803504be1be4b11400b81c2004409a9305229e1cf498440098012000c01d80dd3146002c317800d840a00da005c43b018d00260018025314600ec0018009027e10ac21b8003027e571c01c8017008e4c9c81e8c95002a024407081c3011613d446e87be8013084400b80030012146421684370022002c81590190122163421a80332c4e0be445d848102e62144c5384f5003a1522005c0110006006400b823d00560384018800b012218ecb09895d0f7e1f043e4858b0b1a214440788c525b6629c17082df0c22113422783c11212202415e400b843a4c1a004c0170006002482181490056038421586f900224cac26493488013005c001800b1ff20064008842b01961be493780090359002e0018015001a002c00ec01d01b1002e00880170006002c01680e10062058414c80ad14ee14ac53d40318056005c001823d005204a4adf92db0f821f2402887b5118a01f4b00814710be0c3428a402da03200cc0168295053205842f6969900d2412c1868fa68017000c0058efb030e0f04097402da032120414387310e56002c184904a801b000c029842b2b8e032c1bd80390a1e070c05380e1019200348154017800600a4946803b00a6037482498a326820aec21584370876032c37c9347002a43b42878b4d01c2070a006c4df20690026015858b267203840a64001801a3fb450e800d1fda00fc0388001001a3fb40168ff100123fcc26f8016801300347f680a700123ff40468ff900d6) (q (ReplayFast.packedGroup 3 0x202c0ec8035089100060048005000600a408080010b8e4e8401183a9027a0bf4bdd8601012a004a000c0030026000c00a85c531460024080810d0076000400680050052082c1068a19037e00d40058019086e10ac0cf8299001e0b1409b85b68017000c00540158076000400680030052001c99b84370b7600540cf800b8016019200ac0030076001c99b82992752003a008c009000656b4058400d8012003408a85bd0b8202dc001830906063bec194809e801b00240018053006a003401d830906060c342d18efb002200540418693002e006c0728059003a10ac02e80210e3e027a010c005035e00240018101009e) (ReplayFast.packedGroup 2 0x200ec00480030f3a56b477d801100c64cdc17e8053003e001c9d0851a80030034004800500060004473800b266e01242158013006a2a6400740138092169403f80d702820a640e8400b8076001c00180090002239c2e3800f002618dc03a822d2a7e082c10682c501c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37262 : (runProg 6 (evenMask 217) (s37262,get4 s37262 0) p37262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h88 h90 h92 h100 h102 h104 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z6830,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4652,Z7484,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1817 u103 103),Z5240,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2743 113),Z6158,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3716,Z6943,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1075 u81 81),(R Z4802 u72 72),(R (R Z7679 u44 44) u92 92),(R Z1075 u81 81)⟩,⟨Z2136,(R Z5439 u112 112),Z2136,Z2136⟩,⟨(R Z2988 u26 26),Z6438,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z455,Z3954,Z7072,Z455⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4941 u76 76),Z7768,(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2318,(R (R Z5828 u103 103) u112 112),Z2318,Z2318⟩,⟨(R u63 Z3127 63),Z6566,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R Z4224 u103 103),Z7331,Z688⟩,⟨Z1520,Z5086,Z1520,Z1520⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6038,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3261 127),Z6720,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3561,Z6852,(R u65 Z28 65)⟩,⟨Z948,Z4732,Z7604,Z948⟩,⟨Z1897,Z5296,Z1897,Z1897⟩,⟨(R u120 Z2792 120),Z6263,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R Z6980 u92 92),(R u65 Z237 65)⟩,⟨Z1111,(R (R Z4845 u72 72) u112 112),Z7696,Z1111⟩,⟨Z2169,(R Z5490 u112 112),Z2169,Z2169⟩,⟨(R u90 Z3010 90),(R (R Z6476 u44 44) u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4028 u72 72),(R Z7110 u92 92),(R u90 Z504 90)⟩,⟨Z1366,(R Z4980 u76 76),Z7795,Z1366⟩,⟨Z2354,Z5891,Z2354,Z2354⟩,⟨Z3183,(R Z6610 u44 44),Z3183,Z3183⟩⟩,⟨⟨Z714,Z4272,Z7366,Z714⟩,⟨Z1542,(R Z5130 u103 103),Z1542,Z1542⟩,⟨(R u113 Z2575 113),Z6064,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,Z6742,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3619,(R Z6877 u44 44),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z976 24),(R Z4755 u72 72),(R (R Z7638 u44 44) u92 92),(R u24 Z976 24)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5348 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6302 u92 92),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z290,Z3814,Z6998,Z290⟩,⟨(R Z1176 u88 88),(R (R Z4894 u72 72) u112 112),(R Z7723 u44 44),(R Z1176 u88 88)⟩,⟨Z2186,Z5607,Z2186,Z2186⟩,⟨(R u127 Z3056 127),Z6510,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z567,(R Z4080 u76 76),Z7128,Z567⟩,⟨Z1413,(R (R Z5035 u76 76) u103 103),(R Z7846 u44 44),Z1413⟩,⟨(R u102 Z2391 102),(R Z5984 u92 92),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3215,Z6668,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z735 15),(R Z4340 u103 103),Z7422,(R u15 Z735 15)⟩,⟨(R u24 Z1617 24),(R Z5174 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2624 113),Z6094,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3373,Z6777,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z6899,(R u65 Z127 65)⟩,⟨Z1037,(R (R Z4780 u72 72) u112 112),(R Z7656 u92 92),Z1037⟩,⟨Z2107,(R (R Z5393 u103 103) u112 112),Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z6346,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3866,(R Z7028 u44 44),(R u24 Z365 24)⟩,⟨(R (R u24 Z1208 24) u56 56),(R Z4919 u76 76),(R Z7743 u44 44),(R (R u24 Z1208 24) u56 56)⟩,⟨Z2238,(R Z5730 u103 103),Z2238,Z2238⟩,⟨Z3099,Z6536,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),Z4168,(R Z7158 u44 44),(R u79 Z645 79)⟩,⟨Z1491,Z5062,Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R Z6011 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),Z6695,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4492,Z7449,(R u79 Z755 79)⟩,⟨Z1712,Z5201,Z1712,Z1712⟩,⟨(R u120 Z2686 120),Z6128,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3454,(R Z6813 u44 44),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3538,Z6835,(R u1 Z8 1)⟩,⟨(R u90 (R u82 Z905 82) 90),Z4672,(R Z7569 u92 92),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u36 Z1834 36),Z5246,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2753,Z6164,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3724,Z6962,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1080 24),(R (R Z4809 u72 72) u112 112),(R Z7683 u92 92),(R u24 Z1080 24)⟩,⟨Z2144,(R Z5450 u112 112),Z2144,Z2144⟩,⟨Z2992,Z6448,Z2992,Z2992⟩⟩,⟨⟨Z472,(R Z3980 u72 72),Z7079,Z472⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z4947 u76 76),Z7775,(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2328,(R Z5843 u112 112),Z2328,Z2328⟩,⟨(R u127 Z3151 127),Z6572,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,(R Z4240 u112 112),(R Z7337 u92 92),Z693⟩,⟨Z1528,Z5091,Z1528,Z1528⟩,⟨(R u49 Z2544 49),Z6043,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3267 63),(R Z6726 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z6859,Z35⟩,⟨Z952,(R (R Z4736 u72 72) u76 76),Z7621,Z952⟩,⟨(R Z1923 u103 103),Z5314,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u102 Z2799 102),(R Z6275 u44 44),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z249,Z3769,Z6984,Z249⟩,⟨(R u82 Z1121 82),(R Z4852 u72 72),Z7703,(R u82 Z1121 82)⟩,⟨Z2173,(R Z5504 u112 112),Z2173,Z2173⟩,⟨(R u63 Z3019 63),(R Z6488 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4047 u72 72),(R Z7115 u92 92),(R u15 Z517 15)⟩,⟨(R Z1389 u92 92),(R Z4989 u76 76),(R Z7811 u44 44),(R Z1389 u92 92)⟩,⟨Z2361,Z5954,Z2361,Z2361⟩,⟨Z3192,Z6616,Z3192,Z3192⟩⟩,⟨⟨Z719,Z4288,(R Z7388 u44 44),Z719⟩,⟨Z1546,Z5137,Z1546,Z1546⟩,⟨(R u49 Z2595 49),Z6072,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,Z6746,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3635,Z6881,(R u82 (R u65 Z71 65) 82)⟩,⟨Z980,(R (R Z4764 u72 72) u112 112),(R Z7642 u92 92),Z980⟩,⟨(R u102 Z1970 102),(R Z5355 u103 103),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6312,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,Z7005,(R Z294 u72 72)⟩,⟨(R u24 Z1183 24),(R (R Z4900 u72 72) u112 112),Z7727,(R u24 Z1183 24)⟩,⟨Z2203,Z5652,Z2203,Z2203⟩,⟨(R u127 Z3063 127),(R Z6515 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4104 u76 76),Z7134,(R Z587 u44 44)⟩,⟨Z1452,(R Z5041 u76 76),Z7850,Z1452⟩,⟨(R Z2397 u112 112),Z5991,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3223,(R Z6675 u44 44),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z743 79),Z4364,(R Z7426 u92 92),(R u79 Z743 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5182,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2635 113),Z6099,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,Z6782,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3668,Z6923,Z139⟩,⟨Z1051,(R Z4786 u72 72),(R Z7661 u92 92),Z1051⟩,⟨Z2112,Z5401,Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R Z6404 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z3875,Z7032,Z406⟩,⟨(R Z1260 u26 26),(R Z4924 u76 76),Z7755,(R Z1260 u26 26)⟩,⟨(R (R Z2289 u100 100) u112 112),Z5736,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3109,Z6546,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z656 79),Z4188,(R Z7165 u44 44),(R u79 Z656 79)⟩,⟨Z1497,(R Z5069 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6016,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z6702,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4512,Z7457,(R u15 Z760 15)⟩,⟨(R u102 Z1755 102),Z5207,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2700,Z6135,Z2700,Z2700⟩,⟨Z3462,Z6817,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z6839,(R u1 Z18 1)⟩,⟨Z917,Z4692,Z7578,Z917⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5257,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6244,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z201 1),Z3742,(R Z6971 u92 92),(R u1 Z201 1)⟩,⟨(R u24 Z1090 24),(R Z4827 u72 72),(R Z7687 u92 92),(R u24 Z1090 24)⟩,⟨Z2154,Z5457,Z2154,Z2154⟩,⟨(R u90 Z2998 90),(R Z6455 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z483 u26 26),(R Z3992 u72 72),Z7097,(R Z483 u26 26)⟩,⟨Z1341,(R Z4953 u76 76),(R Z7787 u44 44),Z1341⟩,⟨Z2343,(R Z5849 u112 112),Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z6587,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,Z4252,(R Z7341 u92 92),Z697⟩,⟨(R u90 Z1533 90),Z5101,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2567 u18 18),(R Z6054 u92 92),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R u63 Z3274 63),Z6730,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R Z6869 u44 44),(R u1 Z40 1)⟩,⟨Z963,(R (R Z4744 u72 72) u76 76),(R Z7626 u44 44),Z963⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5320,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2826 63),Z6283,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z264,Z3778,Z6989,Z264⟩,⟨(R u24 Z1130 24),(R Z4857 u72 72),Z7709,(R u24 Z1130 24)⟩,⟨Z2177,Z5591,Z2177,Z2177⟩,⟨(R u63 Z3030 63),Z6494,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4052 u76 76),Z7119,(R u15 Z525 15)⟩,⟨Z1399,(R Z5000 u76 76),(R Z7835 u44 44),Z1399⟩,⟨(R Z2370 u38 38),Z5960,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3197,Z6627,Z3197,Z3197⟩⟩,⟨⟨Z723,Z4305,Z7393,Z723⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5143,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),(R Z6082 u44 44),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3327,(R Z6767 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z6890,(R u1 Z92 1)⟩,⟨(R Z994 u18 18),(R Z4769 u72 72),(R (R Z7647 u44 44) u92 92),(R Z994 u18 18)⟩,⟨(R Z2001 u40 40),Z5362,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6330 u44 44),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3848,(R Z7011 u44 44),(R u15 Z315 15)⟩,⟨(R u24 Z1188 24),(R Z4908 u76 76),Z7731,(R u24 Z1188 24)⟩,⟨Z2217,Z5661,Z2217,Z2217⟩,⟨Z3075,Z6522,Z3075,Z3075⟩⟩,⟨⟨Z618,Z4124,Z7139,Z618⟩,⟨Z1468,(R Z5050 u76 76),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5996,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,(R Z6680 u44 44),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z747 79),(R Z4440 u103 103),(R Z7431 u92 92),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5188 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2655 36),Z6110,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3417,Z6787,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3684,Z6929,(R u36 Z156 36)⟩,⟨Z1058,(R Z4792 u72 72),(R Z7665 u92 92),Z1058⟩,⟨Z2119,Z5411,Z2119,Z2119⟩,⟨Z2965,Z6411,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7036,(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),(R Z4931 u76 76),(R Z7760 u44 44),(R u90 Z1267 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5743 u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R Z3119 u92 92),(R Z6552 u44 44),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z660 79),Z4193,Z7170,(R u79 Z660 79)⟩,⟨Z1503,Z5075,Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z6023,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z6710,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4536,Z7464,(R u15 Z764 15)⟩,⟨(R u36 Z1770 36),(R Z5214 u103 103),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2717 49),Z6147,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,(R Z6821 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,Z6845,(R u65 Z23 65)⟩,⟨Z936,Z4708,Z7587,Z936⟩,⟨(R Z1892 u38 38),(R Z5264 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u120 (R u102 Z2782 102) 120),Z6254,(R u120 (R u102 Z2782 102) 120),(R u120 (R u102 Z2782 102) 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R Z6976 u92 92),(R u65 Z225 65)⟩,⟨(R u82 Z1107 82),(R Z4836 u72 72),(R Z7692 u44 44),(R u82 Z1107 82)⟩,⟨Z2164,Z5462,Z2164,Z2164⟩,⟨(R u90 Z3006 90),(R Z6464 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z492,(R Z4004 u72 72),Z7106,Z492⟩,⟨Z1349,(R (R Z4962 u76 76) u112 112),Z7791,Z1349⟩,⟨Z2348,(R Z5864 u112 112),Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6596,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,Z4264,Z7351,Z708⟩,⟨(R u90 Z1538 90),Z5122,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6059,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z6737,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z6873,(R u65 Z63 65)⟩,⟨(R Z967 u81 81),(R (R Z4750 u72 72) u76 76),(R Z7633 u92 92),(R Z967 u81 81)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5326,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2847 127),Z6290,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3797,Z6993,(R Z273 u38 38)⟩,⟨(R u24 Z1136 24),(R Z4884 u72 72),Z7719,(R u24 Z1136 24)⟩,⟨Z2182,Z5602,Z2182,Z2182⟩,⟨(R u127 Z3045 127),Z6500,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4060 u76 76),Z7124,(R u79 Z555 79)⟩,⟨Z1403,(R (R Z5008 u76 76) u112 112),Z7841,Z1403⟩,⟨Z2381,Z5970,Z2381,Z2381⟩,⟨Z3201,Z6659,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),Z4320,Z7413,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5167 u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6088,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3355,Z6773,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,Z6895,(R u65 Z116 65)⟩,⟨(R u82 Z1012 82),(R (R Z4776 u72 72) u103 103),(R Z7651 u92 92),(R u82 Z1012 82)⟩,⟨Z2096,Z5368,Z2096,Z2096⟩,⟨(R u49 Z2929 49),Z6338,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7023,(R u79 Z343 79)⟩,⟨(R u24 Z1196 24),(R Z4914 u76 76),Z7737,(R u24 Z1196 24)⟩,⟨Z2229,Z5700,Z2229,Z2229⟩,⟨(R Z3094 u44 44),Z6531,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z631 15),Z4144,Z7143,(R u15 Z631 15)⟩,⟨Z1478,Z5057,Z1478,Z1478⟩,⟨(R (R Z2475 u40 40) u44 44),Z6007,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),(R Z6686 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4464,Z7435,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5195,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2678 120),(R Z6124 u92 92),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3434,Z6807,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3701,Z6936,(R u36 Z160 36)⟩,⟨(R Z1070 u81 81),(R Z4797 u72 72),(R Z7675 u92 92),(R Z1070 u81 81)⟩,⟨Z2131,Z5431,Z2131,Z2131⟩,⟨Z2977,(R Z6430 u44 44),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z441 65),Z3902,Z7065,(R u65 Z441 65)⟩,⟨Z1280,(R Z4936 u76 76),Z7764,Z1280⟩,⟨Z2303,(R Z5749 u112 112),Z2303,Z2303⟩,⟨(R Z3123 u92 92),Z6559,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z678,Z4208,Z7297,Z678⟩,⟨Z1510,Z5081,Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6028,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z6715,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4632 u103 103),(R Z7480 u44 44),(R u15 Z768 15)⟩,⟨Z1791,Z5221,Z1791,Z1791⟩,⟨(R u113 Z2732 113),(R Z6152 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,(R Z6826 u92 92),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,Z6831,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4656,Z7485,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1821 36),Z5241,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2744 113),Z6159,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3719,Z6944,(R (R Z190 u72 72) u100 100)⟩,⟨Z1076,(R Z4806 u72 72),(R (R Z7680 u44 44) u92 92),Z1076⟩,⟨Z2141,Z5441,Z2141,Z2141⟩,⟨(R Z2989 u26 26),Z6442,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z459,(R Z3958 u112 112),Z7073,Z459⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z4944 u76 76) u103 103),(R Z7771 u44 44),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2319,(R Z5831 u103 103),Z2319,Z2319⟩,⟨(R u63 Z3128 63),Z6567,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,Z4228,(R Z7333 u92 92),Z689⟩,⟨(R Z1521 u26 26),Z5087,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2541,Z6039,Z2541,Z2541⟩,⟨(R u127 Z3263 127),Z6721,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z6854,(R u65 Z30 65)⟩,⟨Z949,(R (R Z4733 u72 72) u76 76),Z7611,Z949⟩,⟨(R u102 Z1905 102),(R Z5299 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 (R u102 Z2793 102) 120),Z6264,(R u120 (R u102 Z2793 102) 120),(R u120 (R u102 Z2793 102) 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R Z6981 u92 92),(R u65 Z239 65)⟩,⟨Z1112,(R Z4847 u72 72),(R Z7700 u44 44),Z1112⟩,⟨Z2170,Z5492,Z2170,Z2170⟩,⟨(R u90 Z3011 90),(R Z6480 u92 92),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4032 u72 72),(R Z7112 u92 92),(R Z507 u76 76)⟩,⟨Z1381,(R Z4984 u76 76),Z7796,Z1381⟩,⟨Z2355,(R Z5907 u92 92),Z2355,Z2355⟩,⟨Z3186,(R Z6611 u44 44),Z3186,Z3186⟩⟩,⟨⟨Z715,(R Z4284 u103 103),Z7373,Z715⟩,⟨(R u90 Z1543 90),Z5133,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6067,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3319,(R Z6743 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z6878,(R u65 Z68 65)⟩,⟨(R u24 Z977 24),(R Z4756 u72 72),(R Z7639 u92 92),(R u24 Z977 24)⟩,⟨(R u102 Z1967 102),Z5350,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u120 Z2896 120),Z6306,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u102 Z291 102),Z3816,Z6999,(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),(R Z4896 u72 72),(R Z7724 u44 44),(R Z1177 u88 88)⟩,⟨Z2187,(R (R Z5628 u103 103) u112 112),Z2187,Z2187⟩,⟨(R u127 Z3057 127),Z6511,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z568,(R (R Z4092 u76 76) u103 103),Z7131,Z568⟩,⟨Z1414,(R Z5037 u76 76),(R Z7847 u44 44),Z1414⟩,⟨(R u102 Z2392 102),Z5986,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3220,Z6671,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z737 15),Z4344,(R Z7423 u92 92),(R u15 Z737 15)⟩,⟨(R u24 Z1624 24),Z5176,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2632 113),Z6095,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z6778,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,Z6900,(R u65 Z128 65)⟩,⟨Z1045,(R Z4782 u72 72),(R Z7657 u92 92),Z1045⟩,⟨Z2108,(R Z5395 u103 103),Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z6347,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z367 24),Z3868,(R Z7029 u44 44),(R u24 Z367 24)⟩,⟨Z1235,(R Z4920 u76 76),Z7744,Z1235⟩,⟨Z2240,(R Z5731 u103 103),Z2240,Z2240⟩,⟨Z3100,Z6538,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z646 79),Z4172,Z7159,(R u79 Z646 79)⟩,⟨Z1494,(R Z5065 u103 103),Z1494,Z1494⟩,⟨(R u49 Z2511 49),(R Z6012 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),Z6696,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4496,Z7450,(R u79 Z757 79)⟩,⟨(R u36 Z1726 36),Z5202,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2688,Z6130,Z2688,Z2688⟩,⟨Z3456,Z6814,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,Z6836,(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4676,(R Z7572 u92 92),(R u90 (R u82 Z907 82) 90)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5247,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6168,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z194,Z3733,Z6967,Z194⟩,⟨Z1084,(R Z4811 u72 72),(R Z7684 u92 92),Z1084⟩,⟨Z2145,Z5452,Z2145,Z2145⟩,⟨Z2994,(R Z6450 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z480 u26 26),(R Z3981 u72 72),Z7080,(R Z480 u26 26)⟩,⟨(R u90 Z1333 90),(R (R Z4948 u76 76) u112 112),(R Z7782 u44 44),(R u90 Z1333 90)⟩,⟨Z2338,Z5845,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6580,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,Z4245,(R (R Z7338 u44 44) u92 92),Z694⟩,⟨Z1529,Z5095,Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z6050,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),Z6727,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3587,Z6860,(R u1 Z36 1)⟩,⟨Z960,(R (R Z4738 u72 72) u76 76),Z7622,Z960⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5315,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2806,(R Z6276 u44 44),Z2806,Z2806⟩⟩,⟨⟨Z255,Z3771,Z6986,Z255⟩,⟨Z1122,(R Z4853 u72 72),Z7704,Z1122⟩,⟨Z2174,(R Z5505 u112 112),Z2174,Z2174⟩,⟨(R u63 Z3023 63),(R Z6490 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4048 u72 72),(R Z7116 u92 92),(R u15 Z518 15)⟩,⟨(R Z1390 u92 92),(R Z4990 u76 76),Z7812,(R Z1390 u92 92)⟩,⟨Z2364,Z5955,Z2364,Z2364⟩,⟨Z3194,Z6619,Z3194,Z3194⟩⟩,⟨⟨Z720,Z4292,(R Z7389 u44 44),Z720⟩,⟨Z1550,(R Z5140 u103 103),Z1550,Z1550⟩,⟨(R u49 Z2596 49),Z6078,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,Z6747,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z6882,Z88⟩,⟨(R u24 Z987 24),(R Z4766 u72 72),(R Z7643 u92 92),(R u24 Z987 24)⟩,⟨(R u102 Z1975 102),Z5356,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6319,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z300,Z3842,Z7006,Z300⟩,⟨(R u24 Z1184 24),(R Z4903 u72 72),Z7728,(R u24 Z1184 24)⟩,⟨Z2204,(R Z5655 u103 103),Z2204,Z2204⟩,⟨Z3068,(R Z6516 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4108 u76 76) u112 112),Z7135,(R Z588 u44 44)⟩,⟨Z1453,(R Z5046 u76 76),Z7851,Z1453⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨Z3224,(R Z6676 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),Z4368,(R Z7428 u92 92),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),(R Z5183 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),Z6100,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,Z6783,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3670,Z6926,Z141⟩,⟨Z1052,(R Z4787 u72 72),(R (R Z7662 u44 44) u92 92),Z1052⟩,⟨Z2113,Z5402,Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z6406,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3878,Z7033,(R u1 Z411 1)⟩,⟨(R u90 Z1262 90),(R Z4926 u76 76),Z7757,(R u90 Z1262 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5737,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3111,Z6547,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z657 79),Z4189,(R Z7166 u44 44),(R u79 Z657 79)⟩,⟨Z1499,Z5071,Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6018,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z6703,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4524 u103 103),Z7458,(R u15 Z761 15)⟩,⟨(R u102 Z1756 102),Z5209,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2706 49),Z6136,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3464,(R Z6818 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,Z6842,(R u65 Z19 65)⟩,⟨Z922,(R Z4696 u112 112),Z7582,Z922⟩,⟨Z1871,(R Z5260 u103 103),Z1871,Z1871⟩,⟨(R Z2778 u38 38),(R Z6246 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3745,(R Z6972 u92 92),(R u1 Z206 1)⟩,⟨(R u24 Z1091 24),(R Z4831 u72 72),Z7688,(R u24 Z1091 24)⟩,⟨Z2155,Z5458,Z2155,Z2155⟩,⟨(R u90 Z3001 90),(R Z6456 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4000 u72 72),Z7098,(R Z484 u26 26)⟩,⟨Z1343,(R Z4954 u76 76),(R Z7788 u44 44),Z1343⟩,⟨Z2344,Z5852,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z6588,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,Z4256,Z7343,Z702⟩,⟨Z1534,Z5115,Z1534,Z1534⟩,⟨(R u113 Z2568 113),(R Z6056 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3291 127),Z6732,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,Z6870,(R u1 Z42 1)⟩,⟨(R Z964 u81 81),(R (R Z4746 u72 72) u76 76),Z7629,(R Z964 u81 81)⟩,⟨(R u102 Z1956 102),Z5321,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6286,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3793,Z6990,(R Z270 u38 38)⟩,⟨(R u24 Z1132 24),(R Z4858 u72 72),Z7710,(R u24 Z1132 24)⟩,⟨Z2178,Z5596,Z2178,Z2178⟩,⟨(R u63 Z3035 63),Z6495,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4056 u76 76),Z7120,(R u15 Z531 15)⟩,⟨Z1400,(R Z5001 u76 76),(R Z7836 u44 44),Z1400⟩,⟨(R Z2372 u38 38),Z5966,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3198,Z6628,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),Z4307,Z7394,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5144 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6083 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3328,Z6768,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,Z6891,(R u1 Z100 1)⟩,⟨(R u82 Z999 82),(R Z4771 u72 72),(R Z7648 u92 92),(R u82 Z999 82)⟩,⟨(R Z2002 u40 40),(R Z5365 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6332 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3849,Z7012,(R u15 Z318 15)⟩,⟨(R u24 Z1190 24),(R Z4909 u76 76),Z7732,(R u24 Z1190 24)⟩,⟨Z2218,Z5662,Z2218,Z2218⟩,⟨Z3082,Z6526,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z619 15),Z4128,(R Z7140 u44 44),(R u15 Z619 15)⟩,⟨Z1470,(R (R Z5052 u76 76) u112 112),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5998,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3228,(R Z6682 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z748 79),Z4444,(R Z7432 u92 92),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2661 36),Z6120,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3418,Z6790,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3686,Z6931,(R u36 Z157 36)⟩,⟨Z1063,(R Z4793 u72 72),(R Z7666 u92 92),Z1063⟩,⟨Z2121,(R Z5413 u112 112),Z2121,Z2121⟩,⟨Z2966,Z6412,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R Z7056 u92 92),(R u65 Z434 65)⟩,⟨(R u90 Z1268 90),(R Z4932 u76 76),(R Z7761 u44 44),(R u90 Z1268 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z5745,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R Z3120 u92 92),Z6555,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z671,Z4195,Z7171,Z671⟩,⟨Z1504,Z5076,Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z6024,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z6711,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4540 u112 112),Z7475,(R u15 Z765 15)⟩,⟨(R u36 Z1771 36),Z5215,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2719 49),Z6148,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,(R Z6823 u92 92),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,Z6846,(R u65 Z24 65)⟩,⟨Z937,(R Z4716 u112 112),Z7596,Z937⟩,⟨(R Z1893 u38 38),Z5266,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2783 120),Z6255,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R (R Z6977 u44 44) u92 92),(R u65 Z226 65)⟩,⟨(R u82 Z1108 82),(R Z4837 u72 72),Z7693,(R u82 Z1108 82)⟩,⟨Z2165,Z5463,Z2165,Z2165⟩,⟨(R u90 Z3007 90),(R Z6470 u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4008 u72 72),(R Z7107 u92 92),(R u90 Z495 90)⟩,⟨Z1350,(R Z4964 u76 76),Z7792,Z1350⟩,⟨Z2349,(R Z5865 u112 112),Z2349,Z2349⟩,⟨Z3175,Z6599,Z3175,Z3175⟩⟩,⟨⟨Z710,Z4268,(R Z7357 u44 44),Z710⟩,⟨(R u90 Z1539 90),(R Z5123 u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2572 113),Z6060,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),Z6738,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3615,(R Z6874 u44 44),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z969 u81 81),(R Z4751 u72 72),(R Z7634 u92 92),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5340,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2850 127),Z6291,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z281,Z3810,Z6995,Z281⟩,⟨Z1148,(R (R Z4885 u72 72) u112 112),Z7720,Z1148⟩,⟨Z2183,Z5603,Z2183,Z2183⟩,⟨(R u127 Z3049 127),Z6502,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4064 u76 76),Z7125,(R u79 Z556 79)⟩,⟨Z1404,(R Z5010 u76 76),(R Z7843 u44 44),Z1404⟩,⟨(R u102 Z2382 102),Z5972,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3202,Z6660,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z731 15),Z4325,Z7414,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5168 u103 103) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6090,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R Z6774 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R Z6896 u44 44),(R u65 Z117 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4777 u72 72),(R Z7652 u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2102,(R Z5369 u112 112),Z2102,Z2102⟩,⟨(R u49 Z2930 49),Z6342,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3861,Z7024,(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1199 24),(R Z4915 u76 76),Z7738,(R u24 Z1199 24)⟩,⟨Z2235,(R Z5704 u112 112),Z2235,Z2235⟩,⟨(R Z3095 u44 44),Z6532,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4148,Z7144,(R u15 Z632 15)⟩,⟨Z1480,Z5058,Z1480,Z1480⟩,⟨(R (R Z2476 u40 40) u44 44),Z6008,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),(R Z6687 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4468,Z7441,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5196,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2680 120),Z6125,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3437,Z6808,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3703,Z6937,(R u36 Z161 36)⟩,⟨(R Z1071 u81 81),(R Z4798 u72 72),(R Z7676 u92 92),(R Z1071 u81 81)⟩,⟨Z2133,Z5432,Z2133,Z2133⟩,⟨Z2979,(R Z6432 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),Z3910,Z7067,(R u65 Z447 65)⟩,⟨(R Z1287 u81 81),(R Z4937 u76 76),Z7765,(R Z1287 u81 81)⟩,⟨Z2304,Z5752,Z2304,Z2304⟩,⟨Z3124,Z6562,Z3124,Z3124⟩⟩,⟨⟨Z680,Z4209,Z7298,Z680⟩,⟨Z1514,Z5082,Z1514,Z1514⟩,⟨(R u113 Z2534 113),Z6030,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z6716,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4636 u103 103) u112 112),(R Z7481 u44 44),(R u79 Z787 79)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5235,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2733 113),Z6153,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3510,(R Z6827 u92 92),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z6833,(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z901 82) 90),(R Z4660 u112 112),Z7487,(R u90 (R u82 Z901 82) 90)⟩,⟨(R u36 Z1822 36),(R Z5243 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),Z6162,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3721,Z6945,(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1078 24),(R Z4807 u72 72),(R (R Z7681 u44 44) u92 92),(R u24 Z1078 24)⟩,⟨Z2142,Z5442,Z2142,Z2142⟩,⟨(R Z2990 u26 26),Z6444,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z460,Z3966,(R Z7077 u44 44),Z460⟩,⟨(R u90 Z1324 90),(R Z4945 u76 76),Z7772,(R u90 Z1324 90)⟩,⟨Z2321,(R (R Z5833 u103 103) u112 112),Z2321,Z2321⟩,⟨(R u63 Z3136 63),Z6568,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z690,Z4232,(R Z7334 u92 92),Z690⟩,⟨(R Z1526 u26 26),Z5089,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2542 49),Z6040,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,Z6722,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z6855,(R u65 Z32 65)⟩,⟨Z950,(R (R Z4734 u72 72) u76 76),(R Z7618 u44 44),Z950⟩,⟨(R u102 Z1906 102),(R Z5308 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u120 Z2794 120),Z6271,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z244,Z3764,Z6982,Z244⟩,⟨(R u82 Z1119 82),(R Z4848 u72 72),Z7701,(R u82 Z1119 82)⟩,⟨Z2171,(R Z5499 u112 112),Z2171,Z2171⟩,⟨Z3012,(R Z6482 u92 92),Z3012,Z3012⟩⟩,⟨⟨Z512,(R (R Z4036 u72 72) u112 112),(R (R Z7113 u44 44) u92 92),Z512⟩,⟨Z1382,(R Z4986 u76 76),Z7804,Z1382⟩,⟨Z2358,(R Z5934 u44 44),Z2358,Z2358⟩,⟨Z3188,(R Z6612 u44 44),Z3188,Z3188⟩⟩,⟨⟨Z717,Z4285,Z7384,Z717⟩,⟨(R u90 Z1544 90),(R Z5134 u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6068,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3320,Z6744,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3632,Z6879,(R u82 (R u65 Z69 65) 82)⟩,⟨Z978,(R Z4757 u72 72),(R Z7640 u92 92),Z978⟩,⟨(R u102 Z1968 102),Z5351,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6310,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u102 Z292 102),Z3817,Z7000,(R u102 Z292 102)⟩,⟨(R Z1179 u88 88),(R Z4897 u72 72),(R Z7725 u44 44),(R Z1179 u88 88)⟩,⟨Z2188,Z5646,Z2188,Z2188⟩,⟨(R u127 Z3061 127),Z6512,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z577,(R Z4096 u76 76),(R Z7132 u44 44),Z577⟩,⟨(R Z1420 u26 26),(R (R Z5038 u76 76) u112 112),(R Z7848 u44 44),(R Z1420 u26 26)⟩,⟨Z2393,Z5988,Z2393,Z2393⟩,⟨Z3221,Z6672,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z741 15),Z4352,(R Z7424 u92 92),(R u15 Z741 15)⟩,⟨Z1629,Z5177,Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6096,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3376,Z6780,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,Z6921,(R u65 Z129 65)⟩,⟨Z1046,(R Z4783 u72 72),(R Z7658 u92 92),Z1046⟩,⟨Z2109,Z5398,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6348,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z370 24),Z3873,(R Z7030 u44 44),(R u24 Z370 24)⟩,⟨(R Z1256 u26 26),(R Z4921 u76 76),Z7745,(R Z1256 u26 26)⟩,⟨Z2241,Z5733,Z2241,Z2241⟩,⟨Z3105,Z6539,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z647 79),(R Z4176 u112 112),Z7162,(R u79 Z647 79)⟩,⟨Z1495,Z5067,Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z6014,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),Z6699,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z758,(R Z4500 u112 112),Z7451,Z758⟩,⟨(R u36 Z1727 36),(R Z5204 u112 112),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u120 Z2691 120),Z6131,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3458,Z6815,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,Z6837,(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4680 u112 112),(R Z7576 u92 92),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5253,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R Z2775 u56 56),Z6234,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3735,Z6968,(R u1 Z195 1)⟩,⟨Z1085,(R Z4812 u72 72),(R Z7685 u92 92),Z1085⟩,⟨Z2146,Z5453,Z2146,Z2146⟩,⟨(R u90 Z2995 90),(R Z6452 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z481,(R Z3984 u72 72),Z7081,Z481⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z4950 u76 76),Z7783,(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2340,Z5846,Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R Z6582 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4247,(R Z7339 u92 92),Z695⟩,⟨(R u90 Z1531 90),(R Z5098 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2547 49),Z6051,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3270 63),Z6728,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z6861,(R u1 Z37 1)⟩,⟨Z961,(R (R Z4739 u72 72) u76 76),(R Z7623 u44 44),Z961⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5316,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2821 63),Z6280,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z258,Z3773,(R Z6987 u44 44),Z258⟩,⟨(R Z1126 u88 88),(R Z4854 u72 72),(R Z7707 u44 44),(R Z1126 u88 88)⟩,⟨Z2175,Z5508,Z2175,Z2175⟩,⟨(R u63 Z3024 63),(R Z6491 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4049 u76 76),(R Z7117 u92 92),(R u15 Z519 15)⟩,⟨(R Z1392 u92 92),(R Z4991 u76 76),Z7814,(R Z1392 u92 92)⟩,⟨Z2367,Z5956,Z2367,Z2367⟩,⟨Z3195,Z6623,Z3195,Z3195⟩⟩,⟨⟨Z721,Z4296,(R Z7390 u44 44),Z721⟩,⟨Z1553,Z5141,Z1553,Z1553⟩,⟨(R u49 Z2597 49),Z6079,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,Z6764,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,Z6883,(R u1 Z89 1)⟩,⟨(R u24 Z988 24),(R Z4767 u72 72),(R Z7644 u92 92),(R u24 Z988 24)⟩,⟨Z1989,(R Z5359 u112 112),Z1989,Z1989⟩,⟨Z2912,Z6326,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z3843,Z7007,(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),(R Z4905 u76 76),Z7729,(R u24 Z1185 24)⟩,⟨(R Z2212 u44 44),Z5657,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,Z6519,Z3071,Z3071⟩⟩,⟨⟨(R Z590 u44 44),(R Z4116 u76 76),Z7136,(R Z590 u44 44)⟩,⟨Z1464,(R (R Z5047 u76 76) u112 112),Z7852,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5994,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,(R Z6678 u44 44),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z745 79),Z4424,(R (R Z7429 u44 44) u92 92),(R u79 Z745 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5185,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2645,Z6106,Z2645,Z2645⟩,⟨Z3412,Z6784,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3680,(R Z6927 u44 44),(R u36 Z148 36)⟩,⟨Z1053,(R Z4788 u72 72),(R Z7663 u92 92),Z1053⟩,⟨Z2115,(R Z5404 u112 112),Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z6408,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7034,(R u1 Z414 1)⟩,⟨(R u90 Z1264 90),(R (R Z4929 u76 76) u103 103),Z7758,(R u90 Z1264 90)⟩,⟨(R (R Z2291 u76 76) u112 112),Z5741,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3114,Z6548,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z658 79),Z4191,Z7168,(R u79 Z658 79)⟩,⟨Z1500,Z5072,Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6019,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z6706,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4528,Z7459,(R u15 Z762 15)⟩,⟨(R Z1762 u100 100),Z5210,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2707 49),Z6139,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,(R Z6819 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R Z6843 u44 44),(R u65 Z20 65)⟩,⟨Z934,Z4701,(R Z7583 u44 44),Z934⟩,⟨Z1885,Z5261,Z1885,Z1885⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6248 u92 92),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3746,(R Z6973 u92 92),(R u1 Z213 1)⟩,⟨(R u24 Z1092 24),(R Z4833 u72 72),Z7689,(R u24 Z1092 24)⟩,⟨Z2156,Z5459,Z2156,Z2156⟩,⟨Z3003,(R Z6460 u92 92),Z3003,Z3003⟩⟩,⟨⟨(R Z485 u26 26),(R Z4001 u72 72),Z7103,(R Z485 u26 26)⟩,⟨Z1344,(R Z4955 u76 76),(R Z7789 u44 44),Z1344⟩,⟨Z2345,Z5856,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6590,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,Z4261,Z7349,Z704⟩,⟨Z1535,Z5116,Z1535,Z1535⟩,⟨(R u113 Z2569 113),Z6057,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6733,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3601,Z6871,(R u1 Z44 1)⟩,⟨(R Z965 u81 81),(R (R (R Z4747 u72 72) u76 76) u112 112),Z7631,(R Z965 u81 81)⟩,⟨(R u102 Z1957 102),(R Z5323 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6287,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3794,Z6991,(R Z271 u38 38)⟩,⟨(R u24 Z1133 24),(R (R (R Z4879 u72 72) u103 103) u112 112),Z7711,(R u24 Z1133 24)⟩,⟨Z2179,Z5597,Z2179,Z2179⟩,⟨(R u63 Z3036 63),Z6496,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4057 u76 76),Z7122,(R u79 Z550 79)⟩,⟨Z1401,(R Z5005 u76 76),Z7838,Z1401⟩,⟨(R u102 Z2379 102),Z5967,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3199,(R Z6654 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z727 15),Z4308,Z7395,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5146,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6084 u44 44),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3352,Z6769,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,Z6892,(R u1 Z104 1)⟩,⟨(R u82 Z1000 82),(R Z4772 u72 72),(R Z7649 u92 92),(R u82 Z1000 82)⟩,⟨Z2083,Z5366,Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z6335,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,Z7013,(R u15 Z320 15)⟩,⟨(R u24 Z1193 24),(R Z4910 u76 76),Z7735,(R u24 Z1193 24)⟩,⟨Z2223,(R Z5689 u112 112),Z2223,Z2223⟩,⟨Z3086,Z6528,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),Z4132,Z7141,(R u15 Z621 15)⟩,⟨Z1471,(R (R Z5053 u76 76) u112 112),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5999,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3229,(R Z6683 u44 44),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z749 79),Z4452,(R Z7433 u92 92),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2667 36),(R Z6121 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3420,Z6791,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z158,Z3697,(R Z6934 u92 92),Z158⟩,⟨Z1064,(R Z4794 u72 72),(R (R Z7673 u44 44) u92 92),Z1064⟩,⟨Z2122,(R Z5414 u112 112),Z2122,Z2122⟩,⟨Z2971,Z6416,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z437 65),Z3883,Z7058,(R u65 Z437 65)⟩,⟨Z1274,(R (R Z4933 u76 76) u112 112),(R Z7762 u44 44),Z1274⟩,⟨Z2295,Z5746,Z2295,Z2295⟩,⟨(R Z3121 u92 92),Z6556,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z676,Z4196,Z7172,Z676⟩,⟨Z1508,Z5077,Z1508,Z1508⟩,⟨(R u113 Z2530 113),Z6026,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z6712,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4548,Z7478,(R u15 Z766 15)⟩,⟨(R u36 Z1772 36),(R Z5218 u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2727 113),(R Z6150 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3501,(R (R Z6824 u44 44) u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,Z6847,(R u65 Z25 65)⟩,⟨Z940,(R Z4720 u112 112),(R Z7600 u44 44),Z940⟩,⟨(R Z1894 u38 38),Z5267,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2790 120),Z6256,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z6978 u92 92),(R u65 Z227 65)⟩,⟨(R u82 Z1109 82),(R Z4838 u72 72),Z7694,(R u82 Z1109 82)⟩,⟨Z2166,(R (R Z5484 u103 103) u112 112),Z2166,Z2166⟩,⟨Z3008,(R Z6472 u92 92),Z3008,Z3008⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4020 u72 72) u103 103),(R Z7108 u92 92),(R u90 Z502 90)⟩,⟨Z1355,(R Z4965 u76 76),Z7793,Z1355⟩,⟨Z2351,Z5868,Z2351,Z2351⟩,⟨Z3177,Z6600,Z3177,Z3177⟩⟩,⟨⟨Z711,Z4269,Z7358,Z711⟩,⟨Z1540,Z5126,Z1540,Z1540⟩,⟨(R u113 Z2573 113),Z6062,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z6739,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z6875 u44 44),(R u65 Z65 65)⟩,⟨Z970,(R Z4752 u72 72),(R Z7635 u92 92),Z970⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5341,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u120 Z2886 120),Z6292,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u102 Z282 102),Z3811,(R Z6996 u44 44),(R u102 Z282 102)⟩,⟨Z1155,(R Z4887 u72 72),Z7721,Z1155⟩,⟨Z2184,(R Z5604 u112 112),Z2184,Z2184⟩,⟨(R u127 Z3050 127),Z6503,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4072 u76 76),Z7126,(R u79 Z557 79)⟩,⟨Z1411,(R Z5011 u76 76),(R Z7844 u44 44),Z1411⟩,⟨(R u102 Z2383 102),Z5980,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3203,Z6663,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z732 15),Z4327,Z7417,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5171 u103 103),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6091,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z6775,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,Z6897,(R u65 Z118 65)⟩,⟨Z1023,(R Z4778 u72 72),(R Z7654 u92 92),Z1023⟩,⟨Z2104,Z5371,Z2104,Z2104⟩,⟨(R u49 Z2932 49),Z6343,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3863,Z7026,(R u24 Z356 24)⟩,⟨(R (R u24 Z1204 24) u56 56),(R Z4916 u76 76),Z7739,(R (R u24 Z1204 24) u56 56)⟩,⟨Z2236,Z5707,Z2236,Z2236⟩,⟨(R Z3096 u44 44),Z6534,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4160 u103 103),Z7148,(R u15 Z633 15)⟩,⟨Z1481,Z5060,Z1481,Z1481⟩,⟨(R Z2477 u44 44),(R Z6009 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3235 63),(R Z6688 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4472,Z7442,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5197,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2682,Z6126,Z2682,Z2682⟩,⟨Z3439,Z6809,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z162,Z3704,Z6940,Z162⟩,⟨(R Z1072 u81 81),(R Z4800 u72 72),(R Z7677 u92 92),(R Z1072 u81 81)⟩,⟨Z2134,Z5436,Z2134,Z2134⟩,⟨Z2986,Z6435,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),Z3922,(R Z7070 u92 92),(R u65 Z450 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4939 u76 76),Z7766,(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2312,(R (R Z5819 u103 103) u112 112),Z2312,Z2312⟩,⟨(R u63 Z3125 63),Z6563,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z682,Z4211,Z7321,Z682⟩,⟨Z1515,Z5083,Z1515,Z1515⟩,⟨(R u113 Z2535 113),Z6031,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),Z6718,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4644 u103 103),(R Z7482 u44 44),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5236,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2738 113),Z6155,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z6828 u92 92),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R Z6834 u44 44),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z904 82) 90),Z4668,(R Z7568 u92 92),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u36 Z1828 36),Z5245,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2750,Z6163,Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3722,Z6961,(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1079 24),(R Z4808 u72 72),(R Z7682 u92 92),(R u24 Z1079 24)⟩,⟨Z2143,Z5443,Z2143,Z2143⟩,⟨(R Z2991 u26 26),Z6446,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z470,(R (R Z3976 u72 72) u76 76),Z7078,Z470⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z4946 u76 76),Z7773,(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2327,(R (R Z5834 u103 103) u112 112),Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6571,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4236,(R Z7335 u92 92),Z691⟩,⟨(R u90 Z1527 90),Z5090,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2543 49),Z6042,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),Z6725,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3578,(R Z6858 u44 44),(R (R u65 Z34 65) u81 81)⟩,⟨Z951,(R (R Z4735 u72 72) u76 76),Z7620,Z951⟩,⟨(R u102 Z1907 102),Z5312,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u120 (R u102 Z2795 102) 120),Z6272,(R u120 (R u102 Z2795 102) 120),(R u120 (R u102 Z2795 102) 120)⟩⟩,⟨⟨Z247,Z3765,Z6983,Z247⟩,⟨(R u82 Z1120 82),(R (R Z4851 u72 72) u103 103),Z7702,(R u82 Z1120 82)⟩,⟨Z2172,Z5501,Z2172,Z2172⟩,⟨Z3018,(R Z6486 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),(R Z4044 u72 72),(R Z7114 u92 92),(R u15 Z513 15)⟩,⟨(R Z1388 u92 92),(R (R Z4987 u76 76) u112 112),(R Z7809 u44 44),(R Z1388 u92 92)⟩,⟨Z2360,(R Z5935 u44 44),Z2360,Z2360⟩,⟨Z3189,Z6615,Z3189,Z3189⟩⟩,⟨⟨Z718,Z4287,Z7387,Z718⟩,⟨(R u90 Z1545 90),Z5136,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2594,Z6071,Z2594,Z2594⟩,⟨Z3321,Z6745,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z6880,(R u65 Z70 65)⟩,⟨Z979,(R Z4763 u72 72),(R Z7641 u92 92),Z979⟩,⟨(R u102 Z1969 102),Z5352,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6311,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u102 Z293 102),Z3823,(R Z7004 u44 44),(R u102 Z293 102)⟩,⟨(R Z1180 u88 88),(R (R Z4899 u72 72) u112 112),(R Z7726 u44 44),(R Z1180 u88 88)⟩,⟨Z2189,(R Z5648 u112 112),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6514 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,(R Z4100 u76 76),Z7133,Z579⟩,⟨Z1447,(R Z5040 u76 76),Z7849,Z1447⟩,⟨(R u102 Z2394 102),Z5990,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3222,(R Z6674 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),(R Z4356 u112 112),(R Z7425 u92 92),(R u79 Z742 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5178,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2634 113),Z6098,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,(R Z6781 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,Z6922,(R u65 Z130 65)⟩,⟨Z1048,(R Z4784 u72 72),(R Z7659 u92 92),Z1048⟩,⟨Z2110,(R Z5399 u112 112),Z2110,Z2110⟩,⟨(R u113 Z2953 113),(R Z6402 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3874,Z7031,(R Z375 u40 40)⟩,⟨(R Z1259 u26 26),(R Z4922 u76 76),(R Z7754 u44 44),(R Z1259 u26 26)⟩,⟨Z2271,(R Z5734 u112 112),Z2271,Z2271⟩,⟨Z3108,Z6540,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),Z4184,(R Z7163 u44 44),(R u79 Z648 79)⟩,⟨Z1496,Z5068,Z1496,Z1496⟩,⟨(R u49 Z2515 49),Z6015,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z6700,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4508,Z7452,(R u15 Z759 15)⟩,⟨(R Z1737 u38 38),Z5206,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2697 u100 100),Z6132,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3460,Z6816,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z6838,(R u1 Z15 1)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4688,(R Z7577 u92 92),(R u82 (R Z913 u81 81) 82)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5256,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6242,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,Z6970,(R u1 Z200 1)⟩,⟨Z1086,(R Z4826 u72 72),(R Z7686 u92 92),Z1086⟩,⟨Z2153,(R Z5456 u103 103),Z2153,Z2153⟩,⟨Z2997,(R Z6454 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R Z482 u26 26),(R Z3988 u72 72),(R Z7095 u92 92),(R Z482 u26 26)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4951 u76 76),Z7786,(R (R u90 Z1337 90) u92 92)⟩,⟨Z2342,(R Z5848 u112 112),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z6584 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z696,Z4248,(R Z7340 u92 92),Z696⟩,⟨(R u90 Z1532 90),Z5100,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2549 49),Z6052,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z6729,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z6862,(R u1 Z39 1)⟩,⟨Z962,(R (R Z4740 u72 72) u76 76),(R Z7624 u44 44),Z962⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5319 u103 103),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2824 63),Z6282,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z261,Z3774,Z6988,Z261⟩,⟨Z1129,(R (R Z4855 u72 72) u112 112),Z7708,Z1129⟩,⟨Z2176,Z5587,Z2176,Z2176⟩,⟨(R u63 Z3025 63),(R Z6492 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4051 u76 76),Z7118,(R u15 Z524 15)⟩,⟨Z1393,(R Z4995 u76 76),(R Z7833 u44 44),Z1393⟩,⟨(R Z2369 u38 38),Z5959,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3196,Z6624,Z3196,Z3196⟩⟩,⟨⟨Z722,(R Z4300 u112 112),Z7392,Z722⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5142,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6080,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z6766,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R Z6889 u92 92),(R u1 Z91 1)⟩,⟨(R u24 Z989 24),(R Z4768 u72 72),(R Z7646 u92 92),(R u24 Z989 24)⟩,⟨Z1990,Z5361,Z1990,Z1990⟩,⟨(R u49 Z2914 49),Z6328,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,Z7008,(R u15 Z309 15)⟩,⟨(R u24 Z1187 24),(R Z4906 u76 76),Z7730,(R u24 Z1187 24)⟩,⟨(R Z2214 u44 44),(R Z5659 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3073,Z6520,Z3073,Z3073⟩⟩,⟨⟨(R Z591 u44 44),(R Z4120 u76 76),Z7137,(R Z591 u44 44)⟩,⟨Z1465,(R Z5049 u76 76),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5995,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,(R Z6679 u44 44),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z746 79),Z4428,(R Z7430 u92 92),(R u79 Z746 79)⟩,⟨Z1659,Z5186,Z1659,Z1659⟩,⟨Z2647,Z6108,Z2647,Z2647⟩,⟨Z3415,Z6785,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3683,Z6928,(R u36 Z150 36)⟩,⟨Z1057,(R (R Z4791 u72 72) u103 103),(R Z7664 u92 92),Z1057⟩,⟨Z2116,(R Z5408 u112 112),Z2116,Z2116⟩,⟨Z2961,Z6410,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z3880,Z7035,(R u1 Z415 1)⟩,⟨(R u90 Z1265 90),(R Z4930 u76 76),(R Z7759 u44 44),(R u90 Z1265 90)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5742,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3118,(R Z6551 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z659 79),Z4192,Z7169,(R u79 Z659 79)⟩,⟨Z1502,Z5073,Z1502,Z1502⟩,⟨(R u113 Z2526 113),Z6022,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z6707,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4532,Z7460,(R u15 Z763 15)⟩,⟨Z1765,Z5211,Z1765,Z1765⟩,⟨(R u49 Z2712 49),Z6140,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3467,(R Z6820 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,Z6844,(R u65 Z21 65)⟩,⟨Z935,Z4704,Z7585,Z935⟩,⟨Z1886,Z5263,Z1886,Z1886⟩,⟨(R u120 Z2781 120),Z6250,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z6974 u92 92),(R u65 Z221 65)⟩,⟨Z1096,(R (R Z4834 u72 72) u112 112),Z7691,Z1096⟩,⟨Z2163,(R Z5460 u112 112),Z2163,Z2163⟩,⟨(R u90 Z3004 90),(R Z6462 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4003 u72 72),Z7104,(R u90 Z491 90)⟩,⟨Z1345,(R Z4959 u76 76),(R Z7790 u44 44),Z1345⟩,⟨Z2347,(R Z5859 u112 112),Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6595,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z705,Z4263,Z7350,Z705⟩,⟨(R u90 Z1537 90),Z5120,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2570 113),Z6058,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),(R Z6736 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3604,Z6872,(R u65 Z62 65)⟩,⟨(R Z966 u81 81),(R (R Z4749 u72 72) u76 76),Z7632,(R Z966 u81 81)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5325,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6288,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3795,Z6992,(R Z272 u38 38)⟩,⟨(R u24 Z1135 24),(R (R Z4882 u72 72) u103 103),(R Z7718 u44 44),(R u24 Z1135 24)⟩,⟨Z2180,Z5601,Z2180,Z2180⟩,⟨(R u63 Z3037 63),Z6499,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4059 u76 76),(R Z7123 u44 44),(R u79 Z551 79)⟩,⟨Z1402,(R Z5007 u76 76),Z7839,Z1402⟩,⟨Z2380,Z5968,Z2380,Z2380⟩,⟨Z3200,(R Z6656 u44 44),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),Z4312,Z7412,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5147,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2609 49),Z6087,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3353,Z6770,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,Z6893,(R u65 Z115 65)⟩,⟨Z1006,(R Z4773 u72 72),(R Z7650 u92 92),Z1006⟩,⟨Z2084,Z5367,Z2084,Z2084⟩,⟨(R u49 Z2926 49),Z6336,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,Z7015,(R u79 Z340 79)⟩,⟨(R u24 Z1194 24),(R (R Z4913 u76 76) u103 103),(R Z7736 u44 44),(R u24 Z1194 24)⟩,⟨Z2224,Z5691,Z2224,Z2224⟩,⟨(R Z3092 u44 44),Z6530,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4140,Z7142,(R u15 Z622 15)⟩,⟨Z1473,(R Z5056 u76 76),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6000,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6684 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4456 u112 112),Z7434,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5193,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2669 u56 56),(R Z6122 u92 92),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3432,(R Z6806 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3699,Z6935,(R u36 Z159 36)⟩,⟨Z1069,(R (R Z4795 u72 72) u112 112),(R Z7674 u92 92),Z1069⟩,⟨Z2130,Z5417,Z2130,Z2130⟩,⟨Z2976,Z6425,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z440 65),Z3885,Z7059,(R u65 Z440 65)⟩,⟨Z1277,(R Z4935 u76 76),Z7763,Z1277⟩,⟨Z2300,(R Z5748 u112 112),Z2300,Z2300⟩,⟨(R Z3122 u92 92),Z6558,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z677,Z4204,(R Z7295 u92 92),Z677⟩,⟨Z1509,(R Z5080 u103 103),Z1509,Z1509⟩,⟨(R u113 Z2531 113),Z6027,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z6713,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4552,(R Z7479 u44 44),(R u15 Z767 15)⟩,⟨Z1783,Z5220,Z1783,Z1783⟩,⟨(R u113 Z2731 113),(R Z6151 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,(R Z6825 u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3560,(R Z6851 u44 44),(R u65 Z27 65)⟩,⟨Z941,Z4731,Z7602,Z941⟩,⟨(R Z1896 u38 38),(R (R Z5288 u103 103) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u120 (R u102 Z2791 102) 120),Z6260,(R u120 (R u102 Z2791 102) 120),(R u120 (R u102 Z2791 102) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z6979 u92 92),(R u65 Z232 65)⟩,⟨Z1110,(R (R Z4841 u72 72) u103 103),Z7695,Z1110⟩,⟨Z2168,Z5489,Z2168,Z2168⟩,⟨(R u90 Z3009 90),(R (R Z6474 u44 44) u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z503,(R Z4024 u72 72),(R Z7109 u92 92),Z503⟩,⟨Z1364,(R Z4979 u76 76),Z7794,Z1364⟩,⟨Z2352,(R Z5871 u112 112),Z2352,Z2352⟩,⟨Z3182,Z6607,Z3182,Z3182⟩⟩,⟨⟨Z712,Z4271,(R Z7365 u44 44),Z712⟩,⟨Z1541,Z5127,Z1541,Z1541⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6063,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3317,Z6740,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z6876 u44 44),(R u65 Z66 65)⟩,⟨(R u24 Z975 24),(R Z4753 u72 72),(R Z7637 u92 92),(R u24 Z975 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5345,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6298,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u102 Z283 102),Z3813,Z6997,(R u102 Z283 102)⟩,⟨Z1167,(R Z4888 u72 72),Z7722,Z1167⟩,⟨Z2185,Z5606,Z2185,Z2185⟩,⟨(R u127 Z3051 127),Z6504,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4076 u76 76),Z7127,(R Z562 u76 76)⟩,⟨Z1412,(R (R (R Z5032 u76 76) u103 103) u112 112),(R Z7845 u44 44),Z1412⟩,⟨Z2384,(R Z5982 u92 92),Z2384,Z2384⟩,⟨Z3209,Z6667,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z734 15),Z4328,Z7420,(R u15 Z734 15)⟩,⟨Z1606,Z5173,Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6092,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,Z6776,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3660,Z6898,(R u65 Z126 65)⟩,⟨Z1025,(R Z4779 u72 72),(R (R Z7655 u44 44) u92 92),Z1025⟩,⟨Z2105,Z5372,Z2105,Z2105⟩,⟨(R u113 Z2940 113),Z6344,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3864,(R Z7027 u44 44),(R u24 Z359 24)⟩,⟨(R (R u24 Z1205 24) u56 56),(R (R Z4917 u76 76) u112 112),Z7740,(R (R u24 Z1205 24) u56 56)⟩,⟨Z2237,(R (R Z5728 u103 103) u112 112),Z2237,Z2237⟩,⟨(R Z3097 u44 44),Z6535,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4164,Z7151,(R u15 Z634 15)⟩,⟨Z1482,Z5061,Z1482,Z1482⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6010 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),Z6691,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4488,Z7444,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5200 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2684 120),Z6127,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3452,Z6812,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3706,(R Z6941 u44 44),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1074 u81 81),(R Z4801 u72 72),(R (R Z7678 u44 44) u92 92),(R Z1074 u81 81)⟩,⟨Z2135,Z5438,Z2135,Z2135⟩,⟨(R Z2987 u26 26),Z6436,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3930,Z7071,(R u65 Z452 65)⟩,⟨(R u90 Z1321 90),(R Z4940 u76 76),Z7767,(R u90 Z1321 90)⟩,⟨Z2313,(R (R Z5824 u103 103) u112 112),Z2313,Z2313⟩,⟨(R u63 Z3126 63),Z6564,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z686,Z4212,Z7326,Z686⟩,⟨Z1516,(R Z5084 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6032,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),(R Z6719 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4648 u103 103),Z7483,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5239 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2739 113),Z6156,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3519,Z6829,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37262 ok37262)
