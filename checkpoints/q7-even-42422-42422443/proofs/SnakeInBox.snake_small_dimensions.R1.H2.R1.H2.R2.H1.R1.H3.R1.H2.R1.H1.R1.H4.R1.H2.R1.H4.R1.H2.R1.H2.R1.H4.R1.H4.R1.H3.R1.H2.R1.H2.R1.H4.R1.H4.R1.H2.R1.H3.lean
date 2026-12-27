import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s32135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 882786895388770324) (lf 57349)) (node (lf 1318945) (lf 107214866874426) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401632412) (lf 981877085260431400) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16577781959) (lf 891817740720455718) (lf 16577781959) (lf 16577781959))) (node (node (lf 9739988966106397196292) (lf 3318163) (lf 882808885621522468) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 819747494782369808) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 1135002771931398190) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 1004421477313478724) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 95668450738192) (lf 8707755008982864412714) (lf 10134659219)) (node (lf 7583686697) (lf 9297861658262689251352) (lf 7583686697) (lf 7583686697)) (node (lf 7852498965) (lf 846751503112175624) (lf 7852498965) (lf 7852498965)) (node (lf 2056315) (lf 1044956066809110620) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 864783498371137576) (lf 8560280153176907939914) (lf 6107144219)) (node (lf 2040001) (lf 783712104586002460) (lf 2040001) (lf 2040001)) (node (lf 139103053766813) (lf 860290892853379092) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 9002893888271801679880) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597575) (lf 3359031) (lf 9002812830075578630164) (lf 1597575)) (node (lf 319523) (lf 13087146062) (lf 319523) (lf 319523)) (node (lf 565315) (lf 819749695416352812) (lf 565315) (lf 565315)) (node (lf 16712016041) (lf 860290894329774122) (lf 16712016041) (lf 16712016041))) (node (node (lf 5033517067) (lf 3309929) (lf 990900775847247908) (lf 5033517067)) (node (lf 1417261) (lf 94564442800144) (lf 1417261) (lf 1417261)) (node (lf 1810629) (lf 1135009369001033786) (lf 1810629) (lf 1810629)) (node (lf 8121131123) (lf 945864779774967878) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268876947) (lf 13087146000) (lf 8560172059089269456956) (lf 10268876947)) (node (lf 11216124825265393434640) (lf 774702704026288152) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8191327264458147414166) (lf 1062954524547579912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 630578717038575624) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 783720897659125804) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 85769423945756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 990896931314827284) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 7748299120674179547148) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8707754996888236507156) (lf 4630683653)) (node (lf 56628540137479) (lf 13087146080) (lf 56628540137479) (lf 56628540137479)) (node (lf 12027736546106338197510) (lf 94565516820524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 972882534818578482) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 1098999263142838308) (lf 9887652997285959254020)) (node (lf 7315234829) (lf 1135007169977434128) (lf 7315234829) (lf 7315234829)) (node (lf 6107619411) (lf 9298276011418640646208) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 990902981514461258) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 963859940656201752) (lf 8117459212916736180292) (lf 14429642899)) (node (lf 8929061901273685835922) (lf 7896071238244798824472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711885015) (lf 860290892316508172) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245789) (lf 747672307484622856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682637) (lf 837765199141748782) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311931) (lf 9297933724652820332584) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 105015977410596) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 8560036924712169029644) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9003056024455457079316) (lf 9597689991)) (node (lf 2751782949) (lf 83569326358544) (lf 2751782949) (lf 2751782949)) (node (lf 1777861) (lf 837765195719196718) (lf 1777861) (lf 1777861)) (node (lf 7584211047) (lf 990895278490615868) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3473791) (lf 8707755006783841157158) (lf 11745222795)) (node (lf 3154468903) (lf 1135024762163740688) (lf 3154468903) (lf 3154468903)) (node (lf 7852466259) (lf 138546787516512) (lf 7852466259) (lf 7852466259)) (node (lf 113643749955258445950943320) (lf 1044957723190165586) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84122774184073) (lf 107212853329948) (lf 9002983993249698086980) (lf 84122774184073)) (node (lf 11437512784544503480342) (lf 6862945485923151052828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8191345281055680184474) (lf 990868890211549196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 7231925392399170682888) (lf 1056863) (lf 1056863))) (node (node (lf 516119) (lf 864791194952532022) (lf 516119) (lf 516119)) (node (lf 12685107373) (lf 837761896110571560) (lf 12685107373) (lf 12685107373)) (node (lf 15638241477) (lf 120959097602084) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 8707745985290935238668) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 90119) (lf 3162411) (lf 990873288056274964) (lf 90119)) (node (lf 6509830173) (lf 981891934036115520) (lf 6509830173) (lf 6509830173)) (node (lf 516151) (lf 1134999473396383784) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 945860936248999974) (lf 1908841) (lf 1908841))) (node (node (lf 9740061028098951421956) (lf 3473761) (lf 990895278289027108) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 963862685005709328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772377291) (lf 864791191529979958) (lf 15772377291) (lf 15772377291)) (node (lf 7718199347) (lf 1044942878508122180) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 107214866432016) (lf 9003001993354556440618) (lf 12013723795)) (node (lf 4362444841) (lf 6862945483724127797272) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 891817738707189768) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 1062972122370768988) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361547) (lf 963877533915988008) (lf 9002984000946279481426) (lf 10537361547)) (node (lf 12953395353) (lf 7084387479601361141788) (lf 12953395353) (lf 12953395353)) (node (lf 778331) (lf 1004410478975811604) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 8117540244724680163336) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7969840197942238478356) (lf 1335443)) (node (lf 1400995) (lf 117660831187030) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 9150404810258172526636) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 891817740988891178) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3244397) (lf 990902974870536228) (lf 13624254603)) (node (lf 7315234859) (lf 819750793317302288) (lf 7315234859) (lf 7315234859)) (node (lf 1810573) (lf 105560633098304) (lf 1810573) (lf 1810573)) (node (lf 13724936103172250681444) (lf 990900782491205702) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876933) (lf 138546787147792) (lf 8707755018878469062716) (lf 10268876933)) (node (lf 32439284424723) (lf 9297933715856727310360) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777753) (lf 1098953083654496264) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 8707493781512778776584) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85835946946058649289785356) (lf 878307491996762156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 1134992876326748188) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1044916484390510612) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 9002677717688710758412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 8117513229723985657876) (lf 13221568645)) (node (lf 100617059377319) (lf 136352529055856) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036103) (lf 9150548925446248644652) (lf 14430036103) (lf 14430036103)) (node (lf 13429788191944845590572) (lf 1062954527366152242) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11610988683) (lf 3219847) (lf 6936741474914936373286) (lf 11610988683)) (node (lf 59927477723149) (lf 105558351282192) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222074355730) (lf 7516979278) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 1044946171204460618) (lf 16712130803) (lf 16712130803))) (node (node (lf 7896026202252887867526) (lf 107212585041944) (lf 8117477227315245695044) (lf 7896026202252887867526)) (node (lf 16443220147) (lf 9298023787849274884120) (lf 16443220147) (lf 16443220147)) (node (lf 136354006220952) (lf 1004410478438940684) (lf 136354006220952) (lf 136354006220952)) (node (lf 141304224653501) (lf 972852292208590856) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 963877534318641198) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 783718700582027304) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 122608700391460) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 8707628891700623392780) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 909818389160312868) (lf 11208351879)) (node (lf 7046766631) (lf 756690501989793808) (lf 7046766631) (lf 7046766631)) (node (lf 14564237449) (lf 8043645202929371578414) (lf 14564237449) (lf 14564237449)) (node (lf 7449731119) (lf 1098983325056270396) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 107214866432035) (lf 8707836071577133973542) (lf 1140973581)) (node (lf 131403384971431) (lf 7516979216) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241804309) (lf 107764958093380) (lf 6241804309) (lf 6241804309)) (node (lf 13872528070710125199448) (lf 1099000918718709842) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 88520954912905) (lf 89620667564060) (lf 8707908145663846449220) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 756690506821730332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 1044957718492545036) (lf 6510321755) (lf 6510321755)) (node (lf 974911) (lf 7748479262460251439112) (lf 974911) (lf 974911))) (node (node (lf 1319063) (lf 981891933365026870) (lf 1319063) (lf 1319063)) (node (lf 139100906021037) (lf 864783492666884136) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008067021611204) (lf 127558314950692) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359007) (lf 9002920912068589207564) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 7231871355800711905300) (lf 1106053)) (node (lf 4362346513) (lf 107215269527616) (lf 4362346513) (lf 4362346513)) (node (lf 1564855) (lf 6862972516317008347180) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820840) (lf 990896932522786854) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11342520453) (lf 3162467) (lf 891820483057057828) (lf 11342520453)) (node (lf 102815948431499) (lf 1116985074618007568) (lf 102815948431499) (lf 102815948431499)) (node (lf 1941707) (lf 1135007169977909302) (lf 1941707) (lf 1941707)) (node (lf 16443662515) (lf 1062957271447494724) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 107215269134352) (lf 8707746006181656166450) (lf 14161436819)) (node (lf 7583834157) (lf 8043537104443686584344) (lf 7583834157) (lf 7583834157)) (node (lf 103367511432038939215151126) (lf 1004418174752014344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 1062977062656868447) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 92369916395560) (lf 8560280160873489334360) (lf 14698111123)) (node (lf 1116998272919339160) (lf 9297996768450533867548) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1827031) (lf 909808494965243924) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 8560280116893024223240) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3178813) (lf 7305793440084505690132) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 1117010366271782998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 864785691690139692) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1044940128319766570) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3441009) (lf 990907372917112868) (lf 1155085)) (node (lf 33538124898317) (lf 95663954444304) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906414733) (lf 981890278326222912) (lf 15906414733) (lf 15906414733)) (node (lf 16980582645) (lf 1062958370959122502) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691192343) (lf 878296495538143256) (lf 8117540273311982485564) (lf 3691192343)) (node (lf 11289920813158002606098) (lf 783709904489005080) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526963769431) (lf 1004384090159480844) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366077) (lf 6936642379230459625480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 107213927219244) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 6862963506918730334248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 1062972117538930708) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 882782497342259212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 882786900221427845) (lf 3227975) (lf 8117540251321749930004) (lf 882786900221427845)) (node (lf 127005875314855) (lf 756688302966505488) (lf 127005875314855) (lf 127005875314855)) (node (lf 15637995717) (lf 1116987273641721900) (lf 15637995717) (lf 15637995717)) (node (lf 15906726061) (lf 882808887433527356) (lf 15906726061) (lf 15906726061))) (node (node (lf 11611119757) (lf 3416479) (lf 8707709970787567370278) (lf 11611119757)) (node (lf 130304812884109) (lf 105560632983568) (lf 130304812884109) (lf 130304812884109)) (node (lf 133605361344659) (lf 1117010363385905238) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 1098989372571549770) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619751945) (lf 1135014318682636312) (lf 7969939303522319876164) (lf 18143619751945)) (node (lf 2007189) (lf 9150548914451132366872) (lf 2007189) (lf 2007189)) (node (lf 51133398212635) (lf 909832137485139980) (lf 51133398212635) (lf 51133398212635)) (node (lf 139104127525053) (lf 1098953083654012936) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615939724) (lf 107214061436974) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11658630518499585654812) (lf 6863008542915004121128) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7852630117) (lf 111063492804644) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 8560136003903971360780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 1062940778772611108) (lf 13356032135)) (node (lf 57727112224777) (lf 837755296490422288) (lf 57727112224777) (lf 57727112224777)) (node (lf 1908873) (lf 9298023799943902789678) (lf 1908873) (lf 1908873)) (node (lf 62129856946281) (lf 909834889686761540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035172900632860393480) (lf 107212584452112) (lf 7748434245155675324458) (lf 10035172900632860393480)) (node (lf 1071961176664260750) (lf 138546787516432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241853509) (lf 666607518017028104) (lf 6241853509) (lf 6241853509)) (node (lf 17249018101) (lf 1044953873624399960) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805780617) (lf 774711505823563816) (lf 9002956972751445442630) (lf 10805780617)) (node (lf 2039991) (lf 6862963500321660567580) (lf 2039991) (lf 2039991)) (node (lf 6241869853) (lf 1098983321835044876) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 8707709954294892953608) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 1135014320695902262) (lf 1269911) (lf 1269911)) (node (lf 16980123837) (lf 864783494948585512) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 134153237332004) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 8707854071681992327180) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 9002758786880050085908) (lf 1597573)) (node (lf 12953329821) (lf 117660831105102) (lf 12953329821) (lf 12953329821)) (node (lf 12953559201) (lf 9150368781461153497132) (lf 12953559201) (lf 12953559201)) (node (lf 16712016103) (lf 1062954526560845862) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885787659) (lf 3342691) (lf 1044942872669356068) (lf 2885787659)) (node (lf 8633913991695816810658) (lf 837764092583575568) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13624713357) (lf 9150449853951027707962) (lf 13624713357) (lf 13624713357)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946329107) (lf 119859854393360) (lf 7305793462074738245692) (lf 1946329107)) (node (lf 7583637521) (lf 9297915701458217795608) (lf 7583637521) (lf 7583637521)) (node (lf 119311441748119) (lf 990866691188293640) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 1099005867393450088) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 1134999473395925027) (lf 8707908158857985982556) (lf 8043618171440365453450)) (node (lf 67624059232299) (lf 9298023790048298139676) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450695200) (lf 1004418175557320724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 9003074032256896827400) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8117450179329202356244) (lf 1409392645)) (node (lf 30239724216359) (lf 119857707090010) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 864785693971841068) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 882810542271004722) (lf 15772246187) (lf 15772246187))) (node (node (lf 80999653353768227677749252) (lf 3277173) (lf 1062968266563715108) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 864791188308672528) (lf 3020201997) (lf 3020201997)) (node (lf 12322920488879339946054) (lf 1116998268757999680) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023543) (lf 1004418179181199434) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 878304192119652376) (lf 8560280145480326545468) (lf 10268893331)) (node (lf 16308953267) (lf 819738702581776408) (lf 16308953267) (lf 16308953267)) (node (lf 6510288921) (lf 860278797688422412) (lf 6510288921) (lf 6510288921)) (node (lf 114852675792889672658419772) (lf 8117233999950018412552) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 1116999921515298860) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 8043555127638289121320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 122606686879780) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 1044912086343516172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 8560280123490093989908) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 837753097467133968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630345) (lf 9298276000423524368428) (lf 1630345) (lf 1630345)) (node (lf 16980484269) (lf 945860937725395004) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301739535) (lf 3359103) (lf 8560172046994641551398) (lf 5301739535)) (node (lf 1062952877763674252) (lf 7516831760) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1089990970752647314) (lf 1135026961187078234) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 1004421478253002834) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330573015638421454868) (lf 878301993364799516) (lf 9002956971651933814852) (lf 10330573015638421454868)) (node (lf 30239992635415) (lf 1116976278525575192) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 972882532268441612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 8560036922513145774088) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778273) (lf 1116999921649516590) (lf 778273) (lf 778273)) (node (lf 12953559227) (lf 819747498674798632) (lf 12953559227) (lf 12953559227)) (node (lf 7852564517) (lf 122609640030244) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 7748515293456293724172) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541129293831) (lf 3277145) (lf 990885382684229668) (lf 22541129293831)) (node (lf 128104447402121) (lf 1116978477548142608) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829979639883) (lf 981880382721572910) (lf 58829979639883) (lf 58829979639883)) (node (lf 8657969257) (lf 945863680263340100) (lf 8657969257) (lf 8657969257))) (node (node (lf 3422724115) (lf 107213658325008) (lf 8117450191423830261802) (lf 3422724115)) (node (lf 3154485265) (lf 6862891440528599253016) (lf 3154485265) (lf 3154485265)) (node (lf 5973254165) (lf 860278797419986952) (lf 5973254165) (lf 5973254165)) (node (lf 17249018089) (lf 1062972122102333528) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269787) (lf 878297596123529256) (lf 9003074066341757288518) (lf 1269787)) (node (lf 12282306713) (lf 9297933718055750565916) (lf 12282306713) (lf 12282306713)) (node (lf 68725987057693) (lf 122605478903828) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 7969876220142187741192) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 963877535123947578) (lf 1237135) (lf 1237135)) (node (lf 12684992669) (lf 963862685677174824) (lf 12684992669) (lf 12684992669)) (node (lf 16577798375) (lf 860285396503117862) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 9003074034455920082956) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 909808493555646484) (lf 90117)) (node (lf 2214830105) (lf 1135014320964337722) (lf 2214830105) (lf 2214830105)) (node (lf 1564735) (lf 9298140890235679752232) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 1004411579695415334) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740061023700435124228) (lf 3375457) (lf 891816085010481188) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 837761893560287248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094792527882) (lf 9298276001523035996206) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 990899682979577924) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 107214061027344) (lf 8117513241818613563434) (lf 10403094675)) (node (lf 4362461201) (lf 6346436649659320827928) (lf 4362461201) (lf 4362461201)) (node (lf 7852302357) (lf 882810539452432392) (lf 7852302357) (lf 7852302357)) (node (lf 8389615707) (lf 1044957723861254236) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127827) (lf 864783491928686632) (lf 9003002010946742485066) (lf 6107127827)) (node (lf 1384601) (lf 9150368772665060474908) (lf 1384601) (lf 1384601)) (node (lf 16980353181) (lf 846758100181942292) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 7969939270536971042824) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204363) (lf 3424567) (lf 7231970434992514236436) (lf 1204363)) (node (lf 352291) (lf 138551552344142) (lf 352291) (lf 352291)) (node (lf 581699) (lf 7896026213243641315372) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 882810541734133802) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9597722763) (lf 3342697) (lf 1044943972181000228) (lf 9597722763)) (node (lf 3020251173) (lf 94565516541968) (lf 3020251173) (lf 3020251173)) (node (lf 1941701) (lf 1135009369001164858) (lf 1941701) (lf 1941701)) (node (lf 68727597867109) (lf 1004418178912763974) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312403) (lf 136352529055760) (lf 8707746011679214305340) (lf 10537312403)) (node (lf 11216124835161132302352) (lf 774702705234247704) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 9076798002144061571222) (lf 1062924286098661384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 6936606350433440595976) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 878301994438541356) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124557991190806554) (lf 1116978477548699676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876647) (lf 990873288258060308) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 8117234002149041668108) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8117477200926966628372) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 136350381572192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504384708614) (lf 1116987273641574444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824881924623630630956) (lf 990896933328093234) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652997286160605188) (lf 3506553) (lf 1062977062656868388) (lf 9887652997286160605188)) (node (lf 33538124849165) (lf 864793387331960848) (lf 33538124849165) (lf 33538124849165)) (node (lf 7718232147) (lf 981902372551442510) (lf 7718232147) (lf 7718232147)) (node (lf 7986896951) (lf 990902975072010314) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 963877532842246168) (lf 8560181070686570725444) (lf 12282159239)) (node (lf 1548467) (lf 864774697781821464) (lf 1548467) (lf 1548467)) (node (lf 14564384921) (lf 846753702135431180) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180221) (lf 765686706262540296) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386137229) (lf 864786796906020910) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 6715398561528040243240) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 103360468844580) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 8707610877302113878028) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 9003074038853966594068) (lf 10134560903)) (node (lf 22542605918217) (lf 83570400100368) (lf 22542605918217) (lf 22542605918217)) (node (lf 1908933) (lf 9297996778346138517550) (lf 1908933) (lf 1908933)) (node (lf 7584211023) (lf 1004423675799896124) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3506559) (lf 9002956955159259398182) (lf 11745222791)) (node (lf 25841409253391) (lf 119853210615824) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973368853) (lf 1135043453861691488) (lf 5973368853) (lf 5973368853)) (node (lf 13872528070710259515480) (lf 1062964973599031378) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10268893333) (lf 963877533110681628) (lf 8560280149878373056580) (lf 10268893333)) (node (lf 12282388647) (lf 7084306414808068325404) (lf 12282388647) (lf 12282388647)) (node (lf 9224371956933029609626) (lf 1004423672578670604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 8560090965708674318344) (lf 1007735) (lf 1007735))) (node (node (lf 516111) (lf 878307492667850806) (lf 516111) (lf 516111)) (node (lf 12685107357) (lf 837761897184313384) (lf 12685107357) (lf 12685107357)) (node (lf 16443613413) (lf 120952655151140) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 9002893890470824935436) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 1044916484390027284) (lf 155655)) (node (lf 2214797329) (lf 105564055797824) (lf 2214797329) (lf 2214797329)) (node (lf 516143) (lf 1116985074618597416) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 1004418176765280294) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268778631) (lf 3490145) (lf 1044938474622779428) (lf 10268778631)) (node (lf 102816082665643) (lf 981877083783626768) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173196812426) (lf 9298023804341949300790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 1044942872669577284) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 105557411520528) (lf 8707908131370195288106) (lf 14161207443)) (node (lf 3020234769) (lf 7084306412609045069848) (lf 3020234769) (lf 3020234769)) (node (lf 48934106587207) (lf 891787499385962504) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255266875) (lf 1098999268176199772) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550643867) (lf 981891932425502760) (lf 8560280157574954451026) (lf 12550643867)) (node (lf 16711688361) (lf 837755299040804892) (lf 16711688361) (lf 16711688361)) (node (lf 778327) (lf 891817739512496148) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 8560262102494514708488) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3391803) (lf 8560136008302017871892) (lf 1597587)) (node (lf 1466531) (lf 117655261069347) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9297978762848117375020) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 909832139498405930) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476787339) (lf 3309933) (lf 1044946171204288548) (lf 11476787339)) (node (lf 33538124898341) (lf 837765192095219728) (lf 33538124898341) (lf 33538124898341)) (node (lf 1941645) (lf 963875879816708160) (lf 1941645) (lf 1941645)) (node (lf 139104933028083) (lf 990900776048754758) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312389) (lf 138551552344080) (lf 8560199080687033729084) (lf 10537312389)) (node (lf 63225878470707) (lf 6862972505321892069400) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288983) (lf 1099000913752653832) (lf 6510288983) (lf 6510288983)) (node (lf 70926889558077) (lf 9002641686692668473352) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127537679366701088780) (lf 107213927071788) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 9298275991627431346204) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1044957719029415956) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 747674506507878412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 8560235087493820203028) (lf 10000375941)) (node (lf 96218610196615) (lf 138549404860528) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 981879283209945132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314358828) (lf 1098983324385181746) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95118293049477) (lf 3244411) (lf 8707628905994274553894) (lf 95118293049477)) (node (lf 103915460059277) (lf 963875879145439248) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605361377491) (lf 138546787385422) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 1062960575552520266) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 107212585173016) (lf 8560199085085080240196) (lf 1253401)) (node (lf 16443138197) (lf 83569326800920) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 891817738975625228) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 990866690986508296) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6936696433977169445004) (lf 981880387217866798) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311917) (lf 783718701655769128) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852597349) (lf 108864469516324) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 8707664920497642422284) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3227987) (lf 972868784883023908) (lf 13355835527)) (node (lf 57727112241161) (lf 774704900767711248) (lf 57727112241161) (lf 57727112241161)) (node (lf 15637979273) (lf 864786792409727022) (lf 15637979273) (lf 15637979273)) (node (lf 16040943791) (lf 891820491177246788) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973577) (lf 107215269134371) (lf 9002983976757023670310) (lf 1140973577)) (node (lf 131403384971407) (lf 136347495694352) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852417093) (lf 860264503768612872) (lf 7852417093) (lf 7852417093)) (node (lf 16712130805) (lf 990910678095855704) (lf 16712130805) (lf 16712130805))) (node (node (lf 10805780629) (lf 107212853608476) (lf 9003056050843736145988) (lf 10805780629)) (node (lf 1581239) (lf 9150341751067296202780) (lf 1581239) (lf 1581239)) (node (lf 68725987057755) (lf 1062926485121654796) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 7969840191345168711688) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 107214598307894) (lf 1319055) (lf 1319055)) (node (lf 139100906021021) (lf 7896071247040891846696) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 129755190755364) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 8117540246923703418892) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 7748380189865518874644) (lf 1138821)) (node (lf 6509830161) (lf 1116998271643877440) (lf 6509830161) (lf 6509830161)) (node (lf 1564847) (lf 7084333445201925619756) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 1004423674323501094) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11342651529) (lf 3195235) (lf 945863679390810148) (lf 11342651529)) (node (lf 129205167038635) (lf 1134999473395925008) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663117) (lf 864793388271534138) (lf 1663117) (lf 1663117)) (node (lf 16577880275) (lf 1062972120760156228) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 13086867472) (lf 9002893911361545863218) (lf 7748434236364146507923)) (node (lf 7583670289) (lf 756688306724732952) (lf 7583670289) (lf 7583670289)) (node (lf 103367511432038939215052822) (lf 972882532000006152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 1062977070374420584) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 92366493474856) (lf 9003002018643323879512) (lf 12550627467)) (node (lf 1531963) (lf 864776896805077020) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695256) (lf 1004413777510744084) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067521) (lf 8707854069482969071624) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 7453367392674450538516) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 1117010368419266646) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1459221259480481796) (lf 7896071249239915102252) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726059) (lf 1062954526829281322) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3457393) (lf 1098993765584617508) (lf 15944059559947)) (node (lf 59927477723179) (lf 95665028186128) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906611341) (lf 981890279399964736) (lf 15906611341) (lf 15906611341)) (node (lf 16712114405) (lf 1062972120894373958) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 783715955561054232) (lf 8560262131081817030716) (lf 5838675991)) (node (lf 11289920815357025861650) (lf 783709905562746904) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287348761) (lf 105012755988492) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329235005) (lf 7231790284410349322248) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 94568939651116) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 7084324435803647606824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1098983322371915796) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 891789696731217932) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3260743) (lf 8560262109091584475156) (lf 1105927)) (node (lf 127005875364007) (lf 774702701744422928) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277897) (lf 1135001672419639340) (lf 13356277897) (lf 13356277897)) (node (lf 16980484325) (lf 1004410481660166204) (lf 16980484325) (lf 16980484325))) (node (node (lf 774704907278172292) (lf 3441021) (lf 7748515307749944885286) (lf 774704907278172292)) (node (lf 103365704237196) (lf 1116998268757737488) (lf 103365704237196) (lf 103365704237196)) (node (lf 1089990970954113218) (lf 1135024762163822678) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 1098989367538212938) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 878294296783290396) (lf 8117513256112264724548) (lf 48929945329673)) (node (lf 16443220117) (lf 9298140881439586730008) (lf 16443220117) (lf 16443220117)) (node (lf 50033349713947) (lf 909804096918732812) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131228) (lf 6936723444023752441864) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 95668451278894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11658900736126696767532) (lf 7084369471799921393704) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7315693637) (lf 111057050353700) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 8707709956493916209164) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 1098969576328445988) (lf 7305658333200028598407)) (node (lf 7046766601) (lf 864776894657298448) (lf 7046766601) (lf 7046766601)) (node (lf 15638143113) (lf 963865984212058158) (lf 15638143113) (lf 15638143113)) (node (lf 7584211049) (lf 909834883244310596) (lf 7584211049) (lf 7584211049))) (node (node (lf 1204243) (lf 89620666875920) (lf 9002812842170206535722) (lf 1204243)) (node (lf 1071961176664227982) (lf 1135043453861691408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852499033) (lf 1004384089891045384) (lf 7852499033) (lf 7852499033)) (node (lf 136905641238745) (lf 1044957723592818776) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563942553) (lf 774711499381112872) (lf 8707836089169320017990) (lf 14563942553)) (node (lf 12953510057) (lf 7084324429206577840156) (lf 12953510057) (lf 12953510057)) (node (lf 68725718605853) (lf 1098955282677751820) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 9002857859474782650376) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 864793393975787578) (lf 1269903) (lf 1269903)) (node (lf 106115557073053) (lf 9150449844055423057960) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047274535) (lf 134148203995172) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 9003001976861882023948) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 8707628896098669903892) (lf 1138823)) (node (lf 12953329817) (lf 119859854393422) (lf 12953329817) (lf 12953329817)) (node (lf 17248559293) (lf 9297942734051098345516) (lf 17248559293) (lf 17248559293)) (node (lf 15638257833) (lf 1098983323579875366) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033271307) (lf 3178857) (lf 1062957271447273508) (lf 5033271307)) (node (lf 8633859947400709554314) (lf 864785690750451728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611403) (lf 9298023806540972556346) (lf 15906611403) (lf 15906611403)) (node (lf 16309182643) (lf 909835989198389318) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946361877) (lf 10939531280) (lf 7748515319844572790844) (lf 1946361877)) (node (lf 7583834129) (lf 6420241640352802766872) (lf 7583834129) (lf 7583834129)) (node (lf 135804250415255) (lf 1004423672310235144) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315707) (lf 1099008064269221996) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 1134999473396146216) (lf 9003056064037875679324) (lf 1286173)) (node (lf 67624059232283) (lf 85768350056476) (lf 67624059232283) (lf 67624059232283)) (node (lf 12987084341976450662432) (lf 972882532805312532) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969249) (lf 666609713080860684) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 8560172037099036901396) (lf 2483134469)) (node (lf 56628540153895) (lf 119859854573658) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 9150449846254446313516) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 882803389875388466) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 1098997064119549988) (lf 9887580933094851559428)) (node (lf 7315234853) (lf 963870381587218448) (lf 7315234853) (lf 7315234853)) (node (lf 12322920488879339945998) (lf 1135012667535917120) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147507) (lf 972888583004946506) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 864780748853870616) (lf 9003002003250161090620) (lf 10268893319)) (node (lf 12550824083) (lf 7084387477402337886232) (lf 12550824083) (lf 12550824083)) (node (lf 8120901657) (lf 1004393985764278284) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 8559955857719852957704) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 1135014320024813612) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548349) (lf 774711501327269928) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 105014769303588) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1062926485121433612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 8707854076080038838292) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 864774695634010128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143175) (lf 7084369475098456277038) (lf 15638143175) (lf 15638143175)) (node (lf 1135037413930598572) (lf 1004418178241675324) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5301723147) (lf 3383707) (lf 8707745999584586399782) (lf 5301723147)) (node (lf 1062952877763674252) (lf 117654187327504) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929206034056095482002) (lf 1135026961187209306) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 990907373118521426) (lf 2039929) (lf 2039929))) (node (node (lf 10330573011789929414664) (lf 878304192388087836) (lf 8117540277710028996676) (lf 10330573011789929414664)) (node (lf 65424633258023) (lf 1134990677303492632) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 972854491702034444) (lf 121510733439179) (lf 121510733439179)) (node (lf 9335178535360133824700) (lf 9002758780282980319240) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221207) (lf 1135002774548742190) (lf 221207) (lf 221207)) (node (lf 106115557187757) (lf 9150404808059149271080) (lf 106115557187757) (lf 106115557187757)) (node (lf 6778560549) (lf 118760074313764) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 7969876222341210996748) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3359067) (lf 1062942977795899428) (lf 13745036271621)) (node (lf 15637749897) (lf 1134992876326060048) (lf 15637749897) (lf 15637749897)) (node (lf 50033081278475) (lf 95665028595758) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242088) (lf 1004418178778546244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 94568939094032) (lf 8560172049193664806954) (lf 5570207763)) (node (lf 7583686701) (lf 7084252369413516525592) (lf 7583686701) (lf 7583686701)) (node (lf 7852466197) (lf 1004393985495842824) (lf 7852466197) (lf 7852466197)) (node (lf 17249018073) (lf 1098997069152944216) (lf 17249018073) (lf 17249018073))) (node (node (lf 1946378259) (lf 819747502097350696) (lf 8117513259410799607882) (lf 1946378259)) (node (lf 16711606441) (lf 6862972507520915324956) (lf 16711606441) (lf 16711606441)) (node (lf 8389369885) (lf 860278798225293332) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 8117450172732132589576) (lf 2056415) (lf 2056415))) (node (node (lf 1564823) (lf 981891933633462330) (lf 1564823) (lf 1564823)) (node (lf 16980091053) (lf 963862686750916648) (lf 16980091053) (lf 16980091053)) (node (lf 15638257863) (lf 860290894061338662) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 747678904554389524) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 945837291111481364) (lf 286725)) (node (lf 2214830097) (lf 107215269249088) (lf 2214830097) (lf 2214830097)) (node (lf 532543) (lf 92366493712424) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 909832139229970470) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740061028098481635332) (lf 3408225) (lf 909830483788398628) (lf 9740061028098481635332)) (node (lf 90068884532267570048622626) (lf 864783491727163408) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12175328519691862294538) (lf 7084387493895012302902) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 990899676537126980) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013707411) (lf 107214597963792) (lf 9002956957358282653738) (lf 12013707411)) (node (lf 7583834159) (lf 6420223625954293252120) (lf 7583834159) (lf 7583834159)) (node (lf 12544308438262711205956) (lf 882780300131205128) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8389615675) (lf 1062970471157170268) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 878307491728326696) (lf 9003074068540780544074) (lf 6107389979)) (node (lf 2039977) (lf 7084369465202851627036) (lf 2039977) (lf 2039977)) (node (lf 138553297944732) (lf 882810540257738772) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 8117513223126915891208) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3506487) (lf 7305757411287486660628) (lf 1335435)) (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 614467) (lf 819749696624312364) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 882798991828877354) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3178861) (lf 1062958370958917668) (lf 10403029131)) (node (lf 4094009387) (lf 1116987273641295888) (lf 4094009387) (lf 4094009387)) (node (lf 1613965) (lf 9298276008120105762874) (lf 1613965) (lf 1613965)) (node (lf 8389599349) (lf 972886377539240006) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321931657349) (lf 138546786885648) (lf 9002893916859104002108) (lf 86321931657349)) (node (lf 11216124835160998084624) (lf 774702706307989528) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 9076798002144061472918) (lf 1062972116733624328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 7231754255613330292744) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 878304193461829676) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648939) (lf 1134992876326617116) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 1004423673115541524) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 8559955859918876213260) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9002920916466635718676) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 136352529055840) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821735768159698950) (lf 963864884700430380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144620) (lf 990889780932476978) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95118293049483) (lf 3539321) (lf 1099005860212703268) (lf 95118293049483)) (node (lf 59927477723173) (lf 102261024309264) (lf 59927477723173) (lf 59927477723173)) (node (lf 7718264915) (lf 117654187327566) (lf 7718264915) (lf 7718264915)) (node (lf 7986798647) (lf 1004423676739420234) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 981891931351760920) (lf 8707755023276515573828) (lf 14429642887)) (node (lf 1466517) (lf 864774698855563288) (lf 1466517) (lf 1466517)) (node (lf 136903762043033) (lf 882810539720867852) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224719085) (lf 846751500763168776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572181645) (lf 878307492130979886) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 6862972514117985091624) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 107764957872164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 6936741460621285212172) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 846767993437601828) (lf 11208302727)) (node (lf 57727112241189) (lf 1116976278524854288) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613961) (lf 864786791201767470) (lf 1613961) (lf 1613961)) (node (lf 7584210991) (lf 1044957721713770556) (lf 7584210991) (lf 7584210991))) (node (node (lf 95667109314694) (lf 3539327) (lf 8117540261217354580006) (lf 95667109314694)) (node (lf 61026049810471) (lf 119854284357648) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241804357) (lf 1135043453861691504) (lf 6241804357) (lf 6241804357)) (node (lf 13872496543863466164312) (lf 1062972121699680338) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893321) (lf 981891931620196380) (lf 8707854102468317904964) (lf 10268893321)) (node (lf 12282290327) (lf 7895963154052764991516) (lf 12282290327) (lf 12282290327)) (node (lf 9224371956382669815962) (lf 1044940126306500620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 7231970428395444469768) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 107214598160438) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16980091067) (lf 9150422822457658785832) (lf 16980091067) (lf 16980091067)) (node (lf 15906676933) (lf 122610311200804) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 8560181039900245147660) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 1062930883167944724) (lf 155659)) (node (lf 4362346521) (lf 107215269396544) (lf 4362346521) (lf 4362346521)) (node (lf 1581247) (lf 1134999473396514856) (lf 1581247) (lf 1581247)) (node (lf 66528037642341) (lf 972882534013272102) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11342520455) (lf 3514795) (lf 1062952873400696868) (lf 11342520455)) (node (lf 96218878664843) (lf 92365419511824) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663173) (lf 963870383332311094) (lf 1663173) (lf 1663173)) (node (lf 16846332147) (lf 1044957722250641476) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 105564055535632) (lf 7969876243231931924530) (lf 12013756563)) (node (lf 7583670313) (lf 756688305516773400) (lf 7583670313) (lf 7583670313)) (node (lf 65426781003847) (lf 1004411577682149384) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 1099000919389798492) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 107213658783784) (lf 9003002015344788996178) (lf 14698127515)) (node (lf 16711688345) (lf 837755300114546716) (lf 16711688345) (lf 16711688345)) (node (lf 778319) (lf 891794096455729172) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 8707836055084459556872) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 8707709960891962720276) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 117658683834454) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663171) (lf 7084387488397454164012) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 972882534281707562) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3342701) (lf 1062960569982205988) (lf 11476885643)) (node (lf 24741897609229) (lf 864786790262095888) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906611397) (lf 963875880890449984) (lf 15906611397) (lf 15906611397)) (node (lf 16712114419) (lf 1004423676470984774) (lf 16712114419) (lf 16712114419))) (node (node (lf 702645114753925252) (lf 878287699444989976) (lf 8117513251714218213436) (lf 702645114753925252)) (node (lf 11289668611578869858322) (lf 7084333434206809341976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120901719) (lf 860268902083624972) (lf 8120901719) (lf 8120901719)) (node (lf 70926889492573) (lf 666607514057605128) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736280084) (lf 981891932693938220) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 6420241649148895789096) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1062954525352886292) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 765688905285795852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 8707809040083765051412) (lf 13221601413)) (node (lf 127005338443943) (lf 138551552344176) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630405) (lf 981879284283686956) (lf 1630405) (lf 1630405)) (node (lf 16980484331) (lf 1099000916571226162) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246853) (lf 3375485) (lf 7969840207837843128358) (lf 10537246853)) (node (lf 130304812884139) (lf 981890277923356688) (lf 130304812884139) (lf 130304812884139)) (node (lf 120410953375891) (lf 9298140915524447191126) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 1062960569982378058) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 1116982327987077144) (lf 8707773037675025088580) (lf 13745439023113)) (node (lf 1548437) (lf 963853889584152600) (lf 1548437) (lf 1548437)) (node (lf 51133398278219) (lf 891789698409218060) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 1044909887320260616) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117288054694580748428) (lf 981891932828155950) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311901) (lf 9150368779262130241576) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 108858027065380) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 7231970430594467725324) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 990883183660941348) (lf 11208417415)) (node (lf 2751766537) (lf 783712100156669968) (lf 2751766537) (lf 2751766537)) (node (lf 1908953) (lf 864786793483468846) (lf 1908953) (lf 1908953)) (node (lf 16040911023) (lf 891820484734795844) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 119859854393379) (lf 9003074048749571244070) (lf 1140957193)) (node (lf 855780147877691534) (lf 138546787385360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5570600981) (lf 630578720997998600) (lf 5570600981) (lf 5570600981)) (node (lf 16712130793) (lf 990910671653404760) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268876937) (lf 1135014318951071772) (lf 9003074065242245660740) (lf 10268876937)) (node (lf 1499305) (lf 9297915703657241051164) (lf 1499305) (lf 1499305)) (node (lf 53332555816989) (lf 1062954524816015372) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 8117414143935113560072) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 100066497790006) (lf 1564833) (lf 1564833)) (node (lf 12953559213) (lf 8043645199630836695080) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 129749620613156) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 8707836057283482812428) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 7969741118750436147220) (lf 1204357)) (node (lf 6510092321) (lf 1135012670153392192) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 783720899605282860) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 1044940128051331110) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 756688309476966532) (lf 3228003) (lf 972885277557686308) (lf 756688309476966532)) (node (lf 129205167055019) (lf 783720896249823248) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832722117) (lf 864793389479493690) (lf 14832722117) (lf 14832722117)) (node (lf 16577880243) (lf 1098986074036666436) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 117660831105040) (lf 9002956961756329164850) (lf 1220629)) (node (lf 4362412049) (lf 756688307798474776) (lf 4362412049) (lf 4362412049)) (node (lf 119311441748167) (lf 972852292678778888) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 1099005865245966440) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 107213658914856) (lf 9003056061838852423768) (lf 14698111115)) (node (lf 33539064487979) (lf 864776897878818844) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600517664) (lf 945860935041040404) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034801) (lf 9003001974662858768392) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7748515297854340235284) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1135024766928781398) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1876165) (lf 8043645201829859950636) (lf 1876165) (lf 1876165)) (node (lf 16040943787) (lf 1062972119015325738) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3482023) (lf 990910671452045348) (lf 15944059559941)) (node (lf 59926403964941) (lf 1116988373152940048) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970471896088716) (lf 9298140903429819285568) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980549861) (lf 1098987168514957382) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838659591) (lf 878297595049787416) (lf 8707836083671761879100) (lf 5838659591)) (node (lf 12550856883) (lf 9150368770466037219352) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 76972189581324) (lf 66526426882073) (lf 66526426882073)) (node (lf 68726792364093) (lf 7748299118475156291592) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230805) (lf 107213927350316) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 774711500119310376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1099000914557960212) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 972854491231846412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 8707836061681529323540) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 783709901133381648) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1777863) (lf 1116987273641852972) (lf 1777863) (lf 1777863)) (node (lf 139104127590573) (lf 891816086688284732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 3506557) (lf 7969876236634862157862) (lf 1171471)) (node (lf 129754989961386) (lf 1135012667535654928) (lf 129754989961386) (lf 129754989961386)) (node (lf 981902380672499858) (lf 1117010363386036310) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 1099000918181838922) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233353) (lf 783715955829489692) (lf 8560235113882099269700) (lf 48930482233353)) (node (lf 134153036513428) (lf 83570400690200) (lf 134153036513428) (lf 134153036513428)) (node (lf 67626072629275) (lf 945860934504169484) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131196) (lf 7231871349203642138632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615890572) (lf 107214061568046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11658900734477227884572) (lf 7896026211044618059816) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315693605) (lf 122609103093796) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 7305793435686459179020) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3490135) (lf 846770192460890148) (lf 1122313)) (node (lf 11342766217) (lf 85768349646864) (lf 11342766217) (lf 11342766217)) (node (lf 1044953874094915720) (lf 963865985285799982) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7584194665) (lf 1004413780731969604) (lf 7584194665) (lf 7584194665))) (node (node (lf 1543675923) (lf 107212852920336) (lf 8707709972986590625834) (lf 1543675923)) (node (lf 3154485289) (lf 6198808653873847435288) (lf 3154485289) (lf 3154485289)) (node (lf 6241853461) (lf 105012487553032) (lf 6241853461) (lf 6241853461)) (node (lf 16712114409) (lf 1062968272133914712) (lf 16712114409) (lf 16712114409))) (node (node (lf 14563877001) (lf 878296496611885096) (lf 9003002008747719229510) (lf 14563877001)) (node (lf 12953510041) (lf 8043555121041219354652) (lf 12953510041) (lf 12953510041)) (node (lf 8389402717) (lf 105013292859412) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 7453367386077380771848) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 878307492936286266) (lf 1564827) (lf 1564827)) (node (lf 139101174472877) (lf 9298023796645367906344) (lf 139101174472877) (lf 139101174472877)) (node (lf 6912794663) (lf 134155384815652) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 8707908114877520871436) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 9002776801278559600660) (lf 1204359)) (node (lf 105563922071704) (lf 13087014990) (lf 105563922071704) (lf 105563922071704)) (node (lf 1153027620231151776) (lf 6863008545114027376684) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712016101) (lf 1099000915765919782) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885902347) (lf 3211625) (lf 1098986069003108388) (lf 2885902347)) (node (lf 8633913990596238000266) (lf 94563234840592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832722061) (lf 102261024473146) (lf 14832722061) (lf 14832722061)) (node (lf 9224480056519836713138) (lf 909835982755938374) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182728842672787832836) (lf 13087014928) (lf 7969876248729490063420) (lf 10182728842672787832836)) (node (lf 11215908652483279650832) (lf 6862963498122637312024) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 135804116164807) (lf 1044940126038065160) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 1099008059235991647) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069837) (lf 1135014319756378152) (lf 9003074085033454960744) (lf 51129237069837)) (node (lf 67623924949019) (lf 981870487116922908) (lf 67623924949019) (lf 67623924949019)) (node (lf 843877) (lf 972858889748545556) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 6936642381429482881036) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 8707745989688981749780) (lf 4630618117)) (node (lf 30239724199943) (lf 1135026965952036954) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504854511682) (lf 9298023798844391161900) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930661) (lf 1004410480989077554) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 1044956066809085988) (lf 9887652990688889487364)) (node (lf 4094009357) (lf 100062001020944) (lf 4094009357) (lf 4094009357)) (node (lf 12322920488879339913230) (lf 1116998268758130752) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147495) (lf 972888576562495562) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 878307490654584856) (lf 8707908141265799938108) (lf 12282175639)) (node (lf 16308986035) (lf 837753101091291160) (lf 16308986035) (lf 16308986035)) (node (lf 66526963769369) (lf 860280996711710732) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672121417788) (lf 8707529810309797806088) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 819750800632234030) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026797) (lf 774711502401011752) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925315) (lf 105015306240036) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 1098955282677268492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617434119) (lf 3244363) (lf 9003001981259928535060) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 963853888912556048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564253833) (lf 819750797209681966) (lf 14564253833) (lf 14564253833)) (node (lf 1957999) (lf 972882535489667132) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3408255) (lf 9002893904764476096550) (lf 5301723143)) (node (lf 129754989961356) (lf 117655261069328) (lf 129754989961356) (lf 129754989961356)) (node (lf 6241853523) (lf 9298276025712291807322) (lf 6241853523) (lf 6241853523)) (node (lf 66528306077785) (lf 1004423677276291154) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10330573015638421454856) (lf 864780749122306076) (lf 8560262135479863541828) (lf 10330573015638421454856)) (node (lf 65424633258007) (lf 6346436651858344083484) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855771) (lf 1004421473555382284) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872510601273245884) (lf 8560054936911655288840) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778267) (lf 1135014320159031342) (lf 778267) (lf 778267)) (node (lf 106115557187741) (lf 9297978760649094119464) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906709733) (lf 118753631862820) (lf 15906709733) (lf 15906709733)) (node (lf 3522841) (lf 8117450174931155845132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 972875381952888868) (lf 22541666230281)) (node (lf 127554691580040) (lf 774711497837576208) (lf 127554691580040) (lf 127554691580040)) (node (lf 58829174300683) (lf 1116988373153349678) (lf 58829174300683) (lf 58829174300683)) (node (lf 1990771) (lf 972885284470063172) (lf 1990771) (lf 1990771))) (node (node (lf 3422773267) (lf 94562496643088) (lf 8707746001783609655338) (lf 3422773267)) (node (lf 4362461225) (lf 702645111196188696) (lf 4362461225) (lf 4362461225)) (node (lf 7852499013) (lf 860280996443275272) (lf 7852499013) (lf 7852499013)) (node (lf 16712016089) (lf 1099000919121363032) (lf 16712016089) (lf 16712016089))) (node (node (lf 1946378251) (lf 878301994170105896) (lf 9002956974950468698186) (lf 1946378251)) (node (lf 1581225) (lf 7084333436405832597532) (lf 1581225) (lf 1581225)) (node (lf 16980353243) (lf 860280997248581652) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 8560172030501967134728) (lf 2056383) (lf 2056383))) (node (node (lf 1826967) (lf 107214866743354) (lf 1826967) (lf 1826967)) (node (lf 16980091037) (lf 9150548923247225389096) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 882810541465698342) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 765693303332306964) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 972858889278357524) (lf 548869)) (node (lf 4362346525) (lf 963877535526600768) (lf 4362346525) (lf 4362346525)) (node (lf 516155) (lf 1116985074618466344) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 1004413778718703654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740061028098951421958) (lf 3440993) (lf 972880879511109668) (lf 9740061028098951421958)) (node (lf 90068884478223274941366282) (lf 92364211552272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 7896071254737473241142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332403) (lf 1004423676336767044) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161191059) (lf 102265520603152) (lf 8117540263416377835562) (lf 14161191059)) (node (lf 7583686673) (lf 6715371531134182948888) (lf 7583686673) (lf 7583686673)) (node (lf 12544308438262711205908) (lf 1004410478170505224) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8255332443) (lf 1062970465587028060) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361555) (lf 107213658636328) (lf 8117540285406610391122) (lf 10537361555)) (node (lf 2039961) (lf 819740901605031964) (lf 2039961) (lf 2039961)) (node (lf 794719) (lf 882786897200971796) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 9002956938666584981512) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3522871) (lf 7453331363877431509012) (lf 1597579)) (node (lf 1368227) (lf 117658683703382) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 819749697698054188) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 1004410480452206634) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3195245) (lf 972888576092618788) (lf 11476770955)) (node (lf 3020251149) (lf 1135001672419213328) (lf 3020251149) (lf 3020251149)) (node (lf 1941725) (lf 105559559356480) (lf 1941725) (lf 1941725)) (node (lf 8121131109) (lf 1004421477447696454) (lf 8121131109) (lf 8121131109))) (node (node (lf 10537345173) (lf 138549404860432) (lf 8117459208518689669180) (lf 10537345173)) (node (lf 1466419) (lf 9150359763266782461976) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1098983321566609416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 8117197971152999383048) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569869) (lf 864785697394393132) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399583387) (lf 1116978477548830748) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 1044940126843371540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157634752) (lf 8707529812508821061644) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 7969939277134040809492) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 138551552344160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 963864885774172204) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314407980) (lf 1004423675128807474) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537246859) (lf 3187075) (lf 1099008059235991588) (lf 10537246859)) (node (lf 59926403915789) (lf 102262098051088) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107586579) (lf 119853210615886) (lf 6107586579) (lf 6107586579)) (node (lf 7986667575) (lf 1044946177043005514) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 89620398997528) (lf 7969903274725300846660) (lf 14429905047)) (node (lf 2007219) (lf 9150449835259330035736) (lf 2007219) (lf 2007219)) (node (lf 16711884953) (lf 882782499154460684) (lf 16711884953) (lf 16711884953)) (node (lf 141304224719069) (lf 882780298319003656) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730837) (lf 107214061289518) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 7084333443002902364200) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 107758515421220) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 7969759128750899150860) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 882796790993436708) (lf 13355786375)) (node (lf 2751782921) (lf 1134990677302771728) (lf 2751782921) (lf 2751782921)) (node (lf 15638143173) (lf 7896071250339426730030) (lf 15638143173) (lf 15638143173)) (node (lf 7449927727) (lf 1062954528037240892) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 107212852977692) (lf 8560262118987189125158) (lf 9346855575561)) (node (lf 96218744414351) (lf 1135026961187029008) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852499027) (lf 105014501302310) (lf 7852499027) (lf 7852499027)) (node (lf 13872528070710259417176) (lf 1098993770618060882) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14563877015) (lf 107212853477404) (lf 9003002007648207601732) (lf 14563877015)) (node (lf 16577388711) (lf 756690505747988508) (lf 16577388711) (lf 16577388711)) (node (lf 1810525) (lf 1044912086343999500) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 7453331357280361742344) (lf 974959) (lf 974959))) (node (node (lf 1319067) (lf 963877534855512118) (lf 1319067) (lf 1319067)) (node (lf 103916399599773) (lf 9297996775047603634216) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443547845) (lf 127556167467044) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 8707754992490189996044) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 1098959680723779604) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 105564055928896) (lf 6509830169) (lf 6509830169)) (node (lf 1564859) (lf 9298275998224501112872) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 1004421475300212774) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10268778629) (lf 3539297) (lf 1098981670956531748) (lf 10268778629)) (node (lf 129204361732267) (lf 92366493253648) (lf 129204361732267) (lf 129204361732267)) (node (lf 1810635) (lf 100063075106870) (lf 1810635) (lf 1810635)) (node (lf 16443662547) (lf 1062957277017636932) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 105557613084688) (lf 8560172053591711318066) (lf 14161240211)) (node (lf 4362444817) (lf 7895963151853741735960) (lf 4362444817) (lf 4362444817)) (node (lf 103367511432038939215151174) (lf 909801897895477256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114248065300118170422165562) (lf 1062977068226936936) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12550627475) (lf 92366493253667) (lf 9003056058540317540434) (lf 12550627475)) (node (lf 16711491737) (lf 9150422815860589019164) (lf 16711491737) (lf 16711491737)) (node (lf 1827035) (lf 909832138022010900) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 9002983960264349253640) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3522875) (lf 9002857866071852417044) (lf 1089541)) (node (lf 10773348923201055662114) (lf 117660831318102) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1728707) (lf 837764096207568940) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1004423674591936554) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3285391) (lf 972892974139195428) (lf 13624500363)) (node (lf 59926403964965) (lf 963865983540641808) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832672909) (lf 9150548936441364922432) (lf 14832672909) (lf 14832672909)) (node (lf 16980549875) (lf 1044943972181205062) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 878294296514854936) (lf 9002956967253887303740) (lf 1237015)) (node (lf 11289920815357227327522) (lf 7895990173451506008088) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5973401625) (lf 666609717040283660) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366109) (lf 6124985639985762959368) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 94568939520044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 6715389554328785485864) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 1062930883168428052) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 846753699786424332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 9002956945263654748180) (lf 13221666949)) (node (lf 100616656707719) (lf 702645106632753168) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564253893) (lf 94565516967980) (lf 14564253893) (lf 14564253893)) (node (lf 139104127639725) (lf 882810542942093372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988677) (lf 3391869) (lf 8560136018197622521894) (lf 11610988677)) (node (lf 130303739125901) (lf 105559559241744) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605092909203) (lf 117655261151318) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 1062972121162809418) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346057) (lf 1116999920173121560) (lf 9002920942854914785348) (lf 48929945346057)) (node (lf 2007229) (lf 963853890657894424) (lf 2007229) (lf 2007229)) (node (lf 67626206978123) (lf 1004411577950584844) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664395965) (lf 1062924286098178056) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939732) (lf 95668451147822) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 9297942731852075089960) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 122608834625572) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 7305757406889440149516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 1044926379994693668) (lf 13355901063)) (node (lf 7046766629) (lf 819740897712504848) (lf 7046766629) (lf 7046766629)) (node (lf 1777801) (lf 9150449847353957941294) (lf 1777801) (lf 1777801)) (node (lf 131407344877742) (lf 1004411581708681284) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 2214731785) (lf 13087146019) (lf 7231925411090868355114) (lf 2214731785)) (node (lf 1071961176664260774) (lf 136347495825424) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852417045) (lf 1004379691844468744) (lf 7852417045) (lf 7852417045)) (node (lf 16712130777) (lf 1004423677678944344) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563877013) (lf 774711497837576227) (lf 8117513257211776352326) (lf 14563877013)) (node (lf 1499289) (lf 6420241642551826022428) (lf 1499289) (lf 1499289)) (node (lf 8389369947) (lf 1062926485121916940) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 8560136001704948105224) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 107214598438966) (lf 1826977) (lf 1826977)) (node (lf 12953559197) (lf 864783493874843688) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 129757338239012) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 8560280119092047478796) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 8560036929110215540756) (lf 1335429)) (node (lf 10805813401) (lf 1135014321366990912) (lf 10805813401) (lf 10805813401)) (node (lf 11806492703664705601568) (lf 783720900679024684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860028456) (lf 1044926379995160614) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1138699) (lf 3309923) (lf 990899676335603748) (lf 1138699)) (node (lf 6862972516324592599178) (lf 819749693805658128) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906463941) (lf 864793390553235514) (lf 15906463941) (lf 15906463941)) (node (lf 16846315731) (lf 1098986069003329604) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496403) (lf 119857706909712) (lf 9003001997752602951730) (lf 15944596496403)) (node (lf 7583834153) (lf 9150341748868272947224) (lf 7583834153) (lf 7583834153)) (node (lf 135804250415315) (lf 1004421473286946824) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 1099005860212703327) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 1116999921246863400) (lf 9003074076237361938520) (lf 14698373275)) (node (lf 67624059232307) (lf 9150449837458353291292) (lf 67624059232307) (lf 67624059232307)) (node (lf 106390194929471084095537184) (lf 945837291984273428) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 9003056017858387312648) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 7969876226739257507860) (lf 4630585349)) (node (lf 1368103) (lf 119859854442586) (lf 1368103) (lf 1368103)) (node (lf 1613957) (lf 864785692898099244) (lf 1613957) (lf 1613957)) (node (lf 16846250155) (lf 1098983323848310826) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 3228021) (lf 1044953867785797668) (lf 24740957921293)) (node (lf 4094009381) (lf 1135002771930857488) (lf 4094009381) (lf 4094009381)) (node (lf 61028197556295) (lf 105560633245760) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 1099000917913403462) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 878301993096364056) (lf 9002983988851651575868) (lf 5838921751)) (node (lf 12282388627) (lf 7084369463003828371480) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 122604942032908) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792889672658419804) (lf 7969660047360073564168) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914386186381) (lf 1116987276527599660) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 7895981175048344272936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 105014500835364) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 990868890009763852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 9002983966861419020308) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 819738698689216528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1908935) (lf 1135001672419770412) (lf 1908935) (lf 1908935)) (node (lf 15906676909) (lf 909832140706365500) (lf 15906676909) (lf 15906676909))) (node (node (lf 3154255887) (lf 3539325) (lf 8117450189224807006246) (lf 3154255887)) (node (lf 129753983303820) (lf 6443089936) (lf 129753983303820) (lf 129753983303820)) (node (lf 1089988771729391762) (lf 119854284406874) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 972892981051457618) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330320810210796666888) (lf 878297595318222876) (lf 8707809066472044118084) (lf 10330320810210796666888)) (node (lf 1499191) (lf 1116976278525444120) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 1004418175020449804) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345000124) (lf 7969741112153366380552) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270359) (lf 1116988376039227438) (lf 270359) (lf 270359)) (node (lf 11658900736126696652828) (lf 819747497601056808) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7852564549) (lf 115461539381284) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 7453367388276404027404) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271623) (lf 3539287) (lf 972870983906312228) (lf 13745036271623)) (node (lf 15637749927) (lf 85769423388688) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 9150548926545760272430) (lf 1663051) (lf 1663051)) (node (lf 8657969261) (lf 945863686705791044) (lf 8657969261) (lf 8657969261))) (node (node (lf 1812111379) (lf 92369915805712) (lf 7453367404769078444074) (lf 1812111379)) (node (lf 4362461229) (lf 6346382606463792283672) (lf 4362461229) (lf 4362461229)) (node (lf 7852466245) (lf 122604673597448) (lf 7852466245) (lf 7852466245)) (node (lf 16712114393) (lf 1062968266563772504) (lf 16712114393) (lf 16712114393))) (node (node (lf 7969714099905612644488) (lf 783718705078321192) (lf 8707908146763358076998) (lf 7969714099905612644488)) (node (lf 16711688375) (lf 774704905331245084) (lf 16711688375) (lf 16711688375)) (node (lf 6510321693) (lf 81370236092436) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 7748515291257270468616) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 107214866595898) (lf 1826971) (lf 1826971)) (node (lf 139101174472861) (lf 92366493564968) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040927463) (lf 860280998456541222) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 9003056020057410568204) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 7748434233061047418900) (lf 1335431)) (node (lf 303139) (lf 10939662414) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 7084369473998944649260) (lf 1597507) (lf 1597507)) (node (lf 15638241449) (lf 860285396771553322) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033385995) (lf 3228009) (lf 972886377069330468) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 963864884028997648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906463885) (lf 981886979791339578) (lf 15906463885) (lf 15906463885)) (node (lf 2007157) (lf 1004413780866187334) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 10939662352) (lf 8117450201319434911804) (lf 86321931657363)) (node (lf 11216124835161132335144) (lf 7084324427007554584600) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 9076798002144061571270) (lf 1044909887320743944) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 5460866824533992112136) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477269) (lf 783720904101576748) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 9298140883638609985564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 1004421474092253204) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 7231790286609372577804) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 9002893894868871446548) (lf 2483200005)) (node (lf 56628540203047) (lf 10939662432) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664488512300269574) (lf 94564443078700) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930605) (lf 909832140035276850) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605194) (lf 3424633) (lf 1062970465587003428) (lf 9887652997286160605194)) (node (lf 7315365933) (lf 100063074762768) (lf 7315365933) (lf 7315365933)) (node (lf 1728595) (lf 1135012667536048192) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1004421477716131914) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 107212584894488) (lf 7969885260326791331908) (lf 14429659287)) (node (lf 16308920467) (lf 9297996766251510611992) (lf 16308920467) (lf 16308920467)) (node (lf 12691900407449987498008) (lf 860285394758287372) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 139105067245805) (lf 9002677715489687502856) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914654638221) (lf 878301994572759086) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 9150359772062875484200) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 103358321360932) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 6936723446222775697420) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 8707908119275567382548) (lf 4765048839)) (node (lf 1384489) (lf 981868287690473488) (lf 1384489) (lf 1384489)) (node (lf 15637995657) (lf 7084387489496965791790) (lf 15637995657) (lf 15637995657)) (node (lf 7584211051) (lf 990896933999181884) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301985295) (lf 3441023) (lf 7969885243834116915238) (lf 5301985295)) (node (lf 1433647) (lf 1117010363385823248) (lf 1433647) (lf 1433647)) (node (lf 5973368901) (lf 136347495825504) (lf 5973368901) (lf 5973368901)) (node (lf 70926621024345) (lf 1044950569250971730) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10330573015638421438472) (lf 878307490923020316) (lf 8707836088069808390212) (lf 10330573015638421438472)) (node (lf 11437512784544503578646) (lf 6715371533333206204444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675210) (lf 990896930777956364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 8707628889501600137224) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 878304194132918326) (lf 188431) (lf 188431)) (node (lf 139101174472891) (lf 7084387486198430908456) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443580645) (lf 122610042732580) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79790579942186610048679940) (lf 3490139) (lf 1062947375842476068) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 783718697226534928) (lf 1400875) (lf 1400875)) (node (lf 12175328519692063694914) (lf 1116988373153480750) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255348851) (lf 972885278027612228) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 107213926793232) (lf 9002893906963499352106) (lf 5570453523)) (node (lf 3154452497) (lf 702645112269930520) (lf 3154452497) (lf 3154452497)) (node (lf 6241689621) (lf 860285394489851912) (lf 6241689621) (lf 6241689621)) (node (lf 9445854497302812360920) (lf 1044956072647655516) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959660571) (lf 878304193193394216) (lf 8117540281008563880010) (lf 3959660571)) (node (lf 1581209) (lf 783712103512260636) (lf 1581209) (lf 1581209)) (node (lf 14832853149) (lf 860285395295158292) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 8707745983091911983112) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 102265521045562) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100905906333) (lf 981877084186689576) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911015) (lf 1004410480183771174) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 846758097832935444) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p32135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103c930527b885e49ea916c5e124594ae61099234a48718b492152218d3648828edc5d523b5482e211920a85df104c177429784520a5a14dc22905350a6611482988abf163c2af448b885a122a1b4c41106d1134e21784d28773103c1dc43b3881e0eca1d8c40f0761096e113825a84af089c12b425d844e097214ec2290539136e21784da89ab10bc26a4255844e0952293c5910a4d14962c885248a47164429151b3881e46ca1a0c22b06810a7e114829e889710ac22544d9885e136228fc5910a3d14862c885208acb163c2b245618b1e15822b1c58f0ac54ac621592b0a4d710bc93552558452495291dc219247547562c891d48c97089c32552b782b2406644387d991821f62178c25504b617fc1784875911a21d2411c8c11045404e8099018a56b086420e52b3843610728fcc06523f14ac6038860508954abe07180e100594ab62c3879f0b2d4aae185830d15a14aa63cf85390aee046c79c9215254d434e86984e109f613dc81a50d3a1a613bc2759036a1a7411c281915089af10bc26b5015a1a643542819014a1a713ec27b9010a0274aa4809850321a54aa627784eb20214a9e10383bf254b05fc0d652a389de454a950c50309de455294fc7970b164a5c260887b10fa236c468888310e248fc0eb8510a53b1e5c29b85771e724a6e104888f035a1f9e42087e6a5334a6453e8311151d4a66187831b17794a5e0c2870d0982156294ac71707654a4e14a83b2a4bf497c849900109d2425a2cdc5870b354a4629b852d17f12d3629d85370a5a2d32947d15d20a613fc8c8528d830e00b2945c887117f230445f4f398b0e08242bb85969e4f3c9c0d281a71e3d3c9e79c81a11e4d4a262fe8622a50f01940238094a50b40fc8b084e322b14a0e82e916709da463226bc69b09ad4a060c480c5039549fe2c886d3088e149280cd01921c613b486e527d9b6a3ba42768e98a25f40bc89784ed2249135e08884d6876b103c1da480f8c5202642d38287113220d4407527b820e136293cc0190042025293bd26924d949d6023812d24e7007404a5271a4e2139426e9094a4e342bc2789092a4df16442a4526d80ca096a935c58f0b22134a934c6030bfe1e22933c28b07650cc61128330a4cb0c1c6375263885e041c26b52618e2e0ed292fd25f200a1394804525f89fe13b4858525d885e135a450c8a10f7f22043df525b844e17f412b43b7881e0eda92cc40f0e2e0eda92bc18b03a1495631c80af05390bce20982f2a4a7173430a525194fe2a141828a8ea49f0bbc926c66d0cd61712925c44b08e949263c7873aa48f04fc291524583ce07c40bb5243844602841444849910221223e9c8810fa53e167c28f9509d63dea8dac605236949062ee85fd0e2548fe29b8596a47b1e8c3ac523b87ee48e63d1841ca46f1e4c20b52358b0e1e6c2cc52338842174c21952018ba200d4900489d8ba22272918c5d50c52088c04c91db050e48be87b87f0a45b177484d522b8dda1be43c4522981420a1a40bc8c7102d489e18083171559489691285d90baa45b2912d09b0ba24272911c26d04ce419a910c11109b50d7e204835e810300dc2198081243f1eec422521d806e10ca90dc42b00d6112a90cc02d030e07fa90bc5870b3206ac90ac8850fc323443f052138a7a471a389c7130e22171212cc22704b146d611391b4a423177c37a8622a41f20f4445c88d1115075602581010059074e0e981e703a948362e78232a41717d402f8442a413098c903c231240b020c901c7f30f7723243dd5201843e47fe1628234a3fb19d432151fb80b6052c04251f980e211d28fbd1e10fe947d610f8271046547ce138823091531cbc32447b18f6222a432251f18f56210a8f7c26f054608c28f6c6750c89476e10f803b23b547ae3138644a3d3087c1558234a3cf18a415a8644a3cb034c0d981bb03fd478e2198649108e478645d88a8a3bf06dc06951d98cea184a404d1d9101147761378230a3b70b1c11a485990b247664638842a3af176411a51d58dae051c29151d3841207942cb87e911b6220a3e8c7f7115e1f428e8c859118e1f0a8e7c1a30185473609986bf02ba1b9c8e5c7db111a230a8e4c6330b8a009c14e51c7881204c436083610dce208446d88bc9e53471c15d82b91e51471e79082c11e9d471605380d28c9717f413b836500da096a323c64b0b3e191a8e1c6270c91201e2e2866f0d1a1e22081c5a30c250406081810103fd1ff68e187fc8ebb104c178475b8eb61db43ae47b78f6e201a42ac88110a947068e08808909b231c42c47ab8f5621328e1c8c7113543de4638808913b1cc4324486b827e07fa40dc6290c4e43da3d7c7af11391ece3d9881a909f1ebc427481990ba22ec43547ff8ffe232440c51c1918e22928dfc8c90ffd0bb620982ec90171ffc464880aa37b1e5437151bba0020d3484051b9918e1ff23e7c889116a1f3a8dbc141028a00b209cc13b027200b220ec40d083946d6038825aa3670f7410c841c9f930aec15c82a31f9146c685c82c11f6946be86382c11f792d4629c85370a562d428d6c1e903e207428d5c227004216dc12e51a983d607cc0e84231843e08c28d2c7750eda062c1da49c5a34a28444888307138946968d289d5060624828d3c30506362aaa8d2c3050636240a8d1c30506362ad28d0c4df09e241228cfc215082d) (ReplayFast.packedGroup 6 0x4dee2bc81aea6f304cc35f8510919742341368f70905720ac4655377864e1a7c1aa52cf8af20f1c9674767910e222445f88b30dce1d9c33d53758b364dc4413888e83ab029c11481d4a53f08240c0856d253e165a997c209265d4dce613937182621b041b0536f85820aec7dc536da1860ae47fa43a182fe0f1c38283a0a6d718fc96251b1a3620aec15c8feca6d3101c382866311294d9e0a38526a5c7083c97153658e064b129b1c20f02b94d8635f86e2984704c40998c22a6bf04c49ad535d830e072a085c10f021607fa9adc797041e14f497153598ae61212244c18d0912158a9abc0cd0256074a228c45308a209f2999c13726654d564158838a6a7029c9a8c633053549661f59258874320a41d0534f83164982997c17f0e1a15b41d0932f035d490602280d28fc7161c29981332482166a0d4c17f080e08143f181a901d203b43f487d902ad1f8e3f187df0fb21ed40758156a69b0bb40fc8368a69718dc14e5349a65e06b29a3c4bb268b218c444533b8aea083c99d5343828e14929a0c13f0a494cfe18c933d86262efa99dc539249f165c927873aa673209c46c52c58f224b1299bd2af05e54cd6217842d0ac14cce363835ea66306440ff532f8fca20b2967c17f0e0a4b3c0d7532d8fb21fa2995c07d20314ca63f3873aa64f012c06952ed851a1d721edc3db25d94c964258432a6471ebc4225029a26e40a4281911ca64348fc04a531fa49e165a80cc2090a72046c80c8f38a63b046c0d5531b90fa2212977c7e510794bb6977828b083a079c0f592eca6331de4969531783d61072437c86f1106166a974c17f25d14c560c3818900594ba61e392e8a62704c40ae5311831a074292cc18b24b1406680c815ea61f1dbc3bb8758a61b1f2c456530b8d9e1e22984c66909751a5634a8788a60f086492b53058c2a4c0e3d787f2a6031dc417952ff907a4bf6445859aa5f71c7c1db52f985164b4c0f99258a5ef05fc1df81aea5eb08149798667878e199a979c5790f221662978c7a325654bbe145876d0ee20edc0f992d2a5db4b4c3bc83b6a5d705fc974c70507414b9e319829890d716444354125917220e208fc125023e00b2972c28107414b8e2cd901902b9499e3cd926725714b863d788a6a5bf01d496ec23704f94b6e17682f30cd60a7296cc7fb10954a1620b928502b94b5e06f84bca5ab1c842b246678e0a05fc20385790f2208242c38883110a20a43f088b907420e7c0d681af0e7a1cec90480990c521a0c07c8645114a43dc40b8891050e0cc4362866711294a4e3319292a5a70a2c3ae52d1832e158a967c73d0fcf1f9c46b52cd830a1c341d052cb84fe0b5a964c1eb03f205da963c06504b14b169338598a58706342b152c18cc612ea95fc5d5257b0b1c8ed91f70c914aae10492aaa577046c0d652aba5724a7e90a81aea52f483c2cc529381b212ea942c7db107949de3818558a4cf1cf4927c8b911091fb621988490fd949063da8882a47f018403181fea46f003c3f652318bba188a914c1e51131489e00d8094a43b177494452178f2248362bc8596a4131cec2e8873ca3cb012c8f2480f8446203a8e9c58723a5478e21091e285e3089c17851ef8d7e4a7a8f4c413249d475e1139276a39f082490b4081884202028e6c0352411472629a91cca33f434c94248e58f2e48fa471c039239d238611491c89153174445448df86124aaa46ec589252d236e209929291a3104c93348cf8632489a464c2272481231e202923691830b1c91848bb8842487245ac62d2451223601f91d6910317648f4487f843e4832420c5cf23dd0cb6112832c845b087c116428584460a12144c22305110a1e1118286890f109424345998b0e166221ec4230879110e211844286c310241b0424584420912123c221048d090e1108242890710942414233843e08ca117c21f045d0a0e1118282846b087c11a4333844a0cca197c225065d1326202919e882f101420b4433884210ca21fc423087d11062118440888b108c2224427884e13222abc5890aad12ee2c684ba8fd721043f5483f908220fa417c841105d209e42088268fbb21043ee41e5911a07923f2c88d0fc921964468864906b223443f47db911a1f6a40ac83510291fee41a87fa8f9720d43e547c1906a1f0240fc835103d003e440800e8f9322043e448b3916a22ca431c8b510c521b6460886c90e7230443948b991a2233a43ec8d110f920ae468882a912b236c44a47b591b61ed243dc8db10f521be46d886e90c3236c430482991b620a2410c8db104122be45788b890f322bc43c4833915e20ca387c8bb0e1d217645d885c902722ec40947c791761f1a408c8c91021224646388908f53231c3d4476b91c21daa46cc8e50ed5232e46e876a9133238c3b5489791be1daa44ac8d90ed51c3e465870e8b4f22542d348939126169a448c8910b4d1fbe44c85a68fdb225c2d341e58fda07923f5c7ef03c91fa63f581e48f6b1fa40f2400f8f6a003a3d6c7ad001d1ea63d4800ea3ff087c2e891fe8747101c1d1439f880e0e7a1d0c407074115662c485588a1f162c28745118b161442289c58b0a2512e62c684b8897b163425e4481884a1202242c425090911fe212847e8b2f161c2cb45938b0e164a2cac5870b29468627c91a0a55b08549565295881e4a52936c22724d9491e2c89246a4c3)) (q (ReplayFast.packedGroup 6 0x19f419953a787ae36dc01f93dd04694ce69d38dfc87af36dc207840d0542322c1eb8dfb1bee0abc1568e191a721aa63a881c908010f4667c8db7267209b49c7432587a237ec192834f1c350c961928e110a021aa2192c325274b12846fe53a189423842192cdb7064a38542e793390d5200fc673d3b10469321645b91ec87a336dc1928e150b9e4ce4354803f046a1fe43e48115081e07b40fa8413081a0eec6428df907a234e40e581a117120e546fb8ce70c660a7c04b80c099cf1034354811503da07d41dd83d1039634e40d0933905ba2dca1e8cc851bf236dc1928e150b9e4ce4354803f046a1fd48f0840f08264f3c1e883951bee0b3c053829f1c3218948f643d18d5236dc1928e150b9e4ce401f82350fee20cc207840d07a2069470884af1bfa046c27c8b3b1c1a0e0c0ba93a517bd321664283471c3532161dd86a9022a1a7c1aa93d309de3822354d3391b6e0c9470a85cf1af60d341a883451bf6386c6fc93a104be0e0c11787f710661aa436e8c85072a37dc9dc8ce7278132162078411081a321459d83d126e204c410193bf904a1f6c0ac53b99af60d4470d83251c2a36dc99c85cf2742097c11787f523c20d346fd93b91c3222dc39891fca7730c946bd93a10706103c2098633059e09f414f8d39008e025c01193b9033604b29dccdb700760c9470a93390b9e4e8412f822f115f1fe43e480c08d5336dc99c83251c2a173c9d0825f045e1fdc45787f90f9235ec1c283511c364ee41a28df9069a37ec2078413081a326461d86a9072a0f1c3988df71c3218cc16793e0a74335ec1a88e1b27720d146fc834d1bf64ce46db83251c2a173c2078413081a4e849ef822f277e2ecc5ef87f90fee0e543e488af1bee1aa431982cf078e4f8614f8d39012e00ec06053df864a38541378db6a74b09c467c53a186a2386c208840d0db61b741c8816f1c194e7e70c8675116e190a99cd3391b6d0c966db832526734ce41ebc2a11b6e4f2c9e193a4864b0f5c9cf8db70baa38642ed8dfd064a4e842568e10a74336dc2ea8e190bb637f40d184b11a714e7e6db83d70baa38642ed8dfd064a04540f681f5273e4e849ef84b103994f7e6db83d727bb176c6fe85d5274f12b470c53a19b6e175470c85db1bfa10345cc84ad081a38442ba8b92a73f36dc1eb85d51c32176470d8325022a07b40fa840d0e961d340e7865916e50f5e6db8325007e103411a87f710664e8470d93a7273e4f6c1eb8dfb07f60ff45b953db9b6e00fc11a87f523c24f746fd81a51c221d2c9ed53dd8e9a4f6e70c93d7916e19229d3c723273f4e8470d8db7064a00fc11a87f90fa64f549ed8dfd274e383427a939f1c22047425793d6a74f0c949d093a71c354f6e2ef84f909da383470486f327b31a3c35b539f82a613e49cf8cf8a7af34e419281a1069e37ea9d3c5df0de61adc3478e0909da4e9a9d0c3250a064e846fe53b98d064ee46fc53a189f64e829eac0fb01f238246fc93d3881e10449e4c1110d360d029dcc40f082219f4340834102223822192cd7b069a0c92965c0b125954ce61518df6864b0c946fc840f082204141a0869b1c120d2c70d84eb09c24f2245bc629277237da192cdb7267238642ea8dfb19160c943be87750822104c206835104f605b470d8755277e0e4434187310db630f463886a905aa0c0445b93b9278b478432153399bf6322c6db840f0826339c99c82cf0c6634e414f803b012e4f4c3fc87c927894f4e6db82350bb24f461a88e1aa78b36dc01d8c8b0182069c2538e10a7474edc05e53399bf6339c6458db71bee0e5416984b11bfa176c02182350fe243dc9e84ce79916103c2068c2d27864e8a645cdb705420b1415593c4864b36dc67c80351bf6339c20784030822104c206826d045a1fd44098c8b1a7203b45428ac315722ab419283970cca0e0c1c28a5b15a61b049b887952671322e6db8cf9006a09b411687f121ee37ec9e78c8b1bee0b541ca93d1a486127c7024c8b9bf64f3c6db8cf904da18242078413081a0b3c0538e19053e4ee42d985ab19164efc9e993d117bd4f4e5fa86b10c454f4620683c70e6a2d8c0e28e10a77f38646fd877d0eea10349df8e1a991736dc70c85d519f200d4136822d0fea47846fd877d0eea1044206835107060e1470d87550e622d246608c8b0c8614ec33b91c6a79f103c2068c2d27964e8a9e6c4a51bf94f2e207841327594f269d38e0ca78f128c70c53c59c3237dc9e1c40f08264b9a9e0ce151c3637ec3be87751c321d5433a8731057e315a9dfc7550e622fd29dec5c923d94eee04c80c0a773103c20986250c4e0a7c0578e04a76f1f1c3fa53b5a76208ca9d9c87f27631fe49d7c84908654eb605382969c03142428a8e01275717c402d8442a75317c492953a788ce37f29d2ce19058e34e29d1c3951bed4e862338e0ca73f11ac6fe539d8d1e49ea9cdc41108264e660328254a6f314d49bc5397880e1c1444a5395904220da9c9c229044e0bba34cc4cf0a4d1a5634c8694a7231c1439e52ed805a4abc976538f807e08b29c6c75d05e60a3c12685c4a71712a416e530981be4c229a3c21301b24d1c2cd5389841e4e1e0ac87d9110e166a927c791249d0e7e0bf8705073d4e163c8856b0b314e0e1f9841ca7031b1c09b8360a6ff0bcc96d877123654bae1e7828125d54df61e783c7185d) (ReplayFast.packedGroup 6 0x3f269cc0831142184a67ec4311aca130a07ec4c3064a33f407e82a11a723bfc1518d3c9dff0ae426140fd99fa224c26184b10b9e087c1928db708063bfc03a827104621fc43fc87f30f561efc42487af1d8e33a47358d4527de108c2f8939f27a2110c0418615041604cc3d480e701fa03fc3f5887726f13bfe44984c30962173c11a88931a3b130c25885cf0ff221242198325260a340a67ec893098612c42e7832519fa3bfc7878d032736097c68e4f0f8962130c2e782711a3b08c43fa91e10956347277fccfd1126130c25885cf23ba130c25885cf276133f644983251b9633f49cd825f098612c42e793b299fb224c6e58325054234e426184b10b9e10cc77f8cfd055e12ac6904eff90961fec44984c3096238c6138887e9b970c949eb84c29127224c26180431acb0aec9f348939126130c01d8043094612ac6a24893864a12c426185cf19d64e6c12f8893045d33ae26180350076010c68184a519d5224e261803b008612c43fa91e11a3a12944498d6c9a3b130c25885cf1d1e47b43148627279d12c6192930527aa359425884ab1e1d12c626193d5064a12c415082af1c6112c69ea8d1d1aca12c46e58e891d8e212c3fd84c3006a4f326e5c4a51ac912c626193d5275217542588f0e9acb4f546e58f0f24a24f546b28eff09864f5419282a1055a38c669c8e30a4a34f5425193a89dff4f546e58f0f0986347401a823527aa1fe442493f31d8f130c01a84329b974f546b284c31a3a00d42ea82c71b964944763809b27ba1fc43fc87f5109a1f2442491e1090a030432485731dfe12842198e88a7bb476c2615251a7aa130c6b282c70baa347401a8e111c6249449e6c26d0461494604c87f90f92379e07680bc9b9718a43138e311c223b1a261cdcb24a2130c699803d08ca37126e5c4c324a233d40188d3291274fc4314862727e9130e261925127ba4fe2261d3f9064a4e6c9e693d51bce19d42e484110826019412e85eb0b6a36dc6e5825f24a2001c0008005008235d4309889b0f5e1eac221850924c6375c26184e511263784313849d1ba14f366f584ab24a237ac699803d2799494692893e927f312946e253f785f20c3c63647c58f8a1eec04153f59a7a38446a853f18b920c9433a864505420aa41608d391a794fb633a82c10c89184633a8610a5c317c43095251a7da4f54209840d1bce34cc6f585c924a236ec31482b505ae19d460b8c390c8a0c0c9f888aaa4a34f546f3867524a2097c9ea8de7064a36dc6e58d39054238446e886270b9217c430992e10c894fce2518e88a7e31f2470c53ef9a06016c73553eda7d24f362518dc4a4a30c949f493d51b8a4e6c2528cf51bce4f34209840d04e649429f4c325260a4fa29f5c30706362cb29f4c43127aa0c946db93a91bce372c67a85f100b609cc45d884b108a1f043d780830c264f3433a84ab1bd54f9e19282a11a720ae415193d71a7a12c471953e58d1e49729f1c72f23854f8639a83d0a7bf1fec11953d588224f5419253dd808600dc67a53db8b760a7a9ebc2a1054634e471153d5882609dc92d53d18132026c9e7ce231c2239c29e6c0ed1a654f1e16e82d30c660a7a9e0d3b10461202640484329a73103c2088413053234e414b53a9a752173c2e68dc4a7533a242ed8de6820b103c208810506814e9e0999361274b472c0ac53a1838a04b297ec04325fa08ca9cfc05b01094d660768082a6731a3c931530584ea4e6a70fc23110820a849e18e1ea5fb1fcc3d793a89c37029c14f4e19813202f2684cdb70822104c2f585f104ba01946844e158b660972708c40f0826383631c80af053d382601a887e9c0b4bf44124d4b9a96362c0d18ea89c0309742da83409bfb173c982887e9bf714d429e8ada95bf2b7c532853315d537e690182309bef003c3fc4db78822104c6bdc60500e2097269cc5b3116f006c12e43d18baa08d48fb91c2864b0f446fe83251c2236dc6bd8d39007637dc3f887f90fea21343e491e10946123470c8e050baa22dc16391c301364d640604df79b6e35ec69c83d11bfa476c9e34d7ba79a0f461928e1107a235ec27e93d087af176c0218ce6864b0f5c1928db70942129c254848f1bfa386469c8e050bb6010c45b91db01361fe43fa87c923c202f418d86449917026c4574c858be210f21e8c3d11c36140c6fe850127410f469ea8db7007e32146458e1109fe13d46fe8e0d08d20f443fc87d3023a068c2528d38991732149ea8db7007e0c941eb93a70fe21fe440b87d3023a322c6fb834f068e1bdc6fd8df9077e0f3419985a10cfa4f6c35b4df78b8e179c6fe93a70ff221246db803f0865322e70684f9274932166db803f02360d3c6fd8c8b190a383427a84f91c2237f49d384af0ff234e424a87c91c0a33e604d80c0990b0d3c6fd8c8b068e37e408d814b1b6e1df43ba8411081a1bdc1c8825f271e1fdc4198c851c2213fc2748dfd1c12179c34786b70e461d641ea83951bee19649e14c85990a11b470a4c8582961bdc6db834f1bf6322c208840d0722097c9c787f10f56321467c87f523c2205c1a38df927aa0c947008e090d120ccc1e0939f09da4ce29cfcdb70b9e4f5a700ce010a9132166db834f1bf6322c12f938f0fea478437b827b08d238546fe85cf09fe13b47088e090d1e4e7c35b85e3190a38629cfcdb70b9e1c8c3a5939ea773))) (q (q (ReplayFast.packedGroup 6 0xb9473380430bb6360469f87f523c213b427c85031cb239a434782e31c424f2c3d882a10c4a16ac64d42e39b020b9473380430bb634fc3f890f701fa088415782e31cae0b8445a42e58086176c69f87f10962388487b80fd04420a8c17088b5093e395a171c4ff093a397a04ec2b3013a351402185db19ce0a8415582c51a7a4f0c6b6409d85660d246998d85007e38e407e8355013a0b8c74785d5058a34fc3f887f321ee1ebc1728e230f6216ac2dd86b704c21b6c37a8e890be61842172c0fd072a18a4170828485c712c42f18e2305560e5407c80fd081e104c13082e1271e2f143f88385102e4ee435b409d9b0a03f420781ed03ea104c391809d1d1e12c43a58e231d06073c1ca8289834a2e4204ec03f19d217541628d3f0fe21fdc3fa90f7102e20cc8f0809d1c4634843d8419f82a6021204ec0f901fa100c1ca8629050a0a2419983d307aa0cb432182e505c6027434286870f3a067c1ac92289aa300341994d338086176c69f8cf58ff2212460e4ceb860e091a64dc6490e461adc37b86f523da3bc260ec5db008610ca595c6290c912c761628ce6906320fc46242b3869237146998d5f056635d41a88df1009613ac27b84fd1bae376c6f0810702de4e82159cdc11b7a07b40fa811506aa2c740cd81cf056613e46ed42b38dee20c415093cb1b760acc6f5874b165520c641887231aa22cac6f585d300820e5424e8dd11012490a40fc333103e1fba595c5e30d6e1a3c2768dd6906303e45958deb0962178c3a58dbb0d6e0e5433e83d50666205c4184b2b965618943148cea9657174c02091e2963b01046e084ed09fe13e46eb8de11bb61a3c37b8b1d05422cac6dd84b10f6237ac31285ab0ba61adc39191e2965703f42078413072a2cac5c8c2e116f52cae1ca8ddb01fa103c209811b17122cac1c18175178a099c67a4b8985c203f258ec0fd081e104420993cb1b760e545c48c1d16e2304408d8239163a0e0c5d84b8985662e243a58dea9713103c2068c9b17220f2c5c44c9b881e10341e483cf1935357e6e2834d069e35566ba85031be135466dd87b11a9716ac2dd86b69a4318943244ceb8f6236ea3dbc7b71095169612285a506610d269e983491b8a375c6908df1069633aa690c3491b8a4f4c2758dd69a1346e41234ceb89da35d21a4d3d30692171c9d485db0bb2175473b8e951d1e0d2c3488d8509d2138c7418e7d0e9633aa1a4c345069234846844d3f9a3a08ca690d3d309da140c1a38ee69a3b098407e4d09a7a636541a384eb1b6533f602193b499d71bcc35b487f84f6104420681750dfa0e421a4c3451a8a361401f80fd04c221fc15082310fea47841a48e23059612c43d88e4f1d1e1894454c6490e6a12a4741434981fa098401f93d31cee21fc15082310fe243dc110827f05c222d473884ef1d2a0d2424f82d490ff03f4209840d2796388c15182e110832a54609831b182d1ec620784131c35041608283471d29130e1708e228963103c20986331c3504169e98e77068a13bc6c240fd898612c42e793cd0f6200d407e810510fe1fe44248ec71a8a372c7874325858e08c2082c0fd09861ec401a8075279a12c42e783251b6e21fc3fc87bf10923b1c9f7935881fb130c3d88035279a03f425885cf0946129424684a1020a392469f8e3f1c860b1c313809b04621fc43fc87f5109a1f248f09304820b4f34250848d094a128c26187b1006a12c410f83251b6e103c208841327a621fc3f887f9109a1f244548105068203cc011801d04ba16cc14f884119fa0b1c67584250136003c060805b1a9533ae26193cd0946129424684a127a61ec401a84b1064a21fc3f8884d081e104445483410046104c00e825d0b660a7c4208cfd058e04143fc87c91c563b0468e8d8e9153130c3d88035279a12c4192887f0fea47843f8884d27a6128424684a50946103c20884130b6a19f42dd869104ba006c14f884119fa0b1c6758e2b1d823b4431488a899fb3b8c7658f051c66026c3168cfc99d7130c16387f523c21fe43e487f1109a1ec401a84b10b9e087c1928db7084a189c04d84850c92224406085730be23aa2420cd6d1aaa35446af8d3d0c4e028467e47b1864a104420987b11082342408285b504ba01946754d09898600ec01f80431b0a12946964cff813633f62a684849083210419284c3279a12c443f87f30f5e34242e791d890834f3442084a1094a128c67e84c3096221fc3fc87c919fe38046908d6d1e0a34760d193ba9083130c9e684b11a3a21fa3d8ccff279a03f426184b10b9e3a6c3d88e390866212c3fd82311082387c15d8e008f633a6c07e93cd098612c42e78cfd094612341188e491c7e1fd433a86270f613a6e07e84c3008600ec71c84a51a7d348607e83250822104c7248d211b5a019408285b504b933fe07e8325081e104420985b30b76097400e8065068233fa700c0fd064a103c20884131c9238cc690829f00ca008c7004e2991461fec1174d65845e224e8fb864481fb03f42528d651126130c25885cf064a36dc77f93cd04624ecc3fa91e127e218a43138e291c223a6a9e6c4b104de130a9d9c4b10be23bfc6b288930986173c11887f30f5e4762982c48524a303042b991c29dff3bfc6b68d6501fa224c26184b10b9e09bc11887f90f921234765809b017a03b42328d209dff128c07e4d6599fa) (ReplayFast.packedGroup 6 0x16201889f038e129c58e803d1a5a1a0400284a11cf5001625085c9007a001c00180051cea369c31382c123da22944268891098a1212340c4a11d25071e20181c7094e37ba0e3c89f08062c743408d2d1bb219d431d80b10b22163c6fa82c1038e0b7462384c118991a06201889f0582375458e85c91a5a375c25086270136109458e85c90b2210cc73d8da70d0219d48f688a5109a224424284c11455375e313809b0b1e212c42387cb1bad37862c787f90fea1f246ebd1e1018219246e8c19b1b971c8c2c24dc18be6016413582469aeb173c8f941c7838e163c6ba4db98c660a726c9cdb92562373a44fc4031b2612846c4803d163a1734219884723c2129c6d8862727d9100e201889f1b4a36d46decdbd09fa36226decdb508c236ae2798d9e913f100c44f8dab08c234b46de84dd09e63ba26decefd09ce3b626ddc16f24dd36de23086fe9b6716442f985f11c0e4ac474f4dab913e100c6d58d2d1b6613f47744db3913e100c2728dab9a5a3a642738e7a9b4f16442f985f10aa337fc9588e6e8a9f15442a792289a83164470792b11d4d33fe0b68275250d33ae2c88e1d25623ada44fc4031e1a34b476e80b1113e12d423084e11ddd227e44f84a31d0d227e69684eb1db9142e2c885f30be2131e70992b11d59100e0588b1d1a4e142c44f84250136100c76e8e870b9a00f425a8ceb09be3bbc2378d1b0866210c425884d0ff6350424284c5098e22443d485f119fe3ab26a0c5e30c4a3794138823105420b0c32d874d1cc533fe2c892b11c26116402c8d1a99d7087c6f24403913e026c05884b51b4e33ac27284dd1d0233fc2378d411a0e00c42728cff0136100c0604cff85723722201c4e509ba3a043e187c9109a1fe467f859f1b92100c15c82308807349c1388d07080605d49374ceb9a4e39ec67585cd007a35046d04da78136349c2a685711cf633ac2e6803d1b4303046c0c7cb264935a6319865a99d70ae46ec489f9a4e3ae476284e51ce9142e6938b1d09461184232844d0a163ae475f84dd1d89142e693850b1ad2137477c8d171d4e172401885f119d6227c3fb4d699dca3b646888ea30b9200c402d85f11ad233ac4288d81088533ae42e8cea9b031ef444f80851ae314d430a4ceb8f8e33aa6b4c2711bb1142e6938eef1dba3c2468d8ead0b92016c2f8850b08861eac44d87f69a83163c2bb857b1896196466c4ceba3c233aa69ec395248533ae04d862719fe121467582c71bb133ae04d9250963b34f47798b1d1d1a12846758f029a7b2c742308e8c99d735c469384dd1dc12c766b88d271dc2163c69e84e51b563c0c58e8e650e9e33aa58ecde90bb6010c6a08b1d1e2535066f485db008635c46938ee109ca3c0c69e8dab096635a46a08ce69ae335c47468f191b4236ac27d8d809b433c646968ee109c236026cad28b0dcd362e43987e89ae33c6428184eb1ae236aa6c0c4611de535fe2298d7d86a205da31cc5d323c502be2c780af0c72122a6bac74f0b0935c66968ee081bb036c06e87a89adb22fc3734d5f824a1ce26a7c5910b1e34726a0c58f058e0b0c7898e650e9633aa69fc03d275d33362c8858f0ad2333269ec50309da3c646938ee09a6700c407682b91bf20222696c5910b1e3482693c68f24d5348608384d49a3b10bc9104ceb838e1612674c61319d6020a64dcd4f256234ea5c8c721032e0eda59dc3cd078e2cea5c4c5870aea1a94472928b0dc526861f2926090ff4c8c3094833821649723fbc27323b11fbe6fd8ade8f63017c12347ad858608d2354c7150abd1a1e1ff82dc8d0b026c05e4643831a1592241c09b090511062f8805b0881120e31384828c230d8c12d45a58e2e1d522d0c5f10c29130e1428230896346fc3d6449d8d6a1d5222dc6d726cd100e73d84dd0dee3a021eac03b006a3c92195c0ff06660cac11a432d84c208c2142d1bf0fe509163cc841710621b8a0e4c2d1081e1034354409d85660d2407e809d050a38e46a28d8505ca00fc07c8e23065a39f40e4824505c208ea1e9c5d90d0608cc198832b902e1fc2122c0fd04ca098c744887f1a0508ee11d87f1046616842ce83310ffe091211dd1b9102e16920e4c2b31a8a0d2471c83d3065603f41728e2304421a0c2808e83039208ec150888d0fe243dc45a849d1ce108ee2808e830bb203f4110840f0826103420087511d1e0abc3148b6f111a268408d87f1163622441c1823b17590f4e07e8d4505ca130a1accb891c450cb66c284fb06570d3c74a4285813a0acc1a482851a5a140c1a78d70850b0a146bf8503069e392a142c28509fe0f4a142c32d050a0d64281832b0a0613e407c832d0bb6010c21080fd0442347411987f1069e3c5477d887f1a4e01643d480a1093a3b421acc0fd1b4e36841a78db304c213dc6cd80fd07aa17d422d8d8a850b03f413285f3050a0f4c6d0835907ab176c021842101fa088434182330fe22244316849d1b1d0f4e27e8359869e36ca142c4ff0a060a140e4832b869e3c2a142c0fd04ca176c02182330fea47843f891b921ee1fec210840f081a0a14200872306b21d3c3a6832b1e090d66206840f08021c8c78587511e360cae157862923f90a1607e85f304420a84168834f1e3618a417087ef050a0cac122432d85ca35f4281834f1c6d0b9616593ca85c7176c0218234813b0acc04e8e4f1a82)) (q (ReplayFast.packedGroup 6 0x15e45dd4ecfa11a419433a826917793b2e3bc877109521d6425286090b563b2c7678ebf1dab0d1c2f44ecf9d463b3c75b8319062e2a6a767ce9b17822ec41e38b5c9d971de43b88785211a19d45de82731e8a01140328e49012a2a8c1ba831518713a8e62b8c2f1d460f0495a8c3899d30164421884b108a46e43e087af19d13b1e18386129d830ba412c801b05353afe3bc83b3076a0ba4056829a9d730ba414c4eb7a56a3a8c18c8eb394d62a641e38aa69d5303e4341881e9d4f1de43b8849c9d472ddc9be8c569d3f16b42d483630c2200741a04e9ba5324ad4749cbf1150a0c4c5d94d658baa3592195c689065520ce69388329d1b14d49d34e83a7264bb273bd24d27191f8e10787e2901f0ad44074e378d9e38da6f5c5691bd5227e04c889e9a6709b46994e6f807a10ca5c4c78d17111fde2e487f69cd315ac9b24e67a6de4db2732c20926f5398e3c8933a9c9714c48f74e49a736475a5a8ce4b1c912d365a68b50891714c4245432580760c92666c5751999397e2e991c291cb161c4724e598f2e484a71fc2b51c7d35d601a8d7487ab010c1ea46998d9e1a621cfc3c7073d12262bf848891b7082497948b58e3e236a111c2231169223610f888c89931e7c2644e57859e4d4a726c37d0801392e17f82f912e1392647b82f511f5390e2e688ba9c7f026431482869c6f170c2e091b7005a11242924e358dae4d0a719c5f70bf21e22715c57924cd388610c9382971314dc5c4435f8d820d7a70fc28b1721384e05380a30eb9383e2cc93450979382e0f881e9039905163c3877f0b220514292806b80d607fa704c4fd0a064162668c5f3048d290e1a28343039d250e1068158928325044a185c4903b14c440e4a31946214cc5214b57898215c48244b5196a22d5c5a8852f19a1381e06c86630979380e053829c9c031dc43bc87529bff163c9984dfb89c613ec27c8e991a4e39ea6f5c52b11ba4c6c2ca4de9841206b26d3c2132709350610481ae99d7081c97b486f86220c6c550481d8f2e4d8226ac6830661122e3cb820f10de4de20e3cceb038e349c26a848b1aba3b642508609000a13a4777448b891613540e38609103a045400284a11ac52076304881c8917137424584d5894a071e30480f31a6233ac0e384d5087233fc23a448b9a4e18242458d569a771e5c94f4ceb8c1236c440ec0f31a61135630484d51c1e03cc0028d311a7634b47058db11c3a13ac2738ceb1bfd135640e8dff09aa34ec25484f11c2533ae2578e12903b13542528d3a89ab1824245c0f3000911f610f888d245e22d2079c0f31a4e350401f85cf19d6071c2c8847d09aa39ec68384e304e247d42458e8089ab349c01f85cf0b2213e42768ed91a2209c48fa848b8dee1fe42a487bf23f511f60798d2708fa13e427683d31db111f60798d2719d639ec271846f1d010f4e2c886f702ea1522079cd41007e33ac0e3850b0b22163c40e8dff1d3213bc73d842f244213549358e3d01e6008c2da867d0b76122c73a847d1a0e375c1ab826f07a520766a0803f0b9e33ac08a81c70a1616442c7850309f249f470e8efd085e488426a926b1c9a03cc011801d0b6a19f42dd848b1daa2074198835704b6097c97e86db0a9211f40498d2a88fb173c10f842300b647d43f887ab0f52224423e8440903b4ebc40e4d4199d635046e48d938a0637d26a0cd411a4e37626a0cceb09da3722675c4a108c233ac6938cfb1e1a13ec7774cfb8a0213d477e4ceb99d613d42748ed899d73b742718eee9937349c27a84e908c23b620e3c1c70b22364a0e3c1c7193515462528474838f33ac6f48da719f600d413885cf1bd613b42748d410aa2113c0e34ceb9bf6349c6754dfb993613ec6a0850308c215462c88550993718240028c9b1a6216446968de91bf64ac47008e6f09ca12a47564e018c1200142528c9a9bf718246988d2d1bd2001464d8dfb1bfe13942548e129bf7380c2578e13089e13746a041c79cde3ab42578495095a326c74f8eb3058e071c1924deb89f6138c6f54da788b211bc6a084651cde18246d38d311a5a137c6f44da788b2369a6f8c1c3264d369e23784651a8213e47374d0da60608ca285c5f10be6142c6a08d0d0be217cc6d3850309da37ae6758d271bd1369e2f885f30a1635043048d311a5a36c46f484eb19d5142e2f885f31bd633ac693850b1bd2137c6d34deb8be217cc30484e109f637ac6f4450b8be217cc3048d271bd2138c26e80050a1612bc64d4deb9a5a34c26f4c5911c164ac47514d0d88c2369a67dc5911a1a4ac467d4de184e2382264dc5911935375e13a926c9bab46e43dc4db384ca09c467d4db18dee36ea698c0051a6236cc2558db09b6735e40028d31163a36cc2528d889b67173c021843310961fec13782bb046131362508d4894573b3c2a68ee4913f0ac4201c1a7018100162018d79080600142478de5113e12346e4489f9a5a13946ec44c580b24732201c0050922001405780b105ae2c7400387f523c21fe43e482b90076173c24784c51e1238d470c80ed1a4a1234237840309e23be2262c58f0cea47b43238c4f189a18a42b58e2e88073a4c713862923d9001658e8403000a173c01d84a7000e1fe442484c5094210cc74944c5963a173c01d82b9000e1fcc3d7826f0cea071c6d98612838f189c04d8de0800f00ec2e782b923b9) (ReplayFast.packedGroup 6 0x179c84c85c718b209d422c906f214612a47dc85f500be0afc6c08a9b060a0f3412380bf0f8e20026c0c03d0bea017c1838ef098b3177c8458735217a0afc2f390990b8e3d3401b84a9091e3ee485580ed1b021a1256fc5df21161cd485e8723057e1dc43bf8bb3083a4ad410d81e703d212a47dc8adf1e9a116423790b70a4a316418c8a53154214cc54f4c5997762c0c2998bb695bf422c3bc80ed14fa3acc13383b71d8241ba184c7790ee21d5418482bf15be316478a8c5698b31de43b8875506122b7c15f867720da0e2c1c4841d06e6080478a8c591652314c615853d20fe166a78ac7311e2941b63bc87710eaa0c24836873120e5428636086e6a0ff221c3608d6ca0e70afc3bc87710eaa030e7878c3c817f030c00180bea0db2b7c78ac61f21892b7e15f877115be315c5de8731218a3b2c61c841d0436313c5928aa300fa3d441c0847318aa14f485d4ecb9e2a2ef256fc2bf0ef21dc461687350e6243048628adf083a4ad40f384a908e23ef47a880ed14fa3acc13383b71d8241ca56fc2bf17650c263bc87710eaa422c8478adf1dca187c1844eb7806e3ada184c2a920ea16ac053829b05d241943b88ecb06124ad49208f4504ce41b460643099d9641b46068309197d41b639784a9211141a6187830b17e13b2e189863f061a2a4a56fc61f15be30b462b4adf8ee22b7c5de8f151872107410d8b25154601f42388f4495bf1cbc84487710efe2ecc20e821b070207a425484711f5e11b422b8f45210e14940768adf14a614f45504bb397662a6c18b8a7c97670c6418d8bb29d6f020c90f88ba9d374a2c2cd4d3f83160ed2616cbc106322a9a395c49d0e56177c861472b893a1cac30f90c2916319ec37388bf11611cae3bc87710eaa423439582a520f63b048388d3f1d6e30b41848e9a9d6f0a9483d8ee5014e4ad49208f4f04ce3b2a74dc8df17e134fe3b8830d1d3634fa395c7790ee21d5424e90c3218e1cac5de8eb71dff3c5461c4eb7977a107410d8c4f164a2a8c03e8f4f070211cc62a853d21711cae395831725311cae861908d0ee2197475b90711dfe107410d872b0632099c5298aa11e9e11cc85c861d0a7a2a92395cbc1177629f439587332572416644488b30cf53bfe5d9831915353ade3bc87711d8241ec82c841d03ce0edc75b8efea0b330f430e86a518753c661818c169e2b0c545514f1386220c4c1868a849e1f0c6c5534f0b85d219ba782c0371e0701646e08dd501053bfe74f8bb1072a41fa77cc817066530b660683cb17e1229e34180f90665127630485ab0ef212744538c2d057e0aa47729075094a029c70185e905360ba413e92411d8f062c75fc347076930b645386091dca12a42528ef8914f127412f8609114e3bfc61686751d7e3b1c25085e90d6a3b9e3bc87711d46315c1be834718720ed41e6818b16ed3b1e2e387790ee21d6462b87310e6a3edc860906d0bce17cc84b803d10ff21fc2194ebf8b563b1c25085e90d6a1dc475183471d7d3b1e2d587790ee21d647518c571d7e1cd47db834503a640240d08b76985b3bfc12f86090b8e3eec773848f094242b484d809b007a30b4838827d0be61164852805f0866210c425884523721f2c3d78cd11d8e02f2773ceff114e3eec12f86090ef21dc43ac90bf1e0641c413e84351f7616ac2e385a9213600f4337845905be429402f8ee719a13c0e0d382751e9e03b401880c30f96212c721909b0bce431c3998aa69dff229c12f85ab0ef21dc425484a509261d6477f86751d46315c1c98735212e42a431393bd114a22ac87b91b91092490c72190791e96029c13a829b20da0b7c668845900be428277fc4a9094a182477cc5e9217e426c1a88ef389fe4032616c5ab0b5209d47a78e43108643dc33782df05d2088c83d48a784be18243bc8771114e423433a8faf185a419413e8ef32102179c2508755211e42243978c569de700f42f985ab0b8e16a4337845905be420c02f8ef1848e3b9e3db8432985b09d47a280ed1545229e12f85c7094a124c84686752102421431393bd1156229c42487af1c863d1413a90650be6184a24ec49d185a3b9677282bf057a3eea772cfaf05824232767c45922513b062d585a91d8130b62d587790ee212a42498759185a0afc152907b014e0a6c174907104d23a6c69f8ecb981a0f3c5b44d3f86262a4c1e78a68985b1de43b887592112423433a82a920ea029c701829b05d241941348e9b181a2da42b992d1180112763bc87711d9612746168ecf04d23eac8388d3f0e461d543ac85e7091e419c834803d1dc7189c31c4d3f8cea171c62b87310e6a41cc83685e7091e419c8348627277a34fc4554ecf9d9618245de86751d9e17a43b883511f76403477181a116b93b861a881d29d9f1de43b885e709421d5486390bf0e662f02616cecf093b1de43b88ee1093a16ac3bc87850ee23b941398c2d0cea315c75187311d7e0d8c72483471ea130b62d585a90ee23d3c03292c70c220ba475f907f20f63a8c75b8395062e30b2772cecb177a19d47dd8ee51e9e03b453e4ee58b5616a403292c70c220ba475f907f20f60e545d84ee3a56a4a645d94ee19d9616a48468faf0cea2ef41398f45258e0b7c17490750c5238fc8e093bc9d971de43b884a90eb23b2c7678ee10cea2ef462b82690e6a41b2770d071217e09a474d8bc116ba)))) (q (q (q (ReplayFast.packedGroup 6 0xae47e9417b843e29f45da897317762c0c616822f177e2ebc06c879b0af21fe429e840902624d7c8e9807b00ee05ec0be800e805f00bc18442f190460d7a0d8c57911b648540d8404d977a30345f18b69180a0aec3828579258900be5d68bb30b521de43b8836b05e20044009825b005e0d3c1a3841d03ce07ac1da92da805f16a45d9836b175a0bc4008825b00960134022802f002a004c2e385e91a3a0f648df92db03f2171c77f85e90b5a1de43bf8457095211b424985630a4a136c62c4d1d97661dc420e835503ce07a468e4eff84c209b47ad8f2f0a063d5268ec4570ef21dfc254846d0926158c2928d1d18b209848094c5984661fe44248c1d233d305e60b830d18b1305e534831316b92eb617a8bad177a2a8c17f8c1685e316ac2d482f107de484c069801b01c242b2178c7870ee2107495a81eb238a034c176801b05e12ece46f8bb31dfd4b1e66f8b5919ab14cc66a529f86220c4c5695299a6b62fba942d1b919a149f63cc922ca4d72a441898c0aa4430f647015069a0d20c4418982fb1559483e036825a9f77483c7dd4309861211c4910522d841a4a1290fc05f19a1477e05291dea427380c1ee91c4a3fb2bbc1878cbc9e272c5429c8c0485eb0bd418982fb061a29fa46fcf1311bd3d062be87529c0347f45ac853919bd01c603882588bc33d041348f4c87ef487c0444309a442187c18485e1244238041fb8ae9061217849108e0107ee484c30e8aef151e48b429b92519e92099c835522d8efe192c76092510a4a48b42988adc9c03187c2ef83f7242618741858c0b0efe301422b8e010a7a14c458a934117f538068d890b9217612a470090b50e5e3032928c8df1d8246d49168375245f14f45315221a3ae0c221fbc313061a475c30f8311150a1874548921308ae177c1dd87790ee22a34917922105820aa431f8a9307ee0f7c3a9857d14d22a0c9978a8aa45f1dfc3258ec10a4a2a24298922da1720aa483b52218b8e48b47a7907100b23ada7ddd07b054e3eea909c34f08c211b42f450a981c242a23fec5f31b821ff4309520f85820aa47d646778f32083433b4831882e20c43734c8d826604c464651fd8a7614dc5aa51f38d822e22654c30f196e32a465e821301b21e5c25e93450b3546fe0f991bf05d90bd68f98a8f05ea2aca8f9c2f906162f2a834d3f715a20bdc55948dfa0d2237c5474f0380663c0a69dc53d1a753b2e81d8e0920c117862f083091d9647cc1be8075077630e41c28c550f32024c5518b250422105c41d87d906da309c098853b02b947ce7658471061217848f98ecaa3f714f462751f3a3e6315477f8bbd0ef21e143b8877f23f60dd40b281751c9247bc6278531188e116429251fb9546310406c858d23e6315477f865d164a082c1ec83f107de0dac6178c5716ee309c203817f0e0a1e348fac6c1026248a28f9c3811dfd47be85b826920d53bfe77f8bbca3c701940318368a3af0d3c8eb4ecb8bc20c248f18ecaa3db1e5c107853d0b35478e1c08c55069e0d341f883ef06fe315c5bb8b2502361a948074ecb86120eec2f08c391d9647761c2836d070631546138b250f32083420b883b10464dc411b91d98c3e09f2765c5e11872178476551d7886a17a28e6caa106322eea8e3c53d0a6a31128e0cb2718a214cc6244bad975a0c0418c8a949017202c1234ec7900a21549054bad94fa0c1c5d64c25806e18e23e3c2151de119de9b89395082d178618483bb069e0d343e3837d07b20fc41f7838106d60dfc855865d184a11c42f086091d8e470418c8aa50cee209e7a88f470a063cb233bc319152e1b04204867704ce4dc48e3882702a6403c6bb88d90e4a30b28e0c677177e2ec45ae8baf0d8204c48e691c126be2eea8e6cd77035229f28e0c20302a61b9c461888b0b362eea763d00d1e9e054c23690b8984b17a423285e9184a19d48058f4d02a6118485b4c25a38240323e3c3090f8e30926dbc0331e8d30961dd834f069a3b1c2f4900b1b6e2ecc1b68383214a17a423290c30cee3d3413e815302a208dc75991c7183e3bc461251bf874e02b496d50ad84b60bb26dbc34f1b6d3b1e30486750bd2431c80690ad1d8e1b748df4ec78cea3b1c1c18b2708ca47067a78153237f118485c50ad8c1236de3b8877f1b6d41b6106906ca157294c18c8b02a153029c17650a5963e0c6c52950a3a67e2a92839c23704924dca836c53d1de13c56956920f09913bc63cf92ff0991228645080829d8f30ec18b8bbe9d7f016c75b4eb398763a8e18d8aa49b031c3c2d3472b8e560c1c1828a9a8e57304c18d8a94893b0c643078aa486131274184872a96f31a9462a4adf9b2a166a3e3c61f17650c263bc87710612177c84582bf0f8e2b7c61c841d256a079c5bb8b791d7e4df256fc5df21162b7c5bcc6b518ad2b7e3bc87710e460f347518ec716ed1f1e56f837d15be097c18487c70bbe422c15f85e7213236047dc803d16f23acc13a845920de428c02f85f50d6a30f4182831b091e091c85588051dc71f243424eb38bbe422c15f86b51f723d340768aa696f33ee484587790ee21d6485e81a71dc22de26c0c4a906121f1c2ef908b057e1de43b8875901852b7e18487c70bbe422c15f85e721321de43b88c2d15be1d6262cc31914d52b7e2548fb9007a123c77190aa8f8f2b7c1be8adf04be177c8458735217a) (ReplayFast.packedGroup 6 0x2c7c1078b1f186e307c61d879b26e922de9b8853d1c092156834872b15461f3678c8c38805f16c4017464591424b82261c79b20b2166a222c59b110e220c4118861097a30846214435a65a05621c5d1cb02b90c7e2fa844486130b84111417d832e063c26c40f1806a35d402d9204805f00bc1848ae501e20aec15c825f02fa187c7338fc9063e171c22c84651fce10d468692e0863f16ac2d4827d05d241a414d8373116d03c6017830915ca05f455180f1063d0a1629e879702ba472c37140f181262c9410585ab0b5219bc62082df0986036403a861f04be171c32e8275050a191407883250fea1fcc8f087af071519163e68861097a38a497044c385be024c592861f04be171c22c8465086a3d6a221c53b18a910d6021803b1fc10c7e184802f0c3e09f411b8ae502fa16ac2e385a90cde0b7c124831f1dcd0e2e30985a30c890c7e12f841507120e2c18f417d8b5610d426182bb1f920ae40be82fb08860f6475c44438c3e399c12f827d1f86116423784650be63f9c8d88fe1243e017c40291b910aa226c68e84428987187c12f85ab0b8e16a433782df1ae2130c33a828505d23bfc19287f10ff243dc4248e3f1f953bfe23290ad1fbd0a162e38285064a1fc48dc845908ca42b486c87b122850a162e38fc108b211947f28f2f050a1ec2261cd710b5616a433782df0c3e097c2e38275098600ec11887f12372116423290ad228a3bfc8b444c38b8e3fd47e1845908ca3f9c7f084c3243d35c62d585a90cde0b7c30f825f1ae130869b88c209dff487c86d443584be3bfc21a82bb1f920ae483482fb06260c441748fc30c3e024c7338a5b08b211bc7f391b1243e201442a852f241510d677f843521f6116412f872b0c3e3fb42e3803b0126429416f8f5b84ea08c43f987af0fe246e47ad90cb215a45a2865c5f10c2a487c237853b21d13d6e8bb914521c211bc2f98f5b22e53fb604990a50c3e097c87d85c71fea3f84021823108b211bc3f98fe71fda1ebc2f88f5b8a76494a797c231064a010c7ef4d099a121fc277fceff1f9241a417491d89dff097c39582df0c3e35c613e82e90b8e10d485683d504621fc43fc90f7109235c433a8fcb1c7e3f7a6b8d0fd1fc23dfc076815e98631a94374481198620c6c54e431f964a2a8c6138c55063e082c9b88131102220943f987db046200d401f815695cb00bc1be85af1e5e00bc0468eff012647046b8906905be0c2415182bb056e187c12f85ab0ef2471c854924108b212a424985631eb6380c8659101061e2ba45728af1042a39a2880cad1196e2d146598cbf041639a2865c7790ee20fac3ac4f5ba196442c7ad910100be4a1442151c7886a097c2e382e91eb643f4425804327bd3cbe6b8906906120aec1518f2f005d47066b88309005e47042d7808d1dfe0c4c188809314b60aec15b861f0ef210d42f484a909262b3c2b1820f159a39a435a8ad4a38341a415182bb1e5f0adc30f827d05d2475c87a4d71805e02c412f83090cba3cbc03a8d7118722a8c1088c4101b2470407887cd10c212ec3138d64a383024c592825f08de11942e390ad189e14e48af4d719ae243ee33a846508de116439582df0126429430f825f0b8e42b48a1915d04ea43642fa805f048e201442a920b0a663b026b8c72b05be024c852861f04be171c13a8435215a1164237916921b645148af85f300be334440291b910aa226c6b8920aa15b010c9e04f2f805e0c247978ee7886a3b9a7afd3c50fe93b9e61c861f0bd2477435a834f1dcd3cbe30f827d04be171c39582e91e5e19d47af8f5d006a08c43fc88491f9710d460e90fa9ebf3cbc33a825f0c3e1cac16f85c7086a124c7af8231006a010c7be4f5f8fe21fe487b8849044630748a54f2f8c3e1cac13e82e91e5e442c7af8d750ff221247adc435183a43f2797c25f0e560b7c2e3843509263cbc1188043006a3dfa797c7f10ff243dc4248223183a453277fc045014a4a3492044c38086130a3e7c7cf01e11ec62fa87b09d8321bc61b4e19983e0c6c54b4d6ba38e4702415c82106c10d6e10381d7879a231a0afc03b02be38620bdc03b017e057e9db8230809b00fc118402f861200bc026826102be0aec7e482b91d823f0a0afc15f009a09841378bb306fe0e041b58b2518aa309c72c8c4e82bf01345d9830d06320984137837f07020dac85590a3152e3964550415b82be075c0ad404d905605ec5de8a8f16d205f4102804c82f70d6c2f385df175a0b7c0bd82bb1f920ae41898e671fc23b047e18f050be63ca422c8fe700be33442378805237246c442a889b24163476296925298b3076c0d6417b86b61ad44158c171766171c1bf817a90572ecc3b884db87de4ad2026c3bb175a0b7c5d983d907e2013460b84db05760ae41898a83151a2a4c3cd92ce89b729f45dd8bb1185a15e446d817f0e0a220c955926710522304974435b8b8e136c62c8bb30cba0dfc1c0836b07b20fc41a1835b177a2fdc5b48c0d18162f645f182a30b1a1e3497484090d8220aa1adc65d182e347415d82a31f920ae4189926b1ade35ac7608fcb15262a0c54087951f860d6c974882b8e0a20aa68eca7d176a30b45d88b03177e2ebc102858d01b21e3c203817f0e0a47d262cc5c709b60fbc5d944db97661de43b8841d256a1d5410d817d177a2d740bdc38106d605ea0bec2b70576)) (q (ReplayFast.packedGroup 6 0x171435783f10ea90dee7f6879724760dea24ecb210d560e0424e47698aee436a24ed23b21462ed42a48fed0a121e5c5db837ba426083c8858887117e1f643cb923b0a721de43b8865d0632127460b8a9d0dd21b9c08d85770d3e1da40ac875503be0dea5dbd0a305be2ef48e690589643428c6188381176a14e41078fed0f2e442c44388bf16422edc6168c4718ae1a949b04bb79fda2ed41078bb717821afc5c44b21841e3fb48858887117e1e5c29c82df0cba2c844008c2d184e2a8c6208c571c6a03642ba84391c1d30c61c08bb5214614e410782df0ee215247f687972216221c45f8b21185a2a8c62b807d22ee40641dd92b516ed30b6616849d18612c86107910b110621843cb8509177a416453e8e07073622dc83746ab8cd600bc32d87710efe494c3558b2117731ac437f4bb59e062c92590d0a30cd600bc32d923b0c761de432e8fed169a2c843cb921f176a2c0c53e848b268e130423b8bb90afa4a125dad0a30f2e2ed2942cb03091612fc260855f17711aae335802f0cb619b43b8877f0a12487c7f686ff0e9a1aac1bb841d03d207ac292842b236a171411482eca43f428c335802f0cb648ec31d82df0cba487a929d25307021522929d0a30cd600bc32d923b0c760b7c32e85090a823fb490fcb210f2e47345dacbb5164a484e551932b16ed47363cb923b0cba2c0c7f38a7d16ba442c06c8577110e383c411839b26e241ba851d1cd189d3fb68518c54976b3fb47814b2196422ed47f68c40a4171a9439d51f5841229ca8eec57d0ac547662c18b6ea3af08e4809486f8a4a21bc28f47e7841e04c486d41ad8e761f9c0d651c7a63e4e427acc26f04c23d628e0c1330f224b8a837c36b175d3f26139826704da41ba7ddcfc91f7545de1078b890d4a1d8c73145818b024b0a8b9d3a50dc5442e29e91018f2e166a86dd2b70b2942ae0769018a153051c1b44fc184da402a1bdc20f0b0e0eec1ef8a9902fe37a43ef87e110c21ed444284bd026204cc2ca8439152e2a7c2948e34805f0dec1bf8fc1005e0dec5928a6306160df458a4fc186f60dfc017837b06fa3c0e855830d06262942754c1370a2125ce85492da92df436c5b4470f981a0c2c57844b1823606a2017c5ab0b5219bc017837b0962171e865837d180912c61bd837d005e0dec1c0836b0962110c16f85c70cba1c3a400c1310fb222fc4b9815c8e1f083c2c387970a7a166c4438883104622fc7548bd917ee2a3c4b7840902624d7c62190a10d8203649a3872306be370437188950f6a18ac34188010aaa0e743874ea9841e1e5c29e859b110e22fc1858abf26be25ce13990a092df083c3cb853d0b36220c4308887117e208c2c38bd917ee264c4c78a8f181a10240988c4321421b0406c84bb270e0d7c2f986e3272e22543158ea889632a8c6138c55177a027e03e935e805f16ac2d4866f005e0dec1c0863b0cba027c1be8fe51fda3fd204fd10105be0dec017863b0cba0df403dc20f0f363f947f6853d20b23f0403d8313150204c49af8c431e064e1a03dc20f0f3614f42cd888310c2161c53e896f12e62ebc9a380d91c0e1024098935f18861ed43d8805f270e01ec07b809f096144061b5837aa1f74b7c9af50e980ea09f2870d29b0b31436e5bb830b14ed432e574830b189d4166543831317693fd6546831317753fb618683190c1e2a8429e8fc09fcf083c1058a8c9fcb428c186926a9f9748542cb4ec78f2e302a75cc53317f9110e605830b15dd0e6e76387b086f70dec5d9438f9c6a0e421bdc38f07360dec0498443191b298c1878b4488870e141bd839b071e00bc8fe8443061e01d4646813106da2afa646c30f15d214f475c927c88870e3c1bd839b00ea47f465b935f06da32221bdc38f073600bc2ee85e30ee21dfc61c8093164a0dec29486ff08850dee0498b2500ea313c3b8877f0f3e3f2c62a837b0dfe150464692e29f974d7c1b68c269f8715e41e68f14871f0e3c5d94fc1841e130a7add0690e5522c63ca88b090df050426c438f873601d401785dd0bc61dc43bf886f06220c4c567879b1f824a7c1bd86ff071e2ae42948f5b14b53f061898311159e01d47e0809314b53f06189831126be0db455c486f87363f0c43783850126429403a8fc11d653f0e04990a500ea30dc7e083851d653f069af836d1c313d6e09892e287370e6c5d94f2f866a268278cc1db239d3bfe84c826d1ef93b9e19a89a103e20da271fc13106bd34362b1855f032249721cdc38510aa34341cd8e3f061e47f401785dd04fa092471482371dce0e0c5314ee7861e19dc75cc3cb0ca62bc271fcd0d0736215401785dd04fa09247148237070635c2714cabf061e3222702c79f252e13226b8ccbd168a32dc68ec797188534361c2802f10aa177413e839b06220c4c1248ab9253e1e5418983110bba09f411b8acf18860e0c52d4c43841e22da617c79b0b353086098815895cb1e6c2c9439b90aa00bc5728385073520ae41587d487372a8c61c8211188203642ee827d070609246138c550d8230e43cc8c410b1a101417487790cba2c94839813123ba209441183bb03ca225c0bc839b18412b961c28855005e177413e82491c323acc572831b0f2a177413e82371542085445b838321492b9642a802f0bba09f412485dd04fa08dc1c18c371d66429429e8ae498430edc6174ae5986e) (ReplayFast.packedGroup 6 0x310608d857b0f2214e46204c358e0a0f14731497b986a1f5203dc07b12f641a40614e298a762a7a6b8c5cd1d6d1da629c87689a7f15b40c091d285eb0df417a4ca99ffa0aa4806497b80f625ea618c5791f96399260bc88503b61f840d5497b86fa2eb22e3c01b01c64b6a03dc97b0b8e01ec0618ad9996e0c3c574497b81860c4c18885c700f62b3a2e3c97b00f6171a4dcc78d040614ec08d86a50fd125ee1be80c3061a01ec7fa48b78d5e12ce3bc87710eaa12cc3ab475f85760a8c80d435f87c60d7a33ecc2d03b603721afc33d1a7d037608d929c80f7030c03d80dd06be0df48fe435f81ba19f403d825f12f6030c4dc8e290d820d7c5318131041e1e5c3bc8771185a2e2453b8af107fa160c357875686bf1e5c16f865d061e084c5a28d71221614f44438ef91951037603d80c301ba0df494f40dd8f36030c18983110cfa01ec12f897b05be19744dc8a5b1572242c564890f041e14f4098935f221622dc9c38059110e220c01988230ebe2184041835f073612f43dc80f901b926e61be807a8cfb0db403dc97b0186110c60b807b1862030c56c87970cfa2a3c4008abe8cfb14f43cb82df0cba0c2c7ab867d13722f6233ec53d0f2e0c2c7ab80d917b2220c62188610cf901ee06184430f2e0b7c32e830d06263c0c540820f0a7a01ec885867520fd30c6531830b16292b665fb830b15b125ee4bd80c3005e3f94926837d18613f961be8fe5123e0c3c5074fe586220c4c4864c3198622844187892098630c44189891092f700bc06184430f2e30c44bd9017249a3f944009072a02f2ecc061802f0ee2005c1148227004a0bb40f5841d07de0fc40698c591f7530c63cb877f202e41649268fe520de30c4839c8f906262652837c915062628ba82cc229044e08ac9a64fe592960c34497482586be2094410888b0fb622f447281590a021b8a60bc36b176525be60b896e88873f94221497b92f649344f7830d12f925ee4f6830d12f5405e3bf8147202e116c215924d044e08ac1b450178cd619b43bf842f1ada493411383688e1f1c3c186831315253d6e265869c9eaf084c2cd4eb384da3d5a61ac1810f692a7e08d820d079a15ec463883b107a1f643f28c348fd304c436091728f9b064c14d42f185e21fa2061ca9f1546030c7598a9f0f993be63af839a9d834a2c8854eb386fa030c5d64e1983ce1072628c12f0a4d06b62bd81ac964f115429346e98dd22c9c29c8c509ad7083c5c44c598c5e196a624c18b07c60cd41da4c47a5161aaa620c2030b2e221c44287d90fc230d662c8158986749a431a85c4985317dc3114c238f361a942ba837b0d561d8c33a8736977316d42dd866e953f030c5d6837d1eb526e63af88868fff0cf41da467d873612f21bdc78d0d4a1b8a061c02f06f6030c1c28aa3189e084c62080d9136626d4926865d0efe31543cb85370b36221c4418861097a10e433e87ff164a0de49a08c270ebe311a3ffcc411546036432e8c550a6e084c3cb859b1106218425e8887117e1dfc3ff8bb9188d1ffe62a879704be0b7c28487ff184e0e6c621467d9882313c55180d90cba315429b82130f2e166c4418861097a221c41189b3136a49343bf867d164a0de4613875f0a86311a33ec43918aa097c16f814b20e61524284839b26e2309c0a3867d08b526de82a867520a5204609c92188ebf22fc3af869f26c11ffe124814723aa19f634d83688187030c4dc8ec0893b012c09644458ffe0cca061c37b070a11144dc80c306f619ac336802f1d662044852849d06f2386433e853118660c6c54f467d8d821e6c33e831b042a2a7c6178887117e1d7c34f86e28cfb10243cd85870ef2197454d8c33042603649a38137185e11dc443888310e622543da851102f2155425f85651869030e4dc80c30a6e3aca061c44513721e6c1bd866b0cda00bc32e877f1d662044852849d0a860de49a092471c3210e4265868f0d8219f410a87790ee21f1c5c483bb018623f63aa84a70ead19f654d8c35042603642b48e0e893b127418d89a713521712222c67d088919fe217842b0a3d19f61c2837a888b052c47e8d6b202e308c4dc820f0f36161c1bd825f0cd619b4017865d185e4e1c4438883104619fc61d8c49185226dc202831b0f8e1b1c999867d088a225407c83971df21ee233fc14b11fa35ac80b89b906f6097c16f865d041e30bc44388bf0f362ee433f48fda02e26e41bd825f05be1974284867f841e1e6c2c38eb310223864360935f0a7a10240988c2f18864e1c443888304420e6c02c8033117e218444a8e070972020c85086e30cfe18ac47e87b90c1a182c448501786da0dea6b6c22b085e1a6c2e244459ad6083c61192e3270e00cc041805500b6016422249b986fa0dea4dbc9b7137217124d8c9af136217121bdc37b17651d7e36381370ef21dfc43988230ebd30c635f81330a66083c2cd92e3110e09cc6b64801841e14f48858801110d30b629c820f02364adc79c4bb98a7204cc245936109de4e1a5dbc70d030a15625dad01704c2402a590c26d216d1b9637291ee953b46dc29246e584de1b923afc511266612fc193869c8dd314ec29b8b228dcb0984873437b86fe0dea355c6e90ebe1b921bdc66d005e0dec1c08622893b23fc47d85c486f7428c3558bb50ee21dfc590849d177219ac336802f0ef21dc41bd897112ea))) (q (q (ReplayFast.packedGroup 6 0xe545b85237a5b20b8a7e4c01725353e1e27e84e51f0d3d6602f92368bc33f247ac85e0a5bf480c11652dd89be42ca968c5d72189437e13690dea59f0d8c1aa52c78ba617348614df98b9e17542ed916884b317fc12c46558caa37e2782c26b1e094aee95d8f331e6a13ac79f52bba576140c2768f86a5773e042778f76a19f13b48594f53a19e3dbc7a282651ea5433e867908b04d64192867c26304e2433a95bd093200213bc84e529d97c60efc5b4529b805208ac0968354a52f137c27b8f8687ef22ec01b83f6a51b0d1c3aa506d8d3641b2942c03f1e6549962ea8232a4a7174c91252479ee244f484691231c6300dc72192d91c61473635a85e8a0ff3eec0614afd95fa473483f5219a09213ac81c4de9830215b46f44d7180b635c2909c5cf02bd4836101931ca3fb30cc34e415f855a057a3e6d2950f9a4982650c42b085211d257ed1cd041a081c57e4b8b99420f041e68b8a994332841df8ba487cf0a2c0c583e7076d468e1fd828b067a4a528bfc703030215cc2ac4ca585160f8416a44b38cda329435784b2994b0fec3bc87710eaa37e4357924c971f32941e083cd171d32965d583bf194905461c18150a217024c96e4e9b8f2e14c474d881ca20f4ba4416888b11b53bc677883030636320287dc6a50a6e15d49274a078a4e281a856c3fb05b9319e11482d282a301ec633878502a1308e30490a0871704cc1c5936082a301ec63387711c421fbc3de8adb02a2308c856820b23e60db46324c238ee2388418d8ef10416442c44288b9110e22fc29e8c228f0b0ffc3bc87710b061e120a8c07b18ce0544851865900f6319c3b88e2115b61ef43f787711c420db41078bb923e63192872c57b25753b063c6853d2419319e1b68c6694e329c453983c71585319e1be8c670f7a1fbc56d90e518c9319e304837d0f7a1fbc56d91cd0f2e14f46328ec1214131966338c6494e30f041e68a7082a30df40a887eea15b3bc41818c80a0ef0f841db4c83842a166a0a8c38302a12ee65dc8ad482a30df40a84c7d87ea42b2259c62f050b19542e2415180f603441b684b300f6054483b8c83138a2b6c1428c6798fa0c6c63344b386da12ca45bc3bb0f0b19643ac44b380f6054483b8c8315b6271463282858d8204c41fd820f0cb222dc2598df90d3e1e1403a828499072b6c87d836d0a7a439463e831b190543ee1b68adb18ca43963cb90fb188542b632c923c982f083c2ca8c1721b541de1be87bc8f9f1f3c2cc4adf8f2e1afc2988adea0df0c14536506d8222136263ecc7d19111c9644a87250dc13e361838b7c9de332fc1838c709d4f1b044184df987f63a9a65cc5db21590c7e02f831e98cb2ae46328abe98fb0c1c62d4c798f22383a63ac3f524790546236815098cf0c0c62e4c65860a2aa20a8c07b01a205425dccab7060a2bc2597c2e108f905460a885f70c5e19ba557cbb918f22aba3f7cb2f0fdd2ee66338307060632b20a8c15106fa2ee2597cc6506362cba633cc67063631d23f7c7ef15d131e6565830515b9319665b830318f51ef63de8c65197a0c0c63f4c65a34649923dec7bd15dd2ee61c18ada970737e40424adb95b64fac52d8b7f860a2952597c30718d52b6e5a28a6306062cca3f7cab1060a2b3a3ded1a315a505460a8807b0192033c3bf845718fa2a720a8c27b02a11eee0a587ee82a3052c1be87bb165e05423ddccb904fa12948fc415186fa0db403d80b10296097c150827720de0eec1f083fb05960d341a78b830c121de422b84630952124c5dc90771f1a34340a880330f7a1eec56d8c6518f22dfa632cef118ca0c1c90c4adba1ca42d48bf919308fa441a3ddc0830f7641b441886bf15b541be03d906f05aa18d43374c798ae22b8c66b830718f1471e2bc91c6a1470fe416e43a1874220da66ac79d082d333e107828497072e0c8fe4c7d8b7216fc3374c778f32105a639cb93192a0f1c65d4c33820e04b25a7d2c7166a2d3c5aa4b358a7a14d46674b2f965e2cd463990a3169f14c45a74b35965e31f466a8b34965f30cc63990a30a622d041828b2e98e714f429a8c72986731f459a853318ed1e163c387790f0a1dc413e82d5044e30ca641cc8919222e1c7e18c8e970731f48e68c7d17061e6c6418cc1242632628fed1fd1979487e3cb8799196d486665f8b9513723222418c7991061484e0bf8c30a40f17c43fb5205806a481a86fc035240a08b275fc5d31d7d41de81b905520ee401a7c6cf491f1a3de483bc5d521591ef602d805921bd1eee3de87bb10261fcc18e822d20ee0b8483551fd98fa2e0c7e18ce499070c147e18c82a39b08548e651ef996e19dc64751cd8412083c57d50e5a20e0b8487251738c6a0a7a5bfcb7f17252cd659a8b58997309f41b68cb8a1cf32fc5ca83c7192d2e0e5c18b96966b2d1c1828b34a1472d545a1830516612a7633f8a9ca0ff2d0c1018b92a03708a416b4c7798ee0c146574c73a03631ca837c5f70bfe09f20d8c20903612e0e5c18305174d2dfe5d0830516fd3f2e2e98eb699731e1c3bc87850ee23f2a63eccdf19720c1463e501b999e0c146554ff5814a028c0ff407b9fea01ec061901786fe237a7fac38300f53f962a193409f9749a412e4c69857643d2632c797155a319462d8b7d18ce31a406c84090a6204dc69f4f03828e35b41b44ef9804604b2731c1f30771) (ReplayFast.packedGroup 6 0x371401d80fd04c20a8411687f10ff21f240828e39017208f40cd8ef9029605b4681805900fd08f66e2803b0826103c1ac8e0d19f239c205cc413081e0d647068e710136109415083bb01fa08840f68411081a361494081a101f202e43d48303047a2e1211dcdc50542017420784130506388c7068633059e39c414f8d45084a026c11d803b01fa098415083bb081e07b4209840d1b0a4a040d0822d16fa2dec18e831b170108ee6a2803b01fa09841a28e3905a208b411d87f1001646e412142d19a8a00ec07e8261045a1fc48dc881706520b441a886831d290ca607e8261007608b43f891b90f6239ac1948df708b2340a18ec7f510261fe43e4831d077e02e2168cd4501fa103c2098bc50666002c6688e8904f6340c0768aaa850703f46e2826105420eec13f82d301620d2404e8e39072a0d4474a85d90d0608bc3f890f7102e3544141405d9c9e202c711805d0546371202ec0fd00ba340c13380591c9e202c1ac8e231b8a00d41a68d0901390176727880b06b2388c209840d00ba0b446e282a310810b4640580fd05420b446a28dc527a200ec322405d9c9e01741688d4527a2202c1508dc501fa00ec229805f1cd60d341a78d851d2a13ec22e8e7c80bb01d47278ce71c9e202c1ac8413081a388c1538c1327a21f1407e8dc500760d3c2298e9500ba0d346c284fb07060e1458d927d1831339e1a6809c90170b349e147c581fa3a241348413081a4cfa322c45300be131e22f8e6a88a7388c07e835904c2202a211c20d0422298210fc2211eb103ce0798de482bf03b432240f381e6057c2528e8682bf176c021902119cd03ce0798e4702be11c468d40f3898e3a1c079848d1d8903ce0af8d1b098e3a1c07985cf1b4903ce6b1809b02be346c2638e8708a63ab4211803b2042087c11887f90f8a353c007805f01e636962358b1c8f8b11ac00244c782be346c6b184c71e1a349c76e84ed09be00142398eee898f140c2758da51a5a3b720afcd630076408413680ed02be3b1404d80bd098e1f120afc0af1c5e057c2ed85d51d0e125c78444c78b22016402d84c6a043408415c8d62a04312ac15d8f089a9f03ec07c8d4e9c8f09bc58e4d4f9c8e353c76e501fa22a4084275901ea22b140c27691149a130264405cd090b3e167440582869a1308c468487f10b4643dc14353cf8b9e09c46ba93030b4134266848230a79b15e4104924ea78b15bc46e487d8d9a147a438c87d10e125ee4bd8158832b104c3368788832306540c853c1827e4eee10b81769b07398472884ff1b05049639d812518ed4ee62d885c30d6d4ca62bd932921c94ede2ef86b68323064401652efa5de105a96ac19725a94ed62be855e8e3b1c6438e85c4906306944184ef980263be2001c58d0b12000a9d9c4fd1dd9121e01e938d10b210ca050c58d0b1202843168486a75f16342c48587198d4ea600e812ca74f0b1444e4cc58b1a162c2c38cc4800721443d5885d108612040018432a71b16342c4938ca74b0abc17153a1814e00b29cdc58d0b12189c23f4c858b1a162c6425395800e35ca9c6c09b09014e1e3d593aaa707016c21f43318d120cc21ffc58307fd4df63138484865b176c196537b8062020a702c54501110bc610a8e0481ef03dc07a80f905e14dd61fe875aa6e71b4c292534b87524d2a9acd35905dd4d260bf934925d14726105807d23914dbe177875d01c6096a9b6c6970d261e229b3c6cf0f121a5c293536589ce424a858c4eb2161402627e850320114d66070829ca6a717f412d534f8d1a1a2c3c4534d8e0615bc39b4de9824604ac95746cb876a044c390871b09a51b261e68de88c9f1b2c36485c4850b193c14253478d0a474424153438f363d5a9a0c0b103950d8611c836081131b34292408781120004043533fa67e2f2c547830317e14cfe99f831b060a29fa99fcbc7060e2a128c7c4e509fa463a99dd393005a4abc03282f297e72fcc548831b18154cc6216842909691f461fc812703a508ce01f82330fa20472997c68f09a54cb6577830f18a94b6696c916aa64b30ec94f8cbca64716a42d9865a87ff0ffc32c875aa63f18c432d530581a2074a97fc6b125bf0fec3ad41c7838e2c7203fc0ed05724b7c03f52d78bba16cc318922b0c4537de10f826300b237dc11652c784da0c92322c05b0cea17241398644a4a7189c15d93bc96c30f045b04e6f96c62fd41e38bde98e70f045d44b8b971631ca12cc2e904b1392e3cd8791197d18d62e68e6e852315a472541938522064a2ffc6350bfd492e2ed92c6a43f18ec9294ca18f2a487a518c66925ad0c962ea832486bf1c6c1af45818e2a1602038c60500e11a660a0869889131c742444a2787d64d3a2a7c5890a9d207e112881e929b328492549478f2e165a29ac5351462253229ad2ff128e14d451352ff8a7a14c44a052fd895e0b7297bc26519f93c0e78191d4a347468c92650cda23a433467e9086a5e705940ff52ed980e2fe429a8b12a267467c86984f909be413a866d133219a0994843425980ca096267ec5db19f94b668c784ed20c1064e0c99076a19f4b64867900ea5b313ac281900488fb0ab423e48b18d82183c4584eb99d722c5c2988b0e9d7314f475c529d8a5e2fe2785d29d17e117fe2ff8f0aa1d74054875529b975e2eec581935f177d1da6104811b0ed1436e10790da96e3)) (q (ReplayFast.packedGroup 6 0x380a155c21322010a5e20486c111310a2636b90a884870a3c8f4407f80fe4ac20afc03102bd090629686e6847f05fc1e381ae844308242b6923526361562078c27101e107b60f68a9306362fd20f6c31706322b520e4c1ed1c824f4c76b81c91dd608fc6cd834b044108fe0f68e4127a63b5c0e484e91dd508862738efa83930724250805c83db376c110823f048207b40e4805d095a12bc16d41ed84863bac0f682211cba0904716839501fa103c0fa84131b36073c144424386a23bac3ba82211cba0904716839501fa1df420784131df61d5c39982e118c5090611f82a1044239740e4805d01fa103c2098e0d1d76090401d8d59059e3bd42ea8261045e1fd48f084af1dd61cd48e142418826103c7068ebb04863bd431382408487104c2078e0d1d7608fc15082211cba072402e80fd1cae3564130822d0ff21f2412184ad1dd5090e04d8402848308fc15082211cba17549f082351dd61fe43fa87c923c2090444e8efa848317540e4805d095e356404d82430592366a11fc2211cba072402e840f082608fc1208e2d278638349e58ef51d76356401d93e109423baa120c2211cba08fc07e840f08260e541708c10847f0b141558ef5278638b2110c34d0392017411f8ef5044210941954221844235646ed823f1dea202c71682ad0132072402e8d9b007e03f41a78efb111a17643f882410c5a0caa11fc23f044235646ed8d9b007e03f4207841323b617543f884211c5a383414c82971d76189404b842504820b92210cddb0442356407e82e1118108fe1508ddb1b3600fc0e4805d01fa08fc4058e2d04c20b8411687f121ee088c195c4971d7508fe1108d591bb6366c01f8ef523b617543f882d701fa103c2098e0d069e3aec77d84250c4e026c12042219b360d3c77d81c900ba14042578eea839310c40e4823f04420d4c04e42219bb6088477a823f101638b415683d6847f088477a8e5d0656129c11f432b839210c41a8809c847f3bac6ed81c90086176c3be81f5058608d427284ff0ff23b5c6cd87c9273a227c2b18e111c5907266ed832b1df6072411f8e5d06aa010c38d87f90f920b0c1108ef5081e104c2108e2d0c660a7c04b80c1017a066c0768ef902da344a210c0430e3613f477587f121ee0b0c1958e4104423bd41ca924309363aea11fc23f1df507266ed82211dea35642108e5d039213f4775442184423bd42098e571c5a0cac7208043055622041ca87f121ee490c24f8eba86574f4c76b842109d63bea110c2211df60cac7208421a7a60d2c76b84ed1b350cae6ed832b21ee1fc421093a51c590cae6ed84211c5a0abc2e98043046a1fd48f084d5016210c404e82211df62cac15783531cba0e5439a832b24863bac76b8ebb0ab64e7226acd591bb600f42e993b123b5108621080431bb510862108e5d0826103c7068ebb04423bec2e984d50c5235646ed82c981360b2431391db257a1fc43fc884d0f921214060854b078e4e741958ed68c53108472e8413081e383475d93cb1bb60a849f084a91dd513562108e5d0826103c7068ebb0862366c26a80b1013913562e98d590592026c0d08da088430884172c34f1df508861108e5d047f140c1a68d9a8443376c02184eb1dae4f4c72086830d3e174c31d842101fa08843be840f0eea104c1dd8731058a47fc3aa87f10fea205c8f08e5f1d7638447168629072a0b94448823f18c5090640b82210d0603e444887a9048213523e2c59126151eb61b5825a8d8b1b145a38a6506362d62395c0d121451b165328b5906fa0c6458b46958d2a0d0232ac65523451b0e41485790e0a05fc97483c7272e4e449048e650d861b14407471b8bb21eb2351c3e11c3d19160588cea898f102409887ea88bb0c5418b8ae888a7114c28084f52175114e86084fb21690d66351863d0e6d0d26368833906d10cc613586e6865f1c6c3ff4329a64648c2192c69f0ead0c762c1937485cb1a0c1ca832e85a303fc19842c18b9e08ba141c5cd25a108f62d985ab0c4508ee2db85af0c4502e62dc85b10c4501fe8ea91b480bb01fc02e80b905aa339c05c807f00ba02c416b40b99b8a02e46a2823b01da340c16082830826103c7068e7100ba3a3c313807f054203f4192823d0fe219d48dc8e890f62131a11dc23b058303f41308dc4850703f4208840d05060bf4180823919110a0e209840f1c1a39c402e8e8f01723514313807f054208ec183823d1b89090e01c81a1018108f62ea8893064908ee05c8d450826103c7068e7100fe0a8402e8e8f1b8a0c9401d81059dc61fe205cc0fd00fe371413082e51c9e0a8402e8e8f0baa08bc3fa91e10826103c7068e710c4e22a203fc40f00ba3a3c03f93cb1a8a02e408282fd060a104c14c82c10c4a35946e2410580ba3a3c03f93cb1a8a0b04209840d0e56103402e8e8f00fe4f2c6a282c1187102e602e8e8f00fe4f2c6a282c1081e4954209840d1826304425a80b91c9e0f041df91d9183502e6209805d1d1e01fc9e58d450582103c92a84b50ace103460983bb05e2305203fc05d1d1e388c1ac82a900fe393c1a68e8f1b8a230404e407f8826103c608840d18261df43ba83bb07820e5460d928d1c71017620781ed03ea104c206805d077601fc9e18e2306b20a946098c11072a0efc71c8b6f068a4d041a4407f80ba103c209823b06b218cc167829f1a8a) (q (ReplayFast.packedGroup 6 0x29044a48a290c1e47221bcc37d004216dc3d68379004e4dfc0f982190b7a136c1f78a430ee24694286c29d05dd0e8e1d180c286f30df40688e210ee20fcc01085b7235223ba110c00f004e00641bc80b101a60f6c2b9837d0a1a088440680210b6e1e8c63e83f5083a1de40f588ef8f5a0bca406c99d06322932110c22111dd143628682cb101923be10288ef047e24464bf8319140123be3f0888511b623ae4c68319148115ce1be8572916f256422d896286f30df41bc857392a60c644b5437986f24cc431d837d0ae6267445b83db12fe26541e387051c56263245bc5af0b7a196a2b9c379266216bc2de865b07b615ca406c42d085e4cd42af81f30ef21d722b9c2a10632107c52688ef14024bd4520450d885a10bc99a855f03ce0f9e3b6841c86f30fc41bc43a3861641ca1bcd3310cb20df43d1841d03d60e8c1bc87568747009c2de87790e2e0a743ae437986f20d1c1ae43798f4610740f58021004e16dc3d692da86bb1e8c1ef8e1924c1088611085730af228da110c9670ad6259208cc57b0aea259a07dcff301da3e52007c91106ba19743b887791c8e04641bc895f141a10bc216855f141206041028a11062626a450280d90f3615b42cc8e0f110a1f841d180b10f9e016c0078d41116e285a007ca110f3615b41028a0501b21f3c0c08599110a1f840d5803311062184960847b062626a447582df083e1c0c110823f13ea03ec145800f0ff220349c7822320f10e8e214842d1c5a12d21bcc42f085a0d743bc81190abe28245088911062626a4502865d0efe036421480d107ce1e1425a89f5142e18ec203870d030a1e3c50682130b1a10ac21793850ad631e47348883077621ec44a91ad0ab21434503411986ba2844488831313521de43bf8a0501b21634215842f0ace283410992b91106223c43d811912be15fc1f38a0913ea101c0c288dd07461faa08cca0506ba284448880d90ace391c50692b91106218496088850fc2084c32e879b1c1e0c4c4d488eb083e0de450b857d0cb2282423d8181215a02c43e7931d0356016c01981191caf1ea43dc8084930b0a2c16c43798336244472389850e460de24f1c13f0a4124f62a086cd8d9a19fa1aec9111c8e28341ae895f14220c4c4d489851c5a0de4856842d085e02c4254893d0d52282249ec79b0426281433180d90b1a10ac21781810ada0b949558e0f1106222c1dd930f25f227d4203870d11321ed4110850d074704bc5034379941a257c716821314220c4c4d48a170af2236c44287e106f202c411f8ca513e90de65028a11141a257c50b88db1106221445c87e10cc6084c716879b085210b425a83a30b0a28142c682df083e10b421792d513ea05fc36190e513c60de449e4e2d8426284418989a9085a10bc31d8659094e12ac50b85790746499c73487011c590e8e508831313520eec1e389f505160b4a1aec21314220c4c4d48985140a0364214842d01a20d742b38de5096a282432c856b142d0d76068879b140a198c2cc8883214620a40688a050b1a18ec32c84a7142e379450487031cd20eec8d492d305e61d744fa824904fe101c0c293970746278c1ae87b49c9f10ac217813f0a861482723ca1106322442720c3c7272138e6216842f0e2a4ed2717c57f1bc938b62af8a089c4707c40f481ce85fb388c18a82fd1205388e47c830312f138468c3915b09d6464a6fcc429085e461c8ad84ed20a137de06884b49bcb063499a4ddb8432290a6e2c217024e073a6d2c1870246073a6d0c6a50fd314ec3f44d9b878243ea6c2d2e926aa0d6a6b2ca8d06362fba60cc5e31831358e9b684d89ab335146024d5182ea1b926a7c57904124b121d4c63707520a7a639cc73132135165468307179118c631786310f11346e29e813126c5344e7e18a689a132c141838a509a071a3c1aa4ce78e621072668c1e903f24c0420e4ca38ee20bba639c981063623da223c4470daf1b5c7814b7d96fa0c6418b8a5a98c7195c32885c48887110c7f64c5995e20c5465f4c1b95d20c5465b4c19a49a1714319875c982b0fe40e94b85970a2c52229c453200d2e368738c15171a0f346514c15877e31ca608d34b08361e225feca7706062e025e6c28f05a92f1684a90af09da401a5c2ca63062a2d125beca5116160c6c58a414182821ffa5bdcdf92496426c2e4909896df0fb416e4b599c26490258dd1fb16492b4e3de853b15b52aae5f98aab06320c5c5694aab95de0c5465e48cfa64a4cb494f8ea2918340a4460902309ee40ba460c4f909f64492454ceb925d9227e5e683071521227629b852b17f916963d185a4911b40fc27990389103220482a84f720c5220627c8503232d112e30086cd089521061148067085601149d0480b87ea4bc23ffc6cd0a451f0e81d84fb22d51df6179802f805e3162143c633050d1c6e38d906704d2426238dc26f04c24362121c5bb048518a6467871b0c511dd6507831912191cc60f582f28e370bfc17e8ad08c532acc18a8c6c8ab701042194545a45e2ba226ac26f19f9109621584470282109224dc6830665109629184cf0b8910860628ef888070b7405382d4853342ec8438353200d0a1e6dc829901560bca05eccfd183a0c3491b4099807a026405e87c30f9643dc42582870b3e10ca195c13f0d9a151429142e5841215b42cc42c9a3e23072156c633059e) (ReplayFast.packedGroup 6 0x1ede215842f13c51ea615182b91f8d18460fb8788866710a421783331bf213a427f9150884f425485784eb21750cce214842f206e411c272905085fb062c1d842d18b1616242134299a2a213a481b422586ea10bc0b6904680bf184402f8fb5085210bc25492712169017e308842f08522f1408a842d0c22429c04d82fd007a10ac84f842f215e107c214927109d642d485d8299069641f4112868901fe1edc21988431096205c3d487cb06660b4402f80c106ae41ac1df800f23551ede2e984a7217118461eb82fc8beb0fb420e42fd885242541ba85f505fa0dfc93c42fd88520dd42db82fd04c243546eb836f24f10bf6217842922a210ac89f8375004216dc17e82df08e245742e7822f0fe246e440b87b121aa375c308835705a2443217ec2fd022d17d62149095085644fc1ba825f04ea09ec1be90d522ba045c2fa85cf045e1fc43f991b90f5e1ec418286128b33174c45d43758b320dd43db800f0fbd202e92882611d651f7e490830112051ede1ba8599062e24822ccc375062a0c6417f800f13a90dd6215842908ea16643108609085e23bc1ba8a41124229247ab8213110e22fc85089ef08b62b7c51743758b3210ac21484750c4223bc30487b7138a0dd433fc91d060e27421bac375060e4d0c4ec8887117e1b9c35c86bf0cfe27221bac92312060bec47f87df1b2a2b948f6837511e2202c49547df8d721afc33f89148f6f10ac217800f0636248c48e8215185e221c45f90a1120a116c56f89148b3323e44ca830712f215ce18d800e89171ec43db8c1c8747415c276918887131ddc3aa437993e2116c51a43758ace15e42b5837886e7102420589be844314a48994117801e2712074c6b918a1003e007822101d20dcc08b83750ae6045c2b383ef070204c4105814b08120d5c01085b7085610b421792b511de0df43b7876d0ee2096c3218cd105e6149c06a880d0b0e166444188610f6a0e244ca809f14910e2618c89871312262c4cb92c10aa6122a1bac11706fe252c1be8319125d0dce0078221022e0dac1be897d063227ba14bc36704b5056e4f58375129103a60078221022e159c0ad8297071203a41ed842b085e0dcc5118a0313e2291c06c840702fe116c51a8a4d0f361f8a1b9c3a307da1f7c4f5837311d51f7e1e38705040a353c46d91070c76221413f87e105b21cc6058823e87470f6c4ef8373122103a61c4829707b6045c1028567004216dc216842f06ae102409883ed074603a44fb89fd0b1a036446d88830f6a05e40c089fb0aca1db43bc837d083a096c39840e982621024102856702fe0f1c3ef8a1d0f2214e48e980e918611f7e1e3817f02621024102858d01b2131c3da81e511ae1f7c416823f25d202c413f82d90c764e443c7879114810e8e1028a231406291c2c680d902fe131c44792b914990e2608b838901b20dfc49f4389852e045c1c4837f06d624da1c4c3a307b60e240bf837f12710e8e2c3858d14390e261c4888f06fe254446d8948871310241ab83db040a170401085af0b7a16dc215842f105e1fac097813706fa096c1c4837f12722504974852704fe1dfc177438992a2393c51a4297822e08142e085af0b7a16dc1d189ab1376163406c829706e6268c4d888db111e254c26383891261254e216842f030205fc4d692d513490a5e1d18297022d207e4a292d512710e8e08b8567062602dc216842f149a0f3c1d18a3b25aa280452087051a9e0aa488343a3840a06040d787e1110a369c520415b801e08840ad811706fa1e8c01085b707e20dac20e825b03d60e8c1794297936a0c644ba415b801e1e8c1fa841d03d2202c1ed8221022e08142b3842b085e15f414b858d01b2056c4fe8949080e05fc08d8709086a14a4297852114511c26215842f026204cc306c9eb08b628a20adc60d02b624e2306c4070b1a08142e085af0b7a16dc215842f02b625144a58deb0e1a1e6c33192b91282220c29386b91129056e102811b0a72165460b88870fb203b40ad4297885610bc4fb8a1d143624fc6f5811b0a7228643f3845b13c9045e48e8921022e0e0449141178f36159c4a988f50412244c2cc888b0cc61634215842f022e2424203829711fe183444c86c10d7e1b0e482845b12291836216842f0e021c14386892b12321e8c1fa8e190ac90a5e08b8909080e1e6c2b3895311ea08244898599110a22e43f0888b1106198c2c682df083e0c3447c8373120a1b0c360892b113215f43868918822f1e6c2b3895311ea082448985991116198c2c683db11fe045c18688f906e60a5c4824117885e10b496a89190726159c384870706d624143cd82090b32221c45f8823083e0dfc478853d0fce310c8508e3f022e17cc306881e92a7244c2c68567085a10bc1b5890508120e0449187970d822484331823b11062254380864312321c0c2c1892a84771e5c8f6859311e214c472789148443003c1108953120a0ddc11d4953924208ec4a9838d11e1254e48e8131071a23c43d2879b041e254c6f2923b1c4246cc95a8919125623fc48483bb0e1a15ac9b5495391e230b447a423b92a60df411d4953924624844a9860f06fa23e24a9c921123a248c3ca8429085e14dc4a985932316458c44384eb117e1aaa4a9c5770ad20de647a8de5123108860078379044123be4778a450f362922477c7950f2e2902406c98d148a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28f42b48291110621844438873111e0de43cb83eb0b1a10ac4958a4d0426036433192c1098e27c422d8a3509824de41b78950898f0e342048665112a28d42aa8e4f098e25421f5c40b07d61a945114401871a017c16290ba87d70374205838d085a10bc51189f7143a1e3496a85870aea0a4450d888711062214445870310e622fc43d88b9269a0fac4b186bf098214440ed927687d71e341c684090d821b8444c867114410e5e3608d6a86af10a4216842f229245ec275918285231e5c2c942818d821b8a11dc18b07d637120c2c29b24b1056e215842f13f2116c4ef41198eee1d5a06ec18501ba102c1cb8967101a003c01383930b7a0a7c08b86a50b8216bc0ad86b7005610a400c842f0232441487f84ed203a0dfc096411981ba102c1cb8967101a003c4ab81170d4a046438285c10b5e056c35b8393071a00ac2148019085610bc140805f06fe04b42a4891108b60e541a0901f222506160c28de50fc606146f2840b072e1e3438285c10b5e056c35b8393071a00ac01385bd0d4a15d44068357001e0d0414f911722120e5439d840111a906162b3857f05220d5c20583970f1a101c1c6842b085e1f8c2c3880d001e15cc35c86c11246149c4df8185025e04fc4c3820f0b2e220c3da89ef01ae08ea2b9c5670f6e161c3c687050ae51ede406800f12a61edc4e3480d8e0a08546cd47e3872e102c3828407146e1624321ca410c1a1e341c6882f112e0e6645f837a85230d5c1cb840b071a0a44514860d146e27ac332887127890a461cb840b0d4a1c142e085af02b61adc2de84290b6e10bc1488399078a30d487d8941042a049c08b83ef225d1006445859286af10ac217845b12fa102c1cb878d0e0a17042d7815b0d6e101c21686a506ae28a43068a37278a130441a917d22e2226425b8a1c86af0e5c20586a5085610bc22d83570f1a1c141488a25030a0e641e290fb0e760854466800f10524b944a74399872e1c14205838d00be152432190fb04262452148c39708160a441cc84010c870f044bf440185221c1487d821312310e661cb840b0d4a0e342a48945186a017a1cbc15b148e056c06e896d072e102c1bc84070b0e1e5c2008a3d0ad20a4451a8399110622545118663149910060ad80dd1c5e25b21ccc8e5041e393c4a84397885a10bc380870d0c8628f206ec5c10b5e056c35b839308160e3401580270b7a05fc20087e3148e1e5c10485971106223c41f880d11ae003c08b829f11de0d041cb80dd06fe25421cbc429085e0e641cb90ef21e613ac87848ef91ae0dac08b48d78816056c2008a4704120e343cb87e30b2e223c41f88d6901b1e5c2c38379080e225440689dd001e235e1df84c8901b19a451147e38aee291a200c19b02320f1c205878d0e0a066c2e085af02b61adc1c9838d005610a400c842f0d4a1cec9e688cd11ae20a441f88ef025a44bc4068401082a003c3f1480d87da2032477c40b0f1a0f1c38286a50e76235c41f837f101b0d6c08b47e38b8216bc2de85b713a24bac4d8415b9c72056a1ffc429085a19646fb415b88160e34215842f11de056c5208a3b052215a4517845b13de1f8c2c98887117e0ffc00789d50cd228821ffc6c1071a3c5437183bd077e1a7c4da83ff12d51f8e215842f052228bc22d89ef0d821c342c385690ae7101c1c688951106164a0adc8ef02b628dc50d8587080e0e34215842f0ae62594104817f1e72221444787e1101a003c08b89cd06fe037c4a287e3098e24b2406c57719d60c4405889ad0d871964856457392060c6c48c415b91de101c205842b085e162438681850ae61834417889910ea1b0c4f5845b145213049bc891d02b60c6c08b46c38b1223bc417840b0c1a226443a88d9071a1994514891d12f2393c4a4820b098d19962608ea88ae723bc2b9823b8e1a1624203840b052215a436186c10cca2254441823a8ccb198c4894573830a1c3420382131bd6102c2c4880d071a4d0c4478883042610ac21785730cca225435c8527025e1fac06c89628ccb198c4b14573871a4d0c44186c1112a198c3328573138d254e331866913a9248e215842f0d7e1b04496440b9492254c007831b124505e64438823110623d420581790f6a03644b0417982f206144ad89a11e5e0c9c71f895888171014205800f12ad0de6215842f0d7e0de24c4c42d085e22549cb870311fd261e2e085af0b7a16dc215842f0d7e1b044a0845b126d25fe1bf81168c1b10ac21786bf0d8218324bec58b0b1228924bcc0d91439207e216842f103d25d61e392a492c710ac21789e508b62862361c42b085e1b0a4afc88b23d920763cb838d085610bc371881d06f31b041bc495393b229241838922929f10ac21789bf08b6272245bc42b085e1afc36088b6927f034460a492d944a116c4f44911871a4f34927820f1259240e91d811691d7138c8a9467f89ba40d21c6c67f07191b36202840b001e27421c6c38d0a56290233fc6cd11d619fa47fca3725aa27f2475c6cd0ae62472417c66314391b36295838c85cb1e6c33182e4871b14a4366838c85cb0b9444c438d871a28a2406c31b060e20321c6c537146616f42db85af0b8214e44a0838d022e28bc18d8914905b160c4b342e591160b92406c00f13911f7e27184f922351ede3328a208d9b1edc36687df129e14dc4a447df8a521b3429d85391489) (ReplayFast.packedGroup 6 0x346c4e7436180fa24020ebc22b06aa075c4e74333845608a41ec83b103ce0f9c1d941d78af2082408a8229069a0ccc44783611386075c41e87e512ea1b244e08b9113950d86104838106fe275c76089328667082441f87dd06b6270c1b5838106fe26f44eb8933026214f40ac4325845608a41f292948537003c32a42658f2e428211dc6c102621f6441188bf02b238fc371811526ed08962fe827924d9087e2f985cf04ca18520f0c77f0ee21bfa0bcd0d3233e08841d1415b89ee13848a9413589e613c426e9158822f15c42bd857719b1017e1048207040a2b3a010c629267d00665be8b84801f008408b800f0636006418b838511f100861c08018801f003c1c28018801f248401081350b6e096c4ca800f24f200642a38471071a1b92007c17900320e341ba854700be26540ad8a2f1482252c3638137062a4d8c00787d513aa20841b04179826a27ba0adc019071a01d41ba8547132a252c03e8920826b0dc400c40df85964d2a06ec6c70cc9017e49e801880571de43ab40278f22165a00cc42f085a037496a805f026a009c107840b0f2e161c0a580df071a00ac21480190856056c09688b712ca08944728887117e1b8c869854908b62564098817882b7037406f8a27064e04d4013840b071a056c06e818b01be289c38b8c490b060ffc6ed89a3120a0c3c08b415b841e1e5c36081311049037602f8135004e083c20587970296037c06e838d085610bc4ad81e11c72160c4fd856911ca221c3ec88bf02b20454199854907fa1424711815b0a4e1b043b78777064a1b8a02fc40b004e1e5c09a805f185a078609a80dd026204cc0ad405f81be1c5c217840b004e1e5c09a814b071a10ac10f867d185a0f24097805f0a920eec293876f03c1087e06f8717022e1e8c1ef81e18816009c3cb81350296037c1c6842b085e3ce444388bf185a4064097807506ea152429386b90dc61a7c47e4185894e1d52013c13501be0e3436687091c7228dc48e820b12f2078410f800f01ba27f406f80270b7a259c41683ff0309087e48e8979026a082c06f8e39146e1c24366838d0b8216bc2de85b703c2259c41683ff061e26c20f0c589043d04d606f8e3901ba102c1c680270b7a10a4215842d085e04d42c183ff047623a44fe89fb121224e41f5829d0f2e15a41098e4f22f645bc8a9910311ca27e4316888711061afc439887b0a22076c2ac870703c2140c09390488477037c09a858307fe009c2de92590536003c11d88f1061e24c211dc23b01bd04d606f8e39026a089611285690aee2592112c9670ae228da09ac0df1c72102c1c6813506e61b343068949123a259c51b8979044a0604102858906de27ac33281371b150dce1c6879711ca3ce410988f4826b0dcc09a80df1c7203742608399103e0dfc08b831506f10dce44388bf06e6102c1128797071a170401585af0b7a16dc00c842b085e10021f5c0df1c7203744fd89390982393c4fc41e1917e21b4205838d083e078209ac887117e102c1c685c1005616bc2de85b7003210ac2178135044a1e5c1f584019282261c096845b0dc623c434f8401022e0c6c4a54401926e008421485b7085e10541be800f04b624bc8eb893487d704d41b9ce4f122a0dfc08b831b145d08961b98948826b221c439840b071a1afc2888137026a25241b789ea83c31b8428385050be2173402087ec826b102c3cb813501ba207c06f8e39071a221c439840b0d7e144447681e103be143c2c5888310c222fc391841f1476286c33192c10876225431582250dc2183c1bcc3831315089635086a71b0104d62058797071a221c43986bf0a22076c441887b0aae1564315870706f20fac281840b0d4e0e3444388730d7e144409a850f0a1222fc0158429003210bc12085f10802434c112812c8803037c391841f085e1524237816f20923cd425384a9006e0204721904d1f42210c31c8891016e239a1f5c40b071a21cc35f850f085e10a41c6915122a611b423784a7095245547bb915702be3f621bcc38d08161afc44388bf06af1e5c371421f823625ea06fc0df148e0de420586a50f1a037c1f5858d0b8216bc35b80dd085610b421789fd0d9a183496a8a370ade4d3410f88cd131212dc1ab84a723090de606f80dd085a10bc1bc856f11fd0e66216842f12324b54484437986f2102c352878d01be03741c6842d085e27f430692d5146e1c0c39d839911a50de620580df07d6163439486cd0c850dce7278a2881bf17042d786b708160e34215842f0f2e0de426385750522221445c80df08b60dcc3b1873b0e6e0dbc2a4840086e70e3420584c70aea0a441cc8886843f45d4253917881bf0e3420584c70aea0a4444388bf01ba037c10f89de81bf0e3420584c70aea0a4444388bf01be087e360837a81bf10bc21692d5071a102c26385750522221445c83790f2e27a4381934d0e7618ec1dd80df001e0f341e589591346060e068898481bf17042d786b706f2102c3cb84c7071a15d4148888511724d34381888310c2221c436888b111e0fac2c68021083e16dc215842f06e609744df866901be4c24518889908f611e435c86bf0d761af44f38e4f0a4e24dc097820f0fd6154c0c185050a0e438c2e98041043d131e1bc840b071a10bc21680dd14064b5451e85690522221c45f881c86f30e3420586a5085e10b406e8a0325aa)) (q (ReplayFast.packedGroup 6 0xd4477445f58b22163c66984c119b117162ba8ae68b87159c0f781f703a21dec3b984ab0eb1170609993888b7f14dc79c451389b21a3c3888756888b1b1c99985b70a261a2422287b08b7b083433b8ea7026208dc30490e924f916e659d8af907822bea2dbc6c71d5116c6009801b015a02540b892f288171acc356842c860b0c1429b8539162d0c16589853b180d06fe16581bf238902e682891a120710096012815701720c140ab82fb081623ea05cc0b9004b247c00b8157004a0be41f689b280df04e40bb406b80de01aa2d7c61d0c3210b22cbc5350399164e10990fa8ae70aec65c4105857203b401a8105258d0ebe2a983af0331156638a8754833f00cc0cf40ef8cf21b7c30b408781de0554043436186c20372007c00f1831155e0078c62850b003c1424555801e4cda259c00f0965090e00782428aa7003c38e4191801e06422a7c00f267514d600793148a23003c327450f801e37a2263c00f1d0512ee0078e76823f003c08f41d5801e075225bc00f249911ee00791e888f3003c464445b801e1c4a21dc00f100d04e60078138885f003c8db402d801e00b2216c00f0b89107e20f91ae8857003c2098e1310224902214c72f0c8d108e17482d720fd107e15c82bb1ff1102e00b83ed121902062e9808083eb07d430842f784120bda202c7971001056e279815a88030fa497c432d80860cb21ffc79f19050fae38a91dc8507176c14143c3842a108a1c6c79f1c95037e05380de86eb003c16f8157255d0dce10490e085fb084c3e742f78f22471a170c68f10650ad61018ec0803f1e648504017802e007c91d8024835f14f48f681a98476221a012c025035e055a012c157121a0c1c507401782ae005c1c6837d16a1005e00b8157071a0dcc4d34017802e08ac114801f252a055c17c8906802f0a840ab8025002e034c0d488f3060e25a20d4c3c30569007e114801f0352089c17b84ab07fe007c0d4822905c231a483a42e185c2055a17bc01f056a06a200fc2f703520a8400f822b04520f2c1e7837505fa257217bc1a902ae007c17b8a1483530fac0d4815706e70c144d941a983520dca0d7c3050606247a0d4c383070a06bc0d443eb803e269c1c6c22907190dce1b9801f07d50ffe8649065055e43421cac53d21b5007e1be801e81730c1c0ab401f803e0e541138381017217821ccc21926210e560ab88f7060e264200fc01f002e0dfc04a41a9a7723f220abc1a902ae0ffc5058025002e0e54200839907de034a200c1a90452055c1ff8a0b072a16c42df8399135e3eec1f8865a873306a40ab83ff0732282a1ffc1a912360c6c51f4395844e08a49c982ed0ee24c5a1c9c5c3045616c42df82270b720a241b783710a6906a60d48393072a0fae3ba8980877b04fc70243958352055c1f58991077a0ffc1ca830b13650e560ab822704520e5417643eb87d60ef21ffc2270452328a1f5c1570352089c114831927260bb43b881eb07fd0ef61c981a911ee24341de88fb061a247a1dec1570733089c114939305da1dc41cac1eb0be90e4e0d48373882a31cc18a8317123d06a61c98373063606a21c6c2d50956319a0d4c22b02ae4e4c3bc8229044e0bb40f983b9072610541b9890703520ef41c688fa835308540d48927080223cc1ca8399062223ea1ccc0d120350e5631d84a7092239a42b18916835308a418888fb07f606a21c9c3730f360df40ab93930efe41641f589e086e7247c1b9837d141d0dce0ab839507264e4c50f841507320f041df837314961e144b444018af20bc21c6c3bb035e0e321ffc41d0b6200942df8229002e136c1f683f101a625c432d8fba87d7089c1c183851276284c29e935f23da01d444383a384fa22fc611439981b2084c113822927260bb43bf865d0ef207cc0fc905913da1e7c20284c905e21f1c41e85670a52219425e84bb087211dc2928563145a28e436381370a9d0e56115822704524e4c17687791cc627fa1c6c90d120e0efc4794379869e1bfa1bac9a7142a0f144f943739366283c1de89fe86c321c446e433382362d5a15ac22903ae0a9e7d782a720e9075e15182b91f8906be0688c6682af055c4e189d3063624020abc1af133e055c4ed83f5045206a632c82d482af06a40d7899f03ae25541f989d30f1e055c19989c10e0a0ad439c88d306fe24cc480820b06d626f41c089d7047614f44e742b5845218ec06882da83af06bc4cf83ed0666270438281af133e06a411482d5120218ec4e78e2b13a506be0eb838104be06a40d78361035e06a411382290546098486441af869e0dfc49981a907e20fbc4ed81af12a906a61be897706fe24cc1c089d706662704115801f0452005c480809513a602e403e860f1eba0e547b1415786fa06a41dd869f04560d541c0837f06d604544de89330262275c4bb83331382007c11480171202025403e81570faa208471f9371072a09847a14157841601f40ab41a9835225541c089d70d4a48ec4ed41a98d3e08ac15a89db06fe24cc1f8835506fa0dac08a89bd026225dc49983331382007c00b8901012a01f468081a886c325dc4eb89d30172183c84542b587021a944eb41af835e15e44e741af835e075e1be8976835f06bc1b589bc835f0ccc4e089d70f1a080c0eb83ed133e06bc1b08372835f1c140bf87d50fae20a43f088b925d206bc15a873c86e7) (ReplayFast.packedGroup 6 0x1c1c15b82b909aa3f4239dc04304de17c439b41d7856e12ac0eb473998f614f459947378b9a21fa153c2a7054a0af47d6472989463ec217cc0590be609cc01b85cd05f11c7617a906885f31ff430982f9114116c605585b08e270db46bd470980b217cc69c470789463f3236fccfd22451b3629a81f68d93103c19d846700591b1e3a183b48d73154c2af46b3915e08b22aec42f0a4102fe16380be83eb15740fa40bf813602fa353c34305b915ce13685728d4300c46f3413d882204f40fb469d972241b234ac12102520dd2340c26d04de3e5a33cc06d00d207da17dd08d1d9e44f42e792e105f611bc23291352246307442184f9237240b43d88cff21a119c613985f319d1195632a8671209e13f481a467189ca139c81f4655a4324172327c71707be1d5a321c53d0f2e42848e58d1a8b1f10341b383650b1e18e605681f6831708640c583dd039518c6174917288f3177423c931e8c571164237852480d717541174005800a01aa30bc005264116c600285b08857001421545f5800a18c22c8c0051ac5163e0028c108a57001434a4195800a0652285c00526cd119e0028ff4889f00149b6443b800a4d3a1e9c00525ad0ed60028e3283ab00140ea410b800a042a178c005247d0ac600291e4855f00149344263800a392210fc005245507fe002843a8203001408041fd800a1e220fbc00503fd06163c6920a82ef046c3f440f3840e0efc97792a6815f2d0c2958b40801b003429c929c801b2c3c2958b12800b0614057800d02ee11c40fe8ed909da07dc0798005095235720fec18502ee02bc6938d2d1dfa140c6cf41ef879a0bc20c2c00d03ee03cc2548471015e10c433c84df1bf6349c1da40af8c5602bc740817788de003205fd1db00764e8a057c67903ee03cc31580af09523522057c0af000a11c400640af8c5602bc6fd8e80815f0f4c006c00d02ee02bc6e48467163a113c6e786431a6e33dc31c815f1bdd02be321800d1a6e05dc05786fd0dee364c00240af801a05dc6dd81ef1af100360bb821f001a11b40c2400d843e00d40bb800d015e2c74698850b04e205bc0fe926e815f1bf42338dbb1b1100363218177043e193c0fb80f3189a07dc0798681006a16448ed82c70ff21f4c3e480af033602fc060800d023a052c03e85490db61bf458e850b1bf902be0fb80f3094207dc079858f1b96476c3fa91e10baa0abc95f8e270c4e02bc73a421f83ee03cc32a821f0c8633bc0bb8cf3000a05bc37e926e843f140c2768d2b1a4e34420fec6db1bf907be2768dd91a4e364a0c2ce31163905de0bb8d17030a377a0e3c7f30f5e4b820c2c62b092e3a020bbc17704c634ac0f78cf70db61bd458e81c70562142c10f8dfd1146010c3fd81851a0d07be0fe859103de35f45a6426384c613ec67942639a5a1384688418599ee07dc07984af095a33bc8ed8d2482ef185c0c281f701e61dec0fe87730b2207bc2c78b4d02ee0e0c093834d06a217d42c28df504e2098c3aa8653163a4a2470e41858d3e07dc079877b0ee6163c338834d0d3a049c0c285848d3b185c2c88b4c8ce3185c0fe859103de19c233ec5ad0c4519c60bb8b4c8c2f19c430b8df51a4e1bd41a88dd909c634c230bc7730f02185c1a886ff08c619e230bc7730f0219f40a98dfb08c6185c37f467d9a621bd46da46718ee61e0434f86ff08c619c233ccdfb0ce23a646da84df1a5a3ba2338cdfb09ee13846c48d2d1cf5199601a8dfc8c2f2c740e386171bc119562508d068c9f07dc25380f28c8707dc25480f28c7307dc25680f28c5b4a241b4462b83ee1284079461d858e32e230bd2030c2300d402c826301090a76011829c8c1b298452e853114c917d62c89291113a301a2e1d1f904b50abe1578b2a8a9b177c37a849f84ee4a2224bc26d19f90ede1a2869c8587186c21642b1963a071c11b8db304d633da0fbc5f50c1a159c3bd877303ee1d6415884e909ba0b0c1db846706a6367a1dbc5f5056213a43bd860d0ee6159c0fb875906a634c2161c2b109ca13a43bd860d0ee6159c0fb87590bea0d4c6c442b18ef618343b9856703ee1d642fa8d27056239ec27f82c2876b00146ab42b18bea349c30682b10ef61dcc2b381f70eb20b0e1a98d988563326c2fa41f78bea349c0fb85c30bea349c0fb84ff09e236646d88ed883ef128c27484e503ee183432c85f50e9a0ed42c78e531cea15346e482b109563522158c2c3034e2dd20fbc60d0cb217d43a683b50ef607dc057849f092e0edc7138e531b1235241a582b1034e2dc471e45f58ee61dec2b3860d0bea1d4a306c3b50b1e045c30685690ade2e92306c58f022e2e7c2ba8b9c8beb18442fa8d2d0c1a14046de460d9b6a13fc306461189ce1394306c4a31d3117d677484fd0b87128c73d43c580ae395a1dac3b5069e170c2b381f703de0f140e685f50a0213fc2528e988beb34c46da84fd08ce36222e1c3c519f636ac6da44c1811600b21e2c34d076b07dc2b381ef039e170c1da8ccd022a163c2ba85690a5637145a985c10f2e1e7c66e838119690ed60fb856703de0744068860d078a0ed425284e51ca50f162c8858f188a130462543b58b8618342fa856703de07dc0e783c50ade1dec0fb858f193e0d141da460d8b86159c0f781f7039e34b40e880d11cb6183424984ab14561cd462982c51bb118362c78cd90e66))) (q (q (ReplayFast.packedGroup 6 0x16ce00780df07ba0fbc00743dd8542110c30180b1001e0eec4b784a90926158c2cc860d1a760c4c54541bf836e0a84007855307b225ca0dbc00f0aa6052420982a105ce06dc008825b0b6648820dbd1c5037e0f740db8e0303ee16cc907463586860da2308c40b03c1171e03285c68c1b2c546008b691a76302a301ca5106262c522f7c2e706d11796534910715051716007855307e20a841ec8db901c21df400d8149001e0fc415093230f5916665468313180915ae10482051519154e0a488de8a3708741c8836503ed143e26190970a024272261c4ff0a064302256c4ff0ca9122e32a8503250511e63e286d3085902be05785390a5e32aa22fc2130b261d8c5c4442b8ade32c220fcdd50109087e10f847487ef15a42e243e5841e296a1e7d25509690ee62a98f5a874f113c085925c874b2eac2ba8ba2873713e427d84f522cd0cce36a86d108590af63dd860c82930df40a442978ebe32a20a4c3850542052414b8e67119e003c15e91b10dba0c461a7841e857b11bc15e42978542233c15e807b16b2003c1b6838307fa0a5a15ec38504fa0a844678249046e0e0c0a782bd0552347415ccad906220ae2191c88122bd0c3e36e81530d890bee5aa91ef19bd0be6281850122c90a1e14382ee857f18cc2164149870a0522154cab9062632220a4c37d054201ec0a4827505de0a1c15488ce85730c4c56742a98292003c1d282a104ea46fc1b689a101260a5e0a7853b052d0a9e84a900709fe42d20a4c14909560e1413e8249049a0a8403d800f069a0d0c1be8383119e053c15c83e507fa0aa4153875c857b003c1dd830f06221cf2153c1f903e60a9c21b82bb82260dd2154c00f0ea21d243a185e508260a84154925511c2158c15387c50a760a9415d8313172a32b41998cb2857729cc566833315950ae61a1834d0bca35a498f84ad0eba07cc0f581cd077239320a4c37d02910ade0768fb485632afc5318d1d15d10aa61d380ad1b710526255827d0492093400782a1069a0d3c1a183850706014403d88cf029e129c0a481f303f20b9c1ba81130562003c15382a8856314ec3d48452855314a414bc2a5052d0a9e16f815708261d243268653089e10b20a4c00f05420e0c0a78385119e01ec1a7834d095609f4125824904be104c3ae8149094e14ec22982b919fa3f6a0a4c14f001e0a8429482a5052e1d0c3a483e507fa07f46dc821d004602b40fb851b02910a9600783bb061e0c442de8abe852f003c1dd8297062632dc8bb8cbe852f2b548bb8ace84f31d0c3a481fc843f1bbc37d81fc83cb09cc39b41d7879e2d220e0c4c3171906e622b8072833b07cc0f5850f039505563018296829f053c1888c8c829f296c1898b4481771ac43d08754810f07cc0f581ce810307040dc81f6801f003c2528081010e053c00781d70e3a0b7c0aa82bf1e8a42048328267006e174c45d88430ce246e484584570175055684d8f4f20e206742368154833b426c01b8b7b218619c445d40878956003a040c00f094a003c0eb871d08260a8425584a901020a9415f907b213642fc1738ef3014e0ac49934081801e12a424984ab029e075c38e82df1e8a423484090852112174c31385991086212c4228847109a1f0440a87af23c2021c845846d08ae17f4843908300b6020418986410e5e423c13b921081031c740eb82a920ea0b9c2e9800f08260a847e5808104be0c3486581530c8215e47ff82b112dd021e3138dbf1b8609cc33a861325c219042f785ed21061cb43938455112a1dac843883710c6021c20b832301d612f4664856b08fd053e0a782bf001e075c232846f0956426c0aad0b9095213c485f414f83ae11bc84384652102003c254827881771ec4841400f83ae02ec15e8ee5001e129c7db84a31f6211b42788fb4801f005c38e81d71dca0a9c05d82bd1f72053c79082bd0e520af416f800f05f23eaa007c63305ce0ba42e68273057a0a8472188450f5e003c7d9805b25c20c4c75b400f88aa18147da800f09ee3ef2007c413001d053e0eb80bb057a11947d8846f1f6a3b9425384f11f6d003e2f1800f08f2196a05dc0bb03ae053c832871d1f5e0b7c23884571e8a420c02c80ed04ce4dec6ea87b0829f075c153871d05d23b9420982a1043e02ea03fc44f00fd02ee0eb871d1f5e3b9415b82bb1e8a03b484582731ae2420c16f85cd006203b41398439092211548429087013618d41fb8eb7029e0554421884b108a015442687cb102a1ebc05d80ef013636fc6e184a7211206740f287eb107a219c20b83230ce612f4240856d15ad0ade0eb8ee5056e0aee2519080856f075c772846f210e129c13cc4f12111075e17d82bb056e0a8c0eb90f505723f4c38e82df054209e48688261094a448c2158f7108da115c89a91290f620e6c40287bf0a5e1842215c45f091644a213cc0a7002e0b9c17482791196129436f4279808a09e403292410856025217cc2f906263c12215c21708550bee15d82b703ae0ae47e984a522460bec21892468563029c15881bb00da075217dc2bb056e075c15c8fd3094a448c60e88450f5e44f413782fa8e7b19dc55f470784de09b47b744d58f46339a23cc7450875075e25581d705720adc38e841305be0a8426a847108c6115c7918fcd1f9e09b460e884323721ec47df82e9043f11e42fe8277043e48c226ac2b9056e) (ReplayFast.packedGroup 6 0x4d7c5408259860e2f0a10fc21f06020c6455b421f95e20bfc6404147828e0dac00980750ed6087c1ae8659094e11c423784a3092209649e393990a8a1df4983877a84b3196432b84590026087c13f836b066a009403a83db04b20e2c2ab8641169a1b9426d92750f0a2d34327836b05d6154c34f93d90d1a0ddc2af856b0d9e2f845eb8bf917fe045c1b046cf8b363a6c4438b0f04762f5226dc4db26ae1dc42aa46418d9e38dc28f804727b2190212cd26d04b216d435b87808a8b1ce42a286e48f132da46068c0505ee2f8a3c2cb6b180e303c8838be48f030f6c2a78341008e0d5239cc73906020c6455a473998fe0bfc57745458a8a0c0418c8ab115524d7c52a45458a8a0bfc39c477b8ef635623bec89f18151dee175877b0eea1df41838bcf17860e5c582477da03229423bdcb6920322c523bacb5f26be2bd2327cbfb181a30148e08b14871719b4303876f19cd0dde1bb8b67063229d21bbc2eb06ee0c64109838b15e90dde1bb935f14dd17963b88555278d0d76009863306d64d446dc80c306ba1794194846f0c9d1796009821f0f461794673464f801e01d4253864f25350d762f1834706ba196a327c00f0c9e4c8c374926d0dc91dce25b82f2843f0fb410f476b828e0dac3b58bad018600bc3ae83f10f464c5a2f2c7a30026098c2f287a307da0cd420692872732096413183db0a561cfc1aa476b87da0b4a3b3d16b0a02458a3b1c2890a91051e23781468ebf09bc36f438b87162d923a9c253085919965b182f717bd104659a87530f75051e2388146866b0054939414787222ecc0a380170ec60cd42f1834706a20b4c319833323c619643d38659012a0124010828b094e24fc20886e50dbe4332208c5e30822096415c4335828e005c5d986510722195c19987630542004c332875f259e0cd419c93c7085a19b422c86068ec72ecc1c887630cb2178c3ac93d923a91d8e0a38bb30ca2195c00b83910666199496784471699051e5d982a107220d3c1a1834d028e194432b875f804a0ccc8f180950092129c1c9c45307ae0e6a0a3cbb307220e4c32b8651028d1d665a782bd0ea70c64454414787222d340a383330c551d2658d8c548e870fb41c84665808e02541a291e282ef080c0bb45c184e21992299c5330b811cf63c68da0864b003c86f42818f320a0214dc325053515569c985548967009425942438b56090a39bc00f277912ee01284ba88f7009423d4321801e0c82175c79505d51cb610492168c9f1e8c32745bf8f2e16fa196c00f06591ca6048808d0e4f009401642af846e0aba38ec20326510de61bc801685cb1624172470f8f2a1d9a07bc40901ed1b2e0c786ca888f111c71a42a385462cba1acc79506b11c261e3934887a718bc1e940c3801e030a009c013244d06fe27881be87371c241cd888c8e13456c8b08501206d1bbe9e482931ad906fe27b81be8dcf2c847c544ad89d212b48ac41258f1a049205dc3fb0175043608681f68d0b1a1498691ea8dbf1b7c73783cd077e2f9a36fcb6d16c22d8a36acc0916262fbc54f8b668da30ae41aa46c78f26357c46346798cf23db2212c0ad053d090635f8240805300a4212448ba506122c95186548cf344e484493cf224d19c608585908c834f241aa460d84da42f223cc47903f9180e3018b2285ef0f1c17b4603963e2ca47e18af68beb09cc1378f488b6716cc58f45e58e2e36e22edc71503f91716091812b005916ce59483cd15ed16a67a283d71ec91666094812100590abe07e82ae8b1f30dc61d8b1f22ee30f20a7c5cb029d154e1aa844b89ae05e21eec6eb07b910662f186b687bb17d4205430d8aee15d45b642b988761ada154c0411f350a962b48b9e84d71ecc24d414f84d61c2206fc5a90b6a1ada03dc5b91601003e150800f01be01ec0a788df07020c3210fc3d91b7106de09893bf26e101ee0a7901700f505260fc864b05e501ee06f846d029e052403d81b70a7246c20a4c2a1043d01ee0a7807b0702237a03dc2a101be053c007807b054a103438e841905520bbc0a4836b26a50aa606f814f054a08f41509221001d0a961508bb3029f037c310838306fa0a8446782b9029e32841b6853d01be182415282a92142257c461437794ce293c530910714b10c361948749176610341868328862338dc2128698861b1b1c918430b97c21c1460442f58f2a1b9a175c7970f1a338214bc5d70bb6487c86341bf87364172070c5110dfd037e07080df05e9052600891df0cf1038683480df81be0dac2a940df837e037a017d323005e4dba06fc55307020a84007814901be154c03d82ef0eba01a41f8825b26463eec007855307de037c150800f00f61d7407081490aa637c4177806904b60fc49918297036e046c4b7421f8b320c3486541bf86fe154a0dbc60306160c3453140df801e037c1f7855281bf154c1c081b70b8a003c18882a1029217140db84431cce037c36e846f236106de06f82a1014e49020d8c5432781037e2a9837f0b8a154c06f800f1e520fbc2a9800f07e205242e285531cce09cc13f870f0b320a844b78603001e0eec08d83d9036202dc2f240df8aa606dc1bb800f0292037c2a981bf03e60b9c2f083ef07b906fe150855300f606dc00782f30832163a0dbc00f01be154c0a48413054206dc8df85e1037e038c17584a50b661e940fe844b043d)) (q (ReplayFast.packedGroup 6 0x3e1431682710c311d0e227926282b7463c3a14135826a056a3d6c7b10f1e0e6c3d684f109e645aa3d8c697073646448cd84f722c51eb68ca84fd22b91e963d2874304e21ea69b2909c8f4b0f5c3b54743a2aa139c8b5462da18242c484b4619a336458c275918a86670ccc31641959f0e3ddc2738f80826b04d40ca84fd0e85065609a819522c1144628885af0c320ee23c7c78f09e213cc892478fa26e13f488e476d8ede1db21d9cb9120da0eca0adce1102b6459c26f918c8d2f44c489d84f7223d0ece1d983b10d2e05f23c5c18d0ac110ae2158cba8ec71d8c1c84781974a15bc5ce470f8c1e1c3a3bdc01127511dd62b485750aee300c607839909dd1db63bb877f08f11dae27e84e521651d9e1c380128ebf42ec1eb91608ea71ddc3bf878308f11d261b780128e87139c8a8469d8d3a4f2226cd06d1a06136239ecc07151a2c4c5eb8c090e73082c39e463787ae3df21d6d2d92542412c275903a853b18dc1d6829d0a551c862bd8b668e0303b49a346e18f2e1b8237fd3c90e4241b2323cf6501da3f3231cc13900e502ae0558638856733f415943cb8c8e47dc03540cd819a031c09c43c988ce4c9a0ebc1d707962bea0ebc3c903ad1bc67de83d71fc51bae0768f7a8b8317ac2e043cb87962c02367ca93150a0f04541468d9e6e140c7c7467f9ef203b47ed467d95022a4c5488a51151a1e34338c20f035d0ebe1d78ace8cd72a145468d131525199e1098209149d08d62ea889304690a4e14990768cab033c02845b99ebe08c203dc5b900f62d241df8b3e812b2e3c04a431386262a42327c13f1c6a4dcc12d46358cce1cb20fac1f503ed18ae00786e88acb15945504617819a00b2308c2df24b5176e2ef86228683018c1a04101820212722ddc20514c11596552853d14a5154e0f4927e89df2db45b38af5072e2d7a1cdc6df171a13bc3078094854b045c2ba82a4812b025464c83c71981094e3588253017502e68d080b909ea19fa05cd1a111d602e20dfc1bf07350a661c58bc507ae0a622a2c5bb0aa513be36f8b8d0c1e2e3a256d25f07ae447c81184e922350ebe57683c115890d7686792b68693138427d9004866b011c0de81b50c2d06460c8852d0a5e2d1a0c8ccaf0a762d02086d0af200e13bc85d41098dfe113c2d740e1a13a42542709092812b2e3c5cb4067884608d2024c1910ac9004e238846f00920e0400940498026009402480450e720084336866b0c21004e232801280cb00b4031c1090219004e0248349081a004c1d7927480270d24237807506d6019c009835d06ed004e23783490092004c19a80e107da12b40228095095212ac1b58067001e0184032806300ea0bcc182877f0ef243341c5862b18ea193c4db81a509b5019e0248045012a01840328067002601d401285450dca0bcc2ed8758895b0124009833501a2038602280e0875f01140d981bb0c2d0d260248045072212ac1a48ed5075d122e24586550a0212b22edc77f1539171e1fa82dc8a9f19d48af41f583ea19c228dcd09162911ae765846b0ecd12c63d185da876b48443d1873f07690d2604a806500c600941c883490961108e021842288d73b2c70484ff233510464378b4c86bb0d74208415587564f6c1a04147851e1d4a070c0c30a9e2eb2024c46f02aa0e040a38049069e0b745d9404982aa0e0402480e0825f4574829850323290386238846b028e0b741dd90a305ae17a40aa825301760e04012845906e201d4112828f003203843c5851b025e04c40998089190e2aec18a8bd48a37146c00c92e3245a1b543678319159d146e00c85390a3616b66b2855f86321a3228dcc1b1e2511ae2af8154809311ac0f080490e710aa601e82a88a1b453c2479166884700ec01f8f9e84a71ddc3b686fe82ab05540a382dd04a510465ec8c0526be2c521d7c5ad0041094e03a800f17660dac94d844304a6098e6138c4f164a027c5514253801e0eba0aac155044b2eb41f6802082ab0d0c009833502aa01242a785ad0e86030a0aac013069a0d3c129836b07da0f6406185c7044a11bc06184430836003c0098075253605549a582630dca1d241d7c3190c1e294c5508643152d0556237833505de1d740aa926d03f216d4315925d02f1089611e82250a19094e22c8335002600941a783bb028e01d45558391176600641fc83fb05ae0a3c238846f0bd238d43d383330822094c3728635025e49f494c42538722104c211825305ce07f41d7851a8b5b0cd400980950a9e1dfc8f144c38b6a19f21bcc1f30eb90656272918882f7173c0bd41478b5a051c1c0845909861a7c37886f70dd61bd435886ad069e0d441bc82d30aae128c0ca44b1804212dc39c4195854218ec2538021127e0a2c0ca870109621904153875f251d12c657e8019001a14e40448b8b025e360c25886c703da3382258cb93159e12c464a44c3828e0e04261846b009211a40f0873980260cd42a78020898711bc26146cf996e2e845aa8a9f19c11a3618b8ace8987130c02381470702004c19a80210a9e11c40f0465b87ae13f485d4641a23a0f5c84344c38b5a117615084a7015f0e6c1eb90090986403a006c019001a02bc29c845c8b5b051c2afc38117650f7637883dc8aa716b432d44db96ce1dd45b5438ba2b60f5c85a436186c22d721bbc7390ef90d865dd8bc105ee2ec21aecd091a8a) (q (ReplayFast.packedGroup 6 0x6740e08351094e4c120e0c38300520b4c146828b082619640ce87a70c66005c12f85dd0c120a8431d861b0aae10ec32e868b15fa005c1a8805106222d340e041b9874a07220cec0290cb209dc1d78383033a0db41c6419d85a6005c0ce828d094e4c148d69357024606e401643af894e0e0c014865905a618cc00b861b0aae0ebc33787a70fde1ef456d853d0392132a1c6c7ef071a0fda1d7c0290cb20b4c00b861b0aae129c1c187a704be0a8431d828b08fa197457e86090f1e070615b864103820eba23ec413099511ae7c784eb1f050fde3f787bd15b619c463243dd8fde1ef456d8c65194219c21dbc63900590e963f785370f790dd634090c504e63d42176cf8101da3f8a014c02907da0bb219cca7506322e8215bc67f19720adc7a442ed895600a41bf80bc856311ec34c818b86ea0bb2099ca7906322e9a095c2b10e1e3ce426d40bd80520dac1be83810cb20e942f080bd17b6301c58b81310a5604ac25393050ed22daa095c115060a4e2205ec3a500520dac1be812b00a202f4710821903164a049ae85e4817b178432c82eb094e0e04150863b060a0ce405e412b874a0b4c014836b06fa0e043288351076e388410c812302561dc42aa84a702650ede08a86590bc20a84253830508fa0eda0adc6d702b50ede08a83dc874b00a41b5837d0702195c32c863b236a11d429484a707ee4c141db83a508d512b66078c070af22daa235c3810542100405e852b180d0ede1be836b236a11d4294823707020a8417580bd076e46d406f86b70a924f64907868b0a4d0ede2948339076e11ac137850e876f12b419cc67d08fa056c0d284ee817b0e0415084010cfa0ce41ed8789076e03b47db80bd1fb90fde014837d06d646d425384750a520e0432c82a1022a0d4428583990a8e0fdc20086c517b61f9c603454787ba0fde2a383f70b520c6466b856f19c116a6576856f15c50fde1fb85750ad20c6466d45478eea1cf2285c50b0ef60952285c115236a129c23a8529046e0b4c13f83810cb20a8431d83db0a161e1420083a5874a15dc2bd8ce28a170f7423e84ad895a142c18c8b55191e1ce4670450b855615dc2ba870f175112b6158870f095a136e56b86630f5112b68f685bf149d11f6186873c87bb0f74200c401084b09cc1378f4a8803183431b43dd8cfa03ec39e86a516321f9c5ee43b789b63c9c7b6433986ee096428d8fe7035e356212cc25917b10b3e269817885370c6417f8c7a850b486c179419584e609bc7a3414799ca330418d8af28267074492b842481c70a6c2004099806e0104796407f82661da2014c07f004200a404c85ff04f901fe248809900520ba42f0827d0cda0a2c3bc877f0cb20b3411482a1094e155c03f86db028e14a422a86f70a8e15040719305258634841db41478cda1e1c1ee81e080ff00a433680990452155c253865705d20a2c3bf86590c660b3c16685e104fa050c03f847d0d360d14245414385424f641a8893f0dbe12b203fc27d028601fc1c841438672050a014c4910051032e06581d2805306540108029094e02641458529032a196416782cd0542051c2f082f323521b7c335815b8b52191c07683d71f5d051e04c82e7046e00a422a84a70cae0a2c20981950cb20b341508285028e15240ad86f70df61e9426b874306a9051e20982290a821e9c1c883650a16051a0adc0990516129c20982cf059a056a142c36f070e05bc0b987a7050a1b420adc5290542152400c86db0dee1bec1b88fe701c64c1408a87430f16056c09981590faa20849c08bd315020c6c5ec40e38dbe1b543e3867880530654014802080ff1f443d6402981320a2c23a81950cb218cc16782cd054201fc2f082f303e607ac0fc80e30cae129c0e886df219a1a5c1a88d7d00a212b400684c70a3a00a203fc413045246d430283710f4e01fc2ab4195813219641c1838506da199422a827d046e152421585090f4e09f411b80fd04be18cc16782290542093432b84a70aae0ae423c844f0e32056e31685d9045e0f5c3f887ab0c321dac0ad8117032a03b40bd4665870a026413e823701fa196411484750c0a1e9c32b84a70aae0ae4265c44f026911f61aa816f0ec506d60da877a8197048c09584c680cb08dc07e822905ce092c1468064818b0314065847c837b1cfc3a286af037901c6389807088fb085c08f806e813312ac3e282d3069a0f841fc83fb0f6e14a431d84a708fa0e0c13e838506da152411b809908571fbc56d87c10f790266245802505420b7c12685570922132c215809888fb11ac23e866b0f120c6c0f6866517dd11f61378273104d026604c87cf212e40e487c8fdd08fa45223e7c3d720111f2e5c686df03da0c6453847c78f8e15dc2ba8b988f8b0d3c16947c19a3a31922afc55f18350926124827c85770bb40f981f905751eee0f981eb03951ede169834d069e1172215c117054a10ac53a831b1741026607d91091fe602648b347b386ea1d723d8c27d0e6735ec23a46d7834e1ccc378452b85d61e443cd8ce480571dc4015428580c614aa08cc76f0231050e36b8369028625320dec2af050906d60de81b503ed18de31b8f4c8f532af454688b115d51e3e04a86978f1e1a5a04ac07b0a7602523b5cfe309ce3f622ecc2830bb2173c8b546199f0a18649d591408c5b18b43b587a88f4b1ec43d281948f63) (ReplayFast.packedGroup 6 0x4acc017873f0bc610340f080250a9219340618478850f07845d981e101860a1c20d81e10a8a0dfc20c802e850f0b0c0f0932308de0ae41a683d906d60144143825b003600746dc87b285731034959802f0bc60ae2161c1e117590afe1bf8bb2854b0c343908c0880df022c037412b8c1a3e4208bc11702550a761c080208527137c80242639f1203b47f5422784de09cc79641bf8f3614ca089c535022506f629481be82ab089c0de40ad815a0552128c0250ee506e603481b884871c7c1494229881a12c2100c3df0b4907ae012824283d30db43a441e584520afa09bc137088907463c68724831308ac3644135806e0792095c2a50f01046632f8661112100ae25584a30312103401784a7004a04ac32987a3023200ac258841d03fa07a422d871124fe134c09a412b818200bc00981e1031204ac991832906d6170c2f08073801e01ca0c4c0c1087504ae0f080c11766086495a8771094e46a40c4812a80e72d740398bbe83134c1c0e881891b7106be2ee82c28183078425584a30922129c12f802f001e1ba434b838b0cb63f6c8a39095034e026c060415b8ebe233c3528c3d1e1e315a091c0d1093902f6169859a813f46d42f04073975e2eec581856b035d00be128801300e6103401785290c760094253846108aa11b425580bd06d6027c32987a3005604643ab841d08b608040f58607046e003c221812302b604541fb831904c5056e1aa829d02571d745d64123975e2eec68e8b02813f0dac00783490bc21004091823708860bac095815b013d0d265d7867d17762d745df8b03040a06be3cb81ae817b12ac236846104a2004c05e433987b60dda128c37d00e504ce535831916ed048e09982eb06720b4c2cd870f15fe06bc5c3409f98a62ca4553809f185501ce21d84ab08da11bc23084a70a9200bc57e8529004a00341b6827d046e01cc1aa8855022a093400783f7075e048c3268653023210b41dc844f07ae05442bb8571189505463758fdc82472bf41fb8603119e06dc04bcc270636307a039c36d001a0d14039864d0ca6122c1288d6c80e708dc07e85490f4e122c28b869d0bfe0d22017c4ab012e15240f0815106d6086401284a708de11549ab930703a646a48d68da507a6048c00d80730da604646dc802f04ad05461be80968247129c22a8399235a0f9c2934097887612ac04b40c180761aca04bc36d04be07842a48509033614a401284a708c211bc22a846d26ae074c13e8115024608dc42a824b07a600b41008097001e05441fb844f07aa0f5c11787f10ff21eac3e480c11e4a3f549d58fde889f113c07686f11f6213f47db444f9e963d4427e8f46887707845d943f794a62a5c0db8aa487cf49ec2a287a30a250f4e29a81d084a308dc128824d08550ebe5b98b77063629aa1c9c0c3050e21521c6c8cf0aca14ec58f831b16490da627b92dc86bf18cc3e692e686930a740fe43379542313c18d8c3685a7083c33342cd860e2b0a15dc08f09810ade3b7875285631a945554299842647d2141c7950cf509561a490b309c6403a10fc31b1f1907d618d8b6283db07b462c8c0c83c3128c00641b985ce09520c5c24b098d0596263825c8173041c2ae400d801a11c405c41518bb20a0c84e85cb2131032e28c851703e902e605c800d0196050e1bf801281970df405cc0cb0c5e003432c80b9028619bc17980de828702e4010800d019602e423781e102a102e632b80cb004a12dc10f86ad001a06e40b686570196009425b821f0d22023c3478093011619b432c8175094e1d2412d82bb059a05943c3818b0226063c0a180b90dc9087e00681b902ea129c0b683368317009401685b1031506e632b80cb001a009425b82b1002609d410f84a703721a3c356846f05422d341a882988373129c065800d002609d415b80910cae009425b82a108de02bc09182d28197003423780cb094e195c006865905e60d7c0dc837f0f4e4f6415c805d234207220dcc35f001a0bcc32b865900260df43d382b9082606e21afc0cb08b90cde15080ae819712ac253800d0cb205b4009808d008e0e141b6837d069a0cdc065838c866f0d44188cc3302690bce1c2876685a71de43bf834523f90ade0488729051a062a158c4590019087e04882b10d320a3439441c18b1a4da20cec21f179e30341838a9280533bc45dc400d895600a4236800d070200a40068659033a487491884c30bf617e4253849105420dfc1f6836b0382202c5a6841124fe07c40f483e70ac5070618282b70cf906761be800d805211b40e083870052070437a800d069a1172006c0290bba19640ce81c105e61bd43288337004a16bc1af82d30dda0a84010828d094e1a5c9ab8311001a202c15b86ce866f0b4c15083370516008219bc0250f96190437a88c10d2e00341a285110b090bce0e080290dea067415084a705e60d3405742f3846e03f41e982270dda1be437a82d30bfe042409a41c1805206742ee8c29243a070401081ff85e61a5496441c1833a00a491885dd0bf230a490e8391004205241b48345066e01442aa419d833a0d3c01486210cb20674166802904ee1774150838307f20d341a181c1004a186c2ab87a70372054422781788383014423d82bb0316133c2688b4d0b0a0e4a0cec0290c4207040ce82d30c66196401480170bba186c2ab868b0c361e9c0dc81fe8383))))) (q (q (q (ReplayFast.packedGroup 6 0x1b41278062803717541b440118022006c03740c5824e4eec09d9245042e0fe406281ca88f704542b380f288d31ad435784ba856718ec159446781861d7442a4251849a0942228c65925bd0d0607688e280e301c413e403b80760d020a2c03b0289040601d8100815700ec0554233807608ca031c03b00c5032e01d80ca836b00ec0da40818076020219ac03b0669042601d8108800b00ec00244458076119a209c03b1bfd103e01d886a85c300ec170410b8076042a0fec03b03f907de01d81f6881b097c04f43a780760e9a1fac03b036617140dd800487cf130c9db42238076088a1f1c5790412236c90a823e879f380c1e74251a6b209421d8c20d26250eae360835723960bd21abc20318410cb671f93770501070636081c0856722143f0888310520acc11f42f18d5e1ad421642b98076085c366418b831615520f7c57903dd0ace96592e884d33f0479d422387560bc40c441fb8a86135a0f9c4f709f208c20e4c25f0bc2004c14381c91aa207cc38d84f9176907ce23285e083931784232825f0bc209a413782871ff6072412f85e11aa2004a0e4c4f90e35027604e90230392118c81541c9813a408c0e484a51f3907260e48f31005640b42e4800f013a408c018848d088a409a0e4c09d08ca408a04ec09d1ffd03f62e988090445027607e902b013a3cc4015902d0cea1cec22c902481fb02742388f30813b125c7ff409b85160ec40f983f48077026c04e803b01fa08dc0fd8783082610341f3827d08a211a42928adb039214bc557409d8076118c209840d0042442c07e409b88c600ea02ec6c106ad00ee01d82b905660eba006c00d05b900ee1a682b903c20ae404e80b1081e104c16b8e0d069e0a5c04e80b1096a01746aa847b08fa03f402e832d0fea47843f8884d08261034314800f0136189c01d848507c6397a23ecd8f0a063b4208ec0f9023911ee78d85031b5911e65ca831514ed11ae28a93e485b309fc16c445d8a62251a22dc4a922c5113e22a9118888b19d40768684880b07fc1c842a9855211141808ab1080a2aa2222cabf080a2ba2154c29b05fe0c64154443b89520b5a158c1db110a1f8490642a99796101462e4299856207b20eac2b303a9009e2ba8026822710c415440c1822603020adc20902b5085610a8298826f04dc9c044118a52104221bd29708d50f2615983c883af075c2d944278af2109646d83c3220e221431d827f0fc21cc416b441d81620bf2013c20f0a72009a1ecc25f00250a4e10b8596846308c481f900f001e32e4807826d04de1092118c46304620a4c2528fa88527418420e86750b9203b4018800f0d0a0a4a1b4c05b07b108c62328f3e838f09c402d803506d208c490293cf038e082c3f887951d1a4e1a212cf3f08e2418220ec4a320c50a4e246904484f310bc13c4145805a001421781450525106e12c8a8088332e5410f8a7284f709ec00942b3894a017420c80b10565106612f83e788260f9a0e7ce15053d031601280c4830f085c01281cf03a649140528187008a13020e2c1c51789100621b805087ef4eec01280cc8683096c2da834087eb4c6446843e7881a00821f2c0b105b90f8e2a58dd084671db428f400b801601dc11943df84ea004a1ecc00f04da48121eac1e91bad0f4e2d18736838f173c13881c71ae901362e781c700990f0e38283c71a9d0ee617382d4876b47b429e8c4687131dbc1c443af83c20b721ccc65901a21a1a167c86f059d0e2e2ea85b8807700ec645838a85271494290876f0eee158c2c841c5838a13e414941c5a126138c8004101838a0402099c3af02660df45ae439387261e6c7634393980a1e5460342a988460aa21c6c3f509a90e2e01d823086d300d45c140e58b06074a030c06101c90d865608ad515e619dc53343498f2e19c2015c4a300550cee593854886533d340a9900a864319d4190414f8066053a186c51d0c021a4c36c42ef8ee21de43aa40e1884e0da407042eb89c23dda161d1630cea4592157c33b0d950a5e14b9224815b12340564279856e149a0d7c54f22b9065600682d682571094095418f8bea1b9a056cfef217a466405f918080c707dc03180ac82270f0c08940c1878603041058ace82b7080c2dd40c18786044c5a14073a4463d1c1308f54805f065477f402b80e60784061800f005600bc048827501260df41c2885507260bbc2aa818f067626846b485e3071a056a039c46f005f00bc039802b0d5e1cfc3a285e3004a19340d7842d055e09f2039c02b07060e14060834d005e03043a88073015f003c0574073818207842a4846d04fa08dc07e87510186122c28b8278805f07842a2802b070a10640f084a700560e141c1837d01820d3401781bd001e056a017c02b07060e1406081e10a520eec1c2838306da0df401783e3001e0b0c2c7831b00e500be1dd800f0586163c18d802e8587003c4678c39184e16f4592411384260f92069c025005a044c06942b9881a104c42a402b80560e0421d428782da004a04fc175002501ce54c8aa115362a9c4068aa4805f29ac54b8aa7154a26e4529402b88760dfc0f0802b07de0f641f8836b002600bc31d8329013e0c14007836080570dfc0f0802b050e12ac253802f00260dac1a8809f00e50a1e20683b50651027e04f847480e7074c039402b86fe00aa017c4ab03c22ecc14383f10f46) (ReplayFast.packedGroup 6 0x70c226805b0062012c61981cd9cf20d2c71d81a303b9070e03780310386005c1fa40c38ac24eba037c001006201b62528e6c80070b24001403d89523aaa001c031095200f2000c00100da000c168406d800201b403784390062016c2c6858b008a08640e68edf1b521a3c9318107004a38d4001831f087e10f470b80530bd600b412d825d014e024c3d98421018507366428003839a01b401884a90926000a10cc1cd00da00c410c817d89fe05f210cc4f9039b000409d8e8b04323212000c13b0002077442d884f039900060188493095201b400080038006093c75e400390a221742c685890006167c23f424f89e23b0a000c031092616342c4858b049e10fc21e8009000216742198843109a12042388d0e83b30fc491e406d827601b40ec8d05049e0866428885d03bb00c4255849308fa3a420ecc06d027600c425584931d2239cc9cd885b109e32142398e8a80db01b442887ab10ba210c60e81cb1bda4e6c60e8dd3034f124c018413b894a00c2037c031094a04ec018806f034e13a40ec41ad895200c2037c1dd027639fc0d6806f10d2213c127846f1a0906b60d6805a83bb04ec01884dd094a07662548e84839b32142208e8a835b0d2c71d41a7806206862528d868277137c01884e5027605f62548eec82771394276813b00de21a4427806c827700c409d84a900b60d2c722413b806212a46d1406d88de11b4168403d89f213c46d140318276129c247803d059200c4036858d0b0e125456b80b707ae05f40d084f91bb90686164803100da36446d785d3090d05f62c3858d198a150c5a5811b1aed04ee09d803d00da16342c38b9b016e2b5a09dc06d006204ec01e82c9086216342c38b9b187e0fb46c181a1034e368a09dc58d0b0e332409d8ad6807b161c2c68589198e0b240be848f09223314018805b035a07346d184e509e2365c6ce84cd08d6363401e846d1b5107362c3858d0b12331c662803100b613fc27c84ed1db63bb4266846b1d5611b401e8f00835b0b240188daf09fe3c1a0bec5890b0e1634663818d059200c4218805b0d3e1d940ec8581199615fc25a81d3039a18ec1dd82190d8e329a044c5870b1a016c347869f0eca07740ec8761031a05f45cd80891939068e40c806e81130f1c0d6403d80da00c401e8368806301b41648031011216342c48587198e063456b857f039a332410c813b8636329a044cd870b1a161c5cd805b0342068c2c685871d0a39443a78ccb094e3a446648ad7066a0c6c61f83ed194d00c616480310276159c70581d300b611342308cc50bce148404483fd27b104ee16484a1027508ce119887d1a9504ee018819b00da368c6f18039094612347838ec3058e4e348e88cf8806301b42c684a3091a12842418031090a12540d18f0702763b0a24ac58d0b0e2e6a242c483091a36449c6885b109e093c2268d8c8907120c2328cf0890712842328d1909ea118468a4441849e11c468242d1990a093c68f406d80da34bc164c35100b501be34480ff05a101b6164806f00da35842418d4d088213fc6a344418b1a119467684a3091a11046b78d5310a221749cd448388aa0b260368d6109ea356a036c06d0942351a036c04109f2356c036806f88da359a036c5cd094e123c6b7806d1aa5016e24182c900b601bc25084611ac213cc6ad4483894a0b2602d81cb00de120c24282c91a8e3a4474285011b0e371c24a87f124020d347284495909a124c23ed39b1ce50b262428483039601bc27e82c908fa3c1c6f184950fe21eac12784551d551256900834d1cc112162428d0509063a1403784f308de39fa242c48300de13f423e846f1a31028605480a70141120e02d81cb00de12a42478d6f1a8e354c313939b109a22942818d2f00b634d402d81cb1ade01bc9d3834d1a850c7e2c6858b063d0cd631f80b715d1016e0e5848500b61184236845508de3a447368e8b02be341202dc485039601bc02d8ef71d22113423184651d623c446918c850b961b743d5889b0b4209c46f6405b890a16342c583350916125423184651d5e347c02d843f10a22174241848d1d911256245858d0b1639b474584711a0a016c21f88570ff64b1c6e3448b889a115c7454335890a01bc2458335089a116468284f31d0a123c0188e730b1a04ea19ac06f090a122c19a8e6d00de13cc2508eaa866b122c36e85d10b1a162c2c38c850be2215c42988510f561fec43c885d113614fc241861509f613cc0a5825f092a11946c38e85066a49d224ac60908ea476c6e984951bc5122e73f844d08ca3a940af8d14890b122c242436986d248ca245c48b00de175c24381cb092e3b3427e848f1e0d125e2eb8487007a48cc42187ab190a3a7424784fd1d551216245803d03961214236846f1d5e3c4468f923323e2093a242c06f0bae121c242448b80de175c243845500de121627b847d091e3af2050ce25014239ca23ec4f727650da68f88c84859313f42818da280df01bc78e81cb8b1a161c00781e1187d04ee007870080df37cc09d81cb1d2e01bc75a82c9049d01be0378d7303963a5c09d861d04e2115c78b424f8b1a162c9c141cb839612946b941cb827612340828ed2827734a409d84711e2d04ee09d84651d2d04ee67a939500df01bc2528e9680df01bc2498ed280df16342c4862708fe21344218c1c80db10cc42c939a80c7)) (q (ReplayFast.packedGroup 6 0x20a7d0c7029e11948b6414f829e05b40ba8880829f11941ef90ed22da09ec97b919c826f04c400f828107624dc40a7894281ff4ccc2db80ff026d02de2bc8635016e08fa083c28d088a041a0eec25f0061035606a841d0f75061e11e833282af034406040b988da09f2049c43703b9008e01180b8800b061c1fc8005012600c2008c47122d500160128157042e0044002829282af023c200808f07ed044e298936125161172008c025002100e6089803880d31e740ab4043808601a203cc20d18ed002e03c800a8197032c1d341f9980e07f40fc8b6b0432303c256822717ca2fcc6058a910e0a05fc1e392ab1c5602c431d910707da0b62113c77d07b62fca10cc219001e2efc19c8aaa8433302c10c8313177d086655581f916d615dc5f28c0b15224ae444287e10cb205fc1bf8b17241a02c42e341fda4d62efa0d5c79f1e72046c2bb8209203203b40d541f998162a4499e8aab03ef0fcc0edc0d1075d06ae44388850fb21f840ac81db0355079e2bb8769056216520f2c383006107767bc82eb1f01006e12f801a83a32bf40f681cd03a2075e5b18b6903a70c6c53441d18af61c220e6ca8317be0c6c5f1404f8182013c025834d0019072e0fc85ee83870df401841bb8646220481e84fb22d906b60b1816b03ed00e62118fb1007240020d3cc0517e23c2c78a40c180620df404bc031012e0e144674097801e069c0d6803107060db406081b30a7a025c1a483bb0b7a30e46178d1d26be221c11b80750745025e0078097152d06ce00790a5164906b60078336834f1e643ca8c3883470acc39641a181560b6a0c8d03d058a40020bec21500be2e4a04cc4a9015d01060218098807f010401f8db682af1e643c98ce481d70b7401840a7807e0b149f04005824e0012044c191169e0c6c15e407783ae329403d405b8cea0f4c309403197660e045d9836b02ae003c0188a7d177605f49a18887117e208c44788830426110c3ca8bad05be2ebc20486c1057e2c0c13291bd26be4dc471f81310ce6182c03b80eb048e4e2402d80a70112200c1ce826a82fb003c0188bbb0a6e110a018c15708862ecc007831915420c64007836b152e0dfc0184157801e2ef45d9800f02ae04cc551817d0702003c62a837f06d62c94613807d0d8204c46678c4e82fb00740078c5707022de20abc00f02ae0afc5924157801e2a8c5d9838100fa110c0078c4f0f2e4062016c11b0aee00b20a2d1b50aa104ee113826882731d043a381fc823f1b0468d8131047220aa083c1e105b503de007834081a7401c28190ba80d300d4942406380d2018a00dd1b100363ed47a490952172427c0768ebe803732e47bc915f0cfe006c89f40cd843e41ba063cbb30042021e14582d480df456c65c90b4807b0b7c0ab84b6803b00741cc923b176500760638399003a01bc066401d807a00743a6874b06a2021a063c03d003a1d2c3a691a9018e0e64066d23b08cd031e01e801d0e9a1d2c0e9834b003a00f42f1874d0e7e1d141cc8025144e0d7c06381fd0d5e12da063c6330bc61dfc345825103c901be01e801d00de0ab2000c0012451030e00081d08153000421a40a7800203da052c001272d028600087b4811300043f5406d8002236202dc0011129007601e839900b60ff42c1923b01120d4404380a10b0600f41a8800f003a01b41eb80a39de642fa036c05b073200f4007923b01121c8c12f858307fa01b41a8808704ee09d400e84671c0618945bd8649115622b442487fb045e30942ad8f2c803b09d413b83fd0b0600f41a88087001e48ec1cc8383011201b402d825f004a007423380a7275a092c30b401d96f60ff401e83511c461ac41a383990dd20054011801d01a6028c84d915f1efe45a4117854908aa1fc428493872289028e1fe803d06a2021c1cc923b01460f3c23340a396f600f439186250912192499788a5115a14243d587fb045e3d1c84c90952756115484840a192e62152044c03d00df0d1c513406d894a016e2c183fd1dc200f6015831c80631e5c529820f026200c48f98aa7247630b40994031826214f41078a9b006200f43ec88bf02b21404140403d953614f444383fe806304c429e8f15255a0e541dd8887022a208c45f832c805b1e6c78c8768800b03349dd4003801e1a82000c00508ae00046e68001006200f40008031000a1294736804300063a940e58eb100b61bcc0168ea10d1e069c9db8e9d0e4613fc1e88d8d058a0d4c72a402d800200c425284e51cd900160008031000a01b400080051d5e00b47188dcc800b001422a800300b601bc1a88d9c80df000c0be8030805b000c000806f005a3452037c003000211bc22c8ea4805b11546854003800613e4000803100da001609d84591a0a122c0ee885f0ff637846e340038062000c0d08003006200140dd802d02d63be2016c03103ce012c01281ad00de00b408380a30932030a037c06f089a01bc02d80a30d1e11249314005800601bc01880c7004a028404481b3000a047a044c003018e0094018804b0a52028409c806f00b60f2415081ad014a371c051849303ba12ac3479263273a041c739884d1d22051445285d50112470a052c5291afe016a051c1cd00b50286018805b014602a4052840f06964ce40e184af014239e40d18e3a838716342c4858b0ac2330a063c0310386031c77c41c380de) (ReplayFast.packedGroup 6 0x940d04023804a008a0f9c025076d07c601282b883d3009413c41d9804a0ada0dec0250ab904260128108836b009420541b1804a2a720c9c025085d0636012842c830f1a9438e4007830e3d9400384a31ee1001e0c681550b92061c7b281931e46003c33a8f45000e1fd48f091eb091a3d9a0cbc00f0cea10a20c9c4a51eca061e7a2818d030e33f20c6c46d1ed6118c7b2801709ee3dca0c3c15504de3d12054c4090151057e0af84a32119057e2328f4508c605542528faf089a057c841415582aa02c4015913d2116061c89082dd0062097c30e4187891a44ac0aa84651ede00ac89e8105211505567e884a5224212a489c815509fe02720aac00f211632e412f82870e0d04f6330880e821b0fec23481550771040e1df802b05ae335413f83a081ff095408640d381a6019c13680ff1f023ccc27d8f7881a7034c2068067020609bc097c12f03e61f0a081c13d03e6040c875413d827a040c80a413da1ba040e2fe83d481a7098406940ff83e61a32069c067081a099c413406780ce034c84a40e589ea13cc11840df89f6431a05ec5c902060e2a022c675004d00e694993452571004605e85290056088401c81e900221bfc9e4834302221a9c225906d032e064c1d98243008900e60de84a90071019e0f9900109f6427201cc1bd091e00ac05e82dd077614a40dd81f3007213ec8dd8f9f1e6604148194039a13a3f8c8a781051f01004605e8355077600ac29481bb03e606f414b800f01be0b2c01c848f00ce13ec84e914f0c4e08d433a801080cf123c00791bb00ce1fd48f0903324a611c481d40df817a00ac21d81bc808b08ac0158045108210bc54e8223056e05c413d85e8817b003c018838507061ba2024c585091e012204acfdf0cea3f8203dc209031901be0fe8c5f059a07f464b401786a201bc00b846d08e2491404a813d0dea177c24f838306fe01ea04ac01708da11c437a85df093e086c1c1836f00f730a4202802080df005c23684712591006e015938a802f030423180950c3600ac1a783af00f6006c37a846d0bbe0df41b6825f0542005c254849300de0f745e6842d05e21a3c35c8116812b1bd42ef86230bf617e4236802b069e100c1d78017012a033c54e40958dea02541c8801308da177c03d869f0c12127c40581f90d5622f44148821118621d44458393004e30a41a7802b05aa09fc00d80bd151a2d9c5fc8bd7060e03fc5e492e9071a302204ac6f508da177c34f849f047a30a41a780170036111c1b58afd068e061c0a480e480f701ec1a385df069e025430d837d0dea11b406f88b515a5037e00b842d0d1e1a2c19781f10a462d3204ac54d00f61bd42ed85f9012a3b9c06f41ad875e00c204ac34f0dea0e4411e8094834f299c576853d15e501ee37a807b036201ec1be834f0dea025600b85df169a0adc1f382f10d5e06b203dc07b06a20d3c00d86f50bbe09ec0da81a727b2025404e815309c63da20dac34f0dea00ac0ec862a80f701ec0da81b3069e00ac5e68ada83b32f341d241b580f61bd40d8c37d047901ee37a807b06fa1d641be846d069e1bd41f3801705e2154c91c41ad8bf617dc114841080f70d441a7801b0dea01ec0d3c34f002e1bd423682f10c3617ec1c78b4c80f7177c9ec807b013a1f7c0d983af09ea138c257912c833300ac85140e58fde1ef474d8aae8037118c22b847102ae0d3c00b83510dea00ac23685df01ca037c9ec82330bb62d3400d416d869e0eba01fc03f200104061fd861f0bba1d6c0d385ab0bfa0e6416e82d50806386c173857d0c963a7c1aa8101024206640d64101836a040412d836b02d9069e1f485dd27161d6a055c44501560b5a0d1c1e10e5506360d182f6830700ac16b40f38e2a0762075c3e911a102de09381b0815304c40544027818203ac05b8b1503062f6401381f9072e3012013c0f307022fc407580b7162a2a3c10588c7107a222c0138c04830703cc07580b7180a3c4c2ba836b1e2a2fc2079c0eb034e2fc41e08be3031a2da4079802103c2060a0d3c0eb151e02dc58a820b070207e41b58bd923e630120c6c0eb016e2c540c683cd17e20dac5ec89b9070207e20c6c0eb016e2c546208c0481e703ac05b8b1500620fb41fc83e117e22da45f18793023615ec07940eb81d62fc4606801d16d202dc58a8a8f180a3c4c0d540eb870207e4606801d16d230142bb80b7162a046c1ca813106d62f6205bcc0501d630042b48a8f04260dfc5f880b7181a0e1c0fc88e50a6e1a9444388bf05020dbc5ec40b7816e080a075c0b716d20634075857f1b8903ae05b8b6907f200c205bca8f1326263c10281a717f60e1c0fc852d04322f8c602857711ca22143f080b7181a0dfc5f88ceb006202c41fd865901d508660d38bfb070e07e435f8a8f040a08646068b89180908661bf800f044e2ef20d3cc05034e14dc1c381f8834f08640d38c0c844f038c01041a786fe30140078bbd07f615dc0cd8659018e069a10ccc0504321cb4447883f06fe0d6c5f84219980a1e442bb8a8f040a264c4c7853703f20cac1de8bf708720364707800f25ea19a45de8be317960f841b8828b0d3a026a101c01d16d106a63c68203056a14f40d441a183c2022c0b481610b3211140d040cd819a106210bc2c105c64e3c81d40cd819a2ff20fed1a718c20c0c563416d82d60872000c17f0e0a))) (q (q (ReplayFast.packedGroup 6 0x15d409380b7027e01d4047808b03e203541dd845e81bb017400e8b9481b301745ca801d197a32b435f8cb715a2084c5c48cbe80bb32f465080c1196e00e406c805d01b9039e2be845081bb32b406c857715a214dc1558887117e084c084815d0d3e32fc2288ad10a6e0aac44388bf02ba32fc439836f191203742be8cb281b32b449958b4480bb150c65e8cb715a214dc1558887117e084c060802b00720dbc644826523e601743048cbf0d3e0fec1c48fe5236a1b92052c727099a06f201ccbef007202942ba8bf4814b00e4749857707322d8a01cc03916c602941dd81db1d2500e60138a852572221c43680a5077600ac10981250f2a066c07386df01d22fb438a857d17d24c3c3ad853701b2198c01c8e0f0d3e1abc23b84391a1a1aa47f284bf1616046c28340e9804e2a1495c888310f6039c5ef8bb7097e1c342038213024a1e545f4853711ba03643318e0f05ca34fc5f5843901d1039e05283bb00563a4c09e82d48143039c050814d01ea0f12052ce93014a00ac542812505aa04f45ef817d003a2fd4382859282fb3a4c052802b05aa04f45ef8027150a2d8c0bf8577255602c41d7413d9d260a2c01040a587c2009c5428213024a260c5ef83fb07f22fd45b183c311b6220c44287e111720c1c0524139896604e2052c5790c7a0294883813d07c5057e7bf84a11f25049603c81f8823f31bc596831906922f1c1b68c5a81c7044c532818714b604945338a6102fa293c0078a5307f616fc44188290056047c52f8a6302be29640718b7e82bf0efc966827f05a904960be8a4f14b60f3408f8a5f0e06299457e815f0d4a04920c3c17d149e298c0898a6114ca16fc29b888706fa22fc528815906d6295a0afc11f14be05f4527856d14c1047e0af811f030e2b6a0cec8db110a22e43f08883105215e438283c7073e25d49248327022a1a7c1f68354830f047c52a8a6306020df4528411f830e299c38a857d18fa296c015811f14ca29840be8a4f0aee16fc44287e10d461b0c3228a58830f29840be82d3149e1a8c2138a5882fb003c0d18a5282bf003c529415d8d7e14b41bd413d8d7a1aec40740a590521e6c11f8705073e390405283c7220e0d649248683027900b63cd90ab00590566360860f05e901666e08059083d04be09786750375051e0148cbf028e2d6c6488ca5171a16f2095c02f09fe04aa0a7c31b004d05260eb814188f20c6418b8a72826f2b6c3de81b718c904d61628735079504c60ec81b0825b004c003411f8d621e847a04113870a01e2084c7970225026629c8098820300ac5b740eb8e2e03aa011c5df0201005600a8022820707940d940f980f22aaa05dc14f1f31027e29c81aa813308240f3406380f20a6202fc24b00c5010602f8215008205f2049c15f2101008605d809f012601e401083770132004c07c830105fe07245748a63046e0dac0178abf04ae396408f85eb026903e604c851b044a00846ac807906ee0dac1a4841a817708940108079047a0ddc05d80170056024c018836b06fe0b54201829f0402067407c830105fe2ba453b8a6303522afa07cc02b0042005c03c823d044a00c416a8403053e08040ce837f06d60ddc05d8093004e356428d841b060e06a453440bb806208940ed409f844a00c401584a505b9024e049809f05362ac204fc07906ee024c04c809f06322ccc05d82a8813f024c03c83771566026452a809f155202ee1b58020813f183c32182671a3902661bf802081272f2453f822500f207e4010837f0a360d241b5825880ff1e340c34079853a00c4015872b006201fc0b6807f00f20e0404f8103005600c40498387194a0b5c069801904fe03e2049c07f005642b4018407f80f2027c081807f01260d3c04c409387020e1c00c803100560bcc04f81030db60b5404e800711820a3c0a98017036a421c2e0815480ff00c40158ca506e201e41c0809f02060eec3e587a10d62094c05d838905de1564388814900fe0b3a03cc381013e040c0278287070e0d4400c8c33025a024c070814104da01e203fd1b50bf607ac14281090ffd01e60138079026201fc6b2409f805600c43958381013e009c03c83870032009c08d85411aca06fc098409f813e1bf4081802b0062329409b834d001a00cc25492ff0f9504de37e8103013e04dc0178503027504de37e86f706e9040e231810281f303e40134103870e0e042308031005632940098103094a00ac0c7803105ba0d3c1a6837509f604ea081c0310056094c0f68027039a12948518afd00f2040c2138bee82632fac18d8a888233359460240f983a2046c03c408381062b2c18b8adc81070c5418c8cac80f307d4534406d8ef64d4a019c00704e60552002c205158224a4579892507762b54002836114ce01e441d81a7104638fc3ec8131041a1e6446286c1081205640ae90a10dc604dc07c8059066200cc2f985cb0d06020c3dc88170232224424d870b00d900165768af315aa1e6410288c510ee2b0436083bb000a14a42a18f150dc62b8427385b6800b2bb4579853715aa2bb45798205111e0eec78a856715da0d3400285bf14f508161dd883f040a2b542648aec840b0fb40078aa6817b09c46ba93030179010e17384ba8083084453a403f8082010c01f42039586325c7038c9283fb2e1c5ca8aff0cee2e9a012c0250575012601280488343) (ReplayFast.packedGroup 6 0x31c041403d818200f41a3802b01160db41a28ca5010500f6236803b807a009c01d802b068a0d1c097403b807a00640a5800f01160d0c016801b007e085c3fc87bf00560dbc1a3817300620b54652804305ce4f2401d8053010a4aea021c03d00320d1c016836f0056003c00d82170fe246e404582df194a4f24046403d81160d0c016827d00560d1c12685e900860cf40c6803d052a0de497d404386fa025c0168345068e022c124802b0bd209f4125824d0686100c16a863100860cfc32a81648123044426c8e1f2791023680983ad1b824aea045c08b004100761b783630039022e0158347068a0d0c1b6837d0116023442a82d50c36187c3778178811b00b43d8408b88da0e141be836d070600b413e82370855020e9e4817880ff435c28090dc80df3f8c2808fdc80c700b47998f81009314047bd404785ba0302016c02d03ca012401681690242058401580ab004900b6016801906fa025c0f0872b0092006c0238351069a0ebc232804d89520c42024c02b00920e0c01682f306fe003c0fc802702ea11c467e846508b2013429b85ac80930304232804880c32b6c63287bd019a26e40144049805a0064048808d08de003c238837d04ea0bcc015872b19fa11640268049019212a456981eb011202940988e01239a045c1614049805a11c4237802b0032003c67e8459009a0df4395827505e60ebc16b90ad02da0f84024828d15a501262f482d7075e087422c802d00320244046846f0e5201240f581310111012603083a91c1a042c024404da2ba40dc89f81af0099017602087ef00520334212806e8093012425a402d80c609fc12f805d007200b40ee8021062a0c5c1458079805642b40cc80b680c71194016819503b901761bf83d8805b11c40e4825f0026022c143846f04de116432781430106097c07c86bf007200c425480d10abe0504020853120a620c48c8401d8392006602e836b00ba0e0400c81f9005a007402e83ed03ee030a016c02d003a0174007813307de006402e800f00f20e040318bae80f30dac02e4063869207e200ec01d03360a9400e80631812009c03c8be700fe0eec0bf879b001e00ac05091cf01620b745e040a18236006203fc01d00c6003c5e0819b00ba0a941f6801d00c601e45f3817f080e009c5498c090f3626644cd80191fce4ae49558373110602cc05a80a1025901e600e8063001e2f0402e83db0041018e01880191fce017400e802700f200840fc83db00c606741cb836b17a1018e010807903f20f6c5f0817f06160f1c03f405d80c600e400e8027011e16b402e866a805b003c5dd401d803a00b401c8019004e074c01c800f0056009c08c831b14fa0fec95480c7039900b600c8fe700560fc4062838106d60c141c981f9018600b45468bff17ae003c0c0811b036e05dc5dd80a9046e1a7c06b82ef071a027a016c38103f20dac0138349005a2a02061cb6706922d7a00ccb13004e006406d8af5001e2c0c06a83db1612030c0ce8b19080e03740fc802b018a0dac5888b070e1a1b041728b0c81b700640fb80da81bb0e0400c40db801e2c0a06cc3fb25be11ec1aa409f8042036406d80d9013e035406e8c7081b3027c06a8c6a813f03640738113013e2cc2073c1130296039c04fc09f01d1039e20a87ee81bb00841c280dc81b70e1406d40dd81b2027e04f80e701aa31b406e83fb023d027e073841515b60c6c00e809f170103a606a80db0051039e55a80db156e14dc00e8a6d04122acc3ca8021001e2a541fd836d155216fc443823b0706038a06dc0db01ce003c54a40e781b62ad406a8aad01b2038c29e8fc3034629b206ec00f1825036e06d802b01aa1cac42a40db81b6035410f8b8081b70354109802110aa1ef42bc842500de0f841b68c6506922b6c06cc383004103561be8020818b15f407940c38426083c07140b98c4201e205bca77158e2bc46c28ad0813303b4071401b8036025c0e1801b803600ac1f682d501320084147837f08da040402781571866100c252838106a217a422a81e90a9102661be801b88de00ac1a682dd02ae026416a816f003602dc173824b043a075205bc0b90131007e0718b3706362ce200dc16f00560d3416e815715fa02641c2836d06a214a408a87bd15b604dc63280cd046e0d5c13e87db0c12006c46183ab08a2428400f878d197d026601c808f005614a41a8834d05ba055c0a484a908a207b43358fc30abd023e18a814e80eb01d401c407d81820a2c5c64075829203e40f68e290031018e0d1803080bb03e429e8018807301e402e855f0071017602e8039001e018c07c860f06320ed454d86a515aa0074539809901621b0a031c0f9003201f403185750aee2b5400e8a7280c7017456486630a6e003c54d890b121e00e4307879b0522221c441888910da22fc430887b116605641418ab900ea152c0478acb0d7e1b8434f80e700c5023e43086630a8638d48ea8439097e12f425c81e301b6189c9be884d10ba229404780c30c7a1aec35e85a6811f189c3248e5f0ba2141203ac02100ba003c54d80390c1e2b341208acb0a8638d48ea843908b212fc8368075176e45fc10180eb15a901f602e83190071008e011928880eb003c54d80c514e5017665e8ca1196e2b44060802b007201745ca80d901ba32fc2ba8075168a117c03e935b0776077c1f282fc80eb)) (q (ReplayFast.packedGroup 6 0x4600482dd000a003c01d802d06aa005c252802e801700e40a4808f062e0efc56340098776001400083f907da0f841fd8039028207b40478317040e231c56380b7107a05fc13f87e5030602c4732855e800b000401d8019004e001416e82d501a209fc1bf80390f3a00241a880c70292000c06c81cc8013000400c800505ba0dbc1bf82d504fe034401d802d06aa005c25280090042031c23a8003236a12cc0ff4009800a0b7401d83550d3e000400c838703f20dfc01c836f01a214a40638149011e07341038a81077e1b0412240058002006400280d107f60fb41f0836f070e07e401380390f3a07b40a481cd011e0d6c5408a87038220da002c00105ae09fc85690a307da0f84001c03903da05246c281cc8003097c67e8003000a0e0c00480170002012c0ab801b009900060158001000a002400b916d207a13ec236915e801300040158003000a0e0c2548009207a0d44025815700360c42004c00100560014001802d1efe00d412f800f045a124c8a684a922ca09f48b487f90fa61fc43d590f7007644441c1837d001245b41a792471a7a069487e811d09d2054c8ab915f08aa025c8a2872b2756033410e850905ce0b82004c02b000a000417c4003800200ac002802d1efe3f84076803504be003c11687f90f92000c0048324800300041a880050706006c005800d8096055c026400b80020d340064001805a097c002803f24ca1fe44248c1d0002004401680051e66002c1a78007005a12a42498f7b014e3dd2005c02d1e663e0425480488003000412f802d000a00fc93287f91092175445d4001802200ec000801706aa003c13b803d04be00b4002803f24ca1fc487b837d0952124c03f800b0596025a005c00b0a0243e415191488017453c18490fe800300f412f802d000a00fc93287f90f7e1f4c1b68383070a0df4015803b0086054c000910f023a13ec0cd916b09ea138c1a7916322aa05549cf914300e20c3403b8139020500061c1803d0086054c071852904be00b4002803f24ca1fcc3d787f90f7e17541b6838506fa00ac0cf805500ae002c0ad800f04fa03043998675003e1b1407787f7194a02f459e84090d8217b40004043807a00440028043008e116c00281550022029c249914a808f00b40028043001e004401f8047223a016c254915a808f0044254800504be00b401f92650fe61ebc00880430fea011c8f0805280b719d439a80bc80a719d409a925309264522023d207089d010e01e8011000a0d3c021916b0a02116a021c01104be00b4002803f24ca1fd48f0849301821cdc165881a807b0014015803d013a064401d83550d3e175400b903b038e40c4016837d04fa01c40608675021a0b54395807c807b0d3c1188011000a003c12f802d007e49943fa91e10baa12a4249903927c640ca008c011001b00141be800d012d004601e834f000a004201ec34f04be00f40218047005a140c30e8f2a808f00b430e8f1e808715cc01ec03d069e00b40028047008611b47be4047805a001481b8fdb22c219fc28080bf22b6123c8a34043808600f41a7825f005a001401f92650ff21f240238053020a03dc286405388da097c0168005007e499401e8043008e14043fa91e106fa016c082848f2295011e002846d1fbd010e01e800f0baa001481d8f9f04ee03b42629010807b097c0168005007e49943fc8849007a00b401f9232807b00f4016860904fa08dc1a783bb04be001401f92650fe2205c1b68383070a0df4015803b1e66018c7b08f81018219d42b388a7214642b40a381fd00f60bea01ec25f005a001401f92650ff22124721837d000a00f4304834f04be00b401f92650fea4784015804700860bb406086752426014a021c37d012e0df4002825f005a00fc93287f523c2182401e802b069e011c2808813214642b41f0805d05be010a02ec37d00b9016e2ea802b005a0b0c06091e702a2014e1f08078808f003c2ea809500de47ac2478fd6807b3e7c060867501da060c1f0827f00f100162528005069a0df41d78096800b12940168005005600f479e843100a60d3c05d850102bd00f60028463005a00f479d84a5005a118c1be809702da3e5c28084a11f2100f612f800f00d61fcc3d787f523c2175402d4005894a00ac0028053069e011c01e4053875e0302023c4a1069e173c0158005008e014c27d81531a663fe2029c23109e6416a023c34f008e014c1c180ed01c6003c12f80ed023605ea029c02b000a3fe42808ff0808f00ac002800f1f4e415407680f108aa4102002c02b008e1284231802b00a600147f780ed015900161a78053001e097c01a822d0ff21f24231800508c603dc2808ff6800b0d3c1b6838506fa00ac7d28231012e03b439790ad0009014e1a7800f04be00d411687f510260e0c1c2837d005a123402980e515a6020c16f830f01f60c82029c37d005a014c33a80c103060f8413f807908c2098a041cfa3020a410a029c48d069e003c12f8035045a1fd48f087f90f92014c07b80c10cea0d3c1b68383070a0df401590a3215a051c39792531fd1014e0cb8230808703b4190403d88c6417c8ce84a10a02466201dc03b094a010c1be803c80870d0c0d6403d80761294015834305ba025a01dc03b068e0d14069846d005a00ec007802f87ae00ba01dc343007600f400c802b068a0d1c1b7837f08da) (q (ReplayFast.packedGroup 5 0x784002801b009e0d441a682dd01a230cc252807c800b001c0f080050d3e0d1c1a7816d05aa1294004836d001611bc13e80d1019e003c047805900aa016c0418ca102ed003e20185490326087416a87a7001e00f402480850826032c2c28052801f016402a802900b60e5c02b400b83c2001c002816d094a12a401680270cea380403540098032004c1c88021039200cc09d836506ce022c095808100160062002c00703c2001416e82d508060d5400e836d001211bc13e854901a2033c10e819300be01940c4807e801300040f0800725fa01b41aa807b00ce024a002c00703c20a841fc83fb00ea0db4030800508de087423085e9007e00241658493095201bc007400988de09f4025854903c20b5c028804700860124393819303b2042c19d40058002129423281e105ae09fc1f08007000a0044004867500f203b4250802a803b00741c84011806a004404c40078346001a007c037007600bc07e804c8017031c005400786de0e0c0a581e10122003c16a84a5004a150c237801b02e6059c01884a900a6009c17093e5265e043c0dc82af092600841f5839b000d00c61aa81fb00e500960f083830122003c252840306de00c41438171004a12a4016802700720724022403983c20b540dc810b00e100c60f082d50706052c23a91b503920084018800700ee1b7c02e82ee801f0e0c048804100720eec1f083fb069e12a41a68069094a105c41e8839111622e400780af0a52166c2af409183c20b5c1d790ad04fe0f84001c039029207b400181ef0abd021e043809e80cf024404f406185be0182010c2df0041000600080668127000407f408f821a027a046c107013d022e0e5809e810b062c04f408385be033203fc2df039d01f600080e080f70b7c569407783fe027a014c2df00510196032809e80e700041ae407180020712037c0010a1d01b6000845280d7000415340638d2a027a02ec4b3013d016e16f8c6480b30b7c56d405785be1fba02ac2df0f79014e000925e809b0004800404b8496027a024c2e7013d011e147809e80870a3404f403d85d2027a01dc001201900de0008ffc806b00047a640318516027a017c0012005003e00781f88023000419490b6800f00047a98093000e00dc008402d8002028c84d40278002009c84c402b80023d4479685011e95009e000900b09fe42f200fc37d06fe0062008c00102aa001c02c9064801f010415288e518120c2c0c24009800242e406f900c800b00047cd8fbd09f63ed2000c02b000200c40078001007600b4002800905ba0344008802104da026c003800b06fe0dac00f846307ae01b4039401f8002006c01681450391) (ReplayFast.packedGroup 3 0x1820014236800302020dfc002801708c600340004003800a11c400280b9000e002400283af02ae013c00d801708c6000c1c18c3300f9000e0108003000e0d14004801b001600641c8880b05120222001c0050046000c00483af02ae01d2001c1e1001200141d7815705aa09fc1b78611010e000a005c00502c605ac090812900c6023422b81f280130d34003c00508da0006002801708c60002002c00703ee0012003c007001200141f681a106fa49d2004c00507020014003836b06fa0dfc00f8101003607240c791b5024600545a64007800a0df41bf801f0202004c25284a9025604ea002c113000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32135 : (runProg 6 (evenMask 217) (s32135,get4 s32135 0) p32135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h88 h90 h92 h100 h102 h104
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R Z7043 u82 82),(R u1 Z3 1)⟩,⟨Z758,(R Z4504 u120 120),Z758,Z758⟩,⟨Z1550,(R Z5304 u120 120),Z1550,Z1550⟩,⟨(R u113 Z2634 113),Z6258,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3756,(R Z7238 u82 82),(R Z163 u36 36)⟩,⟨Z1025,(R Z4771 u72 72),Z1025,Z1025⟩,⟨(R Z1893 u38 38),(R Z5507 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z6552,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3990 u72 72),Z7459,(R u65 Z434 65)⟩,⟨(R u24 Z1189 24),Z4920,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u42 Z2155 42),Z5987,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3124,Z6691,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4210,Z7812,(R u15 Z622 15)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5099 u120 120),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2384,Z6126,Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z6847,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z7106,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4640 u103 103) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5344 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2693 100),Z6306,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R Z7261 u82 82),(R u1 Z213 1)⟩,⟨Z1076,(R (R Z4795 u72 72) u112 112),Z1076,Z1076⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5704 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u42 Z2968 42),Z6579,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4040 u72 72) u120 120),Z7694,(R u90 Z488 90)⟩,⟨(R u24 Z1205 24),(R Z4944 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨(R u127 Z3166 127),(R Z6714 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,Z4255,Z688,Z688⟩,⟨Z1471,(R (R Z5187 u112 112) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z6154,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z6895,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7143,(R u1 Z44 1)⟩,⟨Z937,(R (R Z4712 u112 112) u120 120),Z937,Z937⟩,⟨(R Z1788 u36 36),(R (R Z5394 u103 103) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2774 u38 38),Z6430,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3861,(R Z7289 u82 82),(R Z272 u38 38)⟩,⟨(R u24 Z1092 24),(R Z4837 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u42 Z2084 42),Z5752,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3025 63),Z6614,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4098,Z7737,(R u79 Z551 79)⟩,⟨Z1287,Z5006,Z1287,Z1287⟩,⟨(R u100 Z2276 100),Z6058,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3209,(R Z6748 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z712,Z4322,Z712,Z712⟩,⟨Z1504,Z5207,Z1504,Z1504⟩,⟨(R u113 Z2537 113),(R Z6190 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,Z6929,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7171,(R u65 Z115 65)⟩,⟨(R u24 Z971 24),(R (R Z4747 u72 72) u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5451 u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u63 Z2811 63),Z6519,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3884,Z7368,(R u79 Z340 79)⟩,⟨(R u24 Z1130 24),(R Z4893 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2139 42),(R (R Z5870 u112 112) u120 120),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3092,Z6664,Z3092,Z3092⟩⟩,⟨⟨Z593,(R Z4160 u103 103),Z7762,Z593⟩,⟨(R Z1366 u28 28),Z5061,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2343,Z6087,Z2343,Z2343⟩,⟨(R u63 Z3235 63),Z6808,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4426,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u90 Z1531 90),(R Z5254 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2570 113),(R Z6218 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,Z6999,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R Z7049 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4536,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5309 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,Z6270,Z2647,Z2647⟩⟩,⟨⟨(R Z167 u36 36),Z3761,(R Z7244 u82 82),(R Z167 u36 36)⟩,⟨Z1048,(R Z4778 u72 72),Z1048,Z1048⟩,⟨(R u102 Z1905 102),(R Z5605 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2932 49),Z6558,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4004 u72 72),Z7485,(R u65 Z446 65)⟩,⟨(R u24 Z1193 24),Z4925,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨(R u63 Z3138 63),Z6696,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4232,Z7836,(R u79 Z646 79)⟩,⟨(R u92 Z1437 92),Z5127,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6132,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z6874,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7123,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4680 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5350,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6314,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R Z7268 u82 82),(R u65 Z227 65)⟩,⟨(R u24 Z1080 24),(R Z4800 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5729 u103 103) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2987 u26 26),Z6586,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4047 u72 72),Z7703,(R u90 Z499 90)⟩,⟨Z1247,Z4951,Z1247,Z1247⟩,⟨Z2242,Z6027,Z2242,Z2242⟩,⟨Z3186,Z6729,Z3186,Z3186⟩⟩,⟨⟨Z692,Z4272,Z692,Z692⟩,⟨Z1482,(R Z5191 u120 120),Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6159,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7159,(R u65 Z65 65)⟩,⟨Z948,(R Z4724 u120 120),Z948,Z948⟩,⟨(R u100 Z1800 100),Z5406,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2778 u38 38),Z6442,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3868,Z7296,(R u102 Z283 102)⟩,⟨Z1096,(R (R Z4851 u72 72) u103 103),Z1096,Z1096⟩,⟨Z2109,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2109,Z2109⟩,⟨(R u127 Z3045 127),Z6619,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z562,(R Z4108 u112 112),Z7744,Z562⟩,⟨(R u90 Z1321 90),Z5011,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6064,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3218,(R Z6759 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z717,Z4348,Z717,Z717⟩,⟨Z1514,(R Z5218 u112 112),Z1514,Z1514⟩,⟨(R u49 Z2542 49),(R Z6196 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,Z6944,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R Z7180 u82 82),(R u65 Z126 65)⟩,⟨(R u24 Z977 24),(R Z4751 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 Z1859 100),Z5459,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2826 63),Z6530,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z356 24),Z3926,Z7390,(R u24 Z356 24)⟩,⟨Z1168,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1168,Z1168⟩,⟨(R u42 Z2143 42),Z5915,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3097 u28 28),Z6672,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z602,(R Z4178 u120 120),Z7766,Z602⟩,⟨Z1393,(R Z5070 u120 120),Z1393,Z1393⟩,⟨(R u42 Z2349 42),Z6092,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3243 63),Z6833,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4452,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1535,(R Z5260 u103 103),Z1535,Z1535⟩,⟨(R Z2593 u82 82),(R Z6224 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3460,Z7015,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7058,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4544 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5315,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2669,Z6278,Z2669,Z2669⟩⟩,⟨⟨(R u100 Z183 100),Z3765,(R Z7248 u82 82),(R u100 Z183 100)⟩,⟨Z1057,(R Z4782 u72 72),Z1057,Z1057⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5651 u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2947 113),Z6563,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4008 u72 72),Z7595,(R u65 Z452 65)⟩,⟨(R u24 Z1197 24),Z4932,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2212,Z6008,Z2212,Z2212⟩,⟨(R u127 Z3151 127),Z6703,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4242 u120 120),Z7843,(R u79 Z657 79)⟩,⟨(R u92 Z1445 92),Z5137,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6139,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z6878,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,Z7128,(R u1 Z36 1)⟩,⟨Z887,Z4686,Z887,Z887⟩,⟨Z1712,(R Z5365 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6338,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3828,(R Z7279 u82 82),Z247⟩,⟨Z1084,(R (R Z4809 u72 72) u112 112),Z1084,Z1084⟩,⟨(R u102 Z1969 102),(R Z5743 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u90 Z3004 90),Z6595,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4060,Z7723,(R u15 Z518 15)⟩,⟨(R Z1259 u26 26),(R Z4962 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2248,Z6032,Z2248,Z2248⟩,⟨Z3195,Z6737,Z3195,Z3195⟩⟩,⟨⟨Z697,(R Z4300 u112 112),Z697,Z697⟩,⟨Z1494,Z5196,Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6164,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3322,(R Z6907 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3645,Z7163,(R Z87 u82 82)⟩,⟨Z952,(R Z4734 u72 72),Z952,Z952⟩,⟨(R u100 Z1847 100),(R Z5413 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u102 Z2789 102),Z6495,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3875,Z7351,(R u102 Z293 102)⟩,⟨Z1122,(R (R Z4856 u72 72) u120 120),Z1122,Z1122⟩,⟨Z2128,(R Z5858 u112 112),Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z6626,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z576,Z4120,Z7754,Z576⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5045,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2304,Z6070,Z2304,Z2304⟩,⟨Z3223,(R Z6763 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z721,(R Z4356 u112 112),Z721,Z721⟩,⟨(R Z1521 u26 26),Z5235,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2546 49),(R Z6202 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z6989,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R Z7186 u82 82),(R u65 Z130 65)⟩,⟨Z986,(R Z4756 u72 72),Z986,Z986⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5463,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2860,Z6538,Z2860,Z2860⟩⟩,⟨⟨(R Z375 u40 40),(R Z3976 u72 72),Z7417,(R Z375 u40 40)⟩,⟨(R Z1179 u88 88),(R (R Z4902 u72 72) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2147 42),Z5959,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u92 Z3110 92),Z6678,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u92 Z608 92),Z4190,Z7786,(R u92 Z608 92)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5076,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u42 Z2355 42),Z6098,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3250 127),Z6837,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4468,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1539 90),(R Z5265 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2597 49),(R Z6230 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7032,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,Z7067,(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z4628 u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u92 Z1644 92),Z5325,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u100 Z2681 100),Z6286,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R Z7254 u82 82),(R u1 Z200 1)⟩,⟨Z1071,(R Z4787 u72 72),Z1071,Z1071⟩,⟨(R u102 Z1957 102),Z5661,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4032 u72 72),Z7688,(R u42 Z466 42)⟩,⟨(R u24 Z1201 24),Z4936,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2219,Z6015,Z2219,Z2219⟩,⟨(R u127 Z3162 127),Z6708,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,Z4249,Z7849,Z669⟩,⟨Z1456,Z5147,Z1456,Z1456⟩,⟨(R Z2478 u40 40),Z6148,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3271 63),Z6883,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7133,(R u1 Z40 1)⟩,⟨Z922,(R Z4698 u120 120),Z922,Z922⟩,⟨Z1765,(R Z5370 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6410,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z268,Z3847,(R Z7285 u82 82),Z268⟩,⟨(R u24 Z1088 24),(R Z4827 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z1998 u40 40),(R Z5748 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3018,Z6608,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),Z4076,Z7727,(R u79 Z539 79)⟩,⟨(R u90 Z1265 90),(R Z4988 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u42 Z2255 42),Z6038,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3199,Z6744,Z3199,Z3199⟩⟩,⟨⟨Z706,Z4308,Z706,Z706⟩,⟨Z1499,Z5203,Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R Z6172 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z6914 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,Z7167,(R u1 Z91 1)⟩,⟨Z966,(R Z4739 u72 72),Z966,Z966⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5417,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u102 Z2799 102),Z6510,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,Z7359,(R u15 Z309 15)⟩,⟨(R Z1126 u88 88),(R (R (R Z4880 u72 72) u103 103) u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2134 u106 106),(R Z5865 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6656,Z3068,Z3068⟩⟩,⟨⟨(R Z588 u28 28),Z4140,Z7758,(R Z588 u28 28)⟩,⟨Z1355,(R Z5054 u120 120),Z1355,Z1355⟩,⟨Z2318,Z6082,Z2318,Z2318⟩,⟨Z3227,Z6776,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z730 15),Z4364,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u90 Z1527 90),(R Z5244 u120 120),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2550 49),(R Z6212 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z6995,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z147,Z3729,(R Z7198 u82 82),Z147⟩,⟨Z1006,(R Z4766 u72 72),Z1006,Z1006⟩,⟨Z1885,(R Z5499 u112 112),Z1885,Z1885⟩,⟨(R u24 Z2877 24),Z6547,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3984 u72 72),Z7449,(R u1 Z414 1)⟩,⟨(R u24 Z1185 24),Z4909,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u42 Z2151 42),Z5966,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u92 Z3115 92),Z6684,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z618,Z4196,Z7796,Z618⟩,⟨(R u92 Z1428 92),Z5087,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z2364,(R Z6104 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z6843,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4492,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u90 Z1543 90),(R Z5299 u112 112),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2622 113),Z6242,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z7036,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R Z7045 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z759 15),Z4512,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1553,Z5306,Z1553,Z1553⟩,⟨(R u113 Z2635 113),Z6260,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3758,(R Z7239 u82 82),(R Z164 u36 36)⟩,⟨Z1044,(R Z4772 u72 72),Z1044,Z1044⟩,⟨(R Z1894 u38 38),Z5508,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),Z6554,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3992 u72 72),Z7475,(R u65 Z437 65)⟩,⟨(R u24 Z1190 24),Z4921,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u42 Z2156 42),Z5990,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3127 63),Z6692,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4211,Z7814,(R u15 Z631 15)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5100,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u102 Z2394 102),Z6127,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3259 127),Z6869,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,Z7118,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4648 u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5346,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u120 120),Z6310,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R Z7262 u82 82),(R u65 Z221 65)⟩,⟨(R u24 Z1077 24),(R (R Z4796 u72 72) u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5706 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2976,Z6580,Z2976,Z2976⟩⟩,⟨⟨(R u90 Z491 90),(R Z4044 u72 72),Z7695,(R u90 Z491 90)⟩,⟨(R u24 Z1207 24),(R Z4948 u112 112),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2238,Z6023,Z2238,Z2238⟩,⟨Z3177,Z6720,Z3177,Z3177⟩⟩,⟨⟨Z689,Z4264,Z689,Z689⟩,⟨Z1473,(R Z5188 u112 112),Z1473,Z1473⟩,⟨(R u49 Z2514 49),Z6155,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),Z6897,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7148,(R u1 Z45 1)⟩,⟨Z938,(R Z4714 u112 112),Z938,Z938⟩,⟨(R Z1789 u36 36),(R Z5395 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2775,Z6434,Z2775,Z2775⟩⟩,⟨⟨(R Z273 u38 38),Z3863,(R Z7290 u82 82),(R Z273 u38 38)⟩,⟨Z1093,(R Z4838 u72 72),Z1093,Z1093⟩,⟨(R u42 Z2086 42),(R Z5823 u103 103),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3031 63),Z6615,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4100,Z7738,(R u79 Z555 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5008 u112 112),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u100 Z2277 100),Z6059,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3212,(R Z6749 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z714,Z4326,Z714,Z714⟩,⟨Z1508,Z5209,Z1508,Z1508⟩,⟨(R u113 Z2538 113),(R Z6191 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,Z6930,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,Z7172,(R u65 Z116 65)⟩,⟨Z973,(R (R Z4748 u72 72) u120 120),Z973,Z973⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5453,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z2814 63),Z6520,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3885,Z7387,(R u79 Z343 79)⟩,⟨Z1141,(R (R Z4894 u72 72) u112 112),Z1141,Z1141⟩,⟨(R u42 Z2140 42),(R Z5871 u112 112),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3094 u28 28),Z6666,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u92 Z594 92),Z4168,Z7763,(R u92 Z594 92)⟩,⟨(R u92 Z1369 92),Z5062,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2345,Z6088,Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z6815,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4428,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u90 Z1532 90),(R Z5255 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2572 113),(R Z6219 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3454,Z7000,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R Z7050 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4538 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5310 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,Z6272,Z2652,Z2652⟩⟩,⟨⟨(R u100 Z176 100),Z3762,(R Z7245 u82 82),(R u100 Z176 100)⟩,⟨Z1051,(R Z4779 u72 72),Z1051,Z1051⟩,⟨(R Z1923 u103 103),Z5607,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2940 113),Z6559,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4005 u72 72),Z7486,(R u65 Z447 65)⟩,⟨(R u24 Z1194 24),Z4926,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2191,Z5995,Z2191,Z2191⟩,⟨(R u63 Z3139 63),Z6698,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4236,Z7837,(R u79 Z647 79)⟩,⟨(R u92 Z1438 92),(R Z5134 u112 112),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6134,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z6875,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7125,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4681 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5351,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),Z6318,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R Z7269 u82 82),(R u65 Z232 65)⟩,⟨Z1081,(R Z4801 u72 72),Z1081,Z1081⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5739 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2992,Z6587,Z2992,Z2992⟩⟩,⟨⟨(R u90 Z502 90),(R Z4048 u72 72),Z7709,(R u90 Z502 90)⟩,⟨Z1248,Z4954,Z1248,Z1248⟩,⟨(R u42 Z2243 42),Z6028,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3190,Z6730,Z3190,Z3190⟩⟩,⟨⟨Z693,(R Z4284 u103 103),Z693,Z693⟩,⟨Z1490,Z5192,Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6160,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R Z6901 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7160,(R u65 Z66 65)⟩,⟨Z949,(R Z4726 u120 120),Z949,Z949⟩,⟨(R Z1817 u103 103),(R Z5408 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2779 u38 38),Z6446,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z290,Z3869,Z7305,Z290⟩,⟨Z1110,(R Z4853 u72 72),Z1110,Z1110⟩,⟨Z2121,(R (R Z5834 u103 103) u112 112),Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z6622,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z565,(R Z4112 u120 120),Z7745,Z565⟩,⟨(R u90 Z1324 90),(R (R Z5032 u103 103) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨Z3220,(R Z6760 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z718,Z4350,Z718,Z718⟩,⟨Z1515,(R Z5219 u120 120),Z1515,Z1515⟩,⟨(R u49 Z2543 49),(R Z6198 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,Z6969,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R Z7183 u82 82),(R u65 Z127 65)⟩,⟨Z980,(R Z4752 u72 72),Z980,Z980⟩,⟨(R u100 Z1860 100),(R Z5460 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2847 127),Z6534,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3930,Z7391,(R u24 Z359 24)⟩,⟨Z1171,(R (R Z4899 u72 72) u112 112),Z1171,Z1171⟩,⟨(R u42 Z2144 42),Z5954,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u92 Z3101 92),Z6674,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4180 u120 120),Z7767,(R u92 Z603 92)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5071,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2351,Z6093,Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z6834,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4456 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1536,Z5262,Z1536,Z1536⟩,⟨Z2594,(R Z6226 u82 82),Z2594,Z2594⟩,⟨Z3463,Z7027,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7062,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z4546,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5316,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),Z6280,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u100 Z187 100),Z3767,(R Z7251 u82 82),(R u100 Z187 100)⟩,⟨Z1058,(R Z4783 u72 72),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5655 u103 103),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2952 113),Z6564,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,(R (R Z4020 u72 72) u103 103),Z7596,Z455⟩,⟨(R u24 Z1198 24),(R Z4933 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2214,Z6010,Z2214,Z2214⟩,⟨(R u127 Z3152 127),Z6704,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4243 u120 120),Z7845,(R u79 Z658 79)⟩,⟨Z1447,(R Z5144 u112 112),Z1447,Z1447⟩,⟨(R Z2475 u40 40),Z6140,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3268 63),Z6879,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,Z7129,(R u1 Z37 1)⟩,⟨(R Z888 u26 26),Z4688,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5367,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),Z6342,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3829,(R Z7282 u82 82),Z249⟩,⟨Z1085,(R (R Z4810 u72 72) u120 120),Z1085,Z1085⟩,⟨(R u102 Z1970 102),(R Z5744 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u90 Z3006 90),Z6596,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4062,Z7724,(R u15 Z519 15)⟩,⟨(R Z1260 u26 26),(R Z4963 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2249,(R Z6034 u82 82),Z2249,Z2249⟩,⟨Z3196,Z6738,Z3196,Z3196⟩⟩,⟨⟨Z702,(R Z4302 u120 120),Z702,Z702⟩,⟨Z1495,Z5197,Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6166,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z6908 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7164,Z88⟩,⟨Z961,(R Z4735 u72 72),Z961,Z961⟩,⟨(R u100 Z1848 100),(R Z5414 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2796 102),Z6496,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,Z7356,(R Z294 u72 72)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4857 u72 72),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),(R Z5859 u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6627,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z580,Z4124,Z7755,Z580⟩,⟨(R u90 Z1333 90),Z5050,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2313,Z6071,Z2313,Z2313⟩,⟨Z3224,Z6768,Z3224,Z3224⟩⟩,⟨⟨Z722,(R Z4358 u120 120),Z722,Z722⟩,⟨(R Z1522 u26 26),Z5236,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2547 49),(R Z6203 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,Z6990,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R Z7187 u82 82),Z139⟩,⟨(R u24 Z989 24),(R Z4757 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u100 Z1864 100),(R Z5495 u112 112),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u24 Z2866 24),Z6539,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z406,(R Z3978 u72 72),Z7422,Z406⟩,⟨(R Z1180 u88 88),(R Z4903 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2148 42),Z5960,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3111,Z6680,Z3111,Z3111⟩⟩,⟨⟨(R u92 Z610 92),Z4191,Z7789,(R u92 Z610 92)⟩,⟨(R u92 Z1425 92),Z5077,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2358,Z6099,Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z6838,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4470,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1540,Z5266,Z1540,Z1540⟩,⟨(R u49 Z2598 49),(R Z6231 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,Z7033,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,Z7080,(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4632 u103 103),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u92 Z1645 92),Z5326,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u100 Z2683 100),Z6290,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R Z7255 u82 82),(R u1 Z201 1)⟩,⟨Z1072,(R Z4788 u72 72),Z1072,Z1072⟩,⟨(R u102 Z1958 102),Z5662,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2958 113),Z6570,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4034 u72 72) u112 112),Z7691,(R u42 Z472 42)⟩,⟨(R u24 Z1202 24),Z4937,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2225,Z6016,Z2225,Z2225⟩,⟨(R u127 Z3163 127),Z6710,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,Z4251,Z7850,Z671⟩,⟨Z1457,(R (R Z5168 u103 103) u112 112),Z1457,Z1457⟩,⟨(R Z2479 u40 40),Z6150,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3272 63),(R Z6884 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7134,(R u1 Z41 1)⟩,⟨Z926,(R Z4700 u120 120),Z926,Z926⟩,⟨Z1782,Z5371,Z1782,Z1782⟩,⟨Z2753,Z6411,Z2753,Z2753⟩⟩,⟨⟨(R Z269 u38 38),Z3854,(R Z7286 u82 82),(R Z269 u38 38)⟩,⟨(R u24 Z1089 24),(R Z4832 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2001 u40 40),(R Z5749 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3019 63),Z6610,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4078,Z7729,(R u79 Z543 79)⟩,⟨(R u90 Z1267 90),Z4991,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u42 Z2258 42),Z6040,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3200,Z6745,Z3200,Z3200⟩⟩,⟨⟨Z708,Z4312,Z708,Z708⟩,⟨Z1500,(R Z5204 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R Z6174 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z6915 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,Z7168,(R u1 Z92 1)⟩,⟨Z967,(R Z4740 u72 72),Z967,Z967⟩,⟨(R u100 Z1852 100),Z5432,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2801 u120 120),Z6512,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,Z7360,(R u15 Z315 15)⟩,⟨(R Z1127 u82 82),(R (R Z4890 u72 72) u112 112),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2135,(R Z5867 u120 120),Z2135,Z2135⟩,⟨Z3071,Z6659,Z3071,Z3071⟩⟩,⟨⟨(R Z589 u28 28),Z4144,Z7759,(R Z589 u28 28)⟩,⟨Z1356,(R Z5055 u120 120),Z1356,Z1356⟩,⟨Z2326,Z6083,Z2326,Z2326⟩,⟨Z3228,Z6778,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z731 15),Z4366,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1528,Z5245,Z1528,Z1528⟩,⟨(R u49 Z2551 49),(R Z6214 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,Z6996,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3733,(R Z7200 u82 82),Z152⟩,⟨(R u92 Z1016 92),(R Z4767 u72 72),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z1886,(R (R Z5503 u112 112) u120 120),Z1886,Z1886⟩,⟨(R Z2880 u40 40),Z6548,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3986 u72 72),Z7450,(R u1 Z415 1)⟩,⟨(R u24 Z1186 24),Z4910,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u42 Z2152 42),Z5968,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u92 Z3116 92),Z6686,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z619 15),Z4202,Z7804,(R u15 Z619 15)⟩,⟨(R u92 Z1429 92),Z5090,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u42 Z2367 42),Z6106,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3255 127),Z6844,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4496,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u90 Z1544 90),(R Z5300 u120 120),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2623 113),Z6250,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R Z7037 u82 82),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7047 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4524 u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5307 u112 112) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6262,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3759,(R Z7240 u82 82),(R Z165 u36 36)⟩,⟨Z1045,(R Z4773 u72 72),Z1045,Z1045⟩,⟨(R Z1896 u38 38),Z5587,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),Z6555,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4000 u72 72),Z7478,(R u65 Z440 65)⟩,⟨(R u24 Z1191 24),Z4922,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u42 Z2157 42),Z5991,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u63 Z3128 63),Z6694,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4212,Z7817,(R u15 Z634 15)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5116,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6130,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),Z6870,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,Z7119,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5348 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6311,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R Z7263 u82 82),(R u65 Z225 65)⟩,⟨(R u24 Z1078 24),(R Z4797 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5707,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u42 Z2977 42),Z6583,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z496,(R Z4045 u72 72),Z7696,Z496⟩,⟨(R u24 Z1208 24),(R Z4949 u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2240,Z6024,Z2240,Z2240⟩,⟨Z3182,Z6721,Z3182,Z3182⟩⟩,⟨⟨Z690,Z4268,Z690,Z690⟩,⟨Z1478,(R Z5189 u112 112),Z1478,Z1478⟩,⟨(R u49 Z2515 49),Z6156,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),Z6898,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7151,(R u65 Z62 65)⟩,⟨Z939,(R Z4716 u112 112),Z939,Z939⟩,⟨Z1791,(R Z5404 u112 112),Z1791,Z1791⟩,⟨(R Z2776 u38 38),Z6435,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z281,Z3864,(R Z7291 u82 82),Z281⟩,⟨Z1094,(R (R Z4845 u72 72) u112 112),Z1094,Z1094⟩,⟨(R u42 Z2089 42),(R (R Z5824 u103 103) u112 112),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3036 63),Z6616,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4104,Z7739,(R u79 Z556 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5009 u120 120),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2278,Z6062,Z2278,Z2278⟩,⟨Z3214,(R Z6753 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z715,Z4328,Z715,Z715⟩,⟨Z1509,Z5210,Z1509,Z1509⟩,⟨(R u113 Z2540 113),(R Z6194 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,Z6935,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R Z7177 u82 82),(R u65 Z117 65)⟩,⟨Z974,(R Z4749 u72 72),Z974,Z974⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5456 u103 103),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2815 63),Z6524,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3886,Z7388,(R (R Z349 u72 72) u103 103)⟩,⟨Z1142,(R (R Z4895 u72 72) u120 120),Z1142,Z1142⟩,⟨(R u42 Z2141 42),(R Z5872 u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3095 u28 28),Z6668,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u92 Z599 92),Z4172,Z7764,(R u92 Z599 92)⟩,⟨(R u92 Z1375 92),Z5067,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2347,Z6090,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z6829,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4440 u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1533 90),Z5256,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2573 113),(R Z6220 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,Z7006,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R Z7051 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R Z4540 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5311 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2658,Z6274,Z2658,Z2658⟩⟩,⟨⟨(R u100 Z177 100),Z3763,(R Z7246 u82 82),(R u100 Z177 100)⟩,⟨Z1052,(R (R Z4780 u72 72) u112 112),Z1052,Z1052⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5640 u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2943 113),Z6560,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4006 u72 72),Z7592,(R u65 Z449 65)⟩,⟨(R u24 Z1195 24),(R Z4929 u103 103),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2203,Z5996,Z2203,Z2203⟩,⟨(R u63 Z3140 63),Z6700,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4240 u112 112),Z7839,(R u79 Z648 79)⟩,⟨(R u92 Z1439 92),(R Z5135 u120 120),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z6876,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7126,(R u65 Z34 65)⟩,⟨(R Z885 u26 26),(R Z4682 u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5352,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6330,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3817,(R Z7270 u82 82),(R u65 Z237 65)⟩,⟨Z1082,(R Z4802 u72 72),Z1082,Z1082⟩,⟨(R u102 Z1967 102),(R Z5740 u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u90 Z2995 90),Z6588,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z507 u106 106),Z4052,Z7719,(R Z507 u106 106)⟩,⟨(R Z1256 u26 26),Z4955,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u42 Z2245 42),Z6030,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3191,(R Z6731 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z694,Z4296,Z694,Z694⟩,⟨Z1491,Z5193,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6162,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z6902 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,Z7161,(R u65 Z68 65)⟩,⟨Z950,(R Z4728 u120 120),Z950,Z950⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5409 u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u102 Z2787 102),Z6448,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3873,Z7348,(R u102 Z291 102)⟩,⟨Z1111,(R Z4854 u72 72),Z1111,Z1111⟩,⟨Z2122,Z5856,Z2122,Z2122⟩,⟨(R u127 Z3050 127),Z6623,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,Z4114,Z7746,Z567⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5043 u112 112),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2300,Z6067,Z2300,Z2300⟩,⟨Z3221,(R Z6761 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z719,Z4352,Z719,Z719⟩,⟨Z1516,Z5220,Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R Z6199 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,Z6982,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,(R Z7184 u82 82),(R u65 Z128 65)⟩,⟨(R u24 Z982 24),(R Z4753 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5461 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u127 Z2850 127),Z6535,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3954,Z7397,(R u24 Z365 24)⟩,⟨(R Z1176 u88 88),(R (R Z4900 u72 72) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2145 42),Z5955,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u92 Z3106 92),Z6675,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u92 Z605 92),Z4188,Z7768,(R u92 Z605 92)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5072,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2352,Z6094,Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6835,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4458 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u90 Z1537 90),Z5263,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2595 49),(R Z6227 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,Z7029,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7063,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z4550,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1606,(R Z5323 u112 112),Z1606,Z1606⟩,⟨(R Z2671 u36 36),Z6282,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z188 u72 72),Z3769,(R Z7252 u82 82),(R Z188 u72 72)⟩,⟨Z1064,(R Z4784 u72 72),Z1064,Z1064⟩,⟨(R u102 Z1955 102),(R Z5659 u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2953 113),Z6566,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,(R Z4028 u72 72),Z7622,Z459⟩,⟨(R u24 Z1199 24),(R Z4934 u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2217,Z6011,Z2217,Z2217⟩,⟨(R u127 Z3153 127),Z6706,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4244 u120 120),Z7847,(R u79 Z659 79)⟩,⟨Z1452,(R Z5145 u120 120),Z1452,Z1452⟩,⟨(R Z2476 u40 40),Z6146,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3269 63),Z6880,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7131,(R u1 Z38 1)⟩,⟨(R Z889 u26 26),Z4692,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5368,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2739 113),Z6344,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3830,(R Z7283 u82 82),Z258⟩,⟨Z1086,(R Z4811 u72 72),Z1086,Z1086⟩,⟨(R u102 Z1975 102),Z5746,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u90 Z3009 90),Z6599,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z530 15),Z4064,Z7725,(R u15 Z530 15)⟩,⟨(R u90 Z1262 90),Z4964,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2252,(R Z6035 u82 82),Z2252,Z2252⟩,⟨Z3197,Z6742,Z3197,Z3197⟩⟩,⟨⟨Z704,(R Z4304 u120 120),Z704,Z704⟩,⟨Z1496,(R Z5200 u103 103),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6168,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z6912 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z7165,(R u1 Z89 1)⟩,⟨Z964,(R Z4736 u72 72),Z964,Z964⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5415 u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2797,Z6499,Z2797,Z2797⟩⟩,⟨⟨Z300,Z3878,Z7357,Z300⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4858 u72 72),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2131 u106 106),(R Z5860 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z6628,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z583,Z4130,Z7756,Z583⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5051 u112 112) u120 120),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2315,Z6078,Z2315,Z2315⟩,⟨Z3225,Z6769,Z3225,Z3225⟩⟩,⟨⟨Z723,(R Z4360 u120 120),Z723,Z723⟩,⟨(R Z1525 u26 26),Z5241,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2548 49),(R Z6204 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,Z6992,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R Z7191 u82 82),Z141⟩,⟨(R u92 Z1004 92),(R (R Z4764 u72 72) u112 112),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u100 Z1868 100),(R Z5496 u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u24 Z2872 24),Z6540,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3980 u72 72),Z7442,(R u1 Z408 1)⟩,⟨(R u24 Z1183 24),Z4904,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u42 Z2149 42),(R Z5962 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u92 Z3112 92),Z6682,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u92 Z611 92),Z4192,Z7793,(R u92 Z611 92)⟩,⟨(R u92 Z1426 92),Z5083,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u42 Z2360 42),(R Z6102 u82 82),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3252 127),Z6840,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4472,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1541,Z5267,Z1541,Z1541⟩,⟨(R u49 Z2610 49),(R Z6232 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z7034,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,Z7081,(R u65 Z25 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R (R Z4636 u103 103) u112 112),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z1656 u88 88),Z5340,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2687 100),Z6292,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3794,(R Z7256 u82 82),(R u1 Z211 1)⟩,⟨Z1074,(R (R Z4791 u72 72) u103 103),Z1074,Z1074⟩,⟨(R u102 Z1959 102),(R (R Z5683 u103 103) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2961,Z6571,Z2961,Z2961⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4036 u72 72) u112 112),Z7692,(R Z480 u26 26)⟩,⟨(R u24 Z1203 24),Z4940,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2229,Z6018,Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z6711,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z680,Z4252,Z7852,Z680⟩,⟨Z1466,(R Z5183 u112 112),Z1466,Z1466⟩,⟨(R u49 Z2509 49),Z6151,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z6890,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7135,(R u1 Z42 1)⟩,⟨Z934,Z4708,Z934,Z934⟩,⟨(R Z1786 u36 36),Z5372,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2764,Z6412,Z2764,Z2764⟩⟩,⟨⟨(R Z270 u38 38),Z3858,(R Z7287 u82 82),(R Z270 u38 38)⟩,⟨(R u24 Z1090 24),(R (R Z4834 u72 72) u112 112),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2002 u40 40),(R Z5750 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3023 63),Z6611,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4080,Z7730,(R u79 Z544 79)⟩,⟨(R u90 Z1268 90),(R Z4999 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2261,Z6042,Z2261,Z2261⟩,⟨Z3201,Z6746,Z3201,Z3201⟩⟩,⟨⟨Z710,Z4318,Z710,Z710⟩,⟨Z1502,(R Z5205 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2535 113),(R Z6182 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3353,(R Z6916 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,Z7169,(R u1 Z102 1)⟩,⟨Z969,(R Z4745 u72 72),Z969,Z969⟩,⟨(R u100 Z1853 100),(R Z5440 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2806,Z6514,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3882,Z7361,(R u15 Z318 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z4891 u72 72) u120 120),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u42 Z2137 42),Z5868,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3085,Z6660,Z3085,Z3085⟩⟩,⟨⟨(R Z590 u28 28),Z4146,Z7760,(R Z590 u28 28)⟩,⟨Z1357,Z5057,Z1357,Z1357⟩,⟨Z2340,Z6084,Z2340,Z2340⟩,⟨Z3229,Z6790,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z734 15),Z4368,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1529,Z5246,Z1529,Z1529⟩,⟨(R u113 Z2568 113),(R Z6215 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3439,Z6997,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z158,Z3735,(R Z7222 u82 82),Z158⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4768 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1887,(R Z5504 u112 112),Z1887,Z1887⟩,⟨Z2912,Z6550,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z423 1),(R Z3987 u72 72),Z7451,(R u1 Z423 1)⟩,⟨(R u24 Z1187 24),(R Z4917 u112 112),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 Z2153 42),Z5970,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u92 Z3117 92),Z6688,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u15 Z620 15),Z4204,Z7807,(R u15 Z620 15)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5091,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u102 Z2382 102),Z6110,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3256 127),Z6845,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4500 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u90 Z1545 90),Z5301,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2624 113),Z6254,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z7038 u82 82),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R Z7048 u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4532,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5308 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,Z6264,Z2645,Z2645⟩⟩,⟨⟨(R Z166 u36 36),Z3760,(R Z7243 u82 82),(R Z166 u36 36)⟩,⟨Z1046,(R (R Z4776 u72 72) u103 103),Z1046,Z1046⟩,⟨Z1897,Z5602,Z1897,Z1897⟩,⟨(R u49 Z2930 49),Z6556,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4002 u72 72),Z7479,(R u65 Z441 65)⟩,⟨(R u24 Z1192 24),Z4924,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u42 Z2159 42),Z5992,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3136 63),Z6695,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4224 u103 103),Z7833,(R u79 Z645 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5124 u120 120),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6131,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),Z6873,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,Z7120,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4678 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5349 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6312,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R Z7267 u82 82),(R u65 Z226 65)⟩,⟨(R u24 Z1079 24),(R Z4798 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5728 u103 103) u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u42 Z2979 42),Z6584,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4046 u72 72),Z7701,(R u90 Z497 90)⟩,⟨Z1235,Z4950,Z1235,Z1235⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨Z3185,Z6727,Z3185,Z3185⟩⟩,⟨⟨Z691,Z4270,Z691,Z691⟩,⟨Z1481,(R Z5190 u120 120),Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z6158,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6899,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7158,(R u65 Z63 65)⟩,⟨Z940,(R Z4720 u112 112),Z940,Z940⟩,⟨(R u100 Z1799 100),(R Z5405 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2777 u38 38),Z6436,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3866,(R Z7292 u82 82),(R u102 Z282 102)⟩,⟨Z1095,(R (R Z4846 u72 72) u120 120),Z1095,Z1095⟩,⟨(R u42 Z2090 42),(R (R Z5828 u103 103) u112 112),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3037 63),Z6618,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4106 u112 112),Z7743,(R u79 Z557 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5010,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u100 Z2288 100),Z6063,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3215,(R Z6754 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z716,(R Z4340 u103 103),Z716,Z716⟩,⟨Z1510,Z5211,Z1510,Z1510⟩,⟨Z2541,(R Z6195 u82 82),Z2541,Z2541⟩,⟨Z3375,Z6941,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R Z7178 u82 82),(R u65 Z118 65)⟩,⟨(R u24 Z976 24),(R Z4750 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u100 Z1858 100),Z5458,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2824 63),Z6526,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,Z3902,Z7389,Z354⟩,⟨Z1167,(R Z4897 u72 72),Z1167,Z1167⟩,⟨(R u42 Z2142 42),Z5891,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3096 u28 28),Z6670,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u92 Z601 92),(R Z4176 u112 112),Z7765,(R u92 Z601 92)⟩,⟨(R u92 Z1376 92),(R Z5069 u112 112),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2348,Z6091,Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z6831,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4448,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1534,Z5257,Z1534,Z1534⟩,⟨(R u113 Z2575 113),(R Z6222 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,Z7007,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R Z7052 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4542 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5312,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,Z6276,Z2665,Z2665⟩⟩,⟨⟨(R u100 Z182 100),Z3764,(R Z7247 u82 82),(R u100 Z182 100)⟩,⟨Z1053,(R (R Z4781 u72 72) u120 120),Z1053,Z1053⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5647 u112 112) u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2946 113),Z6562,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4007 u72 72),Z7594,(R u65 Z450 65)⟩,⟨(R u24 Z1196 24),Z4931,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2210,Z5999,Z2210,Z2210⟩,⟨Z3149,Z6702,Z3149,Z3149⟩⟩,⟨⟨(R u79 Z656 79),(R Z4241 u120 120),Z7841,(R u79 Z656 79)⟩,⟨(R u92 Z1440 92),Z5136,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6138,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6877,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7127,Z35⟩,⟨(R Z886 u26 26),(R Z4684 u120 120),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5360 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6336,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7278 u82 82),(R u65 Z239 65)⟩,⟨Z1083,(R Z4807 u72 72),Z1083,Z1083⟩,⟨(R u102 Z1968 102),Z5741,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u90 Z2998 90),Z6591,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z512,Z4056,Z7722,Z512⟩,⟨(R Z1257 u26 26),Z4960,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u42 Z2246 42),Z6031,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3194,Z6732,Z3194,Z3194⟩⟩,⟨⟨Z695,(R Z4298 u112 112),Z695,Z695⟩,⟨Z1493,Z5195,Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6163,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z6906 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,Z7162,(R u65 Z70 65)⟩,⟨Z951,(R Z4733 u72 72),Z951,Z951⟩,⟨(R u100 Z1846 100),(R (R Z5412 u112 112) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2788,Z6494,Z2788,Z2788⟩⟩,⟨⟨(R u102 Z292 102),Z3874,Z7350,(R u102 Z292 102)⟩,⟨Z1112,(R (R Z4855 u72 72) u112 112),Z1112,Z1112⟩,⟨Z2125,(R (R Z5857 u112 112) u120 120),Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z6624,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z574,Z4116,Z7747,Z574⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5044 u120 120),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2303,Z6068,Z2303,Z2303⟩,⟨Z3222,(R Z6762 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z720,(R Z4354 u112 112),Z720,Z720⟩,⟨Z1520,Z5221,Z1520,Z1520⟩,⟨(R u49 Z2545 49),(R Z6200 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,Z6983,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7185 u82 82),(R u65 Z129 65)⟩,⟨(R u24 Z983 24),(R Z4755 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5462,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6536,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z370 24),(R Z3962 u120 120),Z7413,(R u24 Z370 24)⟩,⟨(R Z1177 u88 88),(R (R Z4901 u72 72) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2146 42),Z5956,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u92 Z3107 92),Z6676,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u92 Z607 92),Z4189,Z7783,(R u92 Z607 92)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5073,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u42 Z2354 42),Z6095,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3249 127),Z6836,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4460 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u90 Z1538 90),(R Z5264 u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2596 49),(R Z6228 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,Z7031,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,Z7065,(R u65 Z22 65)⟩,⟨(R u79 Z785 79),Z4552,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1629 u28 28),(R Z5324 u120 120),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2673 u36 36),Z6283,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z194,Z3773,(R Z7253 u82 82),Z194⟩,⟨Z1070,(R Z4786 u72 72),Z1070,Z1070⟩,⟨(R u102 Z1956 102),(R Z5660 u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2955 113),Z6567,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z460,(R Z4030 u72 72),Z7629,Z460⟩,⟨(R u24 Z1200 24),Z4935,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2218,Z6012,Z2218,Z2218⟩,⟨(R u127 Z3154 127),Z6707,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4248,Z7848,(R u79 Z660 79)⟩,⟨Z1454,Z5146,Z1454,Z1454⟩,⟨Z2477,Z6147,Z2477,Z2477⟩,⟨(R u63 Z3270 63),Z6882,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7132,(R u1 Z39 1)⟩,⟨Z917,(R Z4696 u112 112),Z917,Z917⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5369 u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2744 113),Z6346,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z261,Z3845,(R Z7284 u82 82),Z261⟩,⟨(R u24 Z1087 24),(R Z4812 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z1989,(R (R Z5747 u112 112) u120 120),Z1989,Z1989⟩,⟨(R Z3012 u106 106),Z6600,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4072,Z7726,(R u15 Z531 15)⟩,⟨(R u90 Z1264 90),Z4980,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u42 Z2254 42),(R Z6036 u82 82),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3198,Z6743,Z3198,Z3198⟩⟩,⟨⟨Z705,Z4306,Z705,Z705⟩,⟨Z1497,Z5202,Z1497,Z1497⟩,⟨(R u113 Z2532 113),(R Z6170 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R Z6913 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,Z7166,(R u1 Z90 1)⟩,⟨Z965,(R Z4738 u72 72),Z965,Z965⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5416 u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u102 Z2798 102),Z6502,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,Z7358,(R u15 Z308 15)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z4879 u72 72) u103 103) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z5863 u112 112) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z6654,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4132,Z7757,(R Z586 u28 28)⟩,⟨Z1341,(R Z5052 u112 112),Z1341,Z1341⟩,⟨Z2317,Z6080,Z2317,Z2317⟩,⟨Z3226,Z6774,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z727 15),Z4362,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1526 u26 26),(R Z5243 u112 112),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2549 49),(R Z6210 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,Z6993,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z146,Z3724,(R Z7197 u82 82),Z146⟩,⟨(R u92 Z1005 92),(R (R Z4765 u72 72) u120 120),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨(R u24 Z2874 24),Z6546,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3982 u72 72),Z7445,(R u1 Z411 1)⟩,⟨(R u24 Z1184 24),Z4905,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u42 Z2150 42),(R Z5964 u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u92 Z3113 92),Z6683,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z613,Z4194,Z7794,Z613⟩,⟨(R u92 Z1427 92),(R Z5085 u120 120),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u42 Z2361 42),(R Z6103 u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3253 127),Z6842,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4484 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1542,(R (R Z5289 u103 103) u120 120),Z1542,Z1542⟩,⟨(R u113 Z2621 113),Z6234,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,Z7035,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,Z7101,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4638 u103 103) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1659,Z5341,Z1659,Z1659⟩,⟨(R u100 Z2689 100),Z6298,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3795,(R Z7260 u82 82),(R u1 Z212 1)⟩,⟨Z1075,(R Z4793 u72 72),Z1075,Z1075⟩,⟨(R u102 Z1960 102),(R Z5698 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2965,Z6572,Z2965,Z2965⟩⟩,⟨⟨Z486,(R (R Z4038 u72 72) u120 120),Z7693,Z486⟩,⟨(R u24 Z1204 24),Z4941,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2236,Z6019,Z2236,Z2236⟩,⟨(R u127 Z3165 127),Z6713,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z683,Z4254,Z683,Z683⟩,⟨Z1470,Z5186,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z6152,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),Z6891,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7136,(R u1 Z43 1)⟩,⟨Z935,(R (R Z4710 u112 112) u120 120),Z935,Z935⟩,⟨(R Z1787 u36 36),(R (R Z5393 u103 103) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2768,Z6418,Z2768,Z2768⟩⟩,⟨⟨(R Z271 u38 38),Z3860,(R Z7288 u82 82),(R Z271 u38 38)⟩,⟨(R u24 Z1091 24),(R (R Z4835 u72 72) u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2083,(R Z5751 u120 120),Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z6612,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4092 u103 103),Z7736,(R u79 Z545 79)⟩,⟨(R u90 Z1271 90),Z5001,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2267 u36 36),Z6050,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3208,Z6747,Z3208,Z3208⟩⟩,⟨⟨Z711,Z4320,Z711,Z711⟩,⟨Z1503,Z5206,Z1503,Z1503⟩,⟨(R u113 Z2536 113),(R Z6189 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,Z6921,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,Z7170,(R u1 Z104 1)⟩,⟨Z970,(R Z4746 u72 72),Z970,Z970⟩,⟨(R u100 Z1854 100),Z5443,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2808 63),Z6518,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7365,(R u15 Z320 15)⟩,⟨Z1129,(R Z4892 u72 72),Z1129,Z1129⟩,⟨(R u42 Z2138 42),(R (R Z5869 u112 112) u120 120),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3088,Z6663,Z3088,Z3088⟩⟩,⟨⟨(R Z591 u28 28),Z4148,Z7761,(R Z591 u28 28)⟩,⟨(R Z1364 u28 28),Z5060,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2342,Z6086,Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z6791,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4424,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1530,Z5247,Z1530,Z1530⟩,⟨(R u113 Z2569 113),(R Z6216 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3451,Z6998,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z162,Z3739,(R Z7225 u82 82),Z162⟩,⟨Z1023,(R Z4769 u72 72),Z1023,Z1023⟩,⟨(R Z1892 u38 38),(R Z5506 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2917 49),Z6551,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3988 u72 72),Z7452,(R u1 Z426 1)⟩,⟨(R u24 Z1188 24),(R Z4918 u120 120),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u42 Z2154 42),Z5978,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3118,Z6690,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z621 15),Z4208,Z7808,(R u15 Z621 15)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z5098 u112 112),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u102 Z2383 102),Z6118,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3257 127),Z6846,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4502 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1546,(R Z5303 u112 112),Z1546,Z1546⟩,⟨(R u113 Z2633 113),Z6256,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R Z7042 u82 82),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32135 ok32135)
