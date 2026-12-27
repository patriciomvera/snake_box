import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s38936 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490079) (lf 115455700910088) (lf 90117)) (node (lf 10773348927599370608674) (lf 702640710196887568) (lf 7969840214434912895026) (lf 10773348927599370608674)) (node (lf 860231) (lf 136347495596084) (lf 860231) (lf 860231)) (node (lf 7181262891) (lf 1062972118612672548) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559941) (lf 3424599) (lf 7969876222341210996748) (lf 15944059559941)) (node (lf 16040452239) (lf 8265069165716397735952) (lf 7969885260326791331908) (lf 16040452239)) (node (lf 6510206993) (lf 8855446067257749012544) (lf 6510206993) (lf 6510206993)) (node (lf 16846315699) (lf 1062954527768805432) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 89619861700624) (lf 891794097059708948) (lf 1237015)) (node (lf 100617327796375) (lf 927827290783072284) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 76972189384712) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410180837560) (lf 118760074444888) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 121506840682645) (lf 102265520603188) (lf 8707809048879858073636) (lf 121506840682645)) (node (lf 68723570810909) (lf 1008923970718318636) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929471084095537184) (lf 972882532268441612) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 882796790993436680) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 8117234002149041668108) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 79170474704912) (lf 1062947375842918450) (lf 15503581351)) (node (lf 50033081278475) (lf 8265006136212335362102) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 1004410480452206634) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154255887) (lf 3162467) (lf 9003001976861882023948) (lf 3154255887)) (node (lf 32439284441139) (lf 8855419019271705673744) (lf 9003002007648207601732) (lf 32439284441139)) (node (lf 133605092909203) (lf 9298140911126400680014) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028083) (lf 1062952873400983612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416458901) (lf 1134996725959720976) (lf 747687705076613156) (lf 12416458901)) (node (lf 136902151184567) (lf 9150666010240467468316) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626072694859) (lf 122608163454984) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 129757338239080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 1135007172595253302) (lf 8117414160427787976742) (lf 778273)) (node (lf 516143) (lf 1008901980485484590) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1004396185324437524) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 846774590507466760) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 6936723446222775697420) (lf 13221666949)) (node (lf 129205167055019) (lf 837748699420852240) (lf 8117513249515194957880) (lf 129205167055019)) (node (lf 15906463941) (lf 8043645209526441345082) (lf 15906463941) (lf 15906463941)) (node (lf 7449960495) (lf 846774592856358962) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140957193) (lf 3277173) (lf 7231871355800711905300) (lf 1140957193)) (node (lf 8929061901273685835922) (lf 981870486713892892) (lf 990907373722501202) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 1135030259721961556) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 122608700686404) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 100066497314860) (lf 7748434241857140441124) (lf 10537361555)) (node (lf 138001394393267) (lf 138546787024940) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 120959097602056) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180221) (lf 990868890009567240) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564823) (lf 113260637093966) (lf 7231970447087142141994) (lf 1564823)) (node (lf 17248559289) (lf 8855446057362144362542) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 81370840555540) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 1062950674377408520) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2885787659) (lf 3227973) (lf 8707664920497642422284) (lf 2885787659)) (node (lf 59927477723149) (lf 837748701165731856) (lf 891816087292264508) (lf 59927477723149)) (node (lf 5302214727) (lf 927847081992372288) (lf 5302214727) (lf 5302214727)) (node (lf 13577380161132323242088) (lf 122607492726834) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161207443) (lf 3441021) (lf 6936804515414115024916) (lf 14161207443)) (node (lf 64325255864341) (lf 1116978477548339228) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 9150666044325327929434) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 111057654505546) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237020685) (lf 136350381572140) (lf 9002857874867945439268) (lf 51129237020685)) (node (lf 35738222026781) (lf 1080969471201902636) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980386013) (lf 1004393985764278284) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 81370839941128) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1581217) (lf 1008926176385433690) (lf 8707755008982864412714) (lf 1581217)) (node (lf 5839118407) (lf 1080966172666970164) (lf 5839118407) (lf 5839118407)) (node (lf 6912794663) (lf 882810541331480612) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 1062957271447273480) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 1098997064119549960) (lf 155659)) (node (lf 15369281669) (lf 7895909104260166680592) (lf 9002857882564526833714) (lf 15369281669)) (node (lf 7047012361) (lf 1008926169741606964) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 1004410480183771174) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997286160605194) (lf 3440987) (lf 891789699013197836) (lf 9887652997286160605194)) (node (lf 131403384938639) (lf 963849490866536464) (lf 909834883848290372) (lf 131403384938639)) (node (lf 925713) (lf 9298239982621621616704) (lf 925713) (lf 925713)) (node (lf 68727329415221) (lf 882808887433527356) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237139) (lf 89619861766160) (lf 8117513229723985657876) (lf 1237139)) (node (lf 9076653869361651925158) (lf 981870486714220572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 122605478772744) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255332411) (lf 1062972122102333528) (lf 8255332411) (lf 8255332411))) (node (node (lf 121506572181645) (lf 123156241842228) (lf 9002983975657512042532) (lf 121506572181645)) (node (lf 139101174472891) (lf 1008926169741606956) (lf 139101174472891) (lf 139101174472891)) (node (lf 9445746397716005191840) (lf 1004423672578670604) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056415) (lf 828755793682972680) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 6272631652368769122316) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1080943082922672144) (lf 8117414170323392626744) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 1008906378532257846) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 1004418177033715754) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5301985295) (lf 3211625) (lf 6272631656766815633428) (lf 5301985295)) (node (lf 63225878470707) (lf 9150593946049359642640) (lf 8117513257211776352326) (lf 63225878470707)) (node (lf 1089990970752647314) (lf 9150666037728258162766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555110105330) (lf 1004411581708681284) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 101165808402580) (lf 819744752848519196) (lf 7231889378995314442276) (lf 101165808402580)) (node (lf 1581241) (lf 95663149137964) (lf 1581241) (lf 1581241)) (node (lf 121510733439179) (lf 108864469516296) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 1099008064269221996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778255) (lf 981886984287633466) (lf 909818391173873702) (lf 778255)) (node (lf 1564847) (lf 8264961095818015064110) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 846758100181942292) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 945853783786012680) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 6936741460621285212172) (lf 4764803079)) (node (lf 1053937981793255562) (lf 963849490866274320) (lf 9003002001051137835064) (lf 1053937981793255562)) (node (lf 15906463885) (lf 9298023806540972556346) (lf 15906463885) (lf 15906463885)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662170764) (lf 3375481) (lf 7231889370199221420052) (lf 87970662170764)) (node (lf 64325255864371) (lf 1134992876326191132) (lf 9003074072938827055186) (lf 64325255864371)) (node (lf 48933972254741) (lf 8265123247394833252438) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 1098986074036666436) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 107215269134380) (lf 9002812838871671652388) (lf 12550627475)) (node (lf 102816351084699) (lf 1116992771199516716) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 6980100104) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719037) (lf 738671705165299720) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627507527822) (lf 1135020366734786638) (lf 8117414162626811232298) (lf 8191210140627507527822)) (node (lf 581699) (lf 9298239972726016966702) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1062972117538930708) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 909830483788398600) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033517067) (lf 3162439) (lf 7969822179145682452492) (lf 5033517067)) (node (lf 1433647) (lf 9150422809263519252496) (lf 8117513251714218213436) (lf 1433647)) (node (lf 113813078204559) (lf 9298086860234290741312) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 1098983324385181746) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7231970434992514236436) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 8264961085922410414108) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 9298240000213807661152) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 1098989372571549770) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663781805736280084) (lf 819750800632234030) (lf 8117450188125295378468) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 981897974504865836) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520860) (lf 860285394758287372) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056879) (lf 801730896981164040) (lf 1056879) (lf 1056879))) (node (node (lf 15101075617) (lf 1080983770423492698) (lf 990885383489945642) (lf 15101075617)) (node (lf 118211393151111) (lf 105558753935412) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 909832139095752740) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 972886377069330440) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 129749620686856) (lf 1204357)) (node (lf 56628540203047) (lf 9150287701274697891856) (lf 9002893911361545863218) (lf 56628540203047)) (node (lf 7047159877) (lf 1080987063388209204) (lf 7047159877) (lf 7047159877)) (node (lf 16846250155) (lf 1062972118746890278) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940491) (lf 3277149) (lf 8117513225325939146764) (lf 9731940491)) (node (lf 1974447) (lf 1116971880478834704) (lf 8707809066472044118084) (lf 1974447)) (node (lf 47834460741651) (lf 1008919572671791182) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528305913909) (lf 972882535489667132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 927831143100301328) (lf 972858890352525332) (lf 12282159251)) (node (lf 1515577) (lf 1134992876326518812) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 105014500835336) (lf 15101272279) (lf 15101272279)) (node (lf 16980599019) (lf 120953259155548) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117288054694580748428) (lf 138549404860468) (lf 1062939679261524004) (lf 8117288054694580748428)) (node (lf 138551351550138) (lf 1080987063388209196) (lf 138551351550138) (lf 138551351550138)) (node (lf 942181) (lf 1062954524816015372) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 909820588183601160) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 7231862344203410636812) (lf 4630618117)) (node (lf 1515685) (lf 783705505637187600) (lf 7305793459875714990136) (lf 1515685)) (node (lf 13893197963) (lf 8265123229802647207990) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 105014769811498) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892722831) (lf 3309933) (lf 7231862348601457147924) (lf 13892722831)) (node (lf 102816619585683) (lf 9298275985030361579536) (lf 1062958370959196230) (lf 102816619585683)) (node (lf 64327403610195) (lf 1008923970718318676) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 945863686705791044) (lf 2023543) (lf 2023543))) (node (node (lf 118759605141654) (lf 89620667334684) (lf 8117333094534983532580) (lf 118759605141654)) (node (lf 1531963) (lf 102258474123308) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 111057050353672) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 765688905285599240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 7748434245155675324458) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 927837186387722286) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 1004411578487455764) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 1098976173398310920) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 8117333081340843999244) (lf 11208351879)) (node (lf 24741897609229) (lf 1116971880478572560) (lf 7305793462074738245692) (lf 24741897609229)) (node (lf 15906611341) (lf 981886979388637242) (lf 15906611341) (lf 15906611341)) (node (lf 16040911055) (lf 945860937054306354) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 3473785) (lf 6789203541226405904404) (lf 5570207763)) (node (lf 29140480991253) (lf 819740897712701468) (lf 9003074076237361938520) (lf 29140480991253)) (node (lf 64327672045589) (lf 8855446079352376918102) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393785) (lf 108858631249990) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698373275) (lf 117658683621420) (lf 828752498369429540) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 1008908577555300396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839366271999406669852) (lf 129757338238984) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527069) (lf 828743699054886920) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346513) (lf 131948912214051) (lf 7305793452179133595690) (lf 4362346513)) (node (lf 1630403) (lf 963870381587218484) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 860280998322323492) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 103361072824328) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624254603) (lf 3293515) (lf 7231970430594467725324) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 8043645186436697161744) (lf 8707836083671761879100) (lf 11142328850567594852390)) (node (lf 999912930287337614) (lf 1116998268757901376) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255332435) (lf 1004411580903374904) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 9002857866071852417044) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 8264979100320919928860) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 105014769737770) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283577) (lf 115461539561554) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86322065875085) (lf 95663149137955) (lf 7969885242734605287460) (lf 86322065875085)) (node (lf 35738221977645) (lf 1135020364117164076) (lf 35738221977645) (lf 35738221977645)) (node (lf 778327) (lf 860290892316508172) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 891802890870751240) (lf 1007711) (lf 1007711))) (node (node (lf 352291) (lf 1117015863829921888) (lf 9003074050948594499626) (lf 352291)) (node (lf 1035941177349128326) (lf 1135012667535654964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 972882533879054372) (lf 8121032805) (lf 8121032805)) (node (lf 3375389) (lf 1098987168514752520) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 6272559594774731063308) (lf 1335431)) (node (lf 10847144907794593103878) (lf 819734300642869264) (lf 909824988243640370) (lf 10847144907794593103878)) (node (lf 729097) (lf 1135039055815114804) (lf 729097) (lf 729097)) (node (lf 68726792478765) (lf 1004403883382341674) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10537279629) (lf 3440993) (lf 8707836057283482812428) (lf 10537279629)) (node (lf 1974417) (lf 8855401004873196158992) (lf 8707836088069808390212) (lf 1974417)) (node (lf 102158438020455122562727954) (lf 8265105228598277226574) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582258228) (lf 1004423675799896124) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429905047) (lf 1008895936393117712) (lf 9003001981259928535060) (lf 14429905047)) (node (lf 66524816023605) (lf 8855419025868775440412) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 122607492284424) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 1062972122370768988) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615890572) (lf 927841589735833654) (lf 765703203097755686) (lf 8117414157133615890572)) (node (lf 138551351550108) (lf 1135039055815114796) (lf 138551351550108) (lf 138551351550108)) (node (lf 106994141370981130044981282) (lf 860277698713649172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 93465468026888) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 8117306059743079727116) (lf 10000375941)) (node (lf 58827831894059) (lf 8855220860888101011472) (lf 8707746009480191049784) (lf 58827831894059)) (node (lf 129207314800843) (lf 9298167919530025418806) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 1062972119015325738) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706439) (lf 3457393) (lf 8117306064141126238228) (lf 13892706439)) (node (lf 837769598262853778) (lf 864776894657429532) (lf 1098989367538286666) (lf 837769598262853778)) (node (lf 51132995624981) (lf 1117012562409111636) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 1004421477313478724) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 1116982328255512604) (lf 6789203550022498926628) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 119852807651372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 118760074313736) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 882782497342062600) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269903) (lf 1008911880586788928) (lf 6936804527508742930474) (lf 1269903)) (node (lf 141300197728441) (lf 1008901980485746734) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 972882532805312532) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 945857082320945160) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 6789203536828359393292) (lf 13356032135)) (node (lf 59926403964941) (lf 8043600150440423374864) (lf 882808888037507132) (lf 59926403964941)) (node (lf 129757137682572) (lf 8855446063959214129210) (lf 129757137682572) (lf 129757137682572)) (node (lf 1974385) (lf 990896933328093234) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 3219847) (lf 7969795161945964691476) (lf 10403094675)) (node (lf 33538930286613) (lf 85767544537116) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587207) (lf 9298239994716249522262) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 1004418179181199434) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537051025421) (lf 123156241842220) (lf 7969840206738331500580) (lf 33537051025421)) (node (lf 9224227823600260169882) (lf 105558753935404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977949) (lf 860268902083624972) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 909808493555515400) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805813393) (lf 1008923975214694486) (lf 882798992432857130) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 1135007169977434164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008066820014244) (lf 1004403882979688484) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211529) (lf 909834881834975240) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624369291) (lf 3277139) (lf 8707709956493916209164) (lf 13624369291)) (node (lf 11745452175) (lf 9298023783451228373008) (lf 9003002003250161090620) (lf 11745452175)) (node (lf 794703) (lf 8855401031261475225664) (lf 794703) (lf 794703)) (node (lf 16443662547) (lf 972878680957845560) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645553156100) (lf 95668450910254) (lf 8117450179329202356244) (lf 10182981059645553156100)) (node (lf 65424633159703) (lf 8265006121918684200988) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 107764958093380) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284664) (lf 1062964968028889170) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230797) (lf 1080959579020197934) (lf 909817291662245924) (lf 121506572230797)) (node (lf 68723839311917) (lf 131948912214060) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827031) (lf 882782499154460684) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 990882084149297160) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1400995) (lf 1135039058432458864) (lf 828760194950823986) (lf 1400995)) (node (lf 5973270597) (lf 1117005965339246644) (lf 5973270597) (lf 5973270597)) (node (lf 7315742795) (lf 105014367158308) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 111057654333448) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 1098993765584617480) (lf 155653)) (node (lf 10773348923200854310916) (lf 7084252365015470014480) (lf 8117414167024857743410) (lf 10773348923200854310916)) (node (lf 581641) (lf 138546787287092) (lf 581641) (lf 581641)) (node (lf 16040960235) (lf 1098983323445657636) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957921293) (lf 3490135) (lf 882782499758440460) (lf 24740957921293)) (node (lf 96218744414351) (lf 8855364976076177129488) (lf 891820485338775620) (lf 96218744414351)) (node (lf 7583948817) (lf 9150593972437638709312) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 1062972119954849848) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 79169333854224) (lf 9002902902068126203924) (lf 5838659603)) (node (lf 135801968418983) (lf 8043708243428550230044) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769431) (lf 122604941836296) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 118754235899992) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 105564055535668) (lf 9002956954059747770404) (lf 103914654638221)) (node (lf 68723570745373) (lf 1080981565829988396) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345474265) (lf 1004421473555382284) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105535) (lf 945847186716147720) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1089541) (lf 3359023) (lf 666609717644263436) (lf 1089541)) (node (lf 12282290311) (lf 963849490866208784) (lf 1098976173398753330) (lf 12282290311)) (node (lf 12175328519692063694914) (lf 8855301946572114755638) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 909832139498405930) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301739535) (lf 3195235) (lf 1062926485121990668) (lf 5301739535)) (node (lf 32439150206995) (lf 9150566924451595370512) (lf 1062957271447568452) (lf 32439150206995)) (node (lf 1089990970954113218) (lf 8855446074954330406990) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028069) (lf 1062972120223285308) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14563942549) (lf 89620667007004) (lf 6567806592340562624548) (lf 14563942549)) (node (lf 1515703) (lf 9298239962830412316700) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357961290) (lf 107764957872136) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 134153237332072) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 864793393975787578) (lf 846767996390572070) (lf 221207)) (node (lf 1581247) (lf 1116988373152989230) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 860285395295158292) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 882803388063301640) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 747674510937079820) (lf 13221798021)) (node (lf 129205167022219) (lf 864770297587728400) (lf 9002956965054864048184) (lf 129205167022219)) (node (lf 13624713357) (lf 8265006138411358617658) (lf 13624713357) (lf 13624713357)) (node (lf 7449731119) (lf 1004406082942500914) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 3309941) (lf 9002758786880050085908) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 1008892084880769052) (lf 9003002015344788996178) (lf 33538930286643)) (node (lf 64327672078421) (lf 1117024657037197396) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 1062957277017636932) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 107214597963820) (lf 7969795170742057713700) (lf 10537361547)) (node (lf 103916399583387) (lf 864791188308672556) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 120952655151112) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067049149) (lf 76972793364488) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826967) (lf 1008919577168183374) (lf 7453331375972059414570) (lf 1826967)) (node (lf 17248559265) (lf 9150593962542034059310) (lf 17248559265) (lf 17248559265)) (node (lf 7315693637) (lf 122605479460884) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 1098979471933243400) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 5033271307) (lf 3260741) (lf 9002812825677532119052) (lf 5033271307)) (node (lf 11068316684945203691532) (lf 8043618164838932889616) (lf 8117477222917199183932) (lf 11068316684945203691532)) (node (lf 7449731147) (lf 8265069192104676802624) (lf 7449731147) (lf 7449731147)) (node (lf 16175194349) (lf 1062954527366152242) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013756563) (lf 3473789) (lf 828743702276407316) (lf 12013756563)) (node (lf 33538661720085) (lf 1134992876326256668) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 9298239996915272777818) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643491687329514818043960) (lf 122609103339594) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384569877) (lf 136352529055788) (lf 7305793448880598712356) (lf 51131384569877)) (node (lf 68723839311931) (lf 1116998268757737516) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101304989) (lf 860280996711710732) (lf 15101304989) (lf 15101304989)) (node (lf 9445872510601273245884) (lf 1062930883167813640) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1843361) (lf 1080983764853276707) (lf 909820590197129258) (lf 1843361)) (node (lf 56630687883271) (lf 1116994970222805044) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 882795693293994020) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 1098986069003108360) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 120953259130888) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 8043483056850111528976) (lf 7305793456577180106802) (lf 125355399856260)) (node (lf 729157) (lf 1080983764853276724) (lf 729157) (lf 729157)) (node (lf 16040943819) (lf 1004423674323501094) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997285959254020) (lf 3490139) (lf 8707754992490189996044) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 981863889644453904) (lf 7969939303522319876164) (lf 8781505959233624260750)) (node (lf 7584096273) (lf 9298276011418640646208) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867093) (lf 1004410481660166204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 819744752043212816) (lf 945837292588253204) (lf 1237127)) (node (lf 9076653869361651925142) (lf 1008892084881096732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 105014366601224) (lf 8120901717) (lf 8120901717)) (node (lf 8255266875) (lf 1098997069152944216) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730837) (lf 131952334995508) (lf 990882084955062308) (lf 121508719730837)) (node (lf 139100906021021) (lf 1080983764853276716) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564941984) (lf 105012756545548) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 846770192460890120) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 6567779557548658819084) (lf 4630585349)) (node (lf 1368229) (lf 1116971880478507024) (lf 846777891995222072) (lf 1368229)) (node (lf 99740291233317385788735498) (lf 1116992771199762486) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 972882534281707562) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956875) (lf 3178861) (lf 6567779561946705330196) (lf 9731956875)) (node (lf 92484965266054652776169490) (lf 9298167898639304491024) (lf 972886378143219782) (lf 92484965266054652776169490)) (node (lf 8929206034056095482002) (lf 9298239990318203011150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355885498596) (lf 909834889686761540) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 118757994446996) (lf 837759151358033948) (lf 7305676355290286866468) (lf 118757994446996)) (node (lf 16711688377) (lf 1008901980485435436) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 108858027065352) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 1099008066416705644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614215221262) (lf 1008908582051905594) (lf 1062940778773151782) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 8855274920576303972398) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1004406080929234964) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 972875381952888840) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 7231889365801174908940) (lf 4764852231)) (node (lf 1053944578863022218) (lf 981863889644191760) (lf 1062950674377801784) (lf 1053944578863022218)) (node (lf 15906611397) (lf 927843783457488954) (lf 15906611397) (lf 15906611397)) (node (lf 16175194287) (lf 1004411580500721714) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3408249) (lf 8117333085738890510356) (lf 1204243)) (node (lf 33538661834789) (lf 783712102706954268) (lf 9003002018643323879512) (lf 33538661834789)) (node (lf 64327403610133) (lf 8855419057754612645974) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 1099000917779185732) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 113260637044780) (lf 6936804524210208047140) (lf 14698111123)) (node (lf 138001260109995) (lf 1135007169977434156) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 14966128648) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 747678904554258440) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214830097) (lf 119857706909780) (lf 846770195413827626) (lf 2214830097)) (node (lf 614467) (lf 837769590141796404) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1098983322371915796) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 945859281344233480) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597722763) (lf 3162443) (lf 828739304229896204) (lf 9597722763)) (node (lf 25841409253391) (lf 7600923328666862616592) (lf 945859282820808764) (lf 25841409253391)) (node (lf 131405532717199) (lf 981890277923520576) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 1099000916571226162) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 3383707) (lf 7748479269057321205780) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 8855256896282189807644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 9298276029010826690656) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 1099000918181838922) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280076) (lf 837765199141748782) (lf 882795693897973796) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 1008919572671741996) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 1004400582834143244) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 828752495148040200) (lf 1056863) (lf 1056863))) (node (node (lf 1335331) (lf 1117012565295038554) (lf 8707854088174666743850) (lf 1335331)) (node (lf 127008023044231) (lf 1008911876090232884) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 1004413778584485924) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 990900775847247880) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 134148204068872) (lf 1335429)) (node (lf 56628003266567) (lf 9297861653864642740240) (lf 7969885250431186681906) (lf 56628003266567)) (node (lf 5973254153) (lf 1117015860944044084) (lf 5973254153) (lf 5973254153)) (node (lf 15772246187) (lf 1099000915765919782) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246859) (lf 3293533) (lf 945832894541742092) (lf 10537246859)) (node (lf 12953444497) (lf 1134986279256752144) (lf 9002956971651933814852) (lf 12953444497)) (node (lf 50033618214931) (lf 1080977167783460942) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329300533) (lf 1004421476776607804) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429642899) (lf 927848735286345744) (lf 9002983966861419020308) (lf 14429642899)) (node (lf 35737953558581) (lf 8043744272225569259548) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885015) (lf 122606686879752) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 122610311299164) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939732) (lf 138546787147828) (lf 1098968476817358884) (lf 8117414157133615939732)) (node (lf 1135012671898730652) (lf 1117015860944044076) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876647) (lf 1062972117002059788) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 945849385739436040) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 7305649320498383061004) (lf 2483200005)) (node (lf 12349391012) (lf 7895990169053459496976) (lf 7748515317645549535288) (lf 12349391012)) (node (lf 15772377291) (lf 9298140897932261146678) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 93465468461098) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 3342701) (lf 7305649324896429572116) (lf 11745222795)) (node (lf 133603213631667) (lf 85765396987932) (lf 1098987168515031110) (lf 133603213631667)) (node (lf 48933972369429) (lf 1117010363385823316) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 945863680263340100) (lf 8121147495) (lf 8121147495))) (node (node (lf 118759605141652) (lf 981874339434151964) (lf 765702103586127908) (lf 118759605141652)) (node (lf 33539064487979) (lf 105557411659820) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 122609103093768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 801717702841434120) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564833) (lf 927847087293972544) (lf 801734199140040746) (lf 1564833)) (node (lf 11806492703664705601568) (lf 8265069182209072152622) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990819) (lf 909832138022010900) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 846777889042399240) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 765688909446594572) (lf 13355835527)) (node (lf 59926403964965) (lf 1134986279256490000) (lf 7748515319844572790844) (lf 59926403964965)) (node (lf 129757137682628) (lf 1008908577555513402) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040911023) (lf 1004418177570586674) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 3506553) (lf 6936777493816350752788) (lf 3422773267)) (node (lf 64324987412517) (lf 837755296490618908) (lf 1062970465587101788) (lf 64324987412517)) (node (lf 64327135043605) (lf 9150593984532266614870) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621122617) (lf 122608834904134) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 8043618171440365453450) (lf 117660831105068) (lf 8707691955289546227748) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 1080966172666970156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492374438441811996) (lf 134153237331976) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527037) (lf 846758097832804360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509830161) (lf 131952334995540) (lf 7748515309948968140842) (lf 6509830161)) (node (lf 1663171) (lf 981884780365135924) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 765702102982148132) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 1062952873400696840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476787339) (lf 3342667) (lf 7969840193544191967244) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 8265006115321614434320) (lf 9002983988851651575868) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 1135012667535818816) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 909832140437930040) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981059645553156114) (lf 3539327) (lf 7305793440084505690132) (lf 10182981059645553156114)) (node (lf 31339772796951) (lf 9150422815860589019164) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 105015306608690) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 115455701016658) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103914386186389) (lf 95668451049518) (lf 891802893152731172) (lf 103914386186389)) (node (lf 35738221977629) (lf 117653516222508) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 846753702135431180) (lf 778319) (lf 778319)) (node (lf 974959) (lf 909817289648668680) (lf 974959) (lf 974959))) (node (node (lf 417827) (lf 1135030262339436640) (lf 6936804531906789441586) (lf 417827)) (node (lf 1035945575395639430) (lf 113255335444532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098345) (lf 1004421475165995044) (lf 8121098345) (lf 8121098345)) (node (lf 3391773) (lf 945866977925742600) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 6567707499954620760076) (lf 1204363)) (node (lf 10847144912192639614982) (lf 837748699420786704) (lf 972875383026942002) (lf 10847144912192639614982)) (node (lf 860169) (lf 1135043453861691444) (lf 860169) (lf 860169)) (node (lf 62129722662957) (lf 860290894329774122) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10537246853) (lf 3490145) (lf 9002983962463372509196) (lf 10537246853)) (node (lf 16174817425) (lf 9150548910053085855760) (lf 9002983993249698086980) (lf 16174817425)) (node (lf 102158438020456222074355730) (lf 8855401038958056620110) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 103361073111100) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416376981) (lf 1080953530431176720) (lf 1062930883168501780) (lf 12416376981)) (node (lf 1405189058732695604) (lf 9298140883638609985564) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 51133398278219) (lf 122607894986760) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 1099000919389798492) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 981884785264377910) (lf 6789203551122010554406) (lf 270363)) (node (lf 532543) (lf 1135043453861691436) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 738671709124853780) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 1062942977795899400) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 738667311682322444) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 9150368766067990708240) (lf 9002893914660080746552) (lf 90068884478223274941366282)) (node (lf 129206509461643) (lf 9150666024534118629430) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 1098983323848310826) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3482023) (lf 738671709728833556) (lf 13892968591)) (node (lf 1089973376620322978) (lf 927827290380140572) (lf 8117540285406610391122) (lf 1089973376620322978)) (node (lf 64327135158341) (lf 1135026961187029076) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 1004423676336767044) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959644179) (lf 1134996726765027356) (lf 6936777502612443775012) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 123151745187884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 118753631862792) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245805) (lf 891789696731021320) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564827) (lf 1080969474624847936) (lf 828755796904312874) (lf 1564827)) (node (lf 12953559201) (lf 1080959575597416494) (lf 12953559201) (lf 12953559201)) (node (lf 7852597349) (lf 1004421474092253204) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 972878680487821320) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 891803995751956615) (lf 3522881) (lf 6936777489418304241676) (lf 891803995751956615)) (node (lf 33538124849165) (lf 8264961079325340647440) (lf 8707746011679214305340) (lf 33538124849165)) (node (lf 1062970471896088716) (lf 9150593969139103825978) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856946281) (lf 1004423675128807474) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 3375485) (lf 801722104512135188) (lf 12013707411)) (node (lf 64325524332597) (lf 981870486713958428) (lf 64325524332597) (lf 64325524332597)) (node (lf 65426781003799) (lf 8855446081551400173658) (lf 65426781003799) (lf 65426781003799)) (node (lf 66527500640313) (lf 972888583004946506) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888187405) (lf 123158389325868) (lf 8117414159328276348964) (lf 18143888187405)) (node (lf 1548349) (lf 963875879145439276) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 1004384090159480844) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131196) (lf 945837291111350280) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12953329821) (lf 1008923977362178134) (lf 8707746001783609655338) (lf 12953329821)) (node (lf 15369543813) (lf 864793387331960884) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 860290893927120932) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 945863679390810120) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624500363) (lf 3424597) (lf 9002857861673805905932) (lf 13624500363)) (node (lf 16040452267) (lf 927820693713305616) (lf 1062952873401057340) (lf 16040452267)) (node (lf 925775) (lf 8265123235300205346880) (lf 925775) (lf 925775)) (node (lf 16443662515) (lf 1004423675531460664) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312403) (lf 119857706909763) (lf 882786897804951572) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 8855301932278463594524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 115461539487826) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812229816) (lf 1062972121699680338) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121508719730843) (lf 1116988376039227438) (lf 7969939285930133831716) (lf 121508719730843)) (node (lf 68723839311901) (lf 136347495596076) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 1004410478438940684) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 90166933094408) (lf 2105595) (lf 2105595))) (node (node (lf 1466531) (lf 1135043456478969976) (lf 8707691962986127622194) (lf 1466531)) (node (lf 7047012421) (lf 119852807913524) (lf 7047012421) (lf 7047012421)) (node (lf 7315742763) (lf 90166933577764) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 1098989367538040840) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 118754235842568) (lf 90119)) (node (lf 10773348927598900822020) (lf 7600761199080276983824) (lf 846774593460338738) (lf 10773348927598900822020)) (node (lf 7047159879) (lf 1008923970718318644) (lf 7047159879) (lf 7047159879)) (node (lf 16846266603) (lf 1099000915631702052) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 8707745985290935238668) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 9150512881256066826256) (lf 8707755023276515573828) (lf 131403384971431)) (node (lf 925793) (lf 9298167925027583557696) (lf 925793) (lf 925793)) (node (lf 9224480056519836713138) (lf 1099000916973879352) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659591) (lf 107212047745040) (lf 909808495569223700) (lf 5838659591)) (node (lf 135801968320663) (lf 8265069172313467502620) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 105013292728328) (lf 8120901719) (lf 8120901719)) (node (lf 8389615707) (lf 122610042863704) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719763613) (lf 113260637044788) (lf 972867686445547556) (lf 121508719763613)) (node (lf 95509714816837451367415836) (lf 1117010363385823276) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1153045214564942040) (lf 990896930777956364) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056439) (lf 990883183660941320) (lf 2056439) (lf 2056439)))) (node (node (node (lf 872488965) (lf 3408175) (lf 8707529812508821061644) (lf 872488965)) (node (lf 15503646887) (lf 981863889644126224) (lf 7231970454783723536440) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 8855364996966898057270) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 1004413778987139114) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 3154239499) (lf 3309923) (lf 1098955282677825548) (lf 3154239499)) (node (lf 63225878454323) (lf 9298140877041540218896) (lf 1098986069003403332) (lf 63225878454323)) (node (lf 981902380672499858) (lf 9150593980134220103758) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 1099000917242314812) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14564139157) (lf 783715955829489692) (lf 6789167521225479897124) (lf 14564139157)) (node (lf 16711622839) (lf 9298275991627431346204) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 107758515421192) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492573) (lf 134148204068959) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 221199) (lf 927843788759089210) (lf 8707709970787567370278) (lf 221199)) (node (lf 1564859) (lf 1135002771930906670) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1004400583371014164) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 891810587452260360) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 882795696851353733) (lf 3440955) (lf 6567806579146423091212) (lf 882795696851353733)) (node (lf 837765199679471754) (lf 927820693310439440) (lf 972878681561825336) (lf 837765199679471754)) (node (lf 15906611403) (lf 8855301948771138011194) (lf 15906611403) (lf 15906611403)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956877) (lf 3342709) (lf 6567806583544469602324) (lf 9731956877)) (node (lf 31339638579237) (lf 1080949679992438812) (lf 1062964968028962898) (lf 31339638579237)) (node (lf 51133264076821) (lf 1135039055815114836) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 1062957271447494724) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 102265520603180) (lf 801730900605157412) (lf 12550643867)) (node (lf 138001394393259) (lf 100061195714604) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 122610311200776) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 1062926485121237000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564815) (lf 1008919579315667022) (lf 7748479281151949111338) (lf 1564815)) (node (lf 9445602264933595545760) (lf 9298167915131978907694) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315693605) (lf 1062954525352886292) (lf 7315693605) (lf 7315693605)) (node (lf 9482761497348356702400) (lf 882808885621522440) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 5033287691) (lf 3293509) (lf 6936804511016068513804) (lf 5033287691)) (node (lf 11068532865973856059428) (lf 8264979093723850162192) (lf 909830485801779260) (lf 11068532865973856059428)) (node (lf 5302214671) (lf 8855365002464456196160) (lf 5302214671) (lf 5302214671)) (node (lf 17248952557) (lf 1062947375842844722) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161240211) (lf 3506557) (lf 8707691946493453205524) (lf 14161240211)) (node (lf 64325524299813) (lf 7084369465202851627036) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415315) (lf 9298276025712291807322) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 1062960575552520266) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51131384569869) (lf 138549404860460) (lf 7748515306650433257508) (lf 51131384569869)) (node (lf 33539064504365) (lf 1135012667535654956) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218653) (lf 765688908842614796) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 1098959680723648520) (lf 1056891) (lf 1056891))) (node (node (lf 12953329809) (lf 1080983768276009050) (lf 972870984980430890) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 1135009369000722484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1004410480049553444) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 909835981346619400) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1062970465587003400) (lf 1106053)) (node (lf 1368103) (lf 8264843985735028801552) (lf 7969876243231931924530) (lf 1368103)) (node (lf 860229) (lf 1117012562409111604) (lf 860229) (lf 860229)) (node (lf 16040943787) (lf 105014501376038) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605188) (lf 3539291) (lf 909804097522712588) (lf 9887652997286160605188)) (node (lf 1581231) (lf 1008885487811330064) (lf 8117513256112264724548) (lf 1581231)) (node (lf 1728595) (lf 963883575726997582) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 1004413780195098684) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1499287) (lf 837759150552727568) (lf 9002956945263654748180) (lf 1499287)) (node (lf 9076653869361651826838) (lf 1080949679992766492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 90166329114632) (lf 8120967257) (lf 8120967257)) (node (lf 8255135803) (lf 1099000919121363032) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730829) (lf 136350381572148) (lf 8707854084876131860516) (lf 121508719730829)) (node (lf 139101174472861) (lf 1117012562409111596) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564909216) (lf 76972794044428) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023663) (lf 882798990016725000) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 6789140486433576091660) (lf 1409392645)) (node (lf 12416508069) (lf 1134986279256424464) (lf 8707709980683172020280) (lf 12416508069)) (node (lf 14698537163) (lf 8043744286519220420662) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 990896932791222314) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956871) (lf 3244397) (lf 6789140490831622602772) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 9150666003643397701648) (lf 9002983994349209714758) (lf 92487031301390908245950482)) (node (lf 51133264076883) (lf 9298276019115222040654) (lf 51133264076883) (lf 51133264076883)) (node (lf 138554908754148) (lf 909834883244310596) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 972878685320429716) (lf 864780749122306076) (lf 7748398213060121411620) (lf 972878685320429716)) (node (lf 16711688377) (lf 1116988373152940076) (lf 16711688377) (lf 16711688377)) (node (lf 138003407790235) (lf 122608834625544) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 666609712007053320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 1080966176089964602) (lf 6789203553321033809962) (lf 1319067)) (node (lf 11806208975238779568160) (lf 864786791604420654) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925315) (lf 882810540257738772) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 990889780730806280) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764917767) (lf 3277117) (lf 7305676342096147333132) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 1008885487811067920) (lf 1098979471933636664) (lf 8633913991695749628042)) (node (lf 14832672909) (lf 8265069188806141919290) (lf 14832672909) (lf 14832672909)) (node (lf 16040943823) (lf 909832140035276850) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 3424633) (lf 765693307493105684) (lf 1812111379)) (node (lf 33538661834773) (lf 8264925057125391384604) (lf 1062968266563846232) (lf 33538661834773)) (node (lf 64327672045637) (lf 9150566962934502342742) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 972886377539240006) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627467) (lf 10939433004) (lf 7231952429390097743908) (lf 12550627467)) (node (lf 138001260109979) (lf 864793387331960876) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 129755190755336) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 765693303332175880) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362346525) (lf 123156241842260) (lf 8707709972986590625834) (lf 4362346525)) (node (lf 680003) (lf 864791188308672564) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1099000914557960212) (lf 16443613413) (lf 16443613413)) (node (lf 3227907) (lf 972880879511109640) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10403029131) (lf 3244363) (lf 8707691942095406694412) (lf 10403029131)) (node (lf 61026049810471) (lf 864770298930003984) (lf 9002956967253887303740) (lf 61026049810471)) (node (lf 131405532684431) (lf 1008911876090396736) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 1004406083345154104) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 3408255) (lf 7969840197942238478356) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 9297978754052024352796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 9298276037806919712880) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 972892981051457618) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663780156267462668) (lf 864786796906020910) (lf 8707745998485074772004) (lf 85837127663780156267462668)) (node (lf 68723570860077) (lf 1080977167783411756) (lf 68723570860077) (lf 68723570860077)) (node (lf 794719) (lf 860288693293219852) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 846766893925957640) (lf 1007735) (lf 1007735))) (node (node (lf 303139) (lf 1135026963804553306) (lf 1062942977796407338) (lf 303139)) (node (lf 1035945575865442498) (lf 1080969471201902644) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1108016365720617126) (lf 945860936114782244) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293461) (lf 108858631045128) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1099008059235991560) (lf 1138823)) (node (lf 56628540137479) (lf 783705503087034384) (lf 891810589734125618) (lf 56628540137479)) (node (lf 7046995977) (lf 1135030259721961524) (lf 7046995977) (lf 7046995977)) (node (lf 9224444023324234301610) (lf 860285396771553322) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720901) (lf 3318163) (lf 9002956940865608237068) (lf 86321394720901)) (node (lf 1581201) (lf 8043744265628499492880) (lf 8117540277710028996676) (lf 1581201)) (node (lf 102158438020456222141603906) (lf 1117005965339295822) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329169461) (lf 990896933999181884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 89619862028304) (lf 990873288862040084) (lf 12282159239)) (node (lf 66524279136309) (lf 8265105201110486532124) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711950553) (lf 105014769303560) (lf 16711950553) (lf 16711950553)) (node (lf 16980598971) (lf 1062970471157170268) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939724) (lf 837769597188259894) (lf 9003074047650059616292) (lf 8117414157133615939724)) (node (lf 1135012671898730652) (lf 1135030259721961516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 1098983321835044876) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 972870983906312200) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 7748371178268217606156) (lf 4630683653)) (node (lf 1400875) (lf 8043564121643404345360) (lf 8117450199120411656248) (lf 1400875)) (node (lf 14698504331) (lf 8855446061760190873654) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 122606955855914) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706443) (lf 3285391) (lf 7748371182666264117268) (lf 13892706443)) (node (lf 133602945163411) (lf 819740897712635932) (lf 990902975675990090) (lf 133602945163411)) (node (lf 51132995625029) (lf 1008926169741606996) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 1004418178778546244) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 8707628904894762926116) (lf 1269787)) (node (lf 67623924949035) (lf 5637570604) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 115455096930312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 828739301008310280) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826977) (lf 105564055699520) (lf 8707664936990316838954) (lf 1826977)) (node (lf 11806492703664705568800) (lf 9150512897748741242926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 1004413777510744084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 882806686598234120) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 8707628891700623392780) (lf 11208417415)) (node (lf 33538124898317) (lf 7084369458605781860368) (lf 7969876248729490063420) (lf 33538124898317)) (node (lf 120959836651660) (lf 8043744288718243676218) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040714415) (lf 972882534818578482) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 3539321) (lf 7231925398996240449556) (lf 5570453523)) (node (lf 64324987412501) (lf 864776894657495068) (lf 1098999263142936668) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 9298167937122211463254) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077785) (lf 1062972120894373958) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 119857706909740) (lf 9002839860469435924516) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1116994970222805036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 134148203995144) (lf 15101305051) (lf 15101305051)) (node (lf 139104664395965) (lf 882786895388639240) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6510092321) (lf 131954482479188) (lf 7969876238833885413418) (lf 6510092321)) (node (lf 1728707) (lf 1008906378532012084) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1004396186398179364) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 1098981670956531720) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624270987) (lf 3162451) (lf 8117414146134136815628) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 8855301925681393827856) (lf 990895279094595644) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 8043744292016778559552) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 1004413779926663224) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 89620667195420) (lf 7748515297854340235284) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 9297996768450533867548) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 105015709261880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 122609640210514) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506572230805) (lf 981880387217866798) (lf 8707755005684329529380) (lf 121506572230805)) (node (lf 68723839311925) (lf 119852807913516) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 1004406080392364044) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 945846087204503560) (lf 974943) (lf 974943))) (node (node (lf 1351843) (lf 1117024659922944112) (lf 7231952437086679138354) (lf 1351843)) (node (lf 8486466157489704943750) (lf 1008919572671742004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 990896932388569124) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 972888576092618760) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3375405) (lf 7231790286609372577804) (lf 1335435)) (node (lf 12282355879) (lf 864770297587662864) (lf 9002983983354093436978) (lf 12282355879)) (node (lf 7047159817) (lf 837769591886659638) (lf 7047159817) (lf 7047159817)) (node (lf 68727060930605) (lf 882810541734133802) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 702640716170477700) (lf 3514795) (lf 990868890815528972) (lf 702640716170477700)) (node (lf 131954281660560) (lf 9298122862643030704144) (lf 990899677141106756) (lf 131954281660560)) (node (lf 133605361377491) (lf 8265123242996786741326) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676543674628493180980) (lf 122608163815484) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14563860629) (lf 1116982327450206224) (lf 1098959680724336660) (lf 14563860629)) (node (lf 12953526455) (lf 8855446047466539712540) (lf 12953526455) (lf 12953526455)) (node (lf 67626206978123) (lf 105015977410568) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 129755190755432) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 1008906383028650038) (lf 6936777503711955402790) (lf 270359)) (node (lf 516155) (lf 864786790262145070) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1004392886789505044) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 1098971775351734280) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 8707601870102859120652) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 9297942718657935556624) (lf 891813888269008952) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 9298276005921082507318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 1099000916034355242) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 8707601874500905631764) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 85767544471580) (lf 8707836095766389784658) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 1080987063388209236) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 107764958167108) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 95668450738220) (lf 7231925407792333471780) (lf 3959644171)) (node (lf 103916399648939) (lf 131948911951916) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 122610042732552) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 945832893064773640) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826971) (lf 1116998271643877440) (lf 8707691958588081111082) (lf 1826971)) (node (lf 17248559293) (lf 1135002771931168814) (lf 17248559293) (lf 17248559293)) (node (lf 7047258181) (lf 1004423673115541524) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 990893079265738760) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1188959098322862084) (lf 3547567) (lf 7748434228663000907788) (lf 1188959098322862084)) (node (lf 59927477723173) (lf 8855256889685120040976) (lf 9002893916859104002108) (lf 59927477723173)) (node (lf 129757137633420) (lf 9298167921729048674362) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584211053) (lf 105015306682418) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161191059) (lf 3391869) (lf 8707664924895688933396) (lf 14161191059)) (node (lf 31339638464533) (lf 1008892084880834588) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 9150593986731289870426) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950943320) (lf 1004421477716131914) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537319477269) (lf 131952334995500) (lf 846766896878944292) (lf 33537319477269)) (node (lf 35738222026805) (lf 981890277923356716) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853149) (lf 860277698176778252) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 972858889278226440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15100813469) (lf 1080981571400237142) (lf 9002893906963499352106) (lf 15100813469)) (node (lf 125357547602052) (lf 102260219002932) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274535) (lf 846766896274964516) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 972885277557686280) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7453250302387237781643) (lf 3490133) (lf 7305793435686459179020) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 7896134284241535614992) (lf 1098981670956892220) (lf 11745419407)) (node (lf 647185) (lf 8855419045659984740416) (lf 647185) (lf 647185)) (node (lf 16577880243) (lf 101162049855544) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 123156241842243) (lf 8707745989688981749780) (lf 10537312389)) (node (lf 101717107957911) (lf 9150449837458353291292) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 120959097626716) (lf 5973401685) (lf 5973401685)) (node (lf 1121531563521802424) (lf 1099000918718709842) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223348365) (lf 1135002774548742190) (lf 8117513238520078680100) (lf 88521223348365)) (node (lf 33538661785629) (lf 138546787287084) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 1004413776973873164) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 1062939679260966920) (lf 2105591) (lf 2105591))) (node (node (lf 1351717) (lf 702640709660016656) (lf 9002839868166017318962) (lf 1351717)) (node (lf 4765294601) (lf 123151745450036) (lf 4765294601) (lf 4765294601)) (node (lf 7449960523) (lf 122606553202724) (lf 7449960523) (lf 7449960523)) (node (lf 3408159) (lf 972892974139195400) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 1062968266563715080) (lf 155655)) (node (lf 88255274414894044026257412) (lf 702640712344371216) (lf 8707709977384637136946) (lf 88255274414894044026257412)) (node (lf 5973270537) (lf 1080981565829988404) (lf 5973270537) (lf 5973270537)) (node (lf 15906726091) (lf 1004403883113906214) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 9002893890470824935436) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 9298086833846011674640) (lf 9002902928456405270596) (lf 131403384971407)) (node (lf 794641) (lf 9150666030031676768320) (lf 794641) (lf 794641)) (node (lf 2007157) (lf 882810542942093372) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 783715955024183312) (lf 7969939277134040809492) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 8855364982673246896156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 81370235961352) (lf 6510288981) (lf 6510288981)) (node (lf 8389615675) (lf 1062968272133914712) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386137229) (lf 119857706909748) (lf 8707836070477622345764) (lf 103914386137229)) (node (lf 106115557187741) (lf 1135024762163740716) (lf 106115557187741) (lf 106115557187741)) (node (lf 1013431976714764448) (lf 990868890211549196) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056431) (lf 801734195516096520) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 9002677717688710758412) (lf 1409359877)) (node (lf 15503515783) (lf 1008885487811002384) (lf 7969840217733447778360) (lf 15503515783)) (node (lf 12175328513094792527882) (lf 981884780365381686) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 945860936517435434) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154239495) (lf 3342691) (lf 9003074034455920082956) (lf 3154239495)) (node (lf 32439284424723) (lf 8855446040869469945872) (lf 9003074065242245660740) (lf 32439284424723)) (node (lf 1089988771729391762) (lf 9298167932724164952142) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 891820484734795844) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14564139169) (lf 89620667072540) (lf 6936741473815424745508) (lf 14564139169)) (node (lf 16711622839) (lf 864786790262095916) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 122608700391432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 134155384815720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778267) (lf 102265520816186) (lf 9002893904764476096550) (lf 778267)) (node (lf 1564855) (lf 819750795330633774) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1004403881905946644) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 909824986230177800) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 6789167508031340363788) (lf 2617319431)) (node (lf 1053944579064422562) (lf 79170474770448) (lf 9002983986652628320312) (lf 1053944579064422562)) (node (lf 14832722061) (lf 9150449853951027707962) (lf 14832722061) (lf 14832722061)) (node (lf 16175194343) (lf 882803389875388466) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 3252619) (lf 6936741465019331723284) (lf 10805715085)) (node (lf 31339638579221) (lf 1116978477548273692) (lf 1098993765584797778) (lf 31339638579221)) (node (lf 64327403610181) (lf 1135043453861691476) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 1062972120760156228) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 105564055535660) (lf 8707664933691781955620) (lf 14698127515)) (node (lf 138001394393243) (lf 1008906378532012076) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 12818645000) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 1098955282677071880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826959) (lf 1080977171206242382) (lf 7969840210036866383914) (lf 1826959)) (node (lf 565315) (lf 9150666020136072118318) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1062930883168428052) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 891816085010481160) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2885902347) (lf 3342661) (lf 7231952416195958210572) (lf 2885902347)) (node (lf 11068532865973856059404) (lf 8855274904083629555728) (lf 7969939299124273365052) (lf 11068532865973856059404)) (node (lf 131405532717255) (lf 9150512907644345892928) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 1062972119552196658) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161436819) (lf 3539325) (lf 9002839851673342902292) (lf 14161436819)) (node (lf 64325524299797) (lf 819740899725983772) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415303) (lf 9150666047623862812768) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955257345633878072) (lf 1062972121162809418) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85835946946058649289785356) (lf 95668450787374) (lf 7969876235535350530084) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 113255335444524) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353181) (lf 1004396184787566604) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 765702099425329160) (lf 1056887) (lf 1056887))) (node (node (lf 15100813457) (lf 1080983764853276739) (lf 8707836073776157229098) (lf 15100813457)) (node (lf 127008023109831) (lf 927847081589604404) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1004411579561197604) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 945864778902454280) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1098999263142838280) (lf 1138821)) (node (lf 30239724199943) (lf 8855139796094808195088) (lf 882803390479368242) (lf 30239724199943)) (node (lf 565257) (lf 1135026961187029044) (lf 565257) (lf 565257)) (node (lf 16846250187) (lf 122606687420454) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3244381) (lf 7969939272735994298380) (lf 86321394720907)) (node (lf 1433745) (lf 1080943082922999824) (lf 945863680867319876) (lf 1433745)) (node (lf 50033618231379) (lf 981897974504915022) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306044981) (lf 1004418178241675324) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1761431) (lf 864780748316999696) (lf 8117540251321749930004) (lf 1761431)) (node (lf 9076653868811560468630) (lf 1116978477548601372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 122606552645640) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599027) (lf 120959097700444) (lf 16980599027) (lf 16980599027))) (node (node (lf 6936696433977169445004) (lf 136352529055796) (lf 9003001990056021557284) (lf 6936696433977169445004)) (node (lf 105565801365660) (lf 1135026961187029036) (lf 105565801365660) (lf 105565801365660)) (node (lf 876645) (lf 122604942589964) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 891806189405683720) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 6936714439023520940044) (lf 2483134469)) (node (lf 1515687) (lf 6862972500923845558288) (lf 9002857885863061717048) (lf 1515687)) (node (lf 15772278987) (lf 8265105215404137693238) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 1004423674591936554) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745239183) (lf 3260781) (lf 6936714443421567451156) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 9298239956233342550032) (lf 990900776652734534) (lf 92487031319405306755432466)) (node (lf 48933972369477) (lf 981902372551442516) (lf 48933972369477) (lf 48933972369477)) (node (lf 138555110105316) (lf 1004413780731969604) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 118759605059732) (lf 927831143905607708) (lf 7969759141945038684196) (lf 118759605059732)) (node (lf 2039993) (lf 100059182432300) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675210) (lf 111063492804616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 738667307118723080) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319063) (lf 1116994973108994106) (lf 6936777505910978658346) (lf 1319063)) (node (lf 11806492703664705601592) (lf 8265006131814288850990) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925283) (lf 1004410478975811604) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 97863514603528) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 7969759128750899150860) (lf 4765048839)) (node (lf 33538124898341) (lf 1080943082922737680) (lf 9003074058645175894072) (lf 33538124898341)) (node (lf 15906414733) (lf 9150512904345811009594) (lf 15906414733) (lf 15906414733)) (node (lf 16040943791) (lf 1004413779524010034) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 3449251) (lf 8707628896098669903892) (lf 3422724115)) (node (lf 64325524299827) (lf 8855220867485170778140) (lf 1098997064119681112) (lf 64325524299827)) (node (lf 51132995510293) (lf 9298140915524447191126) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 108864469794886) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 13086916652) (lf 7969822192339821985828) (lf 14698111115)) (node (lf 138001260044443) (lf 102260219002924) (lf 138001260044443) (lf 138001260044443)) (node (lf 12839492374438441861204) (lf 129749620613128) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224522429) (lf 801722100888010760) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830173) (lf 123158389325908) (lf 9002857878166480322602) (lf 6509830173)) (node (lf 1614019) (lf 100061195714612) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1004393987374891044) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 990895278289027080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476770955) (lf 3260747) (lf 9002839847275296391180) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 7896071233846752313360) (lf 972880880585080892) (lf 11142112669538808283150)) (node (lf 1071978770998051014) (lf 1080969471202066496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896947) (lf 1004410481391730744) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 846758100785922068) (lf 10182836931262867980292)) (node (lf 1499191) (lf 7084387479601361141788) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 105013293342740) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 1004421478253002834) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736230924) (lf 927837191689322542) (lf 9002893903664964468772) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 1117005965339246636) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1004403881369075724) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 882795691481792520) (lf 1007727) (lf 1007727))) (node (node (lf 319523) (lf 1080987066810892384) (lf 1098971775352242218) (lf 319523)) (node (lf 963883583311200390) (lf 1116998268757737524) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032807) (lf 1004418176631062564) (lf 8121032807) (lf 8121032807)) (node (lf 3326229) (lf 1062958370958917640) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 6051198665889813790732) (lf 1204359)) (node (lf 10846928735012479320070) (lf 79168327221264) (lf 9002902918560800620594) (lf 10846928735012479320070)) (node (lf 860249) (lf 1117024657037197364) (lf 860249) (lf 860249)) (node (lf 1941613) (lf 828755796300333098) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 3408225) (lf 972854492306014220) (lf 9731940485)) (node (lf 1974465) (lf 8265105194513416765456) (lf 972885278631592004) (lf 1974465)) (node (lf 102158438002440724053245970) (lf 1135020364117213262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 990895278490615868) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 981874338628845584) (lf 8707854076080038838292) (lf 14429642887)) (node (lf 66524816023607) (lf 8265123215508996046876) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354476007638) (lf 105015306240008) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315739) (lf 1062970465587028060) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414155484147122316) (lf 864791194952532022) (lf 6936741474914936373286) (lf 8117414155484147122316)) (node (lf 138551150198940) (lf 1117024657037197356) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 1099000914021089292) (lf 942187) (lf 942187)) (node (lf 1827007) (lf 990885382684229640) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 7969732107153134878732) (lf 4630814725)) (node (lf 32438747504683) (lf 8264925050528321617936) (lf 882806689014251576) (lf 32438747504683)) (node (lf 15772246155) (lf 9150593966940080570422) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 1062954526829281322) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222791) (lf 3441009) (lf 7969732111551181389844) (lf 11745222791)) (node (lf 133603213598867) (lf 837755296490553372) (lf 1062960569982451786) (lf 133603213598867)) (node (lf 64327672045651) (lf 1080983764853276756) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 972885278027612228) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 1080953531236483100) (lf 9002776810074652622884) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 117653515960364) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 122609640030216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 846753699786227720) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269911) (lf 981890282822516800) (lf 9002812842170206535722) (lf 1269911)) (node (lf 12953559225) (lf 981880382318870574) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 909828284765110280) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 9002776796880513089548) (lf 13355901063)) (node (lf 59927477723179) (lf 7896026197850478526480) (lf 8117450201319434911804) (lf 59927477723179)) (node (lf 129755929673868) (lf 8265105217603160948794) (lf 129755929673868) (lf 129755929673868)) (node (lf 8855513644349823500462) (lf 1004421476105519154) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 3187075) (lf 7305712375291212873748) (lf 10134659219)) (node (lf 33538930286629) (lf 927827290380206108) (lf 1099008059235991656) (lf 33538930286629)) (node (lf 102762974726248130400518164) (lf 9150666042126304673878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528306077753) (lf 1099000917913403462) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 119859854393388) (lf 7231970443788607258660) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 1135009369000722476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 134155384815624) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 891794094777597960) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319069) (lf 138549404860500) (lf 8117450191423830261802) (lf 1319069)) (node (lf 1613893) (lf 1080963973643681844) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1004400584444756004) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 891820483057057800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476885643) (lf 3227987) (lf 846753702739410956) (lf 11476885643)) (node (lf 11745452199) (lf 9150449830861283524624) (lf 8707854098070271393852) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 8265105220901695832128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1004418177973239864) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840616371454885892) (lf 10939293740) (lf 7969876226739257507860) (lf 83418980840616371454885892)) (node (lf 65424633258023) (lf 864776895999770652) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 105015977697340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 1062964973599031378) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 103914386186381) (lf 1008901984982138926) (lf 9002902910864219226148) (lf 103914386186381)) (node (lf 35738221912093) (lf 123151745450028) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827035) (lf 882810539720867852) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 972867685371379720) (lf 909407) (lf 909407))) (node (node (lf 1368227) (lf 1117024662070427760) (lf 7969822200036403380274) (lf 1368227)) (node (lf 581701) (lf 1080977167783411764) (lf 581701) (lf 581701)) (node (lf 1925227) (lf 990882084351082532) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 990902974870536200) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335443) (lf 3391789) (lf 7748299120674179547148) (lf 1335443)) (node (lf 11745419399) (lf 927820693310373904) (lf 990889781536456754) (lf 11745419399)) (node (lf 1663051) (lf 864791189650931766) (lf 1663051) (lf 1663051)) (node (lf 68726792429613) (lf 882798991828877354) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171471) (lf 3539297) (lf 8707854071681992327180) (lf 1171471)) (node (lf 1466419) (lf 8265123208911926280208) (lf 8707854102468317904964) (lf 1466419)) (node (lf 120410953375891) (lf 8855419053356566134862) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187076642734132) (lf 1062954528037240892) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14564139159) (lf 1116999919636250640) (lf 6936723459416915230756) (lf 14564139159)) (node (lf 12953526455) (lf 9298167905236374257692) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 103360468844552) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 129749620686943) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 1116992774085738550) (lf 7231925408891845099558) (lf 270351)) (node (lf 516151) (lf 95663149187118) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 860280997248581652) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 828760191729549320) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074183301) (lf 3211577) (lf 9002749775282748817420) (lf 11074183301)) (node (lf 102816082649227) (lf 819734300642934800) (lf 909828286778523704) (lf 102816082649227)) (node (lf 14832722117) (lf 864793388674187322) (lf 14832722117) (lf 14832722117)) (node (lf 7584210991) (lf 1004403883919212594) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3178869) (lf 9002749779680795328532) (lf 1187857)) (node (lf 1089973376418857106) (lf 963856087935975452) (lf 9002984000946279481426) (lf 1089973376418857106)) (node (lf 64327135158293) (lf 1117015860944044116) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 107759119622212) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 10939170860) (lf 7305712384087305895972) (lf 6107389979)) (node (lf 103916399648923) (lf 136347495333932) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555816989) (lf 120952453586952) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 972854491231649800) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237135) (lf 1135012670153392192) (lf 9002839863767970807850) (lf 1237135)) (node (lf 12953526433) (lf 8265105211006091182126) (lf 12953526433) (lf 12953526433)) (node (lf 7047258149) (lf 105013293416468) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 101162049536008) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1138699) (lf 3178821) (lf 801717706465624076) (lf 1138699)) (node (lf 59926403915789) (lf 9150404794865009737744) (lf 7969885255928744820796) (lf 59926403915789)) (node (lf 1695823) (lf 9150666026733141884986) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 97863514972210) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013723795) (lf 3416479) (lf 9002812830075578630164) (lf 12013723795)) (node (lf 64325255864357) (lf 1080949679992504348) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 9298167939321234718810) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 111063493050442) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537050976269) (lf 131954482479148) (lf 8707709969688055742500) (lf 33537050976269)) (node (lf 35738222026797) (lf 1008911876090232876) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 1004392886252634124) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 990873288056143880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319057) (lf 1008926174237950042) (lf 891806191687614506) (lf 1319057)) (node (lf 1630279) (lf 1008908577555300404) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1004406082002976804) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 107759119400968) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155085) (lf 3408215) (lf 7748515293456293724172) (lf 1155085)) (node (lf 16040452263) (lf 8043708236831480463376) (lf 9003074060844199149628) (lf 16040452263)) (node (lf 7584096335) (lf 9298140903429819285568) (lf 7584096335) (lf 7584096335)) (node (lf 16846315731) (lf 122607895380024) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 734172510832263184) (lf 9002893894868871446548) (lf 85771907383428)) (node (lf 135802102669491) (lf 9298023790048298139676) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882133) (lf 105012755791880) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 990910678095855704) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 103914654638229) (lf 100066497314868) (lf 945846088681275428) (lf 103914654638229)) (node (lf 68723570810925) (lf 981902372551442476) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321753) (lf 1004418175020449804) (lf 6510321753) (lf 6510321753)) (node (lf 2105583) (lf 1098968476816801800) (lf 2105583) (lf 2105583))) (node (node (lf 10773132750418740527108) (lf 6420169578360718196752) (lf 7231970451485188653106) (lf 10773132750418740527108)) (node (lf 729159) (lf 131948912214068) (lf 729159) (lf 729159)) (node (lf 8255266891) (lf 1062954526426628132) (lf 8255266891) (lf 8255266891)) (node (lf 3440927) (lf 990907372917112840) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p38936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14d62bb85348b0f15d42c345858aea16122c5c5750b15501e1e89406a8070c9ca0153d587aa4f529e0c1f927814d760fd935ca65f0e9c99747fd8ffa06aaa0dc173039150662d386a6a82f20ec441c89d110520e64678838a82b01440e454138e3e3032a08c145031d503e13c8073049150363f688c2a81717a437c54098c5618c42da42898f320a240e4540780b217ac1fa5405816e02cc0105403874e1b04086830aa80315b43d78580a7ff2e5c23f8b6ea7fb4ff425884cb098e43d29fed3fd097e12ec87b53fda20e134c94544a787aa129a9fdc1cd06c204dc0b453f9897e4a329f5c4d3097e4a3a44fc7a70a1215249f581cf113e05a43fcc85d0ff14f7e0ea93dea7ef04fc386848f0a494fd60ef8128a7931c541a95169a792459485884b922d14fce28484ff18ed4fc62bc85750a2d4fbe32386450b694fb61d3810d060d233646788cca7d715b40e785490b0131e66378c79091e31f29f3d3e727d34fa40b181651e594fa67af815f1e814f9e7a98f3702c23f3a9f2c277048d4f8e88c92a1097a4b0a623c77d0f0a1d62253c683094d2bce6238afd15e60d7c56353e1a1e249b425e925c894f039c25353df8ada1ebc2c0936b0765311e6238b6306c22d529eec03926390d561d28354a7b706b40db8128a7b306d40e18128a7af037425453d58aee15e425153d38bd217943cc42ad83e60ab29e8c1d70251311e1b58377188d4f3e5c2848f17194f361ea80dd094d4f2e38a8354a7934f2485a84b521714f2626784bd22f94d863d993608faf1edc1e2466f87aa129a13ac0a104e9177e2ef866f05ee166410d87d7114d4f1e0ec838b0ace4f0a1abc3a506ad4f161d2871506ad4f0e0a28194a783184c03d824aa77f1e743468732841707d42ea820aa77b4ee49dd464f8ca6193c2da53bb83e2018411e458d8f7e1632940d3bb252e102494053bb882a0ff495553b9a62a1f6a9dbc7850ef61bfa9dac79f0e654ece08784f2a7630e9433b867b06b14c461e5860126224ea29d7c031274d4eb60d681b702554eae1d286770cf60d4a9d4c1f100d208f29cfc1f5273d4e9e2e183d890cb225443253a5835a06dc09853a381a200cc17484bf26464e8699080f48fdb22543f6539f8076082a9cec5cd0ea61a9a9cdc7550d514d6e1e3816126524d6c43387ef909e1fba9ccd39909a212e480153999ffe12fc80747218b4a169c390539781da05a29cac5090b014e4e1d187c303d20f129c8c7c30b154e3e3db875ea71b18fc1d080a104e54e2e3d183b0a71301849a553878b821ca4313538590561fa29c1d3710f621e629c0c3d10af615e41fa537f8f864dfa415c8d710554dfe2ba81e90b194df60ef813381620322097c12f035e04ca9bdc0e709550bee1cf82faa6d30e6c9b442b580424c0c15a830aa6f32144411c8eb10454dde0d981c501911fce46f87f2a6eb07849b9c10f02614dc6388870f0b694dbe3058656a6db04e429344738af602ec239536b90b2226e44e889aa6d307541da5367821a078418f8130a6cb1c3409f8338a6c70e9438e93618c8a1e629afc577074a1c7c3cc535d8d06039c15e41998cea16d435e86aa832f065c0d68198a68f16649a38626a6b70b5426980cf01ed4d662df8204a6af20143ecc8d90fb14d56172825d040d1c0601c818701fd1bf6380877d0df94d4e3d98758a6a3080c312934f915a201a9a6c7270c4d4d2e01280c1010d4d262cc93479156235c45053458e4e134434e534383da00bc12f8206a68317e4311533f83da0b941278206a67b0784096533b813a05c40be81c8a6730d0c0e448ad918e22b299bc7290d394cd60ef8130a66722ac31147d390ca1f4c998c80b04051f3e3e788c10d394cbe365811906154cb62d1859f067a0afa995c65f0c454ca62e3803509a60f62993c6810e3e0afa992c4bf01a203da991c5c905d2081a990c8090fd722d43f5486b90d6235c3ed531f8e2614ca98ec06f013918a62ba858c8c4b18a42c78624a637048408d81c8a63317e4313531780de09dc124476381b2035c0e444738caa11ca3b0c7610ef61d8a979c1fb25e54c362bd8472902b4c040e447d78fae205240bd30d102d21a646b886a8f931f24434531591ae205a454c10f039121e63e788788f971f2c454531390da231c43b43dd879e0f72988c42710e2206a987c86b261b235c455481191b22042985c0db01fd21c63e98870901f235c407482d905a20664638818a61307d4105530781ba03fa3f2c8bb0fc94c16089811700414c0e08a811100414c06085810900414bfe38981470a654bf62bb842d08e54bee42088eb11b50ece1cd83b2a5f3036c15e46af8106030a354c6af0b3e1aa297bc1f70506091261fc365187d4bd65488a8d0a062a22979c0db0cf60af2978c1d7021a04c2977c7830f0205d40c081c8a5db06c40dc8194a487133425a9242a5cf0fec20a84111fd1080e0f68202a5cb07dc2d382b304514b8e97292e725c54bae82d902f05a641ea973d2e722c20b1490452e5a5ca0b6c16182d722914ba63c1877b028a0d52973c2c905be44ea971d2e325cb4b9416782e522714b968aa82cb23f94b8e8a591f305a648ba970c05100aa072296fd2df0a1213fc66452df99ba13ec66652dd807203fa96dd2db25ba00940149016a5bb4b6c7a4802f1e594b6e013802d00663cba96cc1d50761) (ReplayFast.packedGroup 6 0x4f32a63c329272553160a293c4a9870a5c5f754c1846e208ca5954bf8ba61aaaa5ec77d0f0a1d7aa5dc08b0c4e52e63f188b2a96f1b0c3cc54b58cfa1e62a59c64304e552c601f9308a95f21c43ff54ad8c22093238ec71d06ad4db6a3285390a7a4db40ca54ab8f8e200c10354a9826e0d840b5544f86f6513aa53c137294b1c1c19d54a38f7e162aa4ec609048d51de2e983dca8cb519414c9476915315e44545477a8ca51dca4e8c1329431efca26549f8f46526aa4ec48714a1526e1d9873529332304429549781fa5162a4ac2370675524e29a8c0ca91b14449b95465a8ee305ca32945d94a202649be945ca8cb5234a3b856303ba162c3e18bef0f6a306c3bd879b182e0d6c24181d117f250a44298c0111822cfc1c8861d28ca303438285410e6915963da8564a91b305ca468c12a9231c4ca47c14728795236a3b848b08fe29445fc948b83b2521604c8132a8ef51dca428c1329131ed42b0948783c6162aa42d477090a305c14c87b314a2520e2408bf9290318d49a6547f8f6a1584a1a547d840a2034433547b837e04a2a3cd303061951de1cc9475852a0a5c5288489182d51ce38f8536a8e30f84a37c6b9020e1382a36c10d061551ae20f8458a8d3167c15e42b78e32052415b8358a8cf22143f85465885a518e0a885348ffb1fcc3fe54618e6a517e3fc88e6a8bb11ec5fc545b827e1c3419d504fa09e097c8f3542790462104a1382728a47107c2168c0d0e0a148c39984b11801516607d8020918f107c21688c71819515e0d881bf02555156086830ca8a7091c12293c10c5a024c22c54518c96199aa27c7a3076515960ee85650b1551360ee85630b15512e29c8555181a300409c87050a4a05a425f8732a893051c29a54478bd60fcaa22c1b90191510e09c854528831c14293543f909e2392a1ec42d0a6950ee2e2943984be4d0ca1bd34f0c4d50d60f3858aa86710b42395431885a50be0a8871f0a6950b63c684f4a8570734a14c7ad0765509e3b7833aa84b18ec13954238fce2162a10c7af0765507e058941ca7ef04dc0b548bd90b622f29f2c1390e0a4e9e2478524a747153460053958e0a14929c8c1bf02614e2e4608896a713117422b842d0ad14db60a38c0ca6c301cc03d930ca6b706ac45353598c9211d29a6c6490ccd231e38288c6a68b039c34182be84cb207c132533f801a005c07f533b8e66170439a428987520a22991c03926750ad61d382b48bbf07bc2ef53178f4e4e52988c5c126894b662e0934c8d5f072c35748f38ade4fda478c71126c123be034931091db07dc9f24275874209d2475c5752721237e1cd938a91bb07b49d148d9878e4e9a46bc03526b5233e12c9388918f15bc9b648bb80664c8a44ec5c9267d22560f69358911707e498b42ab83e60aaa0ffc1ed03fd0ed61cd83b484e70e84139423d83e208f211dc1f1047510ae1e5842a843707bc10d421983de086210bc1ef042d09be1d0826e884f0f2c2134337873a0cda138c3a104e108160f68204840307b4100420783da081a157c1f3055d21761cd92d887630e6c1d843af87360eba1d6c39b07590f661e383d8892f0f3424b43e587920f9224ac3cd0929126e1e6849a8a4f15bc29345238ade148a42dc85d10b5212e42e884a907b217441e41ab913a06aa43ec89d10f91fde44e87f6909f227444547e7913a1f9a005c84f00152036427880c8fc7213c3f1482f909e20ba3e8c8950fa1224e44a88928fc322543f048b9917622e2413c8bb104d208645d882090f7233c43d4833919e20ca440c8cf1101230646f88dc910f237c443484391be210a40fc8df103d228e47588a28fab23ac3ea488591d62212420c8eb108120d64758834916b22d44604891916a2242426c8b51099223e463888e90db231c43647df918e1f7a41fc8d9107d228646b88a08f8f235c3e3487591ae21d23bcc8f30ef123a64768778914f23c43bc48a591de1de2451c8e90ef116664518598914322842cc4801914e16623ffc8a50b3106ae40081aa8ff71ffc0d547d58ff606aa005c7d500151f463e8800a8f9b1f3400547c78f8e002a9aac1ed0b824d5219cc39d06710cee1ce833a8a4b15bc29244dd8ae2137226fc57109bd13862b884e0884b0f2c2124429879610a2211c3cb084512661e684988b0315b42c0540f83f2503aa00c1d528014f261d293c8a63f15dc98f458d8aea16323ebc3a30fad4ece2bc93b2a7970e949e553c781324f1a9ebc3d527ad4da63d79368a75318049d4537b8d064dea994c3c726514d0e2e29342a64f07ec9935365873a4d9297fc55f25fd0a2e1d4828a88ef15ec23b424583f20912124c1f90491091e0fc82468a5f15dc297443d87a610f297cc1fb25f111c62bd847088df15ec23744758af611d2184c3a706110c361d3830c861f0e9c18744a387aa128a1acc3a506b10d4e1d2835286a30e941a8422983ee08a2125c1f904954bde03992f6857307ec15c42bd83f60af2255c3d5095512961ea84a487e70f441f944f78af213da27ac57909e913ce2bc84f2860f0e9c183430b874e0c2a160c1fb05810aee0fd82ba857f07ec15f424d83f209321fac3d107e90fc61e883f087db0f441f643ef87a20fba254c3d5095113be2bc84ee89e315e427843c587460f122c4c5750b11507632492fc8a6f15dc29b45338aee14ca298c5770a61)) (q (ReplayFast.packedGroup 6 0x54f69908204aa77199ca9cc3a907460a729e6c4e3279954de3a98390aa6b19e49eb553386ea237aa98c5a707e21282a97d52f090e11e453e552f952e11f464c44a1894213daa5ac681296954b63838734aa571efca1a55298d6a141436e5527836e14daa92c10f0255548e03a806b08ad548604c81d90329547e0a8871f0a65304e3d08c12aa3b02ac0568020a9af1ed4a6b5423a8460ed2a8dc1370e0e0ce2a8cc1e911d5079e0f38628aa2f173c31c54a7870608dca5355158a9605aaa89c839108923a642188e8aa2320344004a5186de2942a87c72724e954362a285431981542e2428bb4aa13121423c8b06aa0f541c92586d925ad541e36a86db249d5416a828b8f0a7e2b22a82c53d0a962b02a81c61d0e71540608c84f6a9ff1ad437054fd8282063aa7dc0e501c20722a7bc1952786050c12554a9874a05140e45421828a0d5a542ca8508fa12246544a85955a11ec54253ff83b2026405680c88867051c2198534a78f32542408a90976b11e465448578aca215ca7b8bb5291653f25dad48b1769319e124864d29512ed62b28bb5189f11ec6524bb5a9fa159442b94fb03b24ffc23f856701324f1c064828f189e027c9768295176a08dc1ad8c670c7e508413954fd8aca215ca7d81d919ce2e5c654856701324f1c1478c5f01922f1c11b809f25da0a54a59835b190e508641181d510a25082a7dd4fb19ce2ab42408ca8a9f753ec2458483194953ee554847f150953e632a80bb08e953dea7b8aa9090a2ab2a7bc489090e339a606c107181953d61af823728b54bd606092f4a9e7306c97154f1853a53be0ed838d06521f5aa76c33b29d7537c1d954e98676537e4218852a9a701bca6054c5889211caa61d1cb081a4702a60c6090491215e14c8856a6f34de41394b6f87165312534c1d52841215e3d98291052e215c5b78a77145628ec0ea9263150a02a431a85670cce1e1c3af835b0716508453494c110a12dbe31a885709020a5c14887b316de534ca7494c329be1c541c585670ebd53a69a68c66a9bf4d3462754d3a69a2ed25b7d34d16dd530e050885703a61ecc1af8237284221444118273292318ec3334c5b8ab6524242bc565052e0a443d98aa919062e4c5e181d10142498c65286350ace199c3c687870ebe0d6c1c58c5b053608dca5988251046210c42883b3075a1d941888313066e30dc14f946c903b08dc1af8267103a2084411885704e61da41d95485a90a2aa423e8ca4a90b121c23c8a84a90705149e54a5f8626297aa3ac67b0d5551960928232a72f04e42a19396a8c710d40a8946306ad51860dc940f06ad2cfe3868b3ea7174e2c0a582b8a8bb17343535459808e086a9c5d35d27160aeaa25c59f273d504e308824aa7471c1439a538b8d0214ca993c785264e0c2a9b6c2a126c9306e06d82b8982f043c27a4c138b024e2c3994b3f846e4e3459f833a981b1ae417d4435886a053c29a4c01885a1dec3bf8bf98a6a2fbe0dc930c9747517c0b54b3f90862092528c1370e0e51840b5498f80720272463c1b90a69148e3f1886685370a6c5f78a5085370a6c2918c1a8537231c14d8ba317c6263c609452397462cfc2918bef918e076414d946501324bb40644523918e0a6c5d18be3182629442918c1b131f1ecca41498d8f161d7a291ca51118e26340d881db0a462fba4c6c8c705362e8c5f18c1314a212045fc9465131e2634600809b012651d45f78523037202e4a2c81928a47231c14d8ba317c6304c0e9942110a6230442c884f11361e842408bf90c9250749868c0d0a7a148ca004c019746231c14d8be3182651949b6907501823f3a5f1c1dd29452e8e60b88c70912517259fcb3f06f2530a14dc8c70ac6159c6098c1b17462f8c9d18c17053630029d1c8c70132076423f94de97c72e8c4638be30ace306c600cbef06f22cfa5f1c8c70ac6304c528848b29a52e8e46385631826300429c8ba317de141c9ef4ba3918e158c60994d303b6122c23f8a51290a2fe2570d38b0b01231e570947517de504c609944b118e079c2c587b518360dec3df8c170f3607349d1828f167e2e8c30e949b15c251d45f781cd2826304ca2588c703ce162c3da8c1b289e2144411877b28ca1c1c3828be3181a50c40a88bf906ae02a411a94b2a897231ca25941328fe304aa6fc13317f152a6309930ca927179c1f9544b95c251d45f781cd18360deca6f8c132827121460b8299118f231ca098a5128ca122460b87b30c6a536aa1ec7132879504e4638a510ac2304c2458481182e2fe4931c7b32901231e60d8a512896121c60988c7182e23be3df9486918f512c570947517de0734a2788590fee213c2418bf911de01fc9d1837b039a231c0b594a90272524ca098be291df2b849d1848317f2512c570947517de0734a2788511046216442787a306f65194463907508e6498c22c80831746185c9c6949b0e0e23baa25c48718262b84a3a8bef039a513c42988c110b21fdc42787a306f6512aa73c6350ccd5396086812ca9c716742d586aaa8c70924122861328c553862e89308a9bf513c3d1885910a6213c3fb88c1289553760eb8192a9b71d7ca6cc7870ccd535e2b0858aa9ab0ca41e254d3852e305aa68c4510b15533e1d9816b0fee2162a66c10f09ed529609b94a4a99705040a18020a94b0dbca525493826a04e4a4954c98cf2) (q (ReplayFast.packedGroup 6 0x39646fa8e689b3f2e7c6cf8db3099e36fa6d9cb9f1b3e36fc78784d32ae63c8a6cfcec30b9600dc16880cf040a202c3f6955702aa03ba5d3c1cd299d2e7eab08b9f1b3e558477b8e14973f2e7c2068e5c973f2e7c6d98ba71b8b172c01b8ee89b6710346df4c1d8b9600dca3e4ba785a60b446e54b9f8b9600dc1d283a31b662e7c1ec8867101a394412983910ea637125cfc0691a220ea47118e4d05a2033c5d38b9f0b9600dc1e381ef041e564a5d3c3a5074e0ea460e8ba7046e2d12726c3a5074654dc7314db39e52172c01b8e4d1b660b440678e871dca094c6bb4e878b9600dc1d283a30ea63a1a794ce23089237147318ef78b9600dc1688ee9840a033c9d04e87872a0554739d53d01ed347606a8d1c9ca3172c01b82029c47094c70ec5cb006e1f4c1ec4df5831a55c26bbceab040d3476339849882bb057444ac8951d0d2f2e3a88b9d8b9a1ab244ac40f1a3905766f08797036606ec5e58d771ad235640c780370b960b2c6fa82071006202c40687ed02b90aa668881ef074a0ea470e415d819e0f1c688889505e20bdc6b68e0302ba0ccc1548d6282bb0e941d18bdb17ba1324269815c855334440f783a507520e8c1548361173a3876108820f10021f1c2fb805f0499380e06780ee9bff0e941d18b3116660d845594df5849e09746b1955f1b212f2e6f08797179637d41278dfe9beb1e5c72282cb074a55846fa8e1c9bff558470e4bcb874a2f2c6ff8da305962f741998e029bff0e941d182e317ba2fa41af8b3497972f2c6d184d31cd212f47288679099e396417185cb006e08144038805115a1f2c6ff824f1c461c8c3a88e631c7717ec3134e239a221aa435686cf0b9a397473185dd0cbe17d26ffd5611c292f2e68883a5074e0e8c1658dff1c0612f426984cf0992388c1788bca9c4738ec2e58037074a0e8c7118e7304ba17e41038807115a189c5988e8186c62cca71dd5cf1c76389c71685cd2a8939ce7948e811dee3c1c71b86790de65764ad34e239c465684ad38ee91db639cc2ce85ab2bbf1bcc3554e239c5a111c71155d98b3a1aaa764c6f30d51380eab08d9e9bff0b2c1d2824f1beb0ccc598415d865e03bc14d815d1ba137b642d88d49bc337846fc84151a1537a668881ef0f161e0c1d383a90d0e1ca43ad8ba5268e08445ec482f855e20bc4004dd18f521b8446a885b0769366643387ef01e12f360aa838e97972f2c5e6835f165d35761d283a307292b462ce95b0912b0e941d383a317962f341b08ad08f2f225476495d90f2e3572628c7c70fd1230e25d83d88f2f55b41d283a707520e8c15c8c1b0576032c00d85ab0cf609346e888c3072237b46f08d99097a1e2c1d287970f060ea41d1838f031a4bfc6fa8759089237a428d8c51176e08dc5ba48c39c0637b46f08d99036606ec6ed82e72bbe230c6ff84511bea064c395816315c5577e3c587830eb611443ae55d9874a0e9caebc2b905760044accc59f2611230e2698035074a0e8c1738729266e2f945f888c306c25662778c80f04313b2676485bb0b8e3af2764cec90b7a577a764c29f1d9122560fe95bd2bb2575444a956d1b7e3bc4aef80372bad577eaed8f22abbb17ec31155d785d2575aaedc3a5074e556aaecc8951d79575e10284bf01a24e8299bc4bf0cd64cdaac0d5811189569e1d283a92b4d57561d383a51835574e36b869aaba308341194ec3882a3412758c0d101e9225620688949d57202c43283d8912b0a7c1d283a7112a306c76482e91b592256ab68eb1079a35dc68885dd03de0e941d383a90572306c15d801b1b5a19a42d58033049a225470e8803114217ec3008ec308923aaaae7c3a507521824ad355cd84be080a96cc5fb25b1568e28d8428ab134d3c3114ecf8cbe17e4694c6232b4622ca688cecf08023b3c6889589083634a2767cd471a2256242018eceab9717ec2fc8e312b423b7aa9dc7950f0654eaae4c00d07b9571e40d87e12aa1565601995951a09571633c866eab871cb4ac155c18b56093278acf29099a3c52adfc3a5074e0ea4ac2c2472b0a0912aded5bd0b7e16f46f055bd9d7a172c6fc55bb83160e52adcc7cb0be956de06a87c6ab6b17343a886a4ab671b5c14d55b18b561a9aad7c7532a7d56b619786a8ab571d4c35655a9802e08a2764c3a5074e3b24aad8e44ab4f01bc12655a580c2021aad1c80d040556861d283a92b3f184c03d824cab3b220c453559b8bf62282accc7ed01ed565e3008426ab2b00a40138d98ab271f1c4018204ab2308bc094558f8b9256361698204a6af4d5c101558b8b923c8aac4c3a70752561e2f58059045156162d280150451560e2e28207269e4c62ac0c80d040955fe31188b3101a0802abec8031016201c43487e1115a109c04384830c4555ee031957990161f84045557780c64d2aabac757031a0e52ab9c18d074a0e8cab8c755072955be33c86a4aadb0e941d3956b81ce1a0c16055698e460e52ab3c1ff2acb55340435563838206cc0945561874a0ea4706555f874a0ea4a4e555d81ea503434d555b8cf60aeaaacc5d1273d555e1d283a3071d5556a5c808aaaa700fc105555180c2022aaa7c3330bf64eeaaa6c7df100d552e0209476aa93062496e55478ea21aa2aa2c6790ea21ab2aa1c18f02be550656a8ad306c62b8aa9fc3a507460e42706c06f04893446688841b1c19) (ReplayFast.packedGroup 6 0x3c4c3ac84b70a361c9c65d48718bf2146c21143e3ac06370c2558ee30af215dc25293d5002e169c9c08ed307c611842488f2701ea185c2558ee30f121e042bd8e691b1e1134789875909a21c9c64b43e38aee15e4252801727aa169c9c08ed309223c9cb018dc3079e4dec73082d5019e19b40f980f50b8212ac77185f9079654bc437887110da22d43ff931107c63c4c2268d8f00c600b43e6449189223c146a5d54b27b2235e37993f08923174c0e181b509f254f409540f581ea363c79085790aee124477a84a527aa005c2d393811da6113c1fb8ec08fd711fc65b449181ea363c79084511e263c8407a8d8f09563b8c28d8491096a113c76044918aea15dc2bd8cb5191e120423f8a8b053232da07acf21095601fc07a849108aa124478985cd09563b8cb028ef5092654f46e1449380fe06d40de857701d605840c8851b09722c22248c44b2c6903d62558ee300c63c8479388d71e2603d4b018ef50922112c76084bb092600c42e383d91c1e217c73f81250fd63c12249d6031dea112c76084bb2bf237f42e4802f07b200bc2e496031dea19ac2ba857710ce218c40688b5040e1a7412d87232bfa3a72248d6031dea3c9ca9785770922124c6a581251cfe2fec707c2df2c59352e2ba8577196a1e043c78f050dee140c65c47eb8af615e4a9784d91da6501c70781ef09563b8c1e587c7008e352a07acf271b8600b407a8ef527761fac43193292c754eee0689641005a15d42bb80f12776055474e87570ad103d6b2085790aee0f549bd84a51cc2032c16a844b01ea3b043f5886326515906269963b88963b0246bcf2111ae00b40188dc32c563b0246bcf2711ae58acb1d563f876e0e62b1ec5a7057958ee25585392c6701fc22a562b8b9e54f602083dc91af370c0b084d111ae3b042e796291bfa1724174953d01f1235e268816111ae4ca473088672c361fbc77a80d101e158a60219308a5b3096496c44ab8af215dc2558ef50af658a421e801b094958a62558ef50b564f52255c4ab1b1e110cb1a4e358aea15dc5888cbb0a7e3302255d6391c6a12ac6e1962b1e4258cc12c96291e2658ecaa98f270e4e12dc5be563b8956370cb1596292c661e243c09612ac6b3b042078d4aac6758ac7908dfd04be58ccb1a9629887e58a2b1ace9d1e4201fc3c48781036a06f4789875f032a1cb40b28ac8ac6700bcb158f2104be1714b1c8e3500c258cc0aa9331011558ce2558dc32c563c8412f85c52c7238d42fd96350fb61f8c3f093151166202c731862726860cc4b1956398aee15ecb1bc07b0c2610f2b1ac02f2c563c8412f95a50182352ab19c72307260edc73f82df058a3c9c730963181b658be33d82beac5b57e46fe44ab89563c84b15c4412c533b041fb96191da512ae2558d991d8203ac03f81c7036a06f46a5843f1e26064406484b90182281a6ccc02d01a20f3425e8d99275d589e0e181b5025512ae2ba857702aa05840af8f131d3a12ac79396258eaa15a2255c1611e26055425f962502be3a740b08f13087e3b04255932905aa219c73087e31a96233cab98e34ac4b15d42bb87230ad1588e00a809c895715e42bb80350b8e4ca443388630fde22d407a869d0196034433484ab1de958860da81bd2bf255640c8561f8baa4e7ab0ec33d0721586e2bc85772c0158662bc85770af60fb41f785a52c2f005421e5615867a0e3ab09d5530eb15036a06869ca96719ec35640a9815252cab07c099019154beb0785750af615e4a97560f8532583a9bcc0a90c864de2b08c70d11d24db2b07c5750af215ecb078c9908f63342b07c4850af215ec23c8c9aac1b5264399560b8aea15e4b0485050a1a142c65856099e0a106c69e5607abee363ab01c5790aee580ab02c67927a9580e06e84a4ac030f549bd55ff8eae57f60c58568abf70ba410255f98ba252c2afbc4151a0557d631c860708a957ce3d08738abe32c44af7c53d161157b638f815106ad526e3d187052935511e02c9446abd71ee437f55e986460c329c2c0cf0cda0b5407a9385055d51160d69444abcf1eeca1a55e5809e0862ad1c0632b4522ee12f88baabc7210c19c55e184a23e6aae7d5cf05a60b547a455cf9e9e0ba47b455bd8b2e1262ad3c2032afb018c2fc957cab270afcabac5ab04954cc63f09330aae70cf49e05571884a12042a855578fda03c29a8c72726a155163dc86f72a6f1e343335501a6924caaa67c3b7072151f6172825b040d4eee173815f26494e86389852e91bb094446e4f298b7e080a6accd59055d3bde03180869dd3049c08f81c89dcb051c29b4ec38bf24caa743c33d057d39a603185f9084d398e2fd82592775396638a875a9c9b1774a2c4e45821e13c2711c6cb2a01385601780291e7137d606a82cb055e35641034de1874a0e8c0c595709b9719e46e2c52927ad36ce40588651b5b00dc2e583d89b47172c01b82049b2b1ea45cfc3b11bda1b822cac3a5074655d20aec15d0b2a2e7c6d64d698b9219b410282ad1ab320ac4014b9f8f2e39140678de105a200cc1d283a3071e055407795bd2a7916560ae8de10f2e2e7c6ac87971ad20b442ca8dc49b0b513c6b6c7d510a1165606782d10b9600dc26784c909a636146c08d950b2a35b46cfc6f32735165668882f1040a200c407882b055a165410d804719fd2e7e1d283a3173e367c6d184cf09a6)))) (q (q (ReplayFast.packedGroup 6 0x140a754ce110fa6012475480f52c7237542fd82590b724cac45887e1119e343a97ac5451d77152c65a4ea981ea3844024937b1d523aea3fcc7f90ef13aa6b1c8ea9081a580c3c481bd1d6a19ac3398ecb1c924fc41ab96309d53580c2dc963925ea38847548eb503e209642fd83cd2a013aee9bd80f50b7258e4b01955325ea388475a8ea91d763b2c0f882590bf60f34393866b268d4bd61fd84152c3234b271cc6911989384607a8e3900911f4e02480f50fa6384471c4ed5891e324271cd61908023b52708c0490fa638e47084ce399c614fc6744e3981ea17ecb1c8e4d0b7e4cac01785bf270138be5ca853f171d384602487d32c7200bc7268e3901ea384471792f50b7e1e4c3c086670cbe4c44312938191662034ae653118aea15dc2a2854b19b5384607a9639087e384297ac02f0b7e15dc2bd82031016201c3f088ad0116017c21e85f72655399e14e822f0515393612f82511c711f4e07a80492c7211043e982511c2310347104e098036003c07f47d38aee01242bd8607087a017c01780f50b7e4cc401780870aea15ec23e848716d5140e2bc85771c99012673087d30a063824024960300fe03d43c981c70f0215e40da85770cce03244098e111db2197c0608e4d951e2a842478a989c23018c2dc8ec329724d2a409c5b90aea15e46998d3700c617e432f8ec3115622c443487e11cd210a477b8481197a123c6684049809200946a840499aa23b9c07a804900c60f2c0e1878f1026203c97a8e01007e08c41158e83061a38440f78e4d0f8e0bc40658e672b320af297ac04900c60f2c0f685bf0f8e080c065880b0fc24e0402084151d8d204e40192f5009200fc118822b1d0638440f793bb0196036c3e88e6710264c429ddc7db270303fc0aa808aa5eb3ca470040498af215ec02480471daa501c70845038fa6140c73080f50f021e3c9c092f51d46096c700803f041608c47958e830df20b6cad952f5ac063bec03f81c70f0215d42bc81b50f1e4fc479593bb26f638049e381250dee3c246a880c909624bd29f8c18b0aea15dcb1253c79d0603d43c0878f1e561be436b82df05354eee07a8ec7082a35429c0c25f0fa6398403f845701ea4dec20d8d0ea6f701044614e09804a00bc6878e090046230e2eb93088fa7398428188c30fa54c461788e4c9e4f04946ec48c391863c1620680f49187112c2ba85771186379412d95ff1d15230e0fe88c29c1300c40128d268fa7140c3e98e609b1f3bf436b8e76918757e46f247d38fa6112c03f80f5038e1e040da878f081a3794aa982311d961be47378d2701921b5c0608a2a8fa73c9c225960301ea15d42bb802f0fa61d442b48155031610347578e491d16018c165808b2a9a363a3e9c02f01ea16fc22588c30fa63b2a461c02f01ea16fc2258e090fa71f4c4614e09805e03d42df81ed1e4e112c7578eb51d5239241e5806301aa19cc1698d8f100620ac3e388a1055e17dc30083311c4223b470480471a4d230e07a87810f1e3c144614dcf9b9e501c6f34f279796586c22580f51e4e57e42ba857b1bca38146f78deb0b7a00c425d806307b22d9c5bb88670fc612040434f279796112c7934bcb8cf62f2a793c0f50b7e00bc1018809116a202c432961b0f021e3c79386f92622230e20893f111854c462df85790aee3b2c75a8e6f0cd60b7c36b93cf0d353c9e2df802f0406202c432961b024a230c208841d1a4d3c860ea87af076a4daca0048c39d723c344618eee9e27100407a45038a063982771cdaf082a3422760c4610849398673080f4961f3c8465f853f161d398620d8d088a0739847718f270a063b046fec7810f1e37f2760d6030f021e3c2bb86f71d823c4c28d84ad19713c4e2ba8efd098615fc65f4ec18aee3c3477784b71e25140e7718e611e4e580c98885750af215dc7608f0d1dfa12b42814ec180fe03d436a8eef096e3b02988c6cf27e13c9e07a8eeb26223c9c36b86d51cea049476e53118f021e3c782cf050ded3c9e77596031db212dc03f81c70aea06d42bd8cbf01924f1a754c5790af617742ed8e09280e3aa2790c5771971140e28d8cb50a0632ba709c5790af6384ca038ed69e27146c65c4ee380fe3b8c22c4f05824a1be2771cee32c563aea77ac5cf07b93b8e03f83d708a93986730954b2c653b4e30486389d83146c0e38575036a15dc2bd8c8f196a3a7624080c9151539fe19786fe9cc3581403f81c7036a06f42bb8dbd1b6a06446db851b1cc239fc68480c90182282a73fcdb51b7a58146db851b00fe15d42bb8165010636ac73f8cb50a9632ec3a984589cff071c2ba81b50aee15240648a9e9cc3146c2ba857716ea2b042a48b889c1f00bc1014d8f8b7e218e01782068ff7036c15f4523aaa2148c46c47cd8cd6503499244ab8f9a21b4734404b80961f1a248c8810ff50f8e2fc887710f221b443184290002236207ad635095611343c980f50c2e1e0433383e31dea54bc248848f038e15d40da857b1b1e370e6488cbd090603245464d8f8f2603d430b87810cce0f8c77a952f0922123c0e381b51b1e11fc24080c9151d363e0e381b50af6324c24580c914f512461f18ef509223c9c07a86170f021e3c6c784bf0962370c7828dfd824a1be49f84d8f8af615dc6478575196a1e4c3c086670fd512ae1f18ef509223c9c07a861709563b8c3c487810aee) (q (ReplayFast.packedGroup 6 0xdec4955677934626fc1b7892caceb07ec0fc967387220e64b38c14506b159be2e584cf1aed572625f95c8847701842fd823aacdb00fcb35c18b01fd59a63b180feaccf10c405a8470accb1adc17d5663828e14cab30c1dd0b0d29fe53f848708fa327253fca9f08f229fab2fc2dd05c23dfab2ec05707dd596e0db81af032154c600b81132a61595eb2b965b08fa1224651565bacae2a0423d8aa6acb3182c21e5657890e121423c8a82acab157425456538bc60fc2b28c7950f1a15e408b84f52c9f014c0e4564d84460c32b25c47d18c55926b2490d9059642dab24c2e3059a450a941c4cd09a644527f6d2832c923fb42008fdeac935924941c40f250559267f68fd6ac8f100c8b9521787ee10349595103819e204a86bd0d705a60b4488150d7a1ae0ba490b5645ac8a488c17490daac8b0b4c168911ca507106c20192829fdb10341fb8feca6af4d5c02e5643a96a0afab20c57b01620722a0bc1070d720c4c15084df282e3032b1fc1f707a217ac9b8563b911e21dab1ac56d0ae2334ab16c2a105d958a632685b4ac4b155421696199802162c0d681b10a6a584e3c3930c9aef00dc6bb560780de092aaffc77f0f0e1d62afdc1db078957de9808128abe304e40e7816aab9300cc17487cc9c7b3bacb1c8e3c855b19b4156559985d20b546eb4e73863e04b264fc67b0d4d204e0198e72845b566411688131c0d124e0c393dc845b381c20496051c0e15dc2bd8d37045a0124681844f089a110c7178d511a8a34cc32f84610a36327a116d6051a6e381c11684931aa238bc32f95c88927113c22584411a0635142498d32ab93071c2ba81b50af6324c65e8461090234cc5478443019156f6af88b0aab370cf4b18559987f6381aaa6c2dd040954be2e6939d0ea616ac31c5501992632f42408a8ea8d30cf41cb540d8a3656f4ad154078af215dc9ea84a50b3e344e00883dc845b08b470383fb10271024693422d9c0e08b4689844d087e204cb02844b081203ac96d8d0f1a0634cc6ab8d5103da16fc12f957d1175204e07592db087e1e4c3c084091a1e340c22586671aa2097c4094d13a80e344c25c84091a6d501eb028d1309a210246ab4d1388123512116c0eb27b208b468984091c0d4f1e33380c108c2197c5414e5b85ce396a9ddc5d72c51373e2bc857b1b9d4e061c5875ca68f57241f753118ea618e278dc25f1d853c660c3898e9dc700ccafd4e99897e1a6a73dc0170579396e0b1872b0f9938be3c987810ccd384645686209bfb38446fe8e609c2303ac9ec45db8bba176c703c41b1c0d382e2bc857b07d9381e2bc857b1a5a501c6894da18af215ec73894071c0d363e03782489b131734ad54d67830e58fa6b0cd61058a0b5c7214d619cda0b2c71f4ca1991e151c6504d5bac0e35ea5e8c5770af601c421e48c3807a0f723e9c0f5176a230c3e9844d1dc52ed646187d308a203d43e988c3046210343c987810cce113407a85750f1e15ec7638e6f0cbe554c37c8ecb0dae2ed467348c38fa601246ad823101ea070c3c0878f1ade08ac1868d6117a21be46cb86d711852f4e6b396391af9230e5e88d972c0635fc01f88c318560bc46b580db01fe0a6c0c582db1ae9230e25d88c31af52f46b018d7f0af215dc9f892f31aea35ac16182f117a62f442478bce995b17e44504aed83e216e4acd47d38f121e043e98da12c2636843e9804915da08c46568d891b261c9caa98d96995b070c3c7822b061a00fc3c081b5041652c42cf8d8f007e32b26c7c3c51b1e37267958f1b0e5a3a926c7cd8f0e4e1cac6c98c3d1d45363e6c48f190e523a6461ec18707312bb66d0803f0fa6012407a87810f1e082c11886f915da3c6c73d86d7045639ec0e1878f061a382c61e82f11cb6339606d946929612bb63c7803f046203d40e18aed2962167c2eb822b061a32b4afb8d7a995b1e240de818707320e5c14a898f263a006c619c2bd06b12bb63c0878f007e082c11886f901ea15d45768c332c0637246568d8f19d614ec6634cad81ea15d40de857b0a36339475286d719d632b4a9084811561339607a87930f0238447958eeb2c72339471e4e118dae12dc6634dc99cda39dc6e4851b1ce9372674180f50f261e04b1c8e1919cb199c12b865f173130ce0da82310f020f1401f820b0aee339463f96031b1e30cc74284b7197530ce0e1878f0aee0c5c6e48c3295db06d41188781078a00fc10585771c222bb458d8ce518fe0ddc7178e6c95db38440da82310f020f1401f820b15da3a0c73682571c3258e473a851b2c0639da576c57515da14fc6428ceb06ee38be36b8ea495db070c3c78aff164a0c5c5768dc9845657a26decee70a363bea6d0cdbd0fa637246d08dcd0e4e1e243c0875901ea1e3c71793110a7608c46d386f90dae331a988c2311b9a03d43c0878f0aee369c37c86d719c938be1188dcd01ea1e042ba878f1b4e1be436b8cea99c7338c5914e118aea15dc7178ac89b430124b0f8d5a8fa70124afc95591ab5140e14c8638809315dc2bd80490fa6140c303843d001e38446d04b7189022dc296cc2551d5305940454e11888203d4afc840d1bc93686a708d9c8a07012407a8ea90a0610fc77145039d520124b1c8da11c2236f42818dcd25b222c43f088cf1a11140e07a8e111d5201fc3c981c70f0206d4b028db70cce3424064865f0182) (ReplayFast.packedGroup 6 0x297c18c8317147d297e52f829aaeff15a4229577d8d6e0c5cb52577b8d1a1a445495777aeee0dd41bd8a00aeef284c1b98a5294af0fa402d46e5839a5dda044c6e501121ad452b577988f22a1ab25d64b14e55dde1b996a4aeeb1cb41c256fd8f0e1e34b7e57738fc2021ab6ac7950f26037cb6a57718f520ec2bb7caf918860dbc642576d8d561d62bb5c67b05795da60588470aecf1e9c3d48c80ad4b1ea4b52574b815a016a955c0552e953fa6955841b08023fa2955d00508064aaab5fd6bf23095d96bb28411083a3f12bb2d25908263f42645c38119155d8e9379255082a3f32bb0c01b057d5d7e2f183ecaeb3166cbac42b5ac9a0ad257ac35d06e60dd457a575d981a0a8462145b181b616c2badc0db25b95d662ce86568b6316c4a8e4b2586e60dd459245b18b620af2591c37306ea2c8aba5c7950f0e1e4c3bf974aaeaf01b403581c8aeab00f404e53398f2a1e4c3fa96ff26715d4e071833f05715d4602983f0ae9f1834124574d80ee0722ba5d3d304515d2620a8f3eae8f07e40fd89b72d52268aba2d2fb2a595d0e080830e8feb18341234167826e1a44076962d0fea059aba0c03b26395cfe6f6885cae7b0dcc9cb573b890e2262b85c01907e14cd6086832326695b7606d9548982f078c32386490efe1e342888c170b125b74b855739839a0dcc1d85737893a1a12b69c3192da55cd60e6837b11be37b4b9057338b4e16ac32b5731ae622acc1b08b30ae630dcc1ae8ab6ae5f1a9c971567d86a659f41aa572d829a0922b7cc54d2df1225e3ce81cf112d5cae3018638ae5307dc0fd8308ae4f18346c748978702152c34688970b015c9646d8732ac531944b145723958a0dec5cc57218f3a1a2c370571f8d421d62b8ec56328695c6e1c08ab8ae33087c02d571789e613bc08b83f0ae2b0f541e884eeae2725844b185b492b725644ad85b4ae230b9c8c4570f85aa450ab86c70d027e14925c2cb850a0a13f45bd4b8596e6142c5c24767a2e60ff48b546e78cf21aaa371c6e70ece1b8ab85c3ed07e2549400b965102ea03fab84c14709515c1e0a38190ae0b0d8c38397038d161cca50fc0bd0391226623c8a1e912f226444b88cd11821b84b80c76d277d5b8627a96e109dd5bfe0398248adfb14dc0db84f6adf71c1409c96f98e665bdea2f8168adeb1a5414d56e7919a53fa943c8cd11821a34b735217a42e4a942009286ade7051c2ae8534ade3157ca2456ef867a091a1cfc56f073d046608c830eabe707a4a6b4ae195c257cab76d0b316961024ae756eb820e137ab08d017204e0b4c80d439f873e5842b22c48b2c895a9e19086f8ac8b11fc50f50b3ac8a42ccb729192ab9f573cb5356e9a23a103487f56e78e621db437056e585aa0ba48a256e39ef60b4c7d756e1822612a2b6fc1b7061d5b7600683f0a7ef073c1b593f6a5cf14d4297814b0cdd435e9eb93b2a167591485d4b4ba1ae42ca55acab506f62d2a940d28125cd5b6e1be8afaa2c710542049162adb300dc1ec56d788f6318ab6ac0e303915b4e1b9936aabef168c2d095f6ada305440a484a8ad9f046418656cd8a1e1bfab65c485144d5b2620790109de33bc440156c7805200bc7a256c5949e11f45fb56c3a0224a8c1fe92b0abcb1784af256c1891211ec50f56bfa2220b4490d56a181c65a82b5ec02f26625692b5dc02f26620002b5cc13917464e8a6acc66d1ab1573e0fe95cf1eca0b447d8416fad723d820b6c16d033605baa8ac03304051fe62b687f92a295ae61688fae913f04dc076889ead6f0ba42698d76ad6b2fdc52784811821295652a831514855ace0c68398a47346447be841522d944fe9258fc1082a48e2859d17721660b5489f569980da5a62b58c18d08a55abeb03838726395ab62ad8758ad575aac20c840b1edd5aae7bb840f22cd5aa60a8835898cb319423c8c80acff59fc11456a7ab9e3dfab52c3b11bda1b9271cc68d1c714b9e80292e71fb95a8e02b84e907e55a8619f82bead3f31bc63e854119111fd641987f4ad3b43ec941911cac471e7434686e0a8030034b114b49a8022d241898b62ad370cf4b03569982ee027260bc511182d4ee611d93b92b495a5e0138f6ead2b0d0c1255401862a0c645a1528588121054942536ba8024dac42e56938dae4b42b48cb3516fa1a345bd568f80360272046c21d2b29022635b86e4800302340008088ad1b12045b64285850a195a5abd68d06ea0d745ab568d969a0da45b2568b8d2a1a445cd568985fa5a1e06f82bcad0b19b4b41c0cf055d5a0607b8009011559fe00a8248acfb01dc124535780524d5a3e6c4bf0f9955fe2e2957e9beb19cc6fa42b58b620ad2ae9c5bb2ba53c6e2e28f1a9cb712e472d52d980c24b6299bc2e7266d35a61698d68a65716e499555038f3e540aa8ac1cf2a29518e38f94629aef172c6bb55f18a7e57c2ae6c02f2b995536019954ca623173498848bb83da22eab3dc03107b13b0e2dc8ec2aa9f095caa7550d8a7e54329f2c54327c94c5e2b693168477096411d564d822a5932b3cc377285557a60148f28ab2b0434af44e15806e3852250c6c30941546e1b7951aa91f07f4aca44338aba10caa27c1cd289d50f62ad943ca91b078ca4653af8aba523a475c3c7275d07960f288ea90bb1ebc42e4bb581d62ed297fc57725fd59deb3b967913620d8449d567986c6))) (q (ReplayFast.packedGroup 6 0x2fb463c8c4506ca254a4a1c5632942250c6038be118160d7c247895292870774348837112924f82482c5752942026c04980991c2e145414e93230752144427c856303ba5f7c4828193028a051c0a084a51286255c4af894f14522d845c18b7916a62cf40e887a90d6a1a4418c835d173d257e5bd829b16c64f3c5aa835d12a743ac93484cf24a5253e04c85f3129e2dcc5118b3716b61a4418c81d12f05253e2f980990d6a253c4a949578126026c2b181dd07ba16742d1858b049600843bf821f0515253e2f98563129e43ec94e84b9251d254e59a8b5914422f7418c81d12d49253e2f9856303ba4a0c9228949a9ae1aa24a1c3cf12be253c4b1895712a617cc247910b2582133c947490589f20d6c0bb81c9021a047cbf0979b260225244828963128607442f9977cafc3257c4ae9300afbf02ecbccd6c114522db623e8b6ca6470ea407d811d024a4c8c13e9799280a1684a588232ae171a2c60c55b18b9a56c431c54ed87a60f3c2d685a10c72114a51aca3508dd30fe33c84a297bb30fc5ee8b3506ba2d3a5eec37106be2f7261fcb59187e2fa2a14cded075d3a0692292a49c2f158cb304c138b525c2a598c59b0b4a18e2531c25722b92966baf944707da59741f785a500a652a4125828a946b0fcc029930c944b2cc47408b40907b072c1c180832d711c3e3028638833b06740cd883c873b215442888391082304c17d42718e2609c455197df14e228d438a8a630e221dec3c2832b0df22894123873d0e7e08dc9c995fb1516292c54f8a0b0a920d9c8e442718e265f7c53882970e1e1c4cbef8a7115420ca43898a4b03c21e9451a863f0e2a298c38887030f0a1f5c1ad838d144a091c5058237026e0cec70b8847073a209c52c8271041a5152387c7132fbe29c438a870f0f0a0c440f08a4b062a2964a36810d0ff604a20cfc35f046e1eb431f942904e6067c0d294eca8532094411884310a20cec0cd9428afbf0eac3c3877b0cce0a72116c22d01e903e60f185150f7618a2079c0f9000603cabeec32d0d555f6604c9322a55b4b3c20492acaf170f44bec576faf165dba91ec5490a762c62918d231246e0fdc91e55c98b92572299bc5c1266d0a163068284af8b172cbe257678f4a5d9aa98c6c32a6157362e295ccade31c4cb7856cf8d965b3a250c113094110ce38d8432a9070e2ca414de98b8237a2417c1f3105d5f6eba897bcafb3178c2da579f84be4492ab3c02f2acd40be814979e93d327a412f8259225127a68258253206127764ee89e9091e2752814d029205d5ed68c897b5214540a6130825704ba40a2817d795205e094c824579584be5e52bebd15d20ee09448e5488f98da2bdc29f8c6a90c3223c43057b7897e41fa922d2c7097a447268ed2451a3a42fa922c4bb09a642d2042c16101ee0024042504fa09e4912bced7b72f5122f645e979c850b179414257b7a24a096481657a9a2a641b412891bcaf2b09641309126aecb5d94bdb504fa09e44bc12c9036aecb096412f8f66a48b479c84c8251230d3eee7dd841b24892bc657897a8aec75d94bb148bd917a5e52833cf35082a419abeacf3b07f63d0aacbc0692b2d12ce25984c525855dce26584c30962442255bc333156d206ebb9881aafa7093c798518f84aa3d9a8bed17d217212fc8c74b6796f22ddc23f8b66afa34c049fa57cf895e460abe6c5c723255f2e226875eaf9316fc96b57c7897a204abe2c5c30b7a4642be1c5bf0b8a172c95157c1af823d547ad84bb1ec95f06be084d3097a400abe0cfe3097e3f6a68ec4bd23050f8e1f18d1c8d3b19ac34e57bfa2ca42c425f916ea6af011c9ab57bda99a145abd3c3612f4d5e4e0e69792af7743ec2078f60af2f5e5c7c6840d1f315e5e20d9796af735ee47e8840d1f895ee620d840f24b15ede79882531e5d5ed612891ecabc33d14af08f7ca09f094c82757b388ce4dbabd8d16d23b6093c92d52d1a60204c2964c4af098e400a95ec24f24e14a4695e9299254e12c494852bda57a12bc26392c8a57b4b4425d92bc94bf07ec52f40e78d06039aab3c06104a2559abd7c0331ea95eb67e9927b082a496abd4d7a915f15eae7c482531ed55ea6621836b16bd5e9e09b8ba6af4b0734bbe57a3825204bc0878516a46310342009230af4341dc12f915caf3f41e48e6825122bd5e0e3d49783076953eea7d84a4ae2f1e342f197172ebd5b5e88484bb21f1319663284852dad5e763d683b4a1130ff4844579b83ee5e660fa8232af2f103c8ec5791ad56096cbc84b5191721982578cb5115e20d7c56157958f5a1982bc9c7ad0cc222f4a144b5186ee0d845a856bd84a25af2b96d3c92e5a4f2abc8d09708363cfabc7c1af037e032226ec6b509b95e362f98660af175e2c1b1837b15e15e2e62e8361163d542e38381372a155bde38281390a8a1492a85d6f70e69313ea858c4f19cd578e2888628909706dc0df807d260120f6af19664873b0e7435b831505421de441e884b2f135994609c1a30671142634585090a8e304abc3c47914895e162b0845caf0737b4371578194f20e04521421ba68a388a027c04f0435578eaf18836ae8b5d14a52570186ce0da457f45598ab25122b6ad7012c4531063828c40a82b43848f982d122954aae1ab87fa94bf5b540104a558f2a1e4c95594150451039e07384a8947f28fc52a8a76947f) (q (ReplayFast.packedGroup 6 0x106c6a740059e36001478184191a9100162eb8f1b1bf6173c2cf859d0b6e15cc2b883db092a110c21f8d8d1e22097c017854f0e4e3bcc43c88031016201c3e487e1112622b4a7686270c4a13442c984891b82021c9e6800507ca3b4243cc8bb2686370416f81251cf9125677085f9084621cc4378869101a21e444888ab270e3a6c24a8ef326aa3c4422c872729da4c6426882531b8238cc9eb942f2c0d4d562268d8d26aa5db224ac56f0ae219ac2a7849509363c4425f80cb2cd6370278dc41b2dea197c2eb85b71a1a34c421197df10d21c9c4558d431e36113468057df8bf2108c9878620adeb105c20d84012fbe166c2cf8d2b2fc210b4b7a57e187da34ec2718d34adeb34ecb7a8d34afbf106c2a7843f1a855e0e2b985710ada3264b1a86492efb1ee4333576d91765db29aac02f11764d546e0818b1d355db69838dc0a70f09749c3571d8bf650dab85c06908495bd627184a2a82715cc2b79412adcf06244c754ed8ade15b4a7644958ade15c43358494ad8b5b14207840d1a915b1675f963b883634922a7c56f0ae219ac25b854f2c7612522a7c56f0ada1c9c25b854ead3f005c33754ed8e4e153aa14c06b00e24c32211c5730ade17e4211541380c61092a04c7bf0b093c963df934c9aab355420d8f2480cf4c54033823d02761f1a9ffc01704460ae29e7c4b51aed4d862fc8428a64719249b094c0a643122c2418bf4a5f71fd4acf930ca5c31a843519628a5830e9c3608798a5530164954458783c6161a94fc6bf0df147469708228a27b44f417482d321a9458e8e891d908123e323b3d29f22c61d9a954c5eb07e14a7e7bd8f6f07f63dc2947c6c709e949161a29412a27b42c416a913ca3af52d415d5169891a1492884c68b2de943e636187990cfe13da875c2e9102532a697d833a99371e7438394a525f61cca63cc6770cea1e6262fc1cb0706020c0b54c458baa1ab2612c71506b12f7638285410e5d2d560e8837907652cde3f9885307592a8635e86bb0b692a663dc94090d761a8437c4a83864e5152435cef710d639a24a4c29d017619544a44a7d8f621d6252cc7570321288e03f878b02ba06240c3875e93ef181c21e49dd87da5d7c4eac5e70f31253e2ce85ab129d274e9d6819092c7116477a845492bf4bfc38994c90eb1255e3dd85150b11254e07e80fb075250140e48143292d253e388976c811b07dc1454089811a0a340444913ad8a122423d8a448113158c0ee858b0efe159470b808d01125284a7689131209252623993c10515244e28883a903ba15d407d811d01fa0494bcd9405295207240a18021043e5c641458a59278211ca482c197032205141c848158b360f722d6c05307dd168619192f083cb142c348921d23120b2c939408d8112158ca5081dd0b4251fcb8e81e50ef602349ff9445019206540c880ab2cea525a2d0c56329421566a8c829c87c307441d9408d87a60f3c2d685a10c72116a044c5632a3202641f089530112252423d8a6a8113385c28a809912a60f8440a89050a2213e44a7808d0ab20c8c2418957011115660ee94a10136024c70b857501320a7499189130ab1255e1af8371148102263d28088811b15d4a50809b0126026470b8515053a4c8c0ee8563028a064c1ad8953129e20541f0851109f2120ca2687a50efa0234044ca3f075e215446685f30111254e48994a101320a7470b85110126026c0ee85750176195423994f9288e0a2c0fc93c1260252a24a7c3e1102a1e944828e170a2213e404c894914fa29ec35a85f3148a1a4418c837128521b724a4c48907c115662ac812892270f84a508099053a0f4c2398912923f04340944913891211ec489481587c2385c28a8099102a122448f48159c2e024c04d8815023e156240ac3e11c2e145404c8815091229da40ac3e103ba528470b85150aea026414e890507522054244894902ee072405d8a849293385c288851501322a6c54881dd0136024c2ba93230ac6064c0dc8145028e050455184a5129d20561b8829a87c30774a50809b0126385c28a857501320a74482851112920f844fa8cd7190e2ab44fb9301102a06e40bb8145028e050462f8ce1094a0d7c4a7c48f24d63f2c20a895724a520561d481c9017611f465443e192920f8440a4559af364c021f0c949120a528404c829d1c2e144427c80930136158c0ee857507ba110c2cf85d30b161594239879b0efa1dec52c808d0ab2128c4a9894f07c1254e63c8c892d3e1a2c961494f92a6253a1f0ca9915062a8455783e1091e1504954495386f20dc460c494f83a211f41d98c9b1956309442a868b062e5b9a4a4d4a101320a7470b85110126026c0ee857513aa274c547930108fa324c05d865508e611d4a5493c1288e0a2a40ac5752942024c04c8e170a2a0a7428881dd102a252452c85650d52485c71c970a92930ea42ba9625017653ea4a1c033040a4c840774815920a15d4a50809b0126026470b8515053a4c8c288856303ba250c0c9894f129243e49468815097e4bfc35493e29293253c0ee895321ea13444a4929292a7077425b84b9129243fa40ac3a921f24a344ee84bf27c61aa4b0f875322d24a7c12991d703f209e440a494f8ac607744a7895f0976254a4afc94f0ac6077488484d312a725249f1494f83ba133426784b5129244324a1c563294205dc0a281471286) (ReplayFast.packedGroup 6 0x19e40dc943d0d4a174c2f743e587ca4bf427783e50846138c002887708ce14bc2ad86a890ef144c2774423885a11c21f2c4ef07ca108c98684710a2221da43cc5d307ba004c2da487787a2192432680050ade15b44ef8cdb2f1612242e985cd153e115c229809917122c5c2b492e10eaa302466e837d0be63a6a211c3e50be213bc0028d550846138c2f7442389de144421145f18ca20f9c23a45ef9a1a10342008ea6884713bc1f28513000a15bc2b68cdd021e21bc23a83e71aaa00141f2856d0ade277c087886f08ea0f9c2a7866719b617cc43c8ebe87cb13bc1f28005084619e433d856f0ad615b4288810f10de31e41d38d1119e633bc61882f1024a33d2211c0050cf215ac087886f18f233ec25e84b919f210fc67e43e589de11cc986864910da15bc2b6887719b6278c4f3850f19c2106c2f885ef07ca19a469885f9295e108a1f2c86d08360f946a7486d800a19e433d866910d90f9600286790cf616ac334840d08360f9243bc0050cf219ec2d5866910da197c206841b1a9e0f9643b8e4707ca126a43bc6790b3e0f742258d350082350c25c8d06893715bc2b88ead1d6635e406a849b2626504a1f2c56f0ae2363c2278ead1d66387c06a849b26260f92436c56f0ae23b8472f8ef301aa126c43b886d08460f94a098f1f1c66534c6c644ef800a13bc75b878d1d9a3b4633c93b29d9b1e3432680052dc234042e983dd00265e2a75bc0050ad64c3423a8d3b07ce34046aac3d30ba60f74009842e8a9f0f4c2e6854e89df13bc97e4d3b98f219e433a81c109e513be6a4800509de19e43c697150c9a194469d85b49a9300142e98d0091df3b142068f1e89df1e3447784ee9a77004c1ee8d009a57169c2d483e7010d052e0a580209a4b34941ff84191a55349676684031a75021eb14846f08ea10e40df928f0b69001600280871e0610640438d489a03340475b840f1a75340620c840b1a49297e0db81bf2c2614da477c78708ce549c27944f1837211a429b44ef89e213bc0df878d08e91f260f1858c8c0f1ed424ec1e30c5110be21785b4800b15cc2b785710ada181c3e4849d1992327400284e308de5da43248a9f0912336a002ca5f010e00146aa8ef3097612fc4774bef88de11c43c681bf09ed127676887c90c0e00142b8856d093a2fbc1ea963b1a0233544f996189a03297c04380051aaa156c680563b8ae215b4986846f0372138ca1e8cd497df127476887c90c0e00142b68bef270e0f44b1d930d29da06e44f987130a6d58ee30387870a6e3b443e4849d17de4e1c1f4852f0ada5bf4244855b155627ccb1d56fd8c0e3b4432487c9093a14bc2b6855b19d12fbe29785710ada156c66a449d94be1f246aa85710ada1a5424e8c0493e31e143bd86f8893b181c24e8d55000a1f2452f8ed10d1615b49c383d117de27c4a764bef8f92297c7688d550d16181c24e93870f0e5bf429b83e90ada12245f7963b13e3144c4f8563b8296053c0d683d12c760082b7ec6490ada144c6734bef8ada144c554449d9aaa001430387c914be3b4434a856d07aa2fbc271849d08de5da43249629123212244f74bef8ae215b460248c788de11c43c388c68a5f14bc298878717dd3b462b9856d0f9215c464c8d5514be3b44653868b0a263292b7ad57d268551ce0a894729da31f2404380051aaa156c76849cf939a273c66094ed0e2658a424e855b0a5d579e2b7856d1969297e3e4856f0ada32d43e485730ada324400286070f92579c2b68a5f08de0f444e694ec94bf19243c3878d000a181c3e495e70ada27344e78cbd2c52122424e8a8d2dfa14dc34280b107d206b40a78a5f2c77025c0995619893a58a2af3c7c91e3715c42b68cb08f9303e42888d550f9215542b78571199a1584657868b199d1f2628887c90c0e58642888087000a35542b985711e3553b6237930d09c60f9c0dc87170a6d4e1eb7e846ea6ab2a2c2448cb68e2f1c5c38d85b49e2319249864dc18b9212dc39582e50d39181e3038087000a35542b985711b8210b47888f1b9a023232788cdc1085a181c04380051aaa1444768c5730ada34046484dc18c0e1f242888607010e00146aa856f0ada340465a4d0d9da20fdc75f4d019e22133426888ef9d7e54f46e047c98ade15c42b68cc90f9223bc66547c98ae215bc6aa87c9199a32bc2b7856d0ae233243459489199d1f262b7856d0ae23324af384891529181e6aa856f0ae215b430387c9199215846578ccf0d1622ee07c8ccc8f9315cc2b8856d0aaa10b464c46078c0e1f22437c78d08ce13da303c60709c60fdc2078d2a8c0f21bc0438d550c0e15bc2b68511196921e62078d4890df355404387c90a5215cc2b68555085a181c64847c9810e10fc75f460789763bca043c7c90c0e021c6aa85bb000a11341ee843f00460104021886f083634c46838d0d04be55f445d46078f9221e420d80051aaa340426886069a0335542dd80870cbe1c9cbef94ed112222bc31293bb1a623434221825f1a0137ee01d809c810f1034043963a8f931034b1d4087810e113c2258441000a1f246aa887909a2106c30348798836350a3e4c0050f9221be20d8d008f931f24a09841b1a611f2643788910836350c2b7856d0aa20584303d53d1a0d16163dd85848a9f181c2da44958cc61e621f2c5730ade5c2a002cd552d8a173c0028f1f010f))))) (q (q (q (ReplayFast.packedGroup 6 0x39f420b8e7887ab352435243d3810e0014343867b07a60f543dd87b50f860f9427c85110efa1dd42b781a10ed615c46678c75199a13ac5cf85710ade13c463a43e5810e0f543e187b50f760f4c002867b0efa1a1c3b8856f03421dac2b883e5199e31d466685870a7213ac21c84f186220c5ca368c2c89d715bc2b8835b06f60d8c58992e918a910e639994992ee10f9604380050cf21df49d943d587a6001433c80870efa15bc2b8856d19924ecc2b683d30ade021c002859f07aa336cb628489153e0f7401e937c87ab1bbc3d986a887a7001433c80870efe1dec21681e788de13c49864087800a1dc40d0856d07ca079c2ab84f50a72021c2cf86770cf219d41e9847317de579c772947314be13c4279930d139e19245858c53197a0dbc244886d151a197ca4f829518d90f4e0f383e50ade15b465a8005010e19e427a855703ce0f941e9810f10dd0f4e33a867b0ad615b463c8d3b26be0e9c68895a119e233cc6298c2906660bc467b8d9f19e9021e2ab81e707ca15b429783d3010e27341ea9629085a53b21eac56d03ce0f9400284f50a5e17349a68cbd085a00142e685d30a721a1c3b881a7034215b42ae855b08ae2c2c660807f13b60e0c5bb40879a92155c29783d303ce0f942b5856d139a021a1e9c3d507a60f449c34087ac5234ac04387170b6a10e498681c509d61e62297c1e707ca579a27ac1e707ca15bc2b68cb50aae079c1f280050ada10b429788c707aa19e41f384e3139a13d45fc871b0e2e21e42e6845289eb001432684f48aaf079c1f28f1a89370c84afd41e783ce0f942b785712c4a32ba0f3c5112c4a521c0f38629035e02fc1f280050ade15ac9aa86490ac234ec4f389e30d49079e1f2856f0a22079cb128a8a8847155ca4343e587ca126c2b088ba87cb15c421183e5093615bcb128cce8847126cb1284228bdf0c5cb9a4423800a108c3678b150d4a327c24d83e50d0e1dd43b8856f0ad61dac2b8944d0bde15340f1862909f22efc63c864919961b742448c75052a2a525dfc7750ade15c41d183a71a2233cc63a8c2d05e25cd258ac0050ba65b1236ec37b276a238446686dc9177521c24d45ef8ade15c4b128b128937108c36783e5000a15bc2b8856d199217bc24d88bb162a276435285d30b9a10b422949d98cee19e4b3148bb8ae215b466a856b0a9a33f445d864918f2279c35248bb8ae215b42b78cc90ee2069c0d08cd119aa1a1c21694310a5e315c33c836f0d4a276c2e9963289370f942b8856d0bde33542b78cc908461b3c00286870eea1dc40d0876b0a72276430b95b50e5e19a433b867911c2236c466884111762c54216844b08a214dca3981b918ae50741b7950b2a36334424d84c90dbb17cc36e48bb8cee15bc2b68571117527661f285710ada17bc66a856f199200143438771034e06844ec85d3269a334429c842d0aba115c58a807f13b60d6c1b78c5702a251cc2538d0693b72e8c9da49d98a72108c36780050bde0f942b8856d19aa15bc66486870d4a19e421694330aba51cc5df8b1518ae0dbc64d8237170117be2b7856d0ae20f9466480050ab615bc2b6857119921c4c21692e70cf214ba211c3e5000a1a1c3b8856f0ad6069c0d0876b0ae215b42118cc913b62764b1a85ef162a30140768c2f06b65be466a871325c21a8435187551a024b9ca64843919de33e2680c71325c21a843518755263e4b9c0dd843919f306643cc4c2f884615c41f2856d0bde2c5460280ed2c6a15bc66480050ad633e467b8da9299230bca018d0101b6077c96e8a971a3e03046b94c2f8ade15b42b88cc9185e4bcc72082a118ae34360a88d078e3e0d52680c6c12806043433d87fb02a251cc9af846b039133ee1968a2299f30e041b98cd518ee1a8435197dd144707841e2487791ce216c1d945ef88460f942b8856d0ad600142b78cc913b62764b1a81d7144633540a38c050bde33e467d86ad10ee0dd463b832d2bf533ee2b8856d0cf619dca018355185e315c1b482a11c8133e61f284230ada15c42b580050ade33244ed89d92c6a075c51185ef19aa0d6c43b86ad0cee15b42b8842307ca15bc45dd3af199121de00285710ada174c2e688bb2f06334443b8ef9097a3b122f7c1d70ade15b42b88cc9028e58d4002856b0cf2129c33786ad280603842ce85cd2f0633442f7871f06b252a405d96fe9447051c38992e10d465bc497f855f087253240cc819303221e643a9939f0886288a45dc0050ae215b42e985cd2f06334443b8ec51b8e3a84a64818b1df212d478b48778ada15c430e8b808bdf15c42b68c57180a30bc15d82a11cbe197c7324423ac4a0f942b7857111750f96002856f0ad60f940d881c50162108c43b85ef0c52143c2c58aa3091233843248c792b6a199a2f7c0050ade15ac2b689e113be2a7c66e86bf0912336c3248c790f32199c2e686050b6a0f9c2f7844108dd278e35f800509e612a400894771a0121de2b7856d08460f940588877153e00142448cdb0c92278c4f3c5cd0ccd278e0e2856b000a15bc2b680b1153e122466d864918f21b3ca7386a490ef0f940d895e2876b0ed46f686de89d71e1427584f088470f940e2856b000a108c63c81b9085a50f423783d107ce13bc28986bf0f321c6c27ac8791a0113be354800488470f940df878d08da13d4289878d07ca06fc23684f7000a) (q (ReplayFast.packedGroup 6 0xf661568f0b07520e94acf956107b206cc0dd83a303221d541c843d99db60ab4785878b0376378429a8eff2a6a3bb428d84b507c50ab61d283a9055a12ec26984cd1dda36e477f956d01ba39541ec88171be22714715959f2ac23b6c3b58d80938b205c6f88037055a134c6dc84cd1dfe12ec77680dd2ada39541ec866d0b860f1c68881ef0bf6094c10389cf1005205e15684bb1dda134c6dc80dd099a3bfc40b95491b01205e15684d31b72133477f84bb1dda0374b368e910e5255b472a85c304c2271476d95a11c5638ec40b954e938b0ab42698db9099a3bfc25d8eed01ba59b474882610c2e55b472a83d90cda0f1c2fc8de887b30b4c16789c51be10ab62e183c7074a0e9c1d483d91c56567c76d85f92ac2360401888eb00c6217c43387ef13b236e415682d505ce395474882bb0b565bba156c5f91a22085472a956d1d623bb210ac82b03de19b406788a10f8e085415649d99a2207bcaea8e550cda273a4e2d66d1d210f664e28e550cda170c4ec83d9005634e24ecc5fb0b860f1c68881ef10be273e45085dd1e0127162fd85c307ae0f1c68881ef2baa55b43cb8db91dda00c403088eb01a219ac42f87c7262a2284109823a91df0a848f948df8af252da46cd4b50581234633580d12ab9231e3b180ff023a506a45ec5c928f922ee3d181390a8a2e9a45cc361285604dca7448878e2a4e3a43fcd9d2b323812437c59b0b4e1ab209dc3690275126e3de849a90db0914039974c86430c8436086fe8ed717143b5486181ce388a418d03d049e41523bbc45513ee11722e3c1fd227a484416890fe8b7b170c2de85c725ad1dd62de97cc8ee312bc26390948ed700bc12f96f4811b07e4046471b93d2476c8b6825121091b76731931510065732352c1c1036604c234ecebd0836348a330c2cd02be2b4a2b9c02d02be022a2abc5c52b1257322a8c3a5074e0ae2297cbb504624f6227ac1f100c21f1a278c0c12d7913be20a80f489d71724ac0869c893f03d420d8d44885f1e8c18c88df10aa4a1c42943b58f422b82175c0d1097e19ac24c41a79de2080a09dc31505421adc383879d0d1a069c41888c911b658b417596230dbe1ccc39884c50b720ed4422951b06720cdc09d82530066080caab880a876b1a34383879d05420c540d388db0e6614e435b88c9106258b4b1184c509f203ac1ce819d11be20e4b3281010a1a161c63683292679067618a82a10339069e41a88412f110686398876f0cc1021e443887e800b021c002814f81f25224354414b829e052a043d6c5010e127c954856d0ae62c542b88c990ade3274002856b07ba003401e804307e2594c2d386c7034e4ddc11981a10f321c4c35641a186222c5404380050eee15cc0d0856d085e1bc41e08ca3194a318c2f983b51179069e043849f162a0f7400683f10b4e594c01e80050ae615b464881a7160a2a04b2b842f0cce112c31a8ca716d615340418d86893f34942b680870ae62c542b88c99000a127c28986aa893f15b42b98571193219e433a94cc834f021c2b9856f0ada32742ae81a68867043c1eac1d70255069e04385730ade15b464e8b15034e230c0a383dd008206a20d3c1a7000a021c2b9856f0ada327458a89c5138615c464c856b08ba127c626871f074a276421985b50d8e0f5435687450f32193ca31449f8ae215b42b980871932270c002856f193a276458a89c5086616d43638617028e1dc42b583d5032a06cc0ed8c63093e329c3a287130c6a1e646518b6b0c9e067c5d9449f800a1a1c3b881a10ed60d8c1f2c8770e610f564ec95aa8353075c0c841a7800a021c2b9856d162a1dc40d381a1035201fc04c8b6b15020f5430b845307ca094c12e849f189a4f0419d8e1f10921f9c20780c2893f15c42b68573193227144e1809301364c142b78c9d086627642b5871f2a3e127c64884eb09de0e2c35644ef9d2e3a242678da887cb15c42b685731932270c2b78c9d138a10cc049809b260a15ac1f2871f2a3e127c64884eb2c3e37dc6f184cf1b3513ae1d2809b01265f640c394052dfe50821f2c5730ada2dac0aa856f2782587c6fb8de31ba6095c6ee81871b36133c01a855110c223621eac005010e15cc2b7856d193a276458a88ef08925bc435643d397461cca043c3e51a92021c1ea83d3000a30043a386ac88732c742448a0c885f1ee43d986a487cb0f5404380050dde30043a386a887ab021c1f287b507aa1b3c1e98005162a1a921f2c56d0ade0f541f2842f18f60c64604442f8ada15bc04383d50d9e0f4c00287b70f82337c3528cdb09de17342f98f1e87cb0f941ea80870ade15b421c842f19be1edc3d98c7b076a336a217c43907aa13ac46a885b07ca15bc0d0856d09de10bc63d44ef810e15bc2b687c119b618745c4443987aa13ac46888b907ca021c3bb856f03421dac2b684392f1a336a21cc7b30f82337c21c8c7a89d7001434387750ed61b8420b86de8873235442d842faa6630221f2c3d5010e1ed436784ee876b0014343877503421dac32f83b487ab0f4c043842f07ca0f52217c08708720f4c3bf80050ade15b44f089df19ba1bbc3dc8cdb1a92122454f80b10be210bc98643e5862210e43be8511021e078c86b812c87ab021c21c83d3000a0f9428880f90f6a0f5221cc56f0ae215b466487bb19990f9604380050ade15b466e86ef0de2) (ReplayFast.packedGroup 6 0x10ee21d930c816302c478846cb821e1afc28984f282331b2c08c45c78b8e45ba44ed5c71cc521360f0891e902f0da4150936d2a2630323cbc5eb045e4cbc114461380f6184c12446618ba61ab22cac2d305ca0ba486945898b120b4417192088b1343c416590de88531b0454143e386c250aa156c5452d710aa63de8cfa8437086c99742a5848a02d497d42138b3a16ac35641b38b12084c7838df103663a441548d812ac238ac12985c5054a0e941d1838f0722061c3918db9006650dc10142a984263c1c2c48df1055200bc12f82ad1c560184abc85891be2084cae68f06855b084c78385891be2097c01785c5054a0aa40d98e91074a0ea41d1959f1db60e4403187232975084e109869d07c606cc74895af1e1617240d98e912abe38ac109869d07520e8ca9f8635089e0a746c080bf2d790aa60d98e91074a0e8c5e642a5874a0ea42fd85f91c56567c76d41b384261a740d981bb06b60ab46dc84290552057c0b182a51b0110a60c9844d031d0aa615483a507462b4c56a835f1bfd0aa615482ad1b720b34aed8e54878f550457a970115dd0aa61568db9074a0e9c1d48f0b05ce16246f880330b92165410288031012203445a83c71e0e1ca499b8be513262f645d28eed2ada3954067866d06660aa21e3c2ad1b723c2c1738595078e10a22cac78b06b61e0c3ad875d0426112c34e458984264eec34e4429855a36e41ad83a5036606ec1d195431b010ab6109869d055a0f8e9dd8df0855b0e941d38c1b1caa084c34e83e3055a3bfc225844d087e3c1c6c08edb0b8a00bc21442ad84261a741f185d3074a0e9c60d8e5505960d6c3c58783036606ec29c8589055a1ab42ca86790e5a3bb42998f07089e11046c081951db6059428d8ada855b084c34e83a5074e306c72a82cb06b61e2c3c181b303761d7c22782ad032a37fa2cac5390d5a300c60a86790a7614cc60743e3874a0e9c60d8e5505960d6c3c5878307463c2c1f18eff0eba1cac294cbe517e20d7c5a043e384261a741f18eed01ba3c2c2e483a5074e306c72a866d05960d6c3c587830752112caa48f070eb636043948be5005e22f440b899317b22e941538803101a0aa61548e2a87c73c2c1d283a718363954165835b04261a743c5878307460f8c77f844b1e0e1d6c394825d16810f8e2e4835b0a721cac6e0875d17e223145f2880d06be08021e3c213089e1a721c2c0631d510ab612e824f07c63c1a152c44d1dfd084e1528db9055a01fc1098f0707ae06cc0dd83c71d22063c1c2815f1caa576cab68f0b27fa0b9c56c438584263c1c156807f054a0f1c748955f1c560ccc1c243c7874a06cc0dd83a3071e29641c84385854a36e4156807f074a06cc0dd8e91031e1982152c2131e0e57e415242ad84263c1c15295591b010a961098f07054a56bc15642a5855a37c41528e55006e172c1098f071d220e141e383e30596096c103880310564c540308333047a37d49d485971dda3b6c15786790a52032c2544385870a37c41528e551d22084c78382ad0b9a00dc2e583a91b02534c7158333049e37d477683d98cf21ab21c2cdf1054a395474882cb055a00dc2e582131e0e0f5c1d487230ea20f1c6c0815d29a6081471588090666093c4268df5070a3bb40aa80dd25b90f1e77f8df1054a395416582ad006e172c3c581bb04b6081c9e7966f10163bb46dc87e12a6a4b6429a95a11c550ab66f88f0b055a0f6474882131e0e0f1c1f1d55f1c550f1e2e58037117a202c43283c71dfe200c98a825b054a39541098f0706664ea42228eda87b30a9472a8f0b05a600dc2e582131e0e0e941d1955f1c560944103880b10ca0f1c77f875707b2134cadd8db887b3084c7838f0b054a3954169955f1c5609446bb43c7899a59ea156cdf1054a395416980370b96084c7838d81055a3a442ca8eff1b46133475542ad84263c1c1d494d31c560a9472a8037049e22741998803262a4ea42248eda854b55b477695db1e160f5c3cb83a5074e0ea460d82bb057236e42d5801b049a23747154213874a0e9c1568f0b0426556c72a4213855a3c2c10983e3078e4c5440183d91c56170c01b8253054a081a1e3c213055a3c2c1e383e3ac3e37c21e3c21300fe0f6471585c307ae07f401b825302ba0a941038809109a0f1c0aa818703123a4477f83332ee90f1e1ec8e2b04a6170c01b82a5040e201c456821300fe0f5c0fe815d055a3c2c71d82530e46357474883330e5a37d49d48eff1dda372c76d42a5842601fc1eb81fd02ba0f647158253006e170c1d283a305963a440c383930e465c74101421387b238ac2fd85c3078e34446c0803104b201841f18df1054a0554aa887db0fc24c544058e630476084c10342a587b238ac6c083e31be2205c748806104b200c42fd85c3078e34441d283a3138a4c54731823b042655a4a1c421383de0a9415188a104261f1a4e2c3a5074622acab48e3a902f553c165931510064d0a1f1c1c1036608c409843d987b200c4ab08d8087b30f6474883a9074a567c76d82ad1e16170c1f195611b0210a4aa98df08853018c13085f905964d0ca1c8803101621a43f08429011614641b795351bea3bb21f1c3d91d220ea41d2959f1db636e40679561078e34440f78d8104c2018c0af808b0fb61f1c0238d3887b30ea41d2959f055a3c2c30b83d72ac20f646ae875508b5))) (q (ReplayFast.packedGroup 6 0x152c4bb4ec592ce07e449e81f5205e00740098edb013a25a476d8967127a241c76689791d8a094c4b681fb294225dc3d78a6910a62304240896f0c92199c3bd87b325d24ebc4be896b12ea14f45894edb9d9a0a644bc4ecd92ce24f476281f903ea40bc4b48659053a02644b48659053a25b43d6893d04a601fc4b38925039a59e442988c11d9a25f415689751c6625ac383823b1c3e25da766c96912da196414e87ad03f616bc391972d12d63a9cbd34ec592ce07e449e8969239a3b1432c861d053a25f4a3f848512ed3b160fc8967127a07d4817896912da07ec00e801312f20a64483809d12f752844bb848112de192433387b90f664ba44bd897d12d62efc4b94ebf81321594483848b12ed259e49e896912da0dc44b34ebd80fe5e9a75bc56512ed3ab60fd81f524f2456c16992029a9316cc2d186ac999715146944b9f865e08ca4b4c1fb03ee332c5cf89689997259c75b832d055235244b582a11d5a07ec0fa801d0b5e07e4009893d052e0a544bc8ebd2292448c98891470c3a09644be8ccb20553af64bc893d1d5a07ec2d1801d0b5e07e40098ebd05ba3b1475f8639262233248db809d04a2418a762c93d03f600740fc82530c3a097c862897d208a33244c74ebf83f600740fc90dd236a094478c90609d7b07ec2d781f923fa46b4988825323f53ade75b8ead1a9225ac2d981fb03ea07e44bd832912ce0a8418a91fd23e646b489c939d23f6094c49e4eb79a9225ac4b3836512793ab64b38ead12fa1a344bd832b12ce3ab44be868d12f635244b581fb03ea168c2d781f7105a25a4150893d052e25e431c861d23f60b7c8a34ead9d5a53bc4924eb383f607d486882d321593ab6756897b02aa35244b581fb03ea00740fb81f90026259c19493ed12d224f418a82a1227246b41289059052a0272756c1fb03ea259c75682e905aa0b8419691389d5b259c0aa8d4912d607ec00f81f503ee004c07f832d085225a415090ab05be4342755c9730d2a259a666c79f199935260fd81f91a920d441a981ad0ef653526a4c38912fa259c0fd81f91a9224942d9801f0b46004c4b986ad01fe03b434a83b703f6437c0fb90c327da25a417890e69c6705447194ea792fa25cc2a4947f12ed206e4b58925017e3a9c4be944f10b221443fb884127f600b440d4ea780fe25ac4928361075651fc4bb8ea912f218d4753893c9d5311fc9be896e9d4f01fc0fa81f9071e40ba40dc1cd06c21c1ca52949f04b24ee211dc1cd06c20ecc428884110b21fdc09b80bf28fe25f438394a51d422e9ca4f93fb04b208ec030802d10353a86a3f897d0a9a25ca39cc3cf03be03f4a4b951d011e032239bc7390eca1cda74dc2b106b13a5e1e79445012a532a410c13f0e1a0cec1338821108d3a4627194469d130d541a88e7d8c22363a69dc1451a920d5c3408d3a89bb0e6c3d486b52b3a137273cc6e90dde1e62732c6bd0bd9397e2438a469cb31e8cb0683ae87ff4a04205841907fe3f5a72ac4c709624a32723c4c3098212b49494e418a8615342a48cde9c6707ec0fc871f06b138ae0e681cb121d387e2a587349bff37fc7e2840924b137fe1fe83fb1fa137de11b82a123590fde1fb8b4a9beb1ee437b4df1af563f026aec6b91ab937b611686f89bd31ee437c4de3a9d64d926f0d7652bc120fe41f88049ba710548ef4dcb8f7a1ee414e4d85873604e46c24dc78d820c323fec0a10ffa317a6dcc3872bf51246083849087a3078418f83d09b5307841e8c7b707120f121e7c3cf07a23fb26cdc6b7062a5c826c6c48f1b0f137c0d193949b031adc18b86e09af31ed42c54d778f0a1d726b9c6170ccd32a60cd8ca8977f1c1c0ea8bbe9a4702746914d5d891e5baa6aac617293d353e98482329a930e1c67d4d45ae7e53fa6a1c68d1a5534ee3bd82bd063e57ea69cc37927bd34d61bd88ba8fe71fcc4298a689a6349b4257925c9a5745548df825120dd05a60e6813902d134a638287a30e6534962e5967a9a4718e422b4d1f81062e9a683c1bd0f31340612f915899fb276c840482d8d820c22199c0d506660abc41693a899f705141a84cf9a4be0fec937406581a2250a025c065009533de0058873085533d60f6802f00c652aa679c2e505c6444a678d1f705a6491a677c0290b8a34a22f0c1870139013e2f0804e99a31be42cac7850eb516262ca8588999f0e341544ccd8c3a54b2665c09d1993076c1c687d6994b3cdcbe98f2e994703b434a96f8993715844abc1e312ad31d695d929509764b2a631c64908dd315e148824898ab0b948a14c2fa9be4d92616d62f268a038c98f4c058e0a4f943ce868b110a5c925f7c32729c92f960eb94a8979b075cb834bbf86c614225d9c6cb268a500a5d2cba505ca16225d2cba5217e0b3c8554ba5859a0b9c8a44ba38a1a2ff25cfc31f27d92c56288937e96270d8ca964af580f210f2302c4791821171e89e85c68c07180c3028798943f5d5c50f4ae1a22642dc16990d895b70ddc5094a958f621bfa4e2ca292d1a2e42089c11313892a0e33c84a894bf1e343bf86fe887702d421d4a59af865f148b685b922d527a635086a30b69279e8c286d72311278eb4992cc86431ef419040b3875202cc03c81c893c31edc72c49db8ee2423c25d909a93b318441aa49cfaaa61bf24e2c6bf09e5264e85d82cd228923768a886d522a9) (q (ReplayFast.packedGroup 6 0x3afe4be89bf03a2023405080bf00ce0e840fd801d03ee07e40098e3306a237740a289ed026a268404e893b0ade0ddc041904120b60bc417a8d6d075926564ca8eab135d3ade38187050e0e5d1a483ca6907c2246217cc2f9035523be3d183e1289e23fa033c93f12fa251c4b289071d7e248c033944f10a623040fd81f503ee4b8c75b8687105a332c4a0895511de38cc4a24067a89e214442088590fee073449f8067128a38cc4aa939712993afe4be8965120e251c3d18ebf128a3b1418883af10a2210449f80678e0e23dc03383231281019e04681fb03ea07ac0fb81f9054246bc89d919d240a0ce47d08239041e57a4014806710053b1675f894512fa2594483894703f607dc49f8eb711de20b44a048ef862623ba75fc1fb03f233ea483c94703f607e4483837b06a205144914ebd85ee228a75bc5b303f607d42d1972e9d5707ec0fb83251059241e48389469d531ac4ba14ea78d6a228a750c54d134d24c62a089309bbb07ec0fb81f906a60d443c296de9a47465c88f825323492d5604681f703f208dc1b6919692fb0a544be49e5927e258409d894492fb0ca414b89e512fa262a4f2c3290b6607ec0fa85a325c60aa4353497da7262424245898892f708dc4b0497983f607dc18e8309060e1df40d783c492ef04dc65149759256020c486497383c21f5a49ec93d12e625141be892a92e70d941b38922927b24fc4c0836b124d12a685e82c7228d08ee0fa81f7173d023611d84a9051e24f404684810522246a046c08d0522271a254c4a904760a444f7828f127925be19a82f505ee4d6a156cb1329360ab24b6cc25071d25ae3d18b5492d31ecca73493d895208ec0468969127a24624b4c4a904760234245848313850d86487890d06c223fa4b3c547136924f623f8910924b26ec3d789f9135a25742d185af0c7207d40fc8395126e40bc2a58ebc922b07ec0fc9670920f0d8c4a244a984760a3c25448f991f224dc4fc88bb13c923e63d688f9127627b409c8ba691f3187449188bb12a923ce479892306c22512479c35f06ee24aa254c0890951206e4a389bf06da268a254c4a9003a004c04e44a991e607ec254877b03f207dc11d877f051606e41ac87bb0f861ed43cd8291011a23e4b3b881b03ea168c2d781f90c7240bc4a5848312b923e62b192ec91e702240fd84a90ef607e40fb823b0efe0a2c0dc83590f861ed41ca481b9236243c47f8921122a2474486942b0a9a5264b8244a9895208ea3f9c9cb126225344da89d7010622ea30dc555087912a60f184a88bbf11f424489c689530234a2682910b4600742d7801329ae162c2aa83dd087a168c00e85af0026348a156c9171c662432046c0bb0caa0232043c08711e508ee49e81f50b4607e400982ad047612a42ef863508160f7438d44a9847625a4254897728fe0a7411d84a912ee0ab42d180130c6a0f74bc244a9895224944b3896912da25ec9ef45df84760ab4a44897712f225a4754829c895302244bb85df090e12a22efc08911f225da254c299120d08ee11d8969095225d47198390895325f4254854112e512a64be896912da1e8c4b384a90766214c4608eab1a510ab6254823b12d2186c2ef82ad1c660e522efc013003a186c04e896712d225b4a3f89770fe6004c00e861b013a51fc4bb892500fe259c2ef893c8c37206c75b8099120e206c30d848112de25ac245897892d71ecc9a6481b8132241c30d84a9055a206c4bb848112de4ebc3bd87870cce25a414e481ba94258944bc848312dd12a64b4896d03aa07344bb808912490ab64be897512d225b403f8967127a0ab430e8979095222ec49244a992ea25a44b687a30476259c2d9801f030e063404c94a1120e25dc1f0853d10a64f7c4608d2912e612a4bb942ad92d225b43d1807f12ce0ab44928099293614f44bb94a10539186e03f823b12ce25a44b686170c3625f43d1881b124a0e540e68e33055a25d240dc96912da186c2d185af0c72185c04c94a1120e25dc0e8897d0476259c4b4896d072259d4719870312ea14f4a4f461b8c6a25e430d8ebf1249186e49e896912da18d44bc823b0e9a114403f8967003a004c0aa9679013a2164a1a87f712ee177eaf889751c6625ac4bd93f684770074009861b124a177c03f809d103608ec753497b8a9225ca2efc96912da186c49281cd0bbe185c4b3893d12f60a74483808320ee18d4206897d20e21e8c156844b12ea41d42a5897708fa58944b7497b8c3624946ee897712f63a9c40dc1fb0b5e37744bb897b12fa5cb44b5896912da1ebc30d892510365e9a6eec96912da186c49281cd0bbe185c4b385a30b5e3a84a3f897d0c72526ca95855512e925ee4b3896912da29a442988c10f5e186c49285df0c2e07ec0fc823b0a96387c40d870306a5186e2ef85a30b5e186c281861b0aca25dc14c88f98c3625e423f948b12dd19761288f8a8c3725a4483829d2942121c4bb45df92d225b40fd85df0c360a744bd89068c37177c4b381f503f224f404c902e8bbf07e40fa89671d8a449c8af85fb03f644ec0fb911f1bba24f4817807f12d225b41cd88f9003a16bc0098925013a3db4023823b12fa5cb4a3f896b12ee0cd43d78edb14d225e4428861b0cba177c4514edb92ce07e449e81f5205e004c00e8ecd8532027211dc96712d225b43d188bb12ea38cc4b597a70476) (ReplayFast.packedGroup 6 0x7e42bf8237209218644968083121d1866046823711de21444118841015253d4a5389332c4a24ba2bfc19b01620bd430c893a84cf066c058853905ea24ec033808d04ce54ac2bf82370c333a84495457f8b4616bc033863903360bd440d893b12fa07e48e6861d135a24dc4dd94a529be513a133c19b01620bd449d8067011a14c411b829904cd14c6495854b1355140e496854b1371099e0cd82f5103624ec033897d0b4616bc0fc8639239a187449289ee8337168c2d7819b0c720a6404680670a0608dc0fc881b0b4616bc0cd8639294202c429c893b12fa16cc331861904ce26e429e857f136e471c0a3853084cf18640fc81f5103602340338503046e449c2d7819b239616fc2d186392942185c0fd91af12761c1c5aa80b10a7207ac3d1890710a2214c420881f118253d419d82670e62034c09e807f005e0b4c6b492ed040a083ca0e880311f61f1a30cc97d00ce023428182371036168c2d7819b0c72528449d80b10a4e1e8c4838851104602a44e185471381149e4dc890f090226ca0cdc97d011a09a40fc806703ea206c81780990a0608dc14e94a1016214e449d85b3033626e4487853d0afe12044db91c71366051c3248530833702340338503046e07e440d897d04d207d48178099239a0a74a50893b01621c9430c807f03f646bc3838b550a7216cc483885910a21f9c4118841015253d419d81a5033604d4069813d04e618ec29385470afe471c4e089cb0a635074216846f036214c49e681928a4f07e40fa912703d6277c47e89191386030c2168029008e33dc8e1450385ea24ec05885a30b5e149c28186388a4f019c046897d05ea24ec058881b04d207d40fc902f01320a74281d4a11356151c4d340b185ea24ec03381f503f202c428185270c3a40a44d694a1013226ac243890c8a4f019c30f897d05ea140c4d180b1103624ec0fa852722b649dc128907524ea113c20692568a4f158c293461f92fa0bd428189a30162206c49d85a30b5e07e48e491cd0c725284293c55d135626a40ea949a8a0702c440d8067011a07e411b91c90a06473422594c28a0707e40fa881b011a019c11b912703f646bc0aa893b0b66007c814861f0312431c06782d1089a59548e097c7238902c617a881b1276019c4be808d03ea00740fc8013016224b449582370e0e067c49b85031d9a40a2281c7070f462c4c654949e8163140c17a881b1276019c4be808d0162268c11b8137294e212442388410fee209c46d8c5f199a243c4dd941f0ff102c628182f5103624ec033808d03ea07e4a27885910a2214c3fb88231082207ca5380b10a4e0964814825302da456c2aa844d1356269c8ab84c927bd149e033808d1276513c42888531082529c46082f5103607ec0fa801d00261cdc34387fd0a4e02744ba92eb13011ff640d893b0e6e1a1c17a8ead1301149e40d806703ea168c2d781f9053218e4817844d2f5902c628182f51036019c04685a30b5e07e48e480a9134a02c48e682670c72507c4ba40b185ea24ec03381f5003a07e4009861d205226b404e84470161140e4be80671276206c17a8503011a24b4499892b0e0a08dca7a813f033e21244238841126e213c41388510a4e02a4477841f016224ba281c2f5103624ec033897d011a07d40fc8503136e26a43d182372e8a5e9c12f91268a070bd440d893b00ce25f404687050272140c4d18237294e212442388410fee213c41388db18be149c666890f083e26ec05887f9815226ca281c139103624ec03381f503f21e8c0e687f9174d0bd640d893b00ce07ec0fa81f91c660d446ee814505ea140c4cd8929039a151445d87f9af2a526a281c7f903f607e41a9877b06a20514719893b0a0614e4a1a82f78ffa152c17b450383f607e41a881450a0601fc3fc82f512761e8c09a83530e0638cc40d8ba712720a6447c49398f46527c39a81d511ce24d442d80f9075e0c5c49c45038a061fe603382f512761e8c0fd81f906a206b41a9877b0e060514719881b03ea0074009809d11de40a442988c10e6a14e42c587f90ffb24cc29e89348ff31cd470f82f78a8a277a17ac1fb03f20d4409a81451bba38cc40d893b00ce25f404683a1003a07dc00989b7132e24b42b7854505ee243c04e8e2b01061ff482082f520b50bde4be81fb03f20d440a2892d127638cc4db85450ade37744cb83530e06206c03381f503ee140c17b8d23103624ec033897d03f21fe48e6861d053226ea3fcc97d011a206c49d8067074207ec136829913761e7c30e8735240e3af446d42f783f607e41a8814500fe25f4496893b1c6626dc2a28ddd132e06b409a83530ef61c0c40d808d074207dc228858b240647248d089b905ee09b43d087f88a07206c03381f50b4616bc0fc8503205d206e49d806712fa07ec0fc83790706206c67d892c9277019c4be81fb03f226fc4d0835f06ee26c467d893a9343019c04685b303f607d42d181f9132227e44d88237235e449c15082d31342473c75586a693f35e6c188897d137e02340fd81f906a2051449d81cd075a214471989ed0ade37744d083530e063afc49083a1065e27ec3d486b7114618fc14c89f89d7f0234033897d03f226fc75f89b106be08dc76289a11d5607d489381fb235e16cc2d186a713220b4c8e74ec5811a019c4be81f9137e3afc4d8835f046e07ec8d782a11321)))) (q (q (ReplayFast.packedGroup 6 0x23046b982ac91df243c4bd89211222019c1ad808d11fe38ac48083951c6623bc48b88510a8a34d44a8949a92fb019c1ad808d046e4de41d9497ba912244423c891892f3122423d891092ef1c14651894c92df2514719895492c325944f2894092a70a5c1cc495190460964054493d8f86513249dc709025524e602b964e907b151441e493790960642495c77b29b124a60eb93db031d24968d7913b04a6481a483d16105aa44ea47ec0b9004114260e9850891f71c1c4bb48f9811e025438448f581a21262479c21b25525b3a45ec78d0efe1be245dc2d704011ce607d87389173178c4ea4087810e357243cc37f277d0f3e1e789e8909b0f3c43c4717879e1c5a0a5c3cf0295212e1e794ca905f0f3c54c4827879e2a8240dc3cf12a520461e794788fff0f3c97047fd879e4b423fcc3cf2fa11f561e7884a8fa30f3cb1447ab879e54723cbc3cf292d193e1e7864e8eeb0f3c9f74769879e4e0a0ccc3cf03311c961e793708e170f3c9814709879e4c02372c3cf260900861e780208b6b0f3c2da46418be654a231dd6471ef50e4e98f83928c3f1a542a387328c33267448584811331170e067866d105d16c60fa81f92f39166629987768aff262429e89868adb06ec683453186f6332a261c4c31ca9140e1ad8ba4896701643cb40b7816e5c6213ac27b04e909ae2d9826a887759d4033442382923a6a1f1c02f11790d862e58774863f0c7c426433b8b7e553219ac06f24890bd6326843a856b0f3c134808d28090216016808482cf0c540b342a78a8a5bea13ac60d267109b618c86e484d71b1415a420f83f616c20d2c4cb0965067e2f28a5483370734b9e413d8b861882069c08d130208dc49f40a5827e2cfa033c08d04d2034c09e829d00ce53bc052413d80ce1ecc15380a50ace536a069c0a500ce159ca9080992889029ea508958814b02940fd892703f2019c9e4892b014e02c409e80d3011904f60fd81f503f246bc0d2912681a708dc49140b1803e004c07f40a5827a07ec0fc80672792023413481f5003a004c06980a512020d8404e80b0814b0294a3f806681a70eac14a813d03f607e403393c9011a00740098901121a0274069413d814a531c05380bf03f607e403393c903ea0074009819f013a04f40cd8944827b067c135813d014e029413681390ade02340e580a103f607e403393c907420bd43ea81ab041e2144414884912820f841d693650ed20bc413a42f583f607dc08082f512820c1c18883ad10b21fdc4a6973d127d0bd6083895103c614442c6426d817e0074009809d04d909ae09e80bf014a0074009809d00ce1ed4135826d08462552136c1cb011a02840fa81f9010640a440e426b80ce1ed40fd81f92792108c4d4420f811a02841d081fb03ee1f540d5885110520f841d687690f520c44139882d12f626ba0cfc08d017e067a09ec0bf03f607e403393c91346023400e8013013a251c069c23702790296053820f12b215b449181cf03f607e403393c9128a04dc052808d074207d40fb80d3223e44ec136826b066a25743d5896f128225e417a433583f607e403393c9128a07d489d8335011a07dc88f826b04da0cec4a083e30ada02341d081fb03ee1ebc534885910a206ac75488a286770234135826d0ada0e8428140d3841e25640698299090a257217ac1fb03ee15b404683a1128e29a442c81ab02020c8c18340d3841e256449181cf03f607e403393c9128a04dc052808d04720074009809d01a6196417a833b20b618d42ab9206867702341368901014215b41d0833506762504281c96f0f5e0f8e14b8946867715b404683a103f607dc08c8951052e251c3d78a691d562144753896085eb1964009801d013a019c0fb90410c6a155c8d2420f814a07ec0fc8067279202340fa801d002608dc4d580a7041e0274486902f054e122c4d642a78c6a019a107c29903f607e403393c9041d029e0fd81f900ce4f2449e40a5814a029c14a829701a724044ac848b12b90296053895901a6029c0fd81f900ce4f2404682a70532251c47b892312ba23cc45c863f014a0f8a153c1fb03f2019c9e4808d128e248c48088f3026e0284534942710a1099e046819f84d20a72069c0a703f607e403393c91289029e0fd81f900ce4f2405389ab033e268c0698299041f12144d6419f83f607e403393c9052a243424582971359029e133819e814b21443858709104609cc05380a5041d099e0fc836b1f1607e42d18013081e0f748e041a585a2431a0cfc1a503f607e403393c9126a24f40fc808d053224dc0fb91970c7e23d414a892d1f1629a40cf804710a21c2c384820f10460294139420f83f207d489381fb235e07dc8cb81eb23963e2c2ee85bf00521ffc2cc87d110220a9ca2c41a583f607e403393c9003a004c04e80d3027a24d447f848b126e24f403381f503f2066e31a902e827b07ec0fc836b235e4124041890f12f2242c150890881a7004c00e809d03f607e403393c9011a09a40fa83ab11e602c681786350539019e04681fb03ea00740f581f9002625f4033893b10360bd4058819b04ce0274814857f05ee140c29885190f4623bc11b8b550e0e214442991af224e41244118841118200bc05494a706761cc447a892f034a034c09e8d69085a09cc10791c30c8233da2bfc97d00ce099c009801d0336027440d893b011a) (q (ReplayFast.packedGroup 6 0x526c41e89308473185c9a640a9921602a2058c3f31fd9029e24380a6815302c405481d38f820ab2054c0b1052e02c400f934d04ca08e4058806706b6185c31a843b072252843c287031c6602a44dc89f313be0744a4f8541139902a630b80a900ce0d6c0e98271136e26fc3d0853d0e6a239444d858109f21bdc4de8509136909c630b81d300ce0d6c1d6885311821ebc13889ed0c3e272a138c1d300ce0d6c1d688531182216444d87af016202a4138873527be13e46fa89fb262e275a138c53b0a7a275a132c23901620a5c15682650c6a02c4156890f00ce24841c894a11c66246448b81d504e10ab63bd87b30875099648780b1003e09940ea8f25123109964878901003e02c432480a900ce0d6c1d688511082099449083911c6623fc48b4271803e02c4324853d05590996046826900ce0e2c48694f5122e09c42af87588473019c058829707321ecca40801e842340b483782d320b107ae734930f268102c629382650152019c0fd81f504ce0ef41db80b11b720e340f591fd22aa1de416885e1066d07ae13281fb03ea07ac2f08eb305aa0ba489c41eb8b4616bc31c80a904ca1864293808d03f607d40f581f70b6225044a288f712ca0a8411c86890d2644e482c919b23f60844a8895cc8163019c1db852704ca02a40fa801d0026027436e83890ef202c44a289750d1e40b23bcc1fb03ea07e48fe8d2b12820a844a246dd803a004c04e80a904ca186403381f50b4616bc31c839706621de48aa924f0dba41ba3bcc067072e0cc42d185af0c720074009809d04ca24742d8c68f0b6102c630c808d03f607d411b8941054202c48fe91390e270ba486842f985f21de22efc7132d59149e17782650a4e02a4046826900ce16cc0fd85a30b5e07dc2d481f9053a3aac1db97130c320c2418382370f0a06dc1ac899484cb149c2ef801f00ce0d6c04685b303f6168c00e85af03ee16a40fc801306222094177882d06120c1c4fa8785036e0d644ca9713014a09944f593af0139209629380a9123608ec04685b303f607d42d185af0b5207e44cf9713054208dc47482df224509962ef80a900ce0d6c046823711de4e344748617104a0b7c132491b9236247604685df00ce0d6c134829d12ba25144b783870712248c4b281cb02721e7c4bb491b8622149c046826900ce0a741de891b1b7208ec4d7491b811a09a414e85270bbe019c2d1801d0b5e004c04e88ef0c720e244d789ad1936122c4d548ef83f607d40fc88ef05be0b248158915a24609648a348ef815207d447488ef04a2244612c919491df02a40fd88ef20c5149e293890b86225e6a477c0a903ea0b1c16290bf0bc240fa474c1fb03ea07e48db82c5226d149e046826900ce143c29345e180ce007400985e08a4f149c34888e91299149e05488e90bbe023413481fb03ea47f48aa82d1053a07ec0fb852727da019c1ad895d1282248c3d282a1039625144b782a707122592293c6cf03f607dc9f6852691d302a4046826900ce07ec0fa801d03f2004c14e83b711d247f48aa8d2b05a202740c390e691d30234054806704d20a741db8619046e0ef40fa85a3003a16bc009868d0d1e23a404e902d0b6225d41c4863891d3019c6dc838d13611a3e054861900ce07ec00e801304a20b4c17490590bc23aca30cc1fb03ea07e48d6912505a646fa2efc06706b602341d081fb03ee07e448d863f0bbe08ec48e87a50c32245c2b7868f12160c2418386b10f0a06dc1ac890d0e1a04fc48088e929291a3e30c8917123608ec48e87a50bbe023431f80a900ce0d6c13481f5003a07e400983150d6e0e7c486829d12020e1c1c4809d1a86248230cc23b123a177c054808d03f607d40fb81f91c6624349f6890b062a0a848fe91ad233644e4347823726ae3e7a2efc067011a09a4287452780ce0e341c389608a1f0edc14e40a980ce143c04682691a921d5414e95190151143e287801f00ce16cc3dc8d892699143e2d985a30d5502a605489ef090e246a1fbc7bb261a11bc0d886290a1e0fca054c489090a246200fc8ef003a02341348019017a244400f85df01520a5c293433783f607d403390bf21be0b141db90e6815315d403385b303f600640fa85a30b52004c1f8847d13660e8c9bf81e92be6231c1ee86ad07ee171a00fc8ef0bbe007ca5088ef011a2444050806706b624541c580a91296270c4d28a69046e2144411942512d102a600f806711de244448a838b294202340e8835b0b66168c2d785a90902256c4d5823712fa02a43b287a9104a215c4218eab066e0a8430c4915a9420eac0338391087638cc381877b0f0e019c1ad8915138627244e087af14d2526430f491583a2019c1ad848113e6277c4e685411ae6526a00fc3ab122223bc03381fb003a07e40098399071e027461281ad003e24bc24094d71269007e0fc81fb0756019c1cc838f184a06b409a801d0b5e38cc21e801f03ea004ca6b863508b214e43aa80ff122a25644e6808301da584248ac06706b612043d78d1f12952446477897900ce07ec0fc891113162614240898929420e641c794d7035a3092488c8ef12f211f414b89c691df23bc4bc8297123523be477890f12f624844888979123624540ea94a112312456480890f0f4625f44868e33122a245c3bd878711ff0ab429c853d17c62462156c90f0f46019c1ad83b310a6) (ReplayFast.packedGroup 6 0x15ec424cc61090229b2349d6051ced0ce619c842197e61204523433986b60b74168885d10a221049b2833909022a4c1c58a608673325c1c58c4a84d70d6c5468bfd19820b74168838b071a314c636833903a2537c1d64103904a00cc0f683cb0a7206f40da83f70322026404d8093073a0ec40aa85750af215ac2bb857b105a2a345fe8c91196a32c416e851b0842147c1358c6d0d2604140818c5101e109ae2bc8575196215dc65a838718a6205c614831d04d64f5473b482d8e4614e40de81b507ee064404c8688905315dc2bd881d903a323a412c3f71cc116c61fb8e6109a212e42678efd280e3b2a27dc50519610fde1d8839d176a13ecb01818701d616c41fb85770af6323c0e381b51d3920762408a8a8b63580c07580491afe12b425b8d831b2e160611681252ba113ee2ba84fb076203ac0c396030aee32d41ce83f78b6201242c0853900920fdc2208d7c8d270e6c051896b03a235b227dd6030762061c075839d0aea15dc27d838b176a01246bf84ad096e360c6cb8753024a16c46b78825181113eeb0183b1030e03ac27d86930fe51fae2668eb489f70ec40c380eb0aea15dc2a08c090d2a20741c388250fd60cac27d482581d62ed40248d5f1b2e0b14b188d6a903b15dc2ba854118120ec40c381c30f021e3c63d881d06220c4c18c8c3119ba0c341068dec903b580c07584fb103a12b43f9481d81d6049436ec0491b0513ee0248d6e873b1b741ce881d0a8213ec29c87930aea06d40de857b032202645138b6b172a120c4b48b908dbb13ec1d880eb030e580c36e87f2903b13ec2ba857717111fce0248d7e8fd715d42bc857725be1aa474287af824a3c3227dc39d076215dc2a3853b16721ebc27d8b8f071a2d723d7c5790aee2dfa27dc39d09f61ebc29d83b106b615dc3f587f3171a1a4418c8d448fe715dc2bd8b690f2611fc5c586352ef91fae1ce853b0a8e15dc5c7439d8aee2dd43f58b7d07620d6c1c68b590af22dcc59a857516ee1ebc1c58b4f0e1a07541ce8b4503861e3c3f9830b053e378a3f9c57916e62cd43d7870d03aa0e741918b448fd715d429e8b7689b3394c26c8e4a8f8310a465f477996fa14f45ba476f8a8e14ec5c746dd8aea15e42bb8b811712123c5bb43b1876214e40da81bd0326580ca9085750d121b7474787c10ede2ddc3bc8cc08f8315d42bb8b8919be0dfc604476f8aea15ec2a0872b994e11f455546dd837a14e4a9083b10d1215d42bc85770af61b7464e8ed519311b761d881bd0a7254843448693036a065404985750aee1dbc65a8a8d0a3604043e084490dba1c9c3958ea28f8315d45bb8e8d0ef30dfc5fe476f8d121a4c2ba85770af61cd62a08a7e8dbb14e43c985770af6112421e977d15a23722349c5750af215dc66a8cdf091e3302344c57b0d1214ec29e868f992e120454946898aee15ec30f84811941187e5458547154918662bb857b0fd6323a1d8c1bd0a7254843c487810ebe18d42ba857b2cad0cce1278332873b1ae418982a1073a0ec22d8c5b10c3258e47268e0104b2375230ccdbd04be149a2f0ce8d1c9e061c1688db48b63364c6af8d7f04a6146c5e945818a3635fa2bfc2970721149e6f5851b1bdd14266f98f271b39125676e851b1ddd10ee2bc85772c06586c61f887e87ef06d40de81911ab603ac024433785a6376217bce5705a237ca179cefd05d237ba156c2ad1b9a36741698da4855b566473582d11c0909ce2dd85bf1c0909c66aa866684cf1a542a6873284cb239442788e1110236320f5c6650929074e853825123e106ae31686330b6904d63178637104d040624084831979034e0c1931c81530b8446840a582a21c7caf683550c264d74a39401f8152242405280a9003e02341d0806703f600740fb81f90026028449f8991026a260c1c4838d01a62604493809d026e072c04181d3208a35941db81ab208e0404179830712fd04d609a87ad24c6262a09ac3ab127e019c1ad81fb03f20f8442c88510fee21040f58927071e020c7198c25130e04d40d695f11a3e262429c8d7883d724fc046806707162604a7a8c5b130d074e046823700ce0d6c4148849014f09cc3b79494814b02940548908814b02a400f806706b60234053829703a60e1c4c5893f1302029424589872c4a26220e9c29701521c8c033898b127e0e5c493879f0c3a38cc41e8986814f1c8c054801f00ce099c0f581d3014e0e5471982f6814f029c719857e814f14e42d985a30b5e16a413287a3014e121c4ad40a783a2019c1ad83b310a2210413880a7090e277a138c1d1011a02842d18013085a258c1ee807f08a6185c243881d135509964b389b883a7099c0f580a9003e09940e9855d18024ebc3818271090e26e2138c01f00ce0d6c0e88239293d074e4c1898703a2019c1ad949b0c2e074a053c08d014e121ca7a89aa83a7074c9a6426580ce1c8c1cc41eb8cb2007c22f806706b65284b128265128e248c4aa81d10f460ecc69a85450e0a2164429949f109e2304a21933b03d50996b1294a10c92019c1ad80190b52099475b892d136e072c04181390a8a317c3f888852886107c1fb89bd0f3a0f4c34589b484cb019c39183950f7e0d6c0fd81f903a21e8c1d988531182099449982711a3e0ab409a870306b10ab611c873484e31c8c033835b0a9a1fca132c1d10f46019c1ad87bf0472))) (q (ReplayFast.packedGroup 6 0x9ac9ec43ad837a040c2ba857715ce309c29f8c28873b0e74b0582f8873b1e043c78e7e867336cc6d142f9837a040c2ba8b0e82030404648426b976a08ca0dec13f05f209ac25684b9037a040cb0285750aee03d40248e610fa638bc2c08f091b06110c24a865f247a336a199ce4f08c2392a17cc26b096a12b425c813f1b5e3ae4092822d0fa65742135c13f2c0a09ac75a84ef1a6d09ae09f960504d6552c6db426b827e174c08196051a6e09ac4618d7e84d7071c2ba81b50aee01fc0b080c10192283429d8a0a837b04fcb0282f9038e15d40da857b0c6a09ac0de8eb5089e0e720dec13f2c0a09ac08184cf1b6e06f496e87f2837b1e040da82f9027e1d4cb02826b099e36dc2608eef024a0f14aa98def1d1e18bc08187890aea06f42bb801b01b60d541258af11c5214ec2a4824f158109ae17c862f0c6a04fc3a98789037a12e425684b504d60ce400d8e612aa6036c1aa824b075a3a2c7578eb91bca392471081251ac219cc199433985f218d419c83ad889e071c2ba81b50af60e760649656867312e425a826b05f204fc3a981030aee3a2c7578daf0a36554c6f2833925ba35ea19cc25b02ca2b02135c2f9027e1d4c0818789037a58e4224844106ae38847458daf1af658c412a8165156e392209fc2f90a721e243c085790aee15ec3ac826b13ee110400d84a5027e0ce477e84b51d950ce625b87ea827f1e043c4853905f21d6431a85750aee04fc30c8cb4827f040c3c087890a720be43ac863504d615ec224813f038e15d40da853f1b8504fe2ba857b027d0be608182f9073a38d217cc5750aee390417c853b0a822c7a17cc5770aea390458d8547162d09ae08185750aee09ac19c82f9075a0ec472085490c6a336a1d8c5750aee11e458b43ad8a7615042a18b1f0c6a2c7217cc2f90a8615d42bb857b1606152464e433984d615d42bb857b0672150c2a4847b19390ce6135810308f60be62ba85770af62c1429d8b0284d7040c2ba857b073a38d431a826b05f204fe09f8b0a85f3040c1ce8e350c6a0ce42ba857b1922118430b8103073a38d43c487810a721d742ba8635197a15dc2bd8c910c7a0d6c17c9793111e0a540808a8c85f3040c1ce8e350aea18d465e8b770aee32d428e851f1c0e0eb463681cd05f10eb62bd85751922120c14a8a8c85f308342bd8575192218f42bc8cb10ad60e6cb3c87ad10b2214442d846511460be435a87c1185109ae081839d04d638d21cec1030aea15dc1ce95ef16150e762ba857725e909ae0818eeb027a0eb42ba826b073a2c2a1d6d5591bd60ba41698db52eb6393a1cecd7d02c20122135c63504d60ce629f861884d718d4081857b027f2c3423f8b00827b040c2ba857717fa2fec29f8ad8820714e42ba81b5037a15ec1fb8191013204fc2d8810308422ff2081c103027e04f4775882505d20b846f582311ce904f609f85b10206209429c81bd036a0fdc0c8809b073a0554b1c844917a2110c2ce85ab26124f54135813d0672034471482531df504f629c81bd036a0fdc0c8809b17a21674984813f0f021e2422487590b6202647008e050e4e1a2409e4339806a172cb6c88670fde03dc1748e3d04a63caa135cecb1d6a3b1c6f287272b9104fe08188250a7206f40da83f70322581409f84b9099e3b642218eb4827f14e40de81b507ee06441d8961f020602641ad8575027e11243a98b9d1bd619ec34485e117f904fe29c81bd036a0fdc0c883b12c3e581408188250132026c1ce857b075a04f4414813f067210ec6de8bd104d6084a21dc57b04a609ac1098c7317a25abc712426b871a212209fc539037a06d41fb81912c3e040c6f584431e0a379209ec103104a14e40de81b507ee064404c83b102aa15d42bb857b151a324465a8cc10aa60e2c4488c53115e1c3409f848304d637ac7008bd1088617dc09e8de4875b14e40de81b507ee06441d8961f02060e741ad85750e46084c5e88deb1dce20b41298bfd1c4a5a6c2f041038a7206f40da83f7032202642bb857b0206131426e843b075a207221dc4dd0206131429c81bd036a0fdc0c880990af6149c21d84208a4f137408184c5083e14e40de81b507ee064404c85770af61a3c293881c8d1f137429c81bd036a0fdc0c880990f121e04b1087590d11137608184c5083e209429c81bd036a0fdc0c887890f0215d42bb8bfd196a146c1d6843b05e63bf4b108dbd0eb21c9c660443b8af215dc251944b087513164128539037a06d41fb8191097216c4b02961f1bdd0eb6081841f0a7206f40da83f703225814b0f8526820714e40de81b507ee064404c85750aee15ec0818735104a040c26284b90a7206f40da83f7032202641d885750d260eb426e8c15190a0b7434744dd86b6070c2ba85790f1e15dc1c5838d188631ec63b8beb05ba0b449b288451102357461083230616580473b43ad86b615d42bb857b09ba074423e8c9d194e2fd41c582dd05a2313461783ac89bb131425c85750af215ac3c785770af62aac5268a97153e2a041c582dd0a3a11842318a6509ba505c42b8a5b065e56541068da08d27040c29c81bd036a0fdc0c880990aea15dc2bd853b14fd1a3e19486930b61040e29c81bd036a0fdc0c880990aea15dc08188291969040e08188250a7206f40da83f7032202641d885750af6147428f826b067221741c6868e90bb) (q (ReplayFast.packedGroup 6 0x340c0248d27087e34cc17b876b1aa10bde081844b093d012602482ad1a0604fc17b8c1d1a4901261358049024a342217bc4d3097a355cb028d36855f10546f242ad8206127c22680f5081a106c693426bac12105c07a422d8ce60aba024c1c3036a012407581288093346c081849f01ea01246b7844d082a39ba0f8c5a70d5506f602f8248827f06f411881bd027e049478982ad04d603d41168273082a07c2139c5790af609ca156c5790af6379c07a8d0f082a3794139ce0b0b364d1a135c26b1b620ba476b422d84d6355c1748d0883e309ac76582e91b5d04fe0f88103093e070c0da812b031603ac139822d055a04fc06d954901fe003417b85790af6104c26042f7809235ea09fc27304d604fc6eb83b108263922156c1f10206127c0c580eb027e010422680ff01b601246b5422d83e2040c24f81c3036a04ac0c58273045a09ac09f85790af60f7c1d6843f008203fc06d8e6b1ca6136419984b1191909ce09f8103093e395c1398dbb01b6552436e427384d63c341748df284d707c4081849f27e206f46cf962683e307c409f8103093e09ac6908d0f1a320b8c68480db2a920124681426b84e606f409f8103093e0ab413580491cc2049472b96dd1b0509ae13581bd05c6235c74942ad84d607c40de88d71be509ce20e80f484d707c41358e051d4a0b8c09f8e6b1b9a036c081849f009255246cb426b84d604fc72181f11bbe0ba46d580db0206127c02495491ae909ae0f882e505ce09ac6f280f508221082135c2e505ce040c24f844d0092357a116c48d2c0a580c13541f1846206f61ce81bd1d0a07c473682e505ce0ab20f8c39d0aee15e409f8e3f2c0239dc0de8e850cd60f34081849f01ea176c2dd822d07ee09cc6ec87d3273e12fc6b782f71c3207c41ed8e83088a39d49dd86011cde228442f967a87b70e740de8e850bb615dc2bc813f1c7e580473b866b079a2bb412c85fb11564caa17bc33d26120e44007828d048909ce1ce81bd1d0a03d42dd85db0aee15e409f8e3f2c0239dc33583cd0206127c0f682e900920f6c6b78e6f04e612ec2238e832db20bdc73a43f7873a06f4742813f1c7e040c24f83f71bb20ba46d3804901b655246b743f7873a15dc2bc813f1c7e580473b81bd1d0a0fdc73784bb0206127c3ab8e83045a03d42ed866b079a4e7c6b788eb10be2bb470c833d2612003c008959287ef0e740de8e8507b60ba49dd8dd887b7040c24f8049089a35ba116c1bd073a3a1409f8e3f0206127c116875707ee37642ec82e907b6369c06d966a87ef040c24f87571d06167407a85db0aee15e4b008e770cd60f343e985d71cde4ca442f8aed1c320cf499683378036092a17bccad10bd08b607a839d0aee15e409f8e3f2c0239dc081849f045a1f4c2e885d71d0639bc17b8155031a36646b742f78bb60e742bb8579027e38fcb008e77037a3a1433583cd2652217c57694691c3108b61ce81bd1d0a040c24f85750aee376417495fd1b4d06f61ce813f1c7e040c24f81c30af21e3c2bd867b01ea08b4106830d25e60af400b81bd08761d54a59859b0ba60fd473783fb1ce106f61ce813f1c7e19ec3c781c3045a083418682bd0022082a09fc39d027e0b3416581bd055b1f4c6ec41bd8206127c07a87d31cc201240928d5f1be611342088de4827f0e740e181b5027e03ac16a81bd1cda3a9446b812a837b04fc0de80f5073a0b446ec839d1a3610549dd8e6e837b04fc16880eb053e040c24f80f504620ab46cf82f7083a343a09fc3f71cc2040c24f93f1073a2ed409f83371d0904fe081849f27e20a7c09f82d3037a1eba139c10308a2127a0dec103093e4fc407a841d076104fe081849f27e203d45da82730bb6580c0f98def1c0a0f3433984210daa12c40de87230eae1a5c70088bf027e2282210c39d0a110fde1ce8e6d1b5604947498103093e03d40248d75089a1044745439d873a03d43e982e107ee08b470393bb07f63b2a1fbc39d0fa60b8407a83f727763b2c20a8d5687ef0e743e982c701ea083418883f72776392420a8d1887ef17543c781c3061a19ec15e801126110e76081849f098a13bc26e83f701b6108470282db1bbe062c07f80410739108627784dd07ee036c26282df05ae384c7528103093e062c07f8d5700820ff476543f787ee108473544ef845a1316188878f0386083418684c5062210ec081849f09ba1d54b0285750aee15a47308155031a0b741638d5f1bde375c016867b0d5a2e7415d85d31c020cf46f28dd5097a096429144dd89ba38141708d9c89bb0b7416f8dcc898b0c443c781c3041a0c3426283f70206127c075804909ba0b7c6cb96dd1cd5137607580490206127c6af96dd1bad13161888103093e4bcc9f88d611bae0b0c6ef44c187de34b224ac86910ea5032232c2531c7510ee21d84651b4e0b5c6d5446585ba0b8c736443b9bb2367416c8dde88430b7c6eb43f785920b14702413d8b960b7409e43ad875a34f41fe8eb88763355c1698d18875b101c1fc8d26873b373c68783fd1bc906f6730804903790be6b18819085e72ce459d853d168109ae2bb8579055a58041798db6837b359c6af413f8bf217ec6f596391ba904f660e96d882070e7409f826b0de60be418884f9037a1a1c08185750aee0ca4191888f075a04f43d48d8111aa216cb9c9369161509ae09f822d041a) (ReplayFast.packedGroup 6 0x287e2608f18943306fc98649fb8d920c2a4fcc6c928d927de03b969493eb0cf415d85ab2c0d27ce03b824a93df00e409747a78f4e1e7467449ed812e02443fc49eb893e1aaa4f4cafd15aa0c5457246938c3a1a4a4f2cce30a9614f458c47198e320d624ebc78513ad25de4bb850893c747bcacb92b88def209c37b49df8a4e18e24eed40b0df21b0411449cd8c2227324ebc6150d91275606f881c8e3f1c7cb5449cd868a091a218c4312619272e1228247001e167498449c9a12e1b5c84d45798f7a15e24e3c04907e5270e4e19309001a0044b1e83f09387166c2cf8e7b07e127060ec8190937f0ccc2104997ab520af22f7c6b70bdd1d0e3a18996937b56fc0d896ff0b4a10824ddc6c904d526e63c28341061526de8aa913905aa42b24d7c9af2faa105484449b580920fba4c0d153130243924d9d0072532105496649b18f620fda4d7d07d2106102479c49ad899e172a46fc5cb09a64f8a363c8df0d8e16d2457c8af190526ae3ce883c8f332b843cc970f231126a62a08c7a934f14ec2a38c7e8c3f187c29d853d152526961e788bc856f0adc1ac871f0945268e53d847f15192686a8389e28e2f1c5cb9b499fa23643f420a8f62933b115c2ae96369337139c28b44bd897a134c84a4999a03a409c25d901e932f1d3c13546d5a0d21b548354395868605dc1ca49958aa60fc24c8c99121f63d841fe91009323264420a83fb1ead26467aa840921e5262e1c783990e9a207461246c98d921b142da498984d202341d4823f06861c240e44987a0223e641298f7a930b052c29a4983849616ac160460f8c1e09aa4c0c2d123f525fe37586f104d5171e2e395cf082a42ca4bec757073125eebbd8a4692f30d0c1c74977868607224bac7410e9a09aa4b7c6ed0dea09aa4b5c4152095259e8428f45082a428a485d077121641c2276c05709d9259603980bc927f24fc4b2927d0db249ba4b2c6d70db649ca4b0c1d7031d0fe61fc9259080a49421fcc3f9082249824aec4151f29256e372965c92b35b0c9428fe107f63fba4aad16312aa374c7c7495587f60ff47cc495192aa25447e8495592a2100c93049518802106c7e3494d904e1be24a5c11d0246072248bcdff122e49424a3d0972e9242024a2d30d25523fb24a0d06720d524fe917922b0daa489a49cc06f1d120912490c06d0139246e490891a926b083468883b10606149c2da4933841a34440e4870b084124c63d8875a925f3df420d919088f3592c23c8a6a925b06e40d88192924f249c7b7841b22d5249e2068923881e3dea48ec91d06f20ddc588492186f22b6a48ecc7307062bda48dca03070629e248cc0d121d5245e93084151f8d243e0eb88a8921b48bc17490e09217105479b49098e12148a483c745093d240624f85b491ff13a41f748f7890e2faa478c2e122c123be199822891d31ee438a8631104e09ac323882e91b357ac37e85cd104d235e42581c891ab036c01048d1818e03140e443d382721c141e943d98ba60f62463d3bd2b4922e63928758915f0c5461048a196922cbc599889b862e0a6a447ca1d14320c5c515487f911e21fa44cc02d0fda1f84b404891aaf207fa447d73b08fa2daa43fc899144d21b63c5853490cf1724771485d805e4cc442448578c125bba424c02f1ded20b612f85f90aad13d6ad284f50fb520a6bc38a4c904b0ba4939481d87620af240dc2551c6d1fce23d8b048c0b1fcc23d86048fe72fdc2428bf48a5b14b43f747938f261fcc845825123c11fce129825f20991fbe307843c8fd71cb4312472b8e56121cbbc44958bf20f2c2e0866b26924d0207bc0d102c200b424a87e901ed1f4e12e87c184b642623d7c14d00411e6657082e905a248723c9d03322ea0964895478fa26240e412c918c8f1305340a480208f03143457947698df61aec15e44ed89da524a3b1c7ab01911cd60d8947a8dbb0e9c08681c88d2f03047ea45898b12241c857469382721e7c1c185450d1f4e8ca1f93948d1315340e3467384ee184a31ec05500a2072230cc6f30b361aaa301d6cf094d17861ed85db82e207222e5c5cb0bb6443426690f48bb712d425b90fe8b975b5c88c45b18e2a0e243ae45818c924c3423996fe8af701dc0e445798d825a9a2bbc1db028a0e1c0c74575865e04ba2b5c5cd173a084c33a867703d618e2100c5c50401012602489388aa7012445c41eb809207aa2a4c0491cf114fe02491d681670124059452f8092287a293c0490c05148e0248be48a3f0124463451d80923ba2284c04910d9140602488d889df0124a7d44dd809243e226cc0492c851316024881a89830124bab449f809231e221dc04913b9108602491d087ef012496043db809259a21d8c04929690eb602494a885130124144439d809223c2199c04927a50bde0248768855f01249b142ad80924c6a139c0490ec509ae0248798839301240e441c78f3a5c0a0e1c1cd06e62cdc0cd412d83ae596c09641b588e6319a0abc04912720fc2066c0cd02ae03da081c67b1d0d03d62808cb280930ccc024826b1a963c14693404980920c440e181b5026201241888dfc809314bc081849f0f26071c3c081b50af60ab40248d0f1abe0abc6f28273087e03d46f38deb05ee380406493c6855f14bc0248d0f01ea0f5c157404980920cce20d80f4827f2ccc9b58b3a80930ab409f8103093e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d6a9e8456961f09ac2a986cc922340fc48891368c07180cab54ab7956e2c3c8364d71877a0eec4e695850fea4bdc135830512ed0b064d682c08d3f054c024469980e2114a2c8c69f0b221a6241ec61d0f3e20f236ac6d520dd35be66486a89adb1f4c5ce4d6b80de35a613d974e9acf44bc12b91589acb3ef43938fc0921b24348a54d61935a0afa6afc7bd2bf5044e15e935d022535763e8846e963739042a38b1a86c72f7c1b18c149aaf355c87b4d5b85a247fa6abd16705a248326aac25b21451a4e247869295b7425c56d92cc9a1f5e8493d452b88ba115c29587ee9a03420c8b5825f25451f4e2d58d0e8e431c841f9436998860da464247c18f8234043e94d1d82c22262654cd1d2f7d329e6548d551556120c6534d5588fe122c5434087984231ec63b8087188534061308d00906340a44184345868a0e426a5cd4b22dd3546258907e9a97459c25891648b13131c25892528a07140c2c4491d923a2df45ac837b15793526681915c8e431c842a94be597ca115a666cc5f28ce51020c2c1b7199905ee0c2817b039135160c181770391275e3c689d699532abc6748481195526b606f8ca88b97493416991f88a0f141c2e584d11359350e871915105a247e231cc5cd0a4e1cec31c4d3d8e7e1ab269dd76b0cf62dce07180df16e60aea691c7b10df1341eb4e8d231a0d34de1e785688c1f5ccc24f460b8c16183a699c7ef2cb20fda696cbfd1e422fa2522d6b52642291423f8a4c9a572754693c38306ee2fc2692c6a305ed347e308860d12fd288668f8a2089bb50b426e4d21806e3482691d69d2506133c96a49bb8f6225321d3c3a713752dfe1a495c1058100c60188b7e9a4300bc019901c9a3f2ddc2458b788c37186c22e4d1b896a4afa3f9d5090fe62c7237bc7b10ded34665368f211519343e2cf86388a9f153c22a4b07960e283c2408b1c9a131f4423a4d07a54a134494e4d039a060b8c16590da9a07481416890ee99ef45e490c82d1220933360d7818e93cb15f44f24c4b80525632054c4bf015123ee1b488fa84cf0e0413342658a8209921e4c1b12721012e1e4804a94c3073466644c583ae13121afc35f2e6127565308c4a86bf0dc41af41c1838227524dec2831379256e609895a819b00b406644658b8a119267ac7a91b0119063d2864098ff1a0463f47a78f4a1e9a2d8c7b70b6106ae67a81aa816f042c05b4cf58532007a671c33d0b3e1674bb0824a99bf18c43158299003e16d2199c20d066533761e58cf4999b15bc6c24ca38702328a0b3c36702cd332e1c38d3a980b0ddc68f495f8a86301244ec2591139155e12f85568abf157c4af49d383ae274a5c3c2e305ca439a5adcb8716b5186e30d8456996b4304168919e9967397c5fe4add996632d41ba837b15b91c2e18597290e15322e033879712c127ee4fd81f7060d2bf66458afc935b12e44d69292996b2fac1c08af899672c7c6428373182932b634196d126892046b9488109953038c0e44ca19dee52e49a044fb89f632fa3d5c0670f5530ce00d814d186509b635a826c99372fac5ea829b2f4a2b7264cc2b92a620aea46fd64921da456416892008a0f4f8c46f93f90b9503d6283850d01e9016e37284e300b5325e3ba826a8d8f1b1c1354ab396822acc5994a2596ae2892625cc4b2e362d92217c375085d323e3d9875e991b19e407446f7904e1bdc39d826a98ff0d0415d4c798682136260ecc1d0a0e142c5c94b9b958e0dec5cd4ab386f62aca62dc71514d1314e3c3875e970f2afc1bd8b8698a310047f84c4d83b2583a625c37506e62b2261fcfcd083649ba618c4d3097e494a617c7a9075d25b64b68398970318b43198b80984f04a447c978e971b547c253871e8667344419941c396c62b1c5bd81c3171930765bd850d16ed300634687051cb12fde2a989c697cb199c9a6965897c7511422c861306b12f4e2a08b8890db06ec4364bd1a07209548984bb584b6093c82840f7897203da571c1b700fa1c2a56aca6115aa0de45714b8faabe2e3a5d3c0671d2e064a5d2c36b15a92b4ebdc8927049e5e5a1afc35f06ee2b4a0a4c357029220741a94ba3a39241d4128915a971f376c6b882511c352706a2289c0970315ac4a6454b857a59ca1dac54b0769137626e928f0b692dfe01a901696e70e940e44b69af72095cbcb4a6394c60974531825323952d563d986670f0e5f2a578caf11ef92d2601c83da967f1e0c3ca8666967343348f784d123d12c6e29d8b1a965f2cbc20d840f246d2bc65788f9a966f1df4a9b4b2f9f6a10347df4b1984a6097c8294b1396263d9c12b8f6c9627094c12e8f8a94c7298c8994831a05e20c412a825b22691f4e81b87d320e52c3e823825720c92c2e2cd94189607106c7b84aff8802100c7bd4af395e64ac420d8fee95e71004201901093df27bc3fe40a9804e02a2578c24f1fa52bb695e91e695cf3dc41298f8e95cb184413547c1a4e21f048c34ae19e6a3dac12f8fc095b7097c8c24ad9a076096489948ff809223fc0e4496b84c2095c56c896b1e612b66130825720a52ade55b826104aa46f255bd22d04b246e2550c9af12aa09644ac4a999eee097c79f4a97af522a5c12c979e952f40b4129904694d7043c36643c794d60f1a540c5a5049129ae1bb838306d63122534c7b30eb529861b8837d06fe2bfa52acba30535) (q (ReplayFast.packedGroup 6 0x2c123c8c7850f1a1e44363457f96e60af227dc0f509f50abe25b928a849b1e5c9e841598532007c0ac87b9049a2694157882f0c6218ac732894d120e558c29bd55304650abe0ac824d134a5df2126c24d0cc605643dc824d103614da126c159055e093445488bd0afe08ccaa9961f125109360ac87b9049a144c1578397055222a43c387950c92192c3fa843b112922a6bbe8158912b26645128916903708cc57895532ac50abe1d281590f7210a414c801f055e225440d89531b7208ccafc85d10ad64f444a689f1021216ac304854a912b05643dc8db502b21ee4157824d052e08cc1488db2911f0b8490b47819d024fac88584bb21f50abe1d281590532007c1578781103718ac4744781855e05641d287b90532007c5c042af82b21ee4157829112564d3433394212e4e2672157c159049a14543dc84290532007c59b866728a21be415782330c8e0294b0f8d3708b914de37c834b8d761af40d543378c220d2c19b8500849b093411944b58316311a126c9cf025d05660ac888f13d105660ac824d13d21ecc25a818b0466554caff8666896b09343d989e90466554c495875a849b27a4447815913d2075c14b824d02e60e441d282332962166c25a89c71fd912d64f4824d02b203ec07e8297165e05cc11994b10b3a166c1488391074a061c0eb8299003e043cb678c371baa14da126cb2f02b227a425a82332962166c48d824d128e145a126c9e902b22cbc25a82332962166c48d811d0b3a0a4407e80fb03ae0a6400f96cf1bca206c4548143028a09343c0481b874a22544e5896b1036242a454c8a9186e5bfc4cc491b83ae1a949d292f126e6271c4d78de4896b2cbc14b815913d21aa407e80fb03ae06240b8823305224e7c2cd859d0b3e363c52b84b52d9e246a25ac11d0532007c6f28721133230dc9e6869d112a3c5412b8e2d096a389a52bc1d70d4a4bc4bb193731bca271c52b47218e422f3c18c8313185527a609781592ac6075c9ed87351152246a4ccca57122d23fe6e98190911f57e411944bd897a2662390cbcf183e0c5463844bd897a5edc843460b856a252a2b8c1b9038a2fda1e3ca3f090e22ba0acc3c70c6a056229bcaa11bc90f1e29b83c702b11396272826a878f1ecc4b48fed08ba4d34b29855b078d124604189e8878f00545f2415992a60a5c3058fed07be2cbc14c801f0c6618b436497b9111e0f1c14888ff14d22c9c55c8b43074202840e581590e4252345ad8b850ae21244a3748ff9fda0954bcb94c1264600541f7948d0e43121c56e43c785320a5c3058b2f003e18cc31686c92f72223c7f686650c2e14dc30d84f9090e08cc56e948d03c6521c2aa8445078e29a45b28b6316862d6c6f18b5d0f3a1a2c35b826517b90f1e1e383a529624f6c39a8f1111fd1a7e3908015002e1a7a5cdcd2b15a92ad636c86db214929a65cd83171569182e29b860b165e14dc14c8b3708ae515414b82910c260e64bdc8781111e121c6f54781af2e5ee412a890a8a6f14dcaac82328a6f0a6429b82330d3237ea29bc53708a22cfc14b829927ba24ac01c8dd71242263c035894b0f9208ccb36835714d25d8c18487812edd14de14c853708a2558ca00829707321ecc6d74be9a9120e6229bc451088e1cd4788892b27b604bc14c823314d214dca4689478f7e251a534c92b2c3e29a229bd4011fda0fbc27185372efd22be457829b17d60c5c5ea4bcf85362fa418b8bce9bdb01cc4a54deb96be2e4c18b8b46986f01240e48157016a0082457c8af06260c6461b491ba942145a447c91b111d1b2636494549bcf0a446c74de5852e22826f1cb4516f60c5c5ac4dbb9b7635326efcadd090e2b926eec70927a115ee039857a9bb7375c96e42018c4a4d3c1004dd99c22201a6ebc0112d1d3756b7f89769ba7026c04987089b9f04746e6c4c1131d372606d84d89b871afcb6640a98dae16ec054494792564d3459f843b1fd9186e4a3861b1e86104479c461b88261074841460b8f7e115c9a68b37167e36bc30580150c3536f65038a8b0a8a2a4a6ddcdb11a2923de47b8a4292ab25644aa82530ecd36de1e38a249acf1af46b34db5934a199a6d9cdb3166e1be26d9c399072205143dc85d50dd2082c157800f04924ec43564c458e7e1522578c49f1889269614c801f0c8a191c4d243e58f460f9252bc95504ae25624a0d13f04c22502179cb1315e1045e08b8a56827f2894179813e9b6317ec6d244d39eba134c8044a578172295a572d7772f02280a4b3d56115ca581a485c90b12d6259a6d7c92b1fda4d344ca4dab8e36103c6f04cdf8bf6094c6774ae3837e2b8a483c9070e76154c66f4da78522184a4cec99d08b925768f2895d23a936962e29589040d36867e182e91ea136766ce82df05923da26cecfb1058a3dfa6ccd27324aa12ec9334d97a3ea4534169923a9b2717149a8483f8bf633ba18dc31b107e08124d7c959135e0984bb145e7a552179a6c6c9ad0579137608786c709ba1e34768978a9b1301041ed4d858ba655ba47cc18700ce23e26c1c5fb0aad36061de89cd04d535fe3d88b309afb44b481a82592301179eb6783ed2cba179c1864d798caa35e2155c0cf0555359e35f83f286130c24802840d1fb90c2620d840f252d0c1e18484ed060d2bb66b38aed04ba094c8e34d679ace461a6bdcf77081245c26bcc0bb0515) (ReplayFast.packedGroup 6 0x26546328c4f0c0a13dcb6981cd0d625a946e886910be632f2307c399053225b4b7f82870b4a16ac3a186cd09ce5bb43024393871e0e6438a81df019202ac099944508b22f8c9ae8393087a16742d585c19a260af22dec3a52e5a183caec45bb8b7a16ec95285c1254516ee2dc85bb254d26363c1898c859f0b3c16582e51f612ace4ea8ab2812f024404b87089ab7356c8ab4b9b965e5ee45cd88a0939f5ee449389cf059630245c44c3b86260c6461d4b8997123ebc2068fa29713106c207920e9137226c5eb47f983ea00ec98487f90b3e2e2256ad2a308363f82559cad51565363697c859f2962307a6a4cde10e360ff43c94b4d85c256ca55cd2310ece0b7c90b49939a06264c6a44367969a0d9c55c4d7b9f1a10748ec4d27a88e0a2c6bc975e936b51149bb89b4981306ec0dc8c088c731e143bd8638981326b4bb54aef95de2e92295c4570a56184c1ab4393aa3e0e4a5dfcc09177d326e56c8c799bc210243c94c1f8b4e307a638d4470465312e62491910b82464a624c5bf0b7616e48ca4c09989231c42038c4a977f187c5df8c0923092efe5df82d31f5610249094c71adc6404a625d17325660b4c90a4c49880a10745df8fa505a63fc2604c2d3243527965b889e5090a4dac5f64b7185362dc46084b25964a246a58cc26120752b66bda8b1915b12efe6bd841d080a3dc258ccb192f692e260378c3296e317cc64d4b5d8f161d6a5abc1c9135a2d5a4d1d50513452d3e3098830968f094c82b4b4584f226225a1c25323812cd65a18f21168d28b65ca8b711459085e023821695ab349c56a490b8722242a4d5cc7118e629b463589ab15ed2cce00f80211712027240ecb5d103928ae5998f211675289e5a28b7b16fa2cd409d8b4e9437286c5138a1d145a2efc515406b80d602f203ed3a5079201f25e8c33304512b8e3608ae294171504505472f8f3a1cba5d3c1d12846030a141c28312c911fe23f81009747456c90182c524510dd606884b910250da61ba8369182a15046044b89909603a25bfd4f311e12d5e03b8b7e96371dec58d42b7894e0ada4f0c5c9189526f66248b568f771eec6e1460d87122782296c1b913790a1e306828680f301e429648d583f6235210ac2d50429016e006805a970f07645d343d38a8a0f4a499c1f7126524d60fd89348bc300e42f045c385aa170a58dc78718f1268618889a0856f039415b4947ab7a2c6c4a3437586ea2ff24d1cb95171215145614101aa0204044d14b6ba93a16c47694b0791e24be497149c5938a5914513848316d5206e5c38bd1174511fe23f854d194d11fe583881b09162c1c23f881a9aef408485084bf2121040624581009a6f463c7b64891805e2242698c84b032934ae110828a95df0df41af836515dd346e1178d79053933e66b4826a98930dc41b2837f189133ce59e8a1709162cea57ccaf906fa0dcc5af4af995860dc457c4cd7adb62d8264ac0db1929334e921923a992b4be44cc82b898eb11cc14e4ae395c60c2a62ec4c72f9d31566618a9109063252623c32912e5038e15e82bb01c64f1261fc21d05392e961af8bdb174a2cca143c2872dfd30de140829c98570c8c48f4bb58ff64be40868522970f2ed45d1490d843a5b3a478c90d18562e1c47890ae970f0b6c16c90be921b24345c3915505ce42b23c8c77d0f2130ae16e82d705be43c260fc22904651f563ea8130981f0f243528c03807e0f6a5fdc9ad057120964128cf32e2242da5f2cbcf187d2b7656e829a97bb33842478cd68ae306c42b84bcf882e10647e846978d2e41ea412d0ed104a4562043c08718d9194698684710ca20fca5c0cc7f2ea626fa5b9ca8f08f629ea5b2d0b30836573a54fd10f259612fc95d461fa55a4022266c61f153d0fe61fc8cf924a90d86266836122de16ec8b54b63a1d20ba492e49e5890a2792527cb63149e121c6084b63891212145264b5d874a0ae2218c021016a10c25add0fb05a2483a4dad64113691ed63da943487730ee43e24b2785d226421fdc3fb1f4923f647e840d081e404a592c2b90d020d5a029c05301792c5e80484bb1ff92a7e5468aab0a822a7a2c4c5891a6100ae01580351e912c363a28b058c1e1aaa57ec4e3094d102e0dc81b1031d0c26205830895e30e8c1d28db695bb2c9457e48fd9fc6106c95246578cae09aa05ac0b511f929a602884748a0326b42804a578efa35da502c7d5025511fe23f8a0489fb142c27e8cd293d31a740d984130822351a4e7c2e505c65ba24e5d17b097646224d7c11b0391102e20c840b082e3f7a0c0c18102ea072232bc3330cad26a6206840f1ff1069e2ee81a6933b1c943ae49998d0250821a6c1c9069a3582485c2bb0a051b965868489140d14f60af909c899b0d842e485bf254912be3728153004213dc02981c8855f0abc2574375980614f45fd42af9c8e0dd426682ae86eb391c68d929a86d314ec2a38c0e86c70d8c1aec36906ea0d7462e467f83ae242a1b1c36317d5130eaf680e70cfd12be63a84c3254212bc961467f86a60d4433f96d092d726a46424947963e150458b491ba5f20af4084812a9217065c9e187fa920f57b49c542cf9efe0b3c7b448e9a1760b9c8c94149829222a615d97330a7d05261ab814903725ccc6c64895912a22a41678c54915348741659188912b49cc90082d322b1206e5838a0d0906))) (q (ReplayFast.packedGroup 6 0x8cc1068d11051e0a5405280c503be05445a497a280f30c8c0528019089e01fc092815d023e23440ef829900f20cbc28b83290646029400c844f00fe04940ae811f11a20a644be83992ea61d4c1ad84f90b8e3fb45b884e30a0e12145ff414ba316094c8f440198032052c05280c5052a0a3c0a883472776587c4f8893106a72accbdc4347814a03140ef8233041a34440e1811d0bc1070e03389ec82a3077c1cc838f0f620e9438a8151021a17846154151874a077c0a8823300760f6c3fc415191de26fc99f93da82970a5400c80a5018a077cbd18039029608ac9dd95530b820f6c98581bb0f061e2c4b6875b1735052e00c81df2f46047405280c50466083468885e080330cbc00c405b9fda25442268761156500660528091051e08c41918517023e049405280c500fe077c14c814b02ba234400c85f100b601e435485170532367c3a4873f1fda139c2b697b308a5016e052811f0462049403f814b02ba234419181df0532016c03cc9cf15a62cec2428b3c80b7029408f8231024a01fc0ae88d106520c8c14c835b2ea60e3c0a884f90b8e2dc42428bff247a1b8200cc0a5023e08c4092807f029605744688323018a077c00c807900b607c41f88fec80b70a6402d84d680f332b42bf85a70cfa0fc4bde405b8532070a00cc0a5023e08c4092807f02960574468822f051e0c8c28b80c503be0a640068019002e5d2c1f5805b09ce0d4c3548c0900f2114c6cf87470ab616f4257407980f24dbc2b68749068d0d4e0ef829901d25d4c1a3c9cf0c09070eba980e8829708bc11883290646145c0928311014a031427c81df0532110c01e88c3089a167c2d185d30afe160c0e1930d022e1dfc3c395ff02960d1c1a98ab3121627922c1c1250a3a25b4436898d15e2140c1b48e9483870494074cb650c0902960e180a503be5e3ca4689b5052a535c1cc80e883870294bc793f503be032405780ab0386130eb7f8613072753042ce8d74838702940ef978f27ea032405685832bf208cc14a80af26ee511414c81c303ee16644f889dd07261ec4a0187d307324aaa0e1c2950b06077c06480af015a0294bc793f502664ddca2282990a2e57e40e182332552177c6c683031c4623cc26183990e9a183a2efc96d0e95160e0ef978f0b06144c4da80a50bbe1ed69dd8fec8bbf077cbc78513136a032405780ad01564fd49bb944504663fb4020953d11aa166ca0184208b07145c0ef80c9015e02b4052978f27ea04cc9bb944505320a542ef95530b0607c4119859f0ba6055c210845d08ae371471145df8bbe4eeca58859b02ae3fb22efc5170466177c4798c99071e1d2e97186048bbf4aa428b874b0f5e36349728e2327ae130c2ef83988f5f25b41a8474b8efa1dec3bf87c52f7a0d5c98387430082117238ec11d03f209cc4a587af0a111b361308f6c8cf30834688891f27b61082307c20d1a22149c3a6874112ea09fc32b45c1ad9e10a428b41f18b3607c22ccd5530b9a35b499f87450e76160c11983330dd208341e78d110a4d160e28b94750d564cbc60f452b8ea635b2272cb910be62e4a1c9c9dd1afe10821a3c399071e0d1c3ac407780ee26b41a4898283871aa414c85cd26fa2c320a4c077069255d46b040a5823e04940ef832306520cbc118828f01924ddc0558393014a14444da814929825bfc14386130b4a16ac30886cd04d6160c22c414983be04cc9bb82990292160c0e1871d1fd9070e0ef813326ee511414c81c311524f1407441c386a2140c5d2895082931ed4074cab312a102960ef80c9015604cc9bb9445023e052405294c10a561422052c06703be032405580ad024a0524022802102664ddca22811f0532070c30280a50a0603a435487470e7a19e435585172eb21392052d35d014a038c2d3867d2fb5070e03381df019202ac0568125029201140109445023e070c2cc9475191a1aaa2ccc5cd08b9070e0ef80c9015604cc2cc89070eed05260ef80c902664ddca22811f053205240e196ff0a1216742d586110b820d520e1c71d07ae049418884f90c1e02949e288a90e9620c40e18b66814b1f142b480a51151070e29c84f914562cd414f93c50ab632640e1471d8ba61aa43a38b048c1f14e42818a2b089620c20a4c1df019202ac0a494c10c2611620a4c1df019202ac0999377288a0a6430781490ba651d20a4c9070fe61f1445481490e3a1fbca8b84588fe74f143b082b900223bd2307c1df0266049414c860f0d52135a307d44503be0324055813326ee0a642cc85d3161a1aac2d586770cf214cc21e84588b33077c099829909af140c302439386520e64a448329071e0e640ef80c9015a04cc9bb9445024a08c4147811f065e0c8c18883930a724e6c3a784d7067a183a26bd377071e0e6438a835b288a0a6426b896c87270e4c19481df019202ac14783230b32530422e4599871e0e6438a81df019202ac099944512da4d742cc439386520e3c1cc871503be032405680ab02664ddca22828f065e0c8ca4483930b9e1d34a60896d03f64d7408f862f0d611b865f693df18211ac628b899509ef1e4427b439386520e3c1cc871506b6077c06480ad02664ddca22812504620a3c08f832f06460c4414c83930a724e6c3a7860f09af4d7435841c383861a4435b97670dc2234c464887d106a135c60680ed157d1ac627c85170fe6) (q (ReplayFast.packedGroup 6 0x1ee40a2853906aa1c0c1384835865a36e240cc515002612242428a8c902b3304662848b152506ee0db81bb12ed1fe67e182d31f3d1fce017825f2aca57323f7d46911e10bfe3be82ff10391f6e3358e9881171714128802f05ae022c4038206870b096c017846100c60e143ed87e110d2202c213858f040d130ea2394f909851f7e2e988c28fbb057c17e47d98b9a1c3cb95897f2b611ebe009829d076e08ca3d5cb6b05391dc6019884900bb1f743ec805c8e9b048c3a644b38966511a3b6c6c11a451d8e911841b1f611d3e00980fb1bad1d360098dce8e97004c14e44e58462139239cd5cd0aae20142c995b88117018440c87df115a398c045836f1c751cbe38e90131fc61044804471d8e3a104c20a92ce8e3b4a9420e929a8d8f1b1c1e0470984d61524a7181988deb19ec5da46ed8ec206049778b5c8dc31ecc33345958efa165236dc1f10baa240236cc4e717ed1ac62d2859d29c622e2314d6070c511a9610f829c8cbb0a7413e82328c5327dc0c846118c9e0a72307c02f2af6383a2f7cccf0539170e3799474887710ec67e45af91ba1b6c36c91928b530c0c114458da6ba547c9c544b182724e9a0fbc20d1a2207dc69242fd85fa2b0c2e1858d09622aea2c6cabd05fa2b0c2d48ac503c616342888abf0d6a1efca4385390a1616bcb1294d715822b2438282650d1635cc39745df91a6220c4278d868b8703e456345bd8d7e144c37f434b8df20d2c33345af89622aec3248ac50b5312242d744b188fa11ec2d442fd85fa121c25845af802627f22d4cac509630a644fe44078c365d8c258825b04aa101c20e91328b470ae415d801b2ae916669228cf8803b16bc00e843c847b17ec11e458ba0324094129901680633484018458382c22242290c77f18a513f6267833889f709ac17f853e81eb13ec07a84fc83f307e438485208adb03f407d81f90042212c6f64523823a03f407d81d703f2148400a8073098a1c72290c24b04920ad429144e584560562215c5ff0a4223d4989842a85ab0b54b4244d78ace065a261d58714d208a2258d7912ec510ee3b8843b210d12be65284079a6e096c32e4405880e101420e8ff0880f4acc203901287d73f5492e841524f90f262ce94b086cf1844124435f96f217cc5bd42fd890a2b12149c939028a38320efcb6322ad07162cd859f132d06ce6f0841b15b105462ee85c28297178cbd941338266106c2008fea82674abc201900a81d303a420d8c5081d34acc20190128193052c96940bf95b210746f040af830a14240c283ac815b0bf40a481c881572c9c90b4099ae462d8200cc35f15de0d9c5d24013802600640e28c4c812305cc4d740138032077c0098099012203f407d81b30155024600c93d1025e02442d496a28133004c00c81df013203f407d811b02a202ae0998c130ec5026600c8099002600640ef829902660324bc789c1182602b4ba8840b28ae26d42cd85a51b3e144c28884e304620d1c358801903be03242058133053230ac63f80e88027006404c801903be0324bc780ab015a004cbcd824c802700640ef80c9015a004c07e81250e72168c1ee8308802700640ef80c9015651140568c8b2f1e04cc14c89c128ae367c7f693bb089630ac1978089068e02bc1ee8011002602fcb76935d18fe0af42d586b0817f0a6430240af83be0324a2b8019015651140568c8b065e27046cf84f90a720edc18880af02660a6405f85b70b3a5bfc64d8a2b189e31945b386911e42139414943538a160a6a107c77f0f0e1d6a0d9c8f902a3178438087aa812300640ef8c268033006404886a5065e02440ef80190f0618a40d983a507460e3c60e8aef17c903761f589cb1a9503663b686de812f142c2f74091803202440ef81312f1e0f245a4812e8123024406e809701ba077c0628b48812f019c00c81df012e04aa048c0dd0652006499a81df071e0e64107803d118602442ce859f0b4624ec48d92dd1b12036405796ff184903761978019266a077c099828f01925e3ca22823128ae05441a984af041e0104b15953d01fe20c42cd80dd02ae39145c28fe8841f006418441518032077c0649457288a0a3c194933509620104a9e820f02a112c600c832903be0324a2b80ab288a0a3c09993350532130c1cc838f0f5e246c06d867d2e661d0c4c5845c895f5bfc4ec85088877276c6a843f38dfa2a5435643eb98ba352a1e0c55307e50ee62588fda82a305444b64353a8ae246c06d85ab2dfe2c921a7c5c518950d1e3a783b8852742948f796bd2325070e2cd953c82bb0fbc1f6800d102905462ce96fe8233218499740a5a2125a2c5a0401983be029406280192ac22d24052801903f227b411880a500320314ab0851d02a23fb40ae84e7023201bc6b48293078239f42b6411982a2029414c815d0a22006403780c52ac2147411781df029225e408c828f139e319c302415d814a00640378d69018a558428e815d02a23fb40ef851729ae070c14983c11cfa319c21d41c3872a0d4a0aed5610dda1bd44b7834f12cd05460528019118616741478d8e80b75b2495140198032029414a805b03be113ca6b807987320d4a02dc1df052a006428a8511014a0314a6b83990d522accbdc83990886230c226859b0b161dfc98683ed00b5006605280192ab201e405280c502a208cc1068d1103be2d240e1415180f2) (ReplayFast.packedGroup 6 0xba4433880b0fc220043778d4c900300bc34e955f1a2a112c1288795aaa205846a047838d3a575468b82d30dde3bd46a646ef805e0e941d486170cbe097c3b58dbb2b3e34ba336c5510d3a1134336841b1a8119b633686ef291e1a7422783a50752106c6828d4d1a5e0ba439395831c1a27f2336c4430d39008e01185519a16106c6fc4023943e1a743ca87830cce110434e80410aa21e0c3ca86672abe008a2a8cdbf08363412011ca3f004634440f78551144a0b440678205101a29a42ee841b1aa634bc68a866d079618044004a698d3a00f46888d8b1a8e3b7c718804704a2337251fc5bf2b15289668b841b1cb91546008855081e71a2c0794a218d3a00f400783a50752097c12982451ac5287e34e803d26ee54e2255c3cb00c612aa4fecd4d04a634524f9d3772a750a8e46382a309e927b60098a3e8d3b1a74206869d081e351a4f5c1fd04b62e3c74f49e98b9a23643ba854884af095c12e824f219d095e85e8257215127963dc94508f171e2cbd849dd816a11c24edc25704c2415a29ec53d02c6058483b453d8a7a49d24ecc02d004e00d479c487d98624f820d2c87d034a134425c92be939f113c225819727ce0bf24e5c40f2105234ebdd841b11a527066de8a130a862a924dac59d118502be20580ae8f171e2c12e8b428f1744a412b91568ecb1fd41d146cd9e5e1b347be40d98eca03623a6c013053603e452745e18b6a1c94293875e8007000c10343cd8dde17820f9c3cd03e506ee0dc81ba8d871bbc3a644b18a8612c21a6c78b069916ce2d986c2866f1dec19b42ff8f1a0bfa443c389110d00c61eb8030935f06b4604428380a20a0a4d3c78b16352636304940e93170a6400f820d1a221ecc64b45db807202740be86ef0bb526262e989ea87470e8c6c04983a5922c5a4b5c9a712d50d36340834c92fb1bbc6e649778dde287a361c5a70d850cde3c3833692df0d94a2d43cf879e29f24b3c57b0491259603381d71a6124ee19786fc92630104983463b8c762bfc581490b9aee242c43084b92129242e25b84d1203d241e25b8f5a920345f448090bf0972460a480c4b709a242d247cd4e1046523d681d913304aa5f5a477cb4f08ad23760eb893691a73d842068f548c33169c30c486b8bf239a4435886909124cca464cc6f091229b245cc0f90ad122a612990cc8a8f0ba49524483925a114420541018202329c2a38541099a32742418cda90fb069454f486d84ee215a430d11d08363d9211ec8ab262a08f2424c2c50ec51c5e8f790a504a2464a361c6c30e2d20a6414847d090e2fd241cc1b90362064240ad32f126a5b3a2d6d4471af216b4693460b8f0e598cb2c41f383e656da25dc4bb19a6492225dc60b248212ec91a460ba48612dc919424d803e1bbc01c8ddb02e2061c40a860b052e1d3c194894b272602d40808ddb02fa1bbc0b881870c16007c1948815023a1304126804905524eecaa988392212485a41ccddb030e182c00f83290dde20543a7803902e2252c05a9393052e554caac81890ec2329a305c231102a376c0b893bb0dde00e41158159053a1d3c30548159bb605f400f8039012608c43fe44a3a212128a3b7d4bd0a420bda3b4c77d0f0a1e3438446ef8dde004ca9c46ef8dde34441068b3f089e0562377c2992a76049422789e88d93572c78e464b8ede2f4c5ca4529a5fe159463d44a385362f6418b8bf086db16d411286c8831f581c4f9818e848726f42948723144a0db41bc8bda841308242ba832f04850e4e9a080632aa9090e12181d7028a082407e83df25e21bf49db93b11865090e0eb83a5028a082407e83df072601bc039823f048653dc36e838b0dfa14dc437842087bf004c00f87fc872703ec104814503160aa41ef839306a21d2c07e81d70026007c11f87fc86a3051464a835087bf03f407d8209028a0e940eb8013003e10a436e863d056a02d44b293b728410e4e3dc93b706aa4bcc3b4428788de0a1c23842fb84ee08ca104c3930026007c0eb84a3075a374c2bb85150a2605141d2851d12c2596c1c583df0c961574277810904121bbc41c93bb05f61e063c0841b2f810bee0a283930026007c0eb84a3075a374c4b0838b2cb61b7428a8a2105f6205241cc01318e220d2104c013074a147436e85130a2a082443789c7106b53e4b2b42098026007c37c89f10d76152c120898904ee253410482328c971ee4a28864b0ad60d2a1efc1450726004c00f81d709460eb46e98961071615dc1d2851d00260a746e583df0cf308cc9dd815887bf0f7c33c4819ad62115a3bbc5150d73004cb2b44a390c20e4e0a283a50026007c07d80fd12960ad405a86b90aba06241c984a28a474eec11944a38d72062428980fd028a0e944a580fb056a004c00f80b5094604940eb942119f63254214863d0f2e01d44f8954b1796115a1c9c11d03ae58dc291857b07251ae628980fd028a0e944a580fb056a004c00f80b5094604740eb93c30a5e3a240288429192a4be42d585228947061c0c5896300ea184c5c6843d0eee1674a9e42b789460adc2d596fe87bf21bca0542fb8a72145427c801310320bec5468a8f0f7220d469c8a6c85f72064289851509f2121c6588cbd18520a5c35c810718da1e8c1bc81d107c22154440883928e251bc64883df17fa0c4c17d829f1092062c324847510c30cbc39a48498c92)))) (q (q (ReplayFast.packedGroup 6 0x149e011852e8a3f008c293451d8046147a284c0230a3913be011850889c3008c27744d980461362260c0230981127e011849e8843008c21043db80460f6a1d8c02307610e76011839c85ef008c17b4273804609ca135c02304d5072601181c888f320c44e2446b88f2121cb2540c7804608a421080c7280110a64a3950d1c823aec65d43d180de084cb0f82fb04910f3e163876286db0b1416e90da85f30b7c43042b385660cbc69142b3865e0aca071c0e327910ace01186a30f62004c00f8a950a260acc17c826b05ee311438a87111cca0aa414e85ad0496003c6a7434d85520a7217cca950026007c3ff877685672a5428a8013003e0acc3ff96568567008c54a81f7188a0aa4110874a85130a24154853100460acc19386c11a461a8ca01867b0026007c1ce836c85670be4a0182b30cf60a241548243176610a4a23886f0426213448b42b385660be614482a909c10acea0182b30d5a174c14482a904122acc21483270d82004c61f95eb0a26511c48b428985f216441a6828885f30a2417c834d8ea616ba17cc0230ad615e2144d40305f20a2418f96310b5d0a2601182f903c21ef4086842928060c9c3608013067e26e41e881c905120fdc2a8829712ee15e4aa582130cae11ac22b42f9821a10a4a0183270d82004c17c8209056626e41cc89b10b5e179400f87550d461ffc4c5864f26de114c461845885f304342149403064e004c1c8838f0ace075c1a681b900a20be439f89f085f3008c3d886c1003e0fdc19982890eb20f3c326852f05f10d3601187b11ac20d34b8f45af864e1db42bc8591873215be10483908aa306c4ac84531885213ce0098c3e89c31b042148327002637a461f44db9532401a0d3c5bf034d132601181d711ad0ac600882b10e15131ea368720893b008c3ec44979522330c2458cbe892b131c264886088c70cc4b4143a98596218a1d0c67f26150a1ea7c8613050d0e6e12995dc87035b2c514427184e23d4a16cc8152b0d09c620d90ee84ab0954138916104be49fa138c25b04c2465212ad03f214e097483d423993b647c412a90a682d3008c4b3410585ae0b0c16c90aa8147513c42988c110b2213c3fb88510f4607341cd856f29361c140b494432dee14c499d802d0796018c9a0866b01a23284455886910ea39a424b80a314c2136c08288a30f8e190c4b841a388fa12246494081802652240f180f90702528c29c8555075209c40408c73198e2a4c65d87a9092902061c0829104e20ea40f183812946155429c87c90a2213e400980f901022a2c5db8caf18d632e405086b50f46513c42a885911021f9c5ba8c050d5e068c20184e0810309c41d481e30702528c29c87c90a221efc07c94890112004c48e83a104721e8c0404239802603e41c087bf0f9214440f194a30a720ea41388089291224741d0855508c62d6411c89aa8103072c3828139289e34d4a4f8c0510b2214c040884f118211f424e944287431c141d0800515222a24536879d0d6a0734a27949f10a2185ca4888a288c711f463042718752078c1c094a30aaa1efc00994890112281c57b8b11161211f40e88705160219245888af70a72247413843a9852e0e06a44808900260e041d484632a3214e42aa86e5091211f46628cb7192604e4239841f199a2de2231c08900261b941d4948908c612246624495827230145be446388c61254a278c6e892b0ea4231944f092a20f45ac4495892a0ea2231c3a90702118c24ac489075232dcb12847d1925118e42988c110b2213c3fb885101f2004c00281390e0a1514a2096f718be107c2398c550f3a12244e88c6f19260e6c1bd853108c64e8c45186b309290ea600984f31516522454980f915221e745478089140e0e045b985f308e6107ca218889111a233442d83a9162a2a244bd95288753004c54983a9140d13ce009962516e50ea600985908703004c1c08a8f08f60ea21d0c39b07422eb21c0d4890112004c244847d0dca324cb1280f91986331465b85450e0a13cc4728bff07024efa279ccc5196e151409c87f718be2de224ed33b10d50ea6a4480890026281c53d8a932c4a36f454581390e0a15445448511162a043c24e83a90efa2164279884f22d115460098a8f146218fc1d09489152603e4548879d000a1ad445288cd0aa11646a278a6c8aa3004c54780f9152225ec32043a9a89e23221d2c4bf1d61036606c8730867716bc4f3914e81df0cec40488b505ba1b5c26887270b21008e077802283ff202445a87da81df4eec34e40238aa203bc01195db0d3a552c2e983dd1186351ca478d051a2e003c67f85bf05a2081440587e10c4e33fc34e954b1a0a0e941d4824503fe1e5468a4627801e0e941d48a21048a189a077c69d0046174c1d283a907ba230c00780ef144209143138d911ac656bc1278b8e8c4f09444f595af1c6d03be01195db01dd07fe34e844b13e503be34e85d31186106c014869d2a9636fc72e8d8b05a2033c0ff880b0fda189c787816101dd189e34e844b087e3c743b58ede8047008c6a9841b1e45008e2a88a3f0046351c014866d1e3a1b24377862704051bbe1d283a904be094c6c58e0d1c61189e51f8807115a202c3f0869d0c4e1c9c787844d087e362cabb8ede8cdb1a74aaf844f0cda38c4b5e8d8a8cdb1a7422780c11b15008e2a880230cda106c67f87831a0a) (q (ReplayFast.packedGroup 6 0x6fc78881568c230a843b1455f9012165c3e744fb80525eba0f3c649085a079c2718c6289d7075cbd142eb80660baa25fc4b709722182175c86710161fb4401887505d213ac175854526490e9e559942104850c168ee91d3097e432217cc2dd05f10aee4258526851f0c140e44227843e13120fdc11d0246130400f86c30bb601443cb405580a20152056c0ad1a75006e3a980130035076627386b28037006c113875508b9006e11387550cf607ec2e9828f057e0aec616801b0d56076422c428f8ba619ec0fd828f0eea174cbbe86aa851f19ec14780db0ba61d2439f81fb074e259c3558709086f1bac09743a78cf60e242e981fb0c210a3e33d85d3044e1d543a481fb08b20a3c3ba8906851f19ec1c485d303f618443aa867b057a174c3a4873f03f60fdc35883a6844f02f41138dd7071219ec15e8281187e587c1918232850319ec05e94010e921cfc0fd8b3712ce1dd432485d304ff16bc7f642278cf602f46eb82be83b31d2439f83f70ffe34ca05ec67b03f600740ec838d0e921d541c58c2d057e0aec00d8017022202f41478657044e259c1818b3712921ac421e40bd83b219ec1c582bf00220aec00b801b0e921cfc1c681fb017a13ec48782278502089c61b40bd8cf607641c582bb057e044400b801b0e920e341478657086e259c186827f186e4d3405e443783b20e2c33d82bf00360aec088828f0cae0bd43aa81fb13ae174c22942f584f20912147c1d9071658c433d8755057e004400b81fb11b9076633d81d9057e0504b1881d70477159c0c942278c9202f20ecc14516de07642ce81d7281e1b7469d41d9803a51d20c4c8d3124e0b8cbdc417f8e761d14047826b03d61594009812d0caa595a096c01329e1023e33a85cd0d560076351801d0e761d4c033808f0c56209c0f5408f8f62007439d808f0ea6019c062c13504d5023e35086a3011a023a00ec32f0039025614c801f0ee9007635186a1003a1e3406283f2811f004c2f7401d811e02543aa8459011e1cfc0628967025a1a8c0bf87b10d7e157c2bc8189003a209c07e843707bd06260bf823b01fa0f7c17a8826825b023c39f8579012a03143aa812c812b023c39f86a30d42025404680c50af2061c0974095811e05dc0c1961f0e7e1ec404a857907ee16441194095811e0e3435086a30026007c04a408d84d2023432740c5811e1cfc29886e90de62694159408f8412023a04ac7750539023e197808f1252554c047832f00ce1a8435187b1012a004c07e80c50e7a09ac32787750bdd0316033876f12ca089c11940958ace52f2047d61f011e0624a5e88c90565023e5cf832f011e332403386a30f62232414e85e104421c94384812e811f0cbc35081d9018a1abc1478977051e023c04a81d90dd225d4385852102f2067a4bbc7b1152a4edca5e86c102f216424bac0670d461ec4374870905ee1cf41138b8692e3046c2624005800a4d6a453c005114d259e3a4873f04d507e60eb857b03f1252e0eb93db0321165638a938087030e042438489172112d625a8594899303f426449478c6a595a487c10d0991241e220866691af1dec3d9967291a3096490348c98a3e1ee414c801f0d421a8c3ba8666879b046c09083cc8a3f0a6400f88c90a3e2344350862b0eef1cec3bb46438cee07aa28fc8c911a21ee4375851f0de6173414c801f0d421dd432148d18a9223221bcc37908d52326227866311921ee4117834a919313945cf48a58b9a1d14317853f0b69228e2b580fd01692236044933e874358c433d930b07420e2c10486a88deb1bd49854881ae5614c4ad8486b830e1b0a431c0130499216616e966e8ecb1c1c62046f7848e1d9427785a50b560434535405580aa088c37b483d9676121c50b481592564d4a251c4a30e412006a7c829c8fcf0ca43a546fb8d761bea3edc85b07c117b61958d5e86ef075c9b940a3802628c4051847d1761028e0518bb90026121c51840a38bda2eec14b8bad0c922ca41bb896901462ef21bbc37906ee1f6a051cbad1776004c51894a12c4a2b2c5db8d350a8a020c05147db977a159456545ed802612245184023a97a17b401147d9803e0a743278e668bc309fc14e41a58bc20694bb988608f93162c12c825f2151194e329829c8f2b00343284713936e1c4c43082d10ec51c4e16987128ca7194c69541a383462dca3c1d39910c2241c7af45e1834a2a7c43084b7220d008e01185e08eef008c4f442c180460b023b4c0230ed10ab601182ac8edf008c3b7457b804615ea36dc0230db51c2601187088d8f008c36346d980461b623b6c0231ae116660118598815f008c057475980462e0227dc02309f50f0601183c0815b008c056456d804615b2048c023012101de01180768293008c0a4474380463622398c02318051c460118bfa8def008c5ab418180460602280c0230a011bbe0118dc88dcb008c622469f80461a7a19bc023066d1b26011898889bb008c26e46b380462c3a357c0231ac11a7601189ac82f7008c0bd467f8046277a31cc0230c7119b60118d1e8caf008c6a2464d804625d2321c0230ded18fe01187428c7b008c4e346278046252a2d7c0231329164601189be8af3008c4bf456b8046243a2a9c0230c79154601188d08a93008c2b541578046055a024c023009114fe011855283d7008c0f5453180461522297c0230a7d) (ReplayFast.packedGroup 6 0x16b411983c903f1071604786cf0e9a088c04781c50a261c8c10480fb01fa0224009801f0f721364a0182370b361694437894c846f20a4bbe84c311f1088e04786cf0112004c3a68649105107160e28723011e0824009893b276e1a1c10982230486297c3d0824b0e0e2f6c520823709161cdc5f086172ef9092e52f87a1003e1ccc11b8a4309162fb446c977c846f239c42d81d507650716391808f041202240098a4d17d62f7c1b187a30e0e071427c893b276e1a1c11187330fb6239a111c0fd0112075c11141c581122fac3d18723002629340e2823309ca122460842238a720da421a83de838b023c104808906c62fac0eb81c512760fccb189403041a554c59d839105f61524576420da74a10820e2c20d011208245ef8013149a04741138ba101420f84428882304de08dc59d414381fa075c971896527864ffa08ccfc3249a105491d408f8112023c08c82332776050c28b83088287023c08c823327762cbc04781192d9e022409fc013078d0466a23810f0991023e04786a901121ed47f6953d0b3e046428b80f50b4210147dd92f9177e128a08ccfed2a7a16742cd80fd1dea1ed4119808f0d5202240eb810f26e6089c27c81fb023210840e28173028605140a392e30496228409f4119821e03ec009801f044604643cb93270aba10d2264c0fb01fa004c00f8059255202d426444c5a6e626e2047c08f25e203ec07e80890026007c2e085170446212c2b688a316de23ca047c0fb01fa075c00986ed023a023c11988f909ca1312047c0890a2e0474113958709ee05d40b98147011e5ef4a9a87fd0ec113deac3811d03ae004c00f86270aa610843cb859b0b4a169c03a84f72de24f5a376c08903ae4dcc07a897f18e23fa2113c013003e089a262c29d2aa60ad428e86ec816f004c00f80b709890d36009834c8ffb075c009801f01fa050c3fe81472c5603ec25284e31fd9262ea8389a11f752376309908c8fbb09843ee437386b650844de42af86e60dc417e41a5855e58ac0d247ad819e250a3d4c84919e11db64c597a08dcf167c4fe42eb896e0baa358c6490d6107ee00981fa873717141cd43a984b60ea236dc10b0251187e3c2861e8db309dc3b64671871627aa018c031138113ee3d687a8817b05fc05e4037806e13ea314c5d30dcd06ee0d681ba80ef06e403b4149837205222d9c59f0b650ade15b84a483eb07d436d418f8c52063a30fc77d0db110ae338842a880b101430f40918242024203bc1ad00ed05260d68148822304444784303903a0c0c46e4a0b85920b848554a0790c21d8c16387128c8719d432149fd8b5619ec4fc46ef876e084610888490dde40fa4f9c763183621824f7c18d0b1927aea418299017a316a4f4c1e12f45279e14682288497092c64d46dd80de5d52366c6dd0d9a097c12d8fd28b87174c2e149dfaeba2faa4eeca5b090a29721dccfdd07723f8a4edc48719011b169f686c50ff5226e44d8c2317da0c54643489b9876226a4ebc1cd03a228024e8d09f04a247aa4dcd44707fd1bbe164902a86171e144dc86ef0615271ebb4801f13b903163d880c48bdf007c31585ee87e7166c2d386bd07e50d2e3dc834a938b174c33d809493833484818802d2161029e4118841014d204609781fd1be23f0412e8fb30927004c24946c18d8220424dfcb6105322872384c09b008907de3d894470e1207dc94f48778f4621dc69449b783ba158c0c940a5814a5a4247ad7d711ea093c12d905293632cdcaf549ad91e2293a39cc5c50e7109ce03393dd00de05c40be88d5004224e413c8272935712641d049a5aa1e49f20ffc1ff10cd2666138941505ba0b1c89d49959a1e262c6aa91909317097458c4989801e27ba4bfd3bb0611035e0f083c527260aa4033937501ea035a4bdc03f025d04c6009838081af0784098810b025e035c9ba877f1fd2511c119803f1fd210c4b2e46ad8cf6006c3564801900253e43f348018ea625cc4004977824a58ac1844975876e59ca3abc0130eae11142b0863512e624d20f5c1eb0f22145a49acc752cad241e1de89348ff303e4b2b43d18eaa0f423e4c7f91ed500ae01b802a806b00d401996968f531ea43d18cec8b171f242c590bd04a2433a072c0e52e11238e15c899905792376135834109b112fe25f92c709a2442a464c2e305ca2182462c03304ba0b8cae148bf84a636c245bcf75083645fa3a2c6390e8a127c452484985be21222a7cb310fa6153a3bccdbd13821534505464b8c961de45bb482fa19642e412991168f575b045b6479fa69e3ca2357c4730f550bd6871841b1ea1044619e871281a70cf4b03806f13ea16ac17a82bf2d421abc00881110aa2034a375c9671615193e37589670d421a8c32747778eee0be46d047779ed6597c7a44773802a315a272d3bb09c9023ea5e808f14ad18c639e874704d5029e09b8237014d18ae417862b0c62169c3bb89ba83430a7c68640d98f3e068446680d90dbe238c3b98b5083431e7c45b88e1034121d60f0810d1ce51266020867b2616159c330400385ca17243358dc10a3622fc4628875101a000c24c42b18136024c15847cf97a208ca3bac05100d50ac615880208e171c2c209841120211c2e951841d1fc11c263c286bf07811b767a28f2f04ba3cda359c5c510ce1c9c6ec46b18532007c218435386a629520d7c1b7035e))) (q (ReplayFast.packedGroup 6 0x320c043807f18da06545f58d9b031e232c460813a831f320c6428c6d0d1630846cd86a91196218440f818e832b13e4a9293f2831f2fac1bf826305a21d8c2ae858c818702240b88c8303ae01ac6158c210d6e021c0c7873528ae0c4427c8beb01862dbc6429623119623045af8c6d027657b44f7871e8277321463d896b0e0a21e2061c08916be0224035818f0e6a05c464181d7185630845f58c4302763214118945709f20c4404f86b7010e004c1b2810718ee31b434883650276321415084f900fe29cc0ca870d26ca06744228847119a1b8c3f2841b0185065663d85292de2138c221844912a9041e6218beb020e277c41d88371106210c26f936d091a14a20c7c08903ae01ac6158c2102e2320c0438013003e024c04d8dd316be3774484865701ca310c5f5813b06ca0a846428231124a05fc2814181803e0aea0b8c013011229cc0b880870112004c3dc851f269a11aa0b9c01d102905c62448c80810f02240438c850ace0602043c0870e4615bc0c0855d0112320c04381810a722fac636835b18f61c149df817127e631dc35a826482e305c40358172830305c40bac06b129505ce08793d082e30224636808706b601ac0eb8beb02ea321434a818103222f340a0814518f625ac3b28c4302e221840b983271906071c47288db109e2104b869365091a0b4428393bb120105ce0b98bea82e3321418886a9064e05c4610418182ea56b40c0417198f62a0c0b8418181122fac6368175190a1a54035886103021d8c168801314e608c4ae780c1207d0606043808917d631b40ba8c850d2a01ac1918c21065e320c09d8c4316be4d7419e82310e2e060465484bd2f82094420a8304830302245af844b083637820bac567010e0e2c0448beb00d6075c0c88bcd028205d454187490ea6006c00e894f031e0224043838b18862d7c636806b064608c461080750b160a8425c905d228209448d8417583ae01ac0c88089010e0e2c6218beb18da0cbc6418691064605ce61097530c2105c6365881718ed021e0448beb00d6135c043414786460ae2043c06b12c2051c0cb853903ae53f4a0893ad011231b4642869506ba31ec621806b09f205c4289808718ee1294a01848f2c5e49b20b8cc6d190a1a543868c830d524efc47288db109e2104b869365091a0a7c9f093bb0a05050e03589d28233260c1dc40fd917a0d2a07dc1d72a4a03d2072c3ad0e2102de39380e8811f212410889110592245203ac78f13a2094c12f905080d703ec044808f06220cbc0928323065201d403585392a9202dc47180e52a8e112cafc8407183a225451540b781f603f4047811b00d6060415a81d70af60d9c05b40e5811e0ca407d80fd023601ac0c082b500260a74aa4807506460cbc044892b016e0d4404885670d52090c51380a50d2e286a048c231106101ae0478977012201d4047832906460cbc044892b04620a4464786a9016e0d44121806b02e2051c41880a50c9649e2035c075012224ac647808f06460a4405b80fb11c60cbc3548231024a03f404481d70026007c1568195016a01ac0248142816f01d4047811b0646049407d80fd03ae07e427785ab028a246c1aa4091811e1f9c048808f0652046c07d80fd03ae004c00f82b512e2089c15683cd075a00540a3845912925964b1b8e66812325dc0474075811e062c07d80fd01220ad40728977016e01d4009801f016a0ca4191811882873fa45df835282331f9c309892b0a9625d42d5858d08790396009801f011e024405b80750f2e03ec07e80b5056a05cc0c5812503ae04b431a86e1102a5944ae2860a816f03f40c3818b12c5023e047828d01ca02dc0eb81190b4208cc0e1820c8233039405b81d7098a08ca072c0b703ae52c49dd859b01ca05cc9b9863d07fd039606b808e816f023ca7780b70d520a5c075808903ae004c0e283c5042603941198ce527764ba40a180a513e604641f582c319e5050e047811d03ae07141e2821301ca08cc67292e909de4eec009824d01fa23e4a7780b70d522adc0a1817505b60b248d788d120b5050e00980e50466093407e88f9011e4eec14b80fb0112007c0a18627016a29120bac23907d5050e0ba845c81cb0714109808f03ae0f143be811d29de02dc35482970112004c0fd95870456050c97c8b0725d213bc67988311662108407297bc82870714047822b042607ec08e94ef016e1aa414b808903ae004c2d385ab0fa610840b4883102ea050c679421383ae023c1e2877d29de0a5c07d80fd0112004c00f94552c9a51b40fd822b0ada243c66580b50ff61f4c23c42098d8a0c320e2c08f0026007c07d80fd03ae147405a82970112595a05bc08f052e03ec07e808903ae004c00f82a9016e147405a9656816f023c14482a9051a075c49d83f30411023e04781c5016e24ec0eb801326e6554c17d8089052216b441a41c58426023c0e2801314be5df414e4213811e071449d80130496084c00f88d91ad9088e48b876705ae48c2104c173084214da0e2c11d0026023c12581c5041202240eb824305120e442778c1b044621bcaa982330a9210840fd8175028e20c43258ba284472dfc272829c838b023c00981c5044608dc125c01d1a4617bc25a42378112004c60a848714a5088e0e2808f0112004c05b893b003a3054529848b0522306205bc0fb01fa04742898227016e) (q (ReplayFast.packedGroup 6 0x2244801825109c63e7477a8195131a003c0da400581d20d84227962b25b60a7c2258441000a001c7fb84d11eb1001e3c180790eee1724102880310d220ac031800709a23fac1cf84612b2e109c2128f970bee146447680e706620b547d6400780c601e43bb85c9040a200c4348f5f1eae1184acb84251e9a14ec2a1828715ae02245fa4005889e58ac96d80790eee0d842e48205100621a414f844b0882013c1378063000a3d7c7ad8f570a363b02002c06307961724102880b0fda200c434880f03da01e406680071f7a34fc7f58fff08c2034499281ff0856109c3e3804b02b61b4436985fd009a0012003c5c902c203dc409889904ce3f9c003825b04a211847e58f9310ae09a413b821884df3fdc7ac82eb1fe5013e227962b25b601e43bb83610b920814405829f089611040278ff71eb2058488188991f4e09440738f91285e18244768602809f4b6c03c87770b9208144018869101e018c1b28367073e09bc17a8f4b08c20e14af2804f2b2e09c413482f11e9a215c7a7439f90d2203c7de8f8508c2013c21282f10a32039c7d643679fd63d5c0b088912206096c1288fa51f8e3e3c19e860286cb018c2e480790eee0d947f58f5702c22244881825b04a23e947e3886d1f1d0d96031848d25b61ddc2e48205101222d440587ed100621a41b28fbd1a7e3d7c0668461084e10942cb85fd0bfe149434d884f0da21b4c453436580c64b6c3bb85c9040a202445a880310d209bc17a8461084e165c1b1d5d31ec109be03192db0eee1724102880b11261f843f6880310d205840428891220609bc07385192ae109be3bb826f08c20a1c5f94361ac5601e43bb829f089611047b98f491ef203dc7ba80790c763a44119429f8b9e54f477a844f1e8e3cbc03c8f3525b6112c7a0829f1e5a13440088f430b920b7c1028809116a574c334866f0802138c79d435d84d6052c29a405584e6015411942e785c60b9c7bf4353a2860b248c443518b5619dc33d967c85ef1ffc17b434b80d625b2193caed1b1e1f02186cf6f04ba3f8212bc25704e10c160388dfa85db367c1e842db83a207345074035806a42c2161cf5505a23e8a15dc02f2b4d081e9a78206856b03e415082b509122a3215ac4850543004c5478081090e32f20bfc06b27a101e60bf8078853f3cb479e8f4705d63cba137cf331f0e09447b44267902624640678fa8849b011c0d3423b80d624c203cc24d0652004c03c829d0476092ea6296568477004c1258079093a1d4422a823b2cad098e2718194849b01e400996570652110463a424b8652004c03c824b088224d2125c0790026092cb2b408780d6021a125c3290026346c1258079149d092e4c6824b02921424184424b84622e2449382d311f908660318427084a164c28d82191f0501e600980790b9e522422595190e1e3b4c59887d301121f6468d81b92ea20e641ab8db712a101e61949489011201e210fc49f2bbd07de035892883d71ec46684173999e159400e87b102e6595c2b38595053a252432a94f90442087c11781f682e7159c31a817280f7078c288952480e701cc03d847682ff08c414b89770496075c31a826302fe055419783230026007c12681eb090603946e9818483d7075c31a82630e1218cc31680890026007c1c883412ea60cf41338dd303d607e2133c6330c5a02240eb8013003e064422281eb1409098e227844b1209093646983611712249c5b287ac82ff092c197817f0c865172125c635046225dc14b8ab3073209c414897b9089e18b42258be5024e047c0b4824b139e0bf420d853c849712bc20d88f48477007c40084670e8908e60f087d482231ef40884237846e0fec7d7423787fa105490a4235888611ba113c6ef25d5084e03593dc84233d047bc900d1b063e5a0fdc0132f3107e603583d4838f16246cc41c59222097c5a341b78f7a4a7a0d0c5c52f910676033899c832b0fb41f785a72d3d063e06d806b01fd026604c8b83002628a45bc81951722022407c82fd172e1ad427f818f17321e743d5962517161c1413282671679063e0ca9489172102665bc819517222c5404c80f9172d02665b080131452022417e81cb033a2e6404c854d289e1a2c42a887710662e2c0c78b3d073203b418c81a105d906762888606832b004c2be8380831f0bf45cc8b610f4607345a988fb167905c61dd829c82771c4c50382df1415046e2e8867e821354649bf93bb0a22022400981e902121144a0084471bf6548c26086512cba3fb2084d37f27760424288811b03d21b6c1f78fec821354642aa95f302364dfc9dd85150a2202240f487c3185604a439a810909c21b6c3288fed11a62cbc05884670d3e2764585881d066223f45c49385169a4faa08dd37f27761444a58888d0b3602c2088c8270dfd043e03594dc820f00f436e892106b1030e00981ad036e25f49ed40878026048408d897c80ef02245af8087018608d404481711906075c0358c2b18421adc03f813b17d622bc083823100ee520c62193c11c1a0a841b296f1052231ec640976712de20841cf88450cb6233486d96e50dbd01de03b89f50475041e044817103ae01ac6158087018601bc09d88af17d6320c61086b70026007c09793d11bba13e4084810f007631dc08394832ed60442083cbeb18860d94083413b81123214061823503ae01ac6158c2102e2) (ReplayFast.packedGroup 6 0x49ec32c915d05220f748e583df94c620fa1eec04324f619648ae80130c2649942fc8cef132a0a4c36e43d5808649ec7e8829107aa17e42fd92650c26472a1eac04324f60f448ae85c50cb200a46778a63132a02b46b5806f18ae2d54102977d0b3a201c22688ad24ea18843938c9f24f90f469dd97b8800b010c00980048703457493d85c520ee0e048e584f11fa10e0693d907722ba26541c091a30b8a3f4406093568703457493d85c520ee00bcae689952afa19cc93242178086004c00297b8822b004c10940ad8eda01bc8ae80ad0072021c91582c505be481493e88d502924bcc08a855127ba176c05e940f00a21b0456840ad8eda4574138899305ba0ba40a4922b24fa19ec05696890aa102b616e922b05d249f4056940f0cda538a056cd6b00de185c05683bf042e39f4124829d0af20e0210bc08704e209a413b91a3042e113492c840f1fa1085e056806f042e4964baa85d3017a52ca10bd275099e36b442f880f042e5dac0eb8dd6842f3f44177821684e700e41394173853205ca1e6c04313610f266348a79090232121e3d14520be097c91043c599c64c220b9c1730add0ee6811825f22350ece0f086f68763006c35443ad83ae0a6400f80431ba6114c0e48469030101de2438ba700ed0e7e11a8fec870b010cbbe43818dc22b421bcc04312550d9e021934c86cb01bc5688c5686c7010c14c86991e310b667288807115a0e6cbcb40d19d920344a3a42bf803e2614a24940082fb0164158958680ab05f402a42518c265e5a0fad4e303e9075613b958483a3010c2e895f4837f1c1c34441ab80863c920acc013100103f60358bcc808705647f686630cca010c1d893bb037d010e332844b0356521c3328297088218cca9e844b089e03f4021896281fb18d414c81590882318c39581a30896113c03c823306661c0c0e8868701fa521434688288387022403584ea83470754395415980f2068ca23815900f2068ca2385228347068c0e141d586f221fa0e1c0790cf1068e31985eb00f2198c332829105b100160029489128e1104239862f003e173c03c93bb2c5606fc0d189bb135a05c4bd141a593ba121c2448c34834719ec42687d11aba0f9c0e14005800a4eec0ea8380800b173c1ee8011277606fc22584410fa60014a1782be800b4eec0df80e70896173cb95870f06ca5464220829d08e600140d281a2800b173c220844b2a320a74239962b277606fc073972b0e1e0d94769844f000a5e64040890b120209441b14365ab6214c42c2436388362ce20eac4410b9e112c0ea844f2e56595c98688390082063c0df41d58896173c387972b088207542148bf908fd07562e784411da6112c22781bf16625cac40d85cf00f2595c239930d037206c432e8233120e10820dfc1d5037e1efc2259486837f075408282991052110431680790b9e318c2398f11037e27ecac382c083ab004c08289130896110408284730ab2293a0e8c0790c2e11ac39583e5039a07440ea894b14190b0603c8232820b01e4b15813b058204142958998859b2664082c10505ea0b8c166913885830a6400f80790cc619941b1849f058218ac5ce436380f24b8c09d863500d6254a160c6650cc61b2209ac0750242048caa586fc80eb0cbc03a8135001a003c0088041008600f4a01812f0e6a4f6c1608513021631c423a42c18a260d843c6877f0f0e22f41e085d32b8a14cc160965908b20acc33f42c18f0e1dfca7c87ce826b01d4a0183dd277651dc2cd86fd0a2622f400987f9098608ca085c0130ff101d607b832f06c2004c00f812927b623fc39a891f0252042c1b083650a26129c9ed82c1026a0d9c9dd8957002631c44d687f92cce194423a844108861e343bf859900e904d634e836706c2255c009801f08520d8c09a82b2858314cca8f8681058101d603a838086cf0d9428993bb0026007c2e185d30cf61cd43fc8c711a110d965f7893b0cf6246a1b1c761134e29f20d0c5c903410d8619783610dfa552c09743618a260d841b1873506ca10fc0e14365917a51dc21f879486c754f4aa5859b087e22f451a436188964eec009801f0ff21ee44f2977d125603f44e2864528ee174c4fc800d0f9d070e9868a3503861cd2175c87d04e10b5616a8fe31eaa132c7ee42d5892a134a15acd9708261f2214fc2311b55090e5598145048508fe11f859881bb4a4421d825f01b90a5602089aa84df01bc133c013131d08b614a82b481ab0354116425b80d61b0a10cc27d045107fe009931c832b503c4fb862682b71d3c38040f78082063a068d77d138a5512066c0130a1d02166178855119a33d2027d2a908e612ca026c6390b9a2202025c4a922a5001e16e82c521b900162258441089e01e414f962b0eee4b6c1b08005000e1724102880b0096013c7c882510099013e96d85c9040a200c434804f010a09447cb816109a203dc8818f9315fa3e1a042c60f02c23e5cacb845f255208ca027cf5f1e9a565c300845f2b46098c7ad404d9fee3d642688d1c8097113cb1592db00f21ddc1b0829f000a001c2e48205100a1f2c40488b510161f843f6844b0882012c95482630f0609bc0268f5b1f723ffc7c1808520021b5c2ee84890be9013603c866b009a03dc1b182f4809b3ef4ae9900a80971824009844b0882173c2c086ae800f112c220900f10c23fec0b080f700c6))))) (q (q (q (ReplayFast.packedGroup 6 0x338407682a6833702b424a8043190e11fc57d8c8903961e74b128c7d0e0a04e46518080815b125432186170912152c05683fd08aa0a74b1287a50426151409c868f0a2202042478406815b12242a584950c8613e430b8511010258940568559033502b623080ad06ea17cc136419b8d2a1cdc47088e5119a1fdc0cd83fb0c8210ea0cdc1cd033610bc13f4265892a190c021864f0e9a03e4288808104ca122426284bd0a9611944af96250531099624a864309f2010c30b8c19180e2b7cb1291090d6a15341bd8c0b04ca1cda327c4c309122fb224ac043092a138430786b901021a4432786a9000a23f224ac043021511ee23d842708fa32aa23dc48908f61252327d48900861ae2325c5150c850d4e7dd87a906a5190e0028308856b212415a87a886974e941a545b180f21d5c2d840bb808601e40d880bb0fae1d2a31ec04309e518d636a8ab51391137626e80f4809b010c02645cf890e112a18bc0430d421cec2e78158810b0c5c04246338cee34f2316c9db08fd18ae32b8542861f192446b830f0c26286201bd12304b240aa01ac0890731008e2908022805700ac01b803489cf139c184462785964352139c4730fcd004e00982728793004c1e446118026194a0d1c0130345183e0098912857f004c15f460b80261caa17bc01314590b6e00982da803f007c17b430580260c12125c0130495014e00980528223007c0884239803e08e22a7c01f0a9d182600f86e682e3004c0b84607802620f20c0c0130301180e00989d68c03004ca4240c5803e03120d2c013034917fe00f89888bfb004c36e45f5802632ca2f7c01f0e890ac600f82b08bc3007c32745dd80261dd205ec0130179176e00988288ba3004c2f04023803e008a2e7c01f1149125e00984968b93007c6ee446b802611aa2e0c01f0f1116fe00f87688b7b004cbaa45b5803e1dba2d0c0130cb9167e00f86c68b33007c4dd459580261a922c9c0131ccd16360098d1a8b13004c5994585803e2b8a141c0130505133600984cc8873004c21c457d8026293a218c01f086115ee0098dde816b007c05a456f803e1e422b6c0131bad159600988f68ab3004c3bc4551803e374a2a5c01315c9137600f84dc8a87004ca00453d8026346229dc0131e3114d600997408a67007c49b452b802621fa294c0131241149e00985268a4b004cb73451f803e209a28cc01f0ffd143e009894889ff004cbbd44f7803e1f42277c0132d3113ae0098a7e89c3004c5424199803e066226fc01f0e490276009809c89a7004c51744cb8026240a264c013148d13160098a528987004c52144bd80262922010c01f004112e60098a1c896b004c53344af80262992254c01f0b69129e00989fe894b004c50a44a3802628f224ec013146d12560098a86891b004c554448380262a6a240c013154d11fe0098a7488f3004c52d447780262a3223ac013146511be0098a3a88cb004c500446180262ac222ac0131405112e0098a0e8877004c508443580262ab2215c01314b9109e0098aae884b004c51c4407802629ba202c01314e50ff60098a7687f7004c50443f380262aaa1bac01315390a760098a788533004c525427f80262a8a109c01314e1007e009801e840f094c103846483a70e1c9748db8836b4534174923a809703dc97140079302001c025410185f6184a077c03f031d0156bdc805527763db202ac0ef1e6e00bc13f97b9000a07f436680551fa6019c2df81d32afa0a443098fc881df09fcbdc800500aa004c0338fd30cbe16fc6b586dd020e110c109844d2efa05547e482711f9e17e43598fd50ba655bc7e5837505a2327c7d0405580aa004c033827f2f7200147e9865f03fa0264366806f0dba110c109844d1f9209c44968fcf0bf21acc0da8fd501de581c2d5866d297d03be0a2829d285e26dc08040559f6607f4009806704fe5ee40028fd30cbe08cc17d86731f9217e42ab8f37089a00f436e8fcf05260154077427faf7209fc0028fd284ff3e2c0fe8b130bf609fc03385bf0cbe188c459880d2a2a552c138427f80ce3e2c2fd865f03fa2c4c7ea957f05d20b4c13880f71f41074e2df95e91c1e3cda077c06704e20b7407784fd1faa1f7c7e241c5922207140e9410787e6041c3d98043053250042268367125609fa1f9c567020f010c08386e08503010c32c876712b2055c4c88955046f0b441004157846e483c90584091f45041e3d983670532010caff85210502191c3c38299052e055ca00838f2ca6041c7f641578136060c0bb947702ae3fb21f7cf4304c240420bfc10d02fd03ee27c806b01f50f960218b3687c30af409d43dd845e493a1eac7bd0b79056e0ad82f4853b520c1c580bd0ec1085ea3a8dc72ed5081612f863a82fb019c20d8f6c815b004c509406780ce085c93d406787a2185c1c097b908860f448ae85c51fa200a40338203100e22b4bdc926526321f7c22689a480cf5ee403383d11fa2468c8ae85c507aa00a40098a63015a110c36e8d6b04260814226815504e2200c93a892d101e0dd4986926b02fa0a7413495e524c2098c5f2417d927a2912033c9512552117c5f28e9124d6511c27380132f720f448ae85c51fa200a411780670406200c434817d089a110c93a887124c905f61e886170701019e30b806714c6265436e806f04ee05f412243d5af720f547e883d10086) (q (ReplayFast.packedGroup 6 0xd9c4b483092812174c31484dd2e2e3fa2011c01903e2538c3d9849f109a1cfc00d84e505221c8c092811f024e0c8c0b481430501007e00c86fc803b0cbc00c819b03d5006600c832b003a04bc0fc8094803300644ab801f017600643d880230ebe0cbc9db4023803e00740fc812f0bc21d2a00fc1f90d421a8c374801f12ce02343a5401f8de602ec08580190d461ec43af8213003202ec3d8875f0e2a1a8c2da852103f2007c379801d02161a8401182250a5e0b34302401f8176042c00c86a10d461ec428c81e90de61b942988715003e084c011807304ee52b2109d63f0465007e0f4810b03f21bcc374801f0b4218420f4c575003b07e400e878505650076085801d065e08cc00c895701764cfc35086a30f621d7c00d940317a2023414682fb0a620d2a085c6a3261200fc08586e9086d042e0fc82b2812b1ba415940198d421a8c0f480190e7a1d5400e87b1012a09ac29886bf06c215d499f8212812b1a8435184f7021500663aa86a10d4600640468095069900663aa82a90d461cf43d8826b0a3e1af4298857907ee1d54350801d0032038c120822d274a4f2a116c2bd132e00446a7421387820fe20fcc6a10d4607a604a896883b30a5c116417b8cae05ec22d41cf855e335a0c0c181039d06fe1b781be803f1a8c00f409180f202420a0c77b028107462d8860c83830cb41ea41918c2e0d3a0c6c0430ccd061602186708303010c31c417981764e220b9c7ef0275051e021854e8287076413540a786d6029a0a0c7870615046e6ce87c8800712dc00140fd80d61722079c5c52686157ca1d409f8462046c19780b3013e0224035874b03f210cc191855101ea06140a1939b068e1e640e086550d7102ce0a080f3013e047c04480bb03ae01ac26b856708b20e2c096822f107203f49e080b30a1e59642c94141823603cc04480bb00d608c40a080fb03110506079838b013e0224117850f0d71046e04f80890af903ee22687df0ec103ce04f80f3011203ec22182730d7103ee04f80fb065e1aa4044857d046201ac0eb8191028a05040a38b6481e708c4197809f00d6055476480f281f70cbc764811b11fa027c04480fa8237022404f86b9087e09ca07dc57d01f6046c8848496823733b42428cea81f738e424484fe81e723f4469892710ce0ba4405829b02361fb4079409f865e01dc04f818d0a7201ac14b8659062202242b386a9064608c407d808586b605ccb0e8b65053617d42b28f2117aa3054884808482e702ec0b981b3014905ce05d81c5166a05cc5af8085172505ce9b58487137d03c63be8366813f0cbc03b806b052e0c4404485670aba027c0b98961081614e4188824326b203c20b9c55d0ace14e4044844718c6068c078c5db0c0211ac2758c010c15027e03b85670d5201ac14b80890176075c0aa809f02f2026c226855109ca012414885bb03021ac406588d3124e06244a1409f8ace01ac4b08243033901fe033841500a901de03f806b032e041c044807680ff022403b8297020e01ac3d9836703ae064407e8173011202ec4a78af508b101de14b807706b6090c087407780d60a5c0eb819d02e60e440a2819105220744354844300ee03a463186010bb61a34305407780d60a5c0ce839103ae05140c880bb05220744221942f0aa207e40b986a909f2195c04f809b0982139403f83110092014c010845f269a032c3cd81e90b12587403580bb042603c443080a5105e133403b841b2236086e45490ba81e301ac0aa80bb043603c403b84cd0a7903c6013841b01e21fa443489e3014a0ba4064919122fe21c48bc421ba732240420d82e9097e4b52109c0bb0c0e0da469680c9105e106c9cc41e989c60ada0e8c06b03ae064404d8fed00920eb20cec067083601520cdc0f901750566035812e82a74eac07140c5887212142e740bb833602b431b849501760f9c26f864309c6010c0a9874b0caa17bc2398441018a01e4486875702b204fc25d4159833602b40a980430e96125403c80bb0c6e0f9c26f8655018a11cc220890d0e422cba0a9c0ad02a61d4c6234153833602b424a862f0c6e02ec1f384df07d21edc2cf864309c601e43ab8467274211b466484a909d215bc2d8875d0d0a0eec34e81c902a6003c03689628177066c056863700f21d5c24a804329f205643a587b703a2067405d85f083a301e40cd80ad00861254a7c874b02b216c410d87b71992599c31786370ade190c3a0864d077613dc25082b90b66054c2c88513015a010c3a5863700f20b04a5889e8839f190c02185312a5d066e0568495033618dc3178079062e16620cdc5170c85046e60c8489098902b6056819b0f86010c0e7878d023601e424a8b310c86546422284732726158c1cb81e9000a3fb4b51846d03920cfc25987ae839f12540cd8043015a2cc4a8c8445162a28d20e6c1cf0769066e00280430afa152403c8b2f11fa0b7c17089272bf2234a056c005008601e4056819b0afa2cbc0e6862d0912121420241cd8b9a010c03c8313034a182408686a70c7a371a0cdc0ad0c961aa2056c0ad0112010c2be8005092a01e43a58b2f11fa11cc12582df088a074449340ad815a15ec00283992f7102b6321851504ca02b40cd804316460b6c27d84950c8613e42888081042658940e6421399b233b435a83191c7236520e6c04305b6185c34a842f1642) (ReplayFast.packedGroup 6 0x184c11781f90182132c02e85c509e24d5c8cc405d805e47b48d596bd2ace011c2c781a1054613d4463922101960cc4b1740258086040412f8da7256d008e00481fd00464234148812b0c260402011c001008651aa004c1eb00124eec81d4009801213947bd400989ca000402191910cb20a4422c8613020244cc46784190fc6461445995dd0c4a06443918ec8800307ac021844d087e0a441f284e5045e0a5c0f68001207645e48908f7b080600941e580630bf207bc0239173001204044ca8143078e008c62591930832461409290bb16ca033c10a84ab0fd2117c1d28263116d002602380c1004a0174abb400183da07ac272843f089a00047a18127000a3fe2000c00103da17140f58297045e010c27283e5052210fc22680290336040412f8143211a410c1e383cb0bf2011c00481bd214a563c401821503e6408c11d9092837b0004011cd9f0eaa008a004c00900be5d3c12283850662057c9cd90a4833707b42e281eb09ca0a4421f844d0cb2066c6778005018213c42fb87f3037a478a000c1ed0b8a07ac14b84e5087e113432c80670eda066c70780051016201c7fc87e1115a0304000862506f612e20f6c1eb045e010c272843f089a428c8c892b723564044060804703da265442e87710b6e35d488d41ed808607ac8088419259a08bc8d58047089a428c21f92b700c60f2c272919103da0304b63829707ca0a440928d9f22364b5c3b888670202200c0a187c7019e0f1a0f5c04303d65b2410942258cb257749a086230fd617dc11284471bce478a112cde723d107ae1128213008607ac2728a59020e1964043822d1ca2387440388ad268208dc6838ec9004508de22389a8845b084c2728922844b139449381eb04ba094c0338087045a43341488224845b07ac12e806704a6084c02184e5020e0a441128297130e5acc06484fd08260ba48f28ec923dd08960f5833500de021c10984e5020e363cba78245067a065c85983391a0e0a5cb59421383d613940838043254645ac109825d04a6019c8ec82911ad6045419a8e0d1fbe363c87d8331067a483c067815f032e4a92109c1eb09ca45ac0218a59042622cc4069515010e43ea109c0432546139452c86592bba4d048ec8da72511081ea8a90fa83d7010c0f5845683f3010c32c90111b063e620f5c2310522184c080819b03d6249c32c804305b25b220f5c0430cb24a8c8ec8d8322d5066e148812a832f15e4568415f93c20b4c6ac4143adde0e74b0e412b808619648518f43207633bc2fd85f911ba414a093cf7b04be3d0a080c04309ca2b62079d2a92ea20a2a026c0bb08a201342c3402d80aa019c914927904e202a493440058b8a0aea001c1431f6a00147e081271f7e197c0f58f6b00060404007803d1ad23cd457080f30e72026436789690d51000e001812703d63dac0a18fb5000a3f047df865f005a3ef42498f3515c200bc6c9954b1f850406001812703d63dac0a18fb5000a3f047df865f005a0bd4019812b0e4635947e181010aae3cd419a84431ad63edc0ad88110a621aa20adc5b91d9d04060a18fb5000a07ac0938fc10bf204047db412b8006049c0f58f6b02863ed40028fc11f7e197c09585f91f6e55cc2218f9f15c208da095c1eb1ed6050c7da80051f823efc32f85b90c4222cc406886728ee3f0a079c1fd02863ed4002802d1f8635947de8fc105ea1ddc26880f2824f049c79a800302b6050c7da800503d637c47b58fc11f1217ec019812b0ba63efc32f8da505a202647cf89c5070a51d2095c1eb1ed600cc07581431f6a00147e085c51f1200b47e187771aca081a093c1eb1ed6050c7da80051f823e242fd8fbf0cbe155a001c12702be3f0c0a18fb5000a3f040958fb7005a3ef402a8f6b118a097417a800304763ee2093c127025600b40a18fb5000a218c22c412782863ed42eb82f5273e049a0afc1431f6a00147e0812b1f6e00b47de805508b200f40af82f5118a082c7b5415f8286552c7da412b80aa00b47de81431f6a00147e0812b05ea01042218f3504c23efc2dc865f0fd622cc406815f1f860e847cf83a92aa63daa0afc1431f6a00147e08261005a3ef432f87eb116620341f1937b1ed5049e02a81431f6a00147e0802d01d6049a095c055005a03ac0a18fb5000a3f042218127824e3cd2016c1431f6a00147e0844d1e6a3efc2dc865f02560bd4016819b00aa09840af8393032d066e0a18fb5032e050c7da819b0ba61ab47cf812b05ea113479a80051f8207ac7b582d10ed507ae0a193bb1f6904ae0cd81431f6a04ac02a81e986c24e6a095c1431f6a066c21f8fb709323e7c7df844d1e6a00147e0812b1ed60b2c3b5419b82863ed422681e902863ed402081eb0336063c08d419b83d63dac79a81431f6a00140cd8fc083d7050c7da937b03d307a40a1844d1f6907a60a18fb51e6a4eec0a18fb5000a3f047b5877703371dac0cbc43f1f6d050e1eb8b2e825709842eb843f1f6e018c76188b10fc215cca9e82f4824f065c3ee411f858a055a085c6a904a902563278565012a06ac5f3409588fa130a046c06b03ae154409540238d520f34ad6802300e71ecc1b394890a55008e2728107008601cc0468023023e049c13a81b2811b139408380430d9a106c4ca407389ca0a4400c94e3020e010c03986cd064e10744ca40738032538c3d9939b0e7e))) (q (ReplayFast.packedGroup 6 0x3ca3b820f0bb63824b0a8b4a8047191c02183f10ee63782004c001081a010c7f6871b0ee60fc2000c0090002008c0d582910c9225a41bc84e50cf218ec7bd958718e210648c281e702fe10a42b4918a8047000433c92a90012139431d4009800219e402180232022002420192b10bd6009420f92a9009e06bc78881b101ee04a2012c0250086002420f8456804b0a5c0128027020e0e62013c067052e00940838ab2804b0004049809b01f9008e00480010cb217142fc802300ce0094abf8253004e00a40aa80930136061c0bb81830cf20a442a98021019600bc2a9809b0126222c70685a5045224cc15880f10bb900be4a190cc8053000432c80090046019c01480278cb200242fc80010046019c41685c520d60a5c01390232a9a201c45686210e460e642e28659001220b4000906b004e408caa6880b0fda00cc2fc80252afe040401180670522273420f81552de60194701909301ce417a013c659001217e4012957f03fa010c000802300ce04044168297004e0f1c14889cd0b8a107c017872300d618841c788ab11660cc4415880d01aa368c849823b1a0100be1cc818b29425bcc1b4909c804f01acb0a40258cb20004004802300ce20b42fc85c5004a0b7416282df004e4d0467788b3101a394401790a52046417c14a9082805f0b747b081870053041c4a940278cb20004004802505be0b1416e802300ce20b40218253004e46cc08090cd23de0a5c00d8c3c804f009c1dc90a52b36417a013c49301a6436a012c02300ce20b40fe906b004a094c8dd80d30926350a012c5f919de000a011c5f904ba33bcabf800b85ae000a004c0010cb2002c033802504ba00240118027247e423416b855701160a4410085f723c6091c1248729281e003c0a692b90dea0de41aa4027804600940058067000219646d3802705ae41ac6c191ba804f369c0058067004a097432c957f040217ec3968027087e47a2011c0090016019c012825d052e196408380231b4e110c038802706f2099c2fd83732afd008e0058067004a09742e28001247e22ec40388ad044900260058067004a09742e280010cb2008c91f910505ae22ec019957f1016201c45f85f70fc222b48f1822500ce42340048572804b002c0338043256e010c01290a30886016a012c0431b4e47b4127800124960b5c030889102ca4b4c21f802480170004021800b24964adc6d391ed005210fc22192d30202428c030802f223600c4b5e956703420b1414a92208063010c0609010805f0b742c140298016010c012d2a300865b22005c6590016369c011802500520404013839b0bf622cc2ab880d1ca2420a014c44706c5009e6d391d90cb20b62012c023052e369c32c843f08860de408080250bf647a4829802f2b9a364c40391ef115a0a5431287232ce5009614881fd0cb2155c09540239b4e17140008659004610fc2218101004a17ec2ab957f20d60b748114025820247a4866905302c25aec0608f98804707f46d385c50cb2008c22381010062080c40388ad2bba0b648ec402383fa000402186590046094c06491bb219a476416e84fc80471714011839b116620347288206804746ec8f490cd10b24762005c5c503fa000491f800b04be094c84691e3052e0a440838e0d09260e546c78331067a44142d28cf724325534401882b05560bbc17891a9018e060c210400b800248fc2e286590016441416e80332a9a55fc45f88030b2e17dc8f1882b05225bbc12384632431002e32c829700164234ae68557101617dc2fd87e123c6315c02f934b1ff1002e0838c3c8013017c62b4001808619640f580010012041c221803d05220de411882bf052e002c8bc92b5256e3fe4011806b220a009c033802519be478a013c25d0e5a0b8c1004023a2f217f48f1839907bd002e0f58009052e08bc00082310522008c7bd80870462462c021919106f2110c01e82bf020e42ec013800b00ce1cb401481ad037214a40a294a31e22514c53182f6805308c485d918b00ce058c02191910e5a009c1bc8443007a0afc083802903623c440248a630bfa363cb938939294216741c283c9193e0dc4625919301ce1f348bf404985ee26dc17e4029820e528c0c98428801708c4890804703de010c8c883cb007a041c277802522660e6403480930306591c02480210196002c439959726c2117c28d852701c245fa011c009052e08c41bc83e500860a4408380010cb2008c2fc8029201633bc12e80c900ce04546c78e0d2e4e050c88a8331032e487c96a80cf02bd00a601185f900120a5c08386590052019c12e88c519de55fc7b0806b13a900a601185f903d6002414b83790886000401e82bf00860a440838659010e0094a6789750662017401485d301a10176129839b00d208f2014d0cd0d6647ba012c08704620de41f281070bfa363cb9381432942065c02e402383d6002414b83790886000401e82bf04620f940218291020e4b4c8088029004617f408a972729420e14012814306ca01768598368804b363c2ce911b0bfa4b4c0338293193e068496b8e5b01ce4b12011c009052e0de40838023074e019a011c04303d6002414b803d020e021c277911b07320554049818303d60024021800125a600f457980490fbe00840d092d70196134487540098002010ca35800900460094000804308b2008c00480430522) (q (ReplayFast.packedGroup 6 0x2b446c74095863a5dac568828d2cf90216a4487b707121c5405d938f0eb6021405e9482810b0e240e88543051a02143eb81ad1d124f14b9385351b1e18c411985a50b5102161c48351063a038ca718d8e8093025c04a81612a3214e49bf84f901f20a6ca4481a9010a1e740cd91090ac615540958049162a1c1406884b10356123c444840d0341025e0d781b105360584a448085011204ac1bd8097020e03440d18161011204aca4480852c4a01244af819a820f0c8ca46409782c25224042808902560a6c0838097033506c607c816080534eec01441af82c206a60d480f9053506a63d2848902c2522426281a9097a068c2f99625053213240d5c5050d6a1b3c8848541091e177ca9441a982c2144424481612912131436784c92212385c9bf84650a9602542a686030b0e155443b8298834321ec26a415d875604fa099c231181d047e08f8766821f104c91b40fb8cbe066a074c05f0106031a072ca9705ba162a05ac54721f5010e03581a8806b522401a402d805a110c05a844d007a51dc0729489089e010c288815d01d22bca072c02d0886053405ac473027d00b601e802d0126076c05a83b7030e57dc46140b5805a110c2269519029a00f4a3b8133016a4c340dc810e816b076c0a6877f0bc611b4afd96a3046201ac18e80e50a060582016c443089a54640a68473026203ec01e94770ada150c2de86c30a52271c05a84310ca21e343bf878709c613a40d084c108520efc1dd802d034b03141c180f481f700f4a3b844d089e03ecaff838d285216f2099c443089a08d4b3394f908e21dfc2de813f125a021cafd40e981d21c9c09940f581ea121c244805c822f0264252848b165503d605c80b1890a0fca02cc489090a123200ac01508e61d540d240158032538c0f8843f0ab606bc0d8863101621d1c39e855b0032538c0d78015036207d422385610eaa1d4402c81170a2e03d40d54015887a00542d741b188ce585cb2941af887e3fb20d5c7c1026102c627380b0834b311c09f4001800207ea03ac00100e9068e000860e834300041ae419b80020a820b8c00102e1033600080cc8133000404c4197800206920c9c0011135064600087e6825b0004096418d80021742098c0010261062e000835e830b0004279418380021eba0bfc0010b4105de000859482eb00042c6416580022f720b1c001039d0586000857c818b0004062414b8002052a0afc0010f4d056e000850e82a30004142414d80021ae20a1c00109c104fe000874a826b00043e2412b80022b7a083c00117ad040600084b481e3000458e40e78002336a070c00109010356000844a81a3000460340cf8002321a065c001178d031e00084348183000421540b98002109a05bc0010849022e0008baa810b000460c407780023162039c001178101a60008ace80cb0004575406380023382030c00119cd017e0008b2080bb0004674405780022f22029c00119d901260008c0a8087000423d403385961d8a018c001026900be1678054805317f4576402785ce3d22012c0fd0139008e179841d15d9004e366841d0f81000614b8000801f0a0c2a9828f17a10006272800080133d1c80a825f1efd00161cc8ab300a90006021829100021964206841b001e001479c892715aa20b42ab8fd90bf60942002c00f000a19241c281ab0002196420d841700120de402182910026008c01380251e7e3ddc803882d1fe9009e0218659087e184c21689a30421009602184590ad2079c28b4023801e000420d800900860e643664013801e0014000841b00120de414880130046184c2c08f110b3a54f42054023874e0152009c00f0002106c0098023062205d2009c00f0086000420d80131bc20014324838502aa00240c592db07224e6c0528331202a3d1c44e8f9c8027003c0028649070a0d9c0d580010cb2105c00483e500860a443098581050e0a9419e84590b3a16ac259853903161a9c33c830f06220212007c0050c920e140d58001083600241bc82912852003c221844d007a16f478880b5037206c405c8013004a26d46c740258722108c09f802380ee000a009c0550326004c1d3400f800a19241cf94290002106c206800906f2010c148892715aa003cbdc830d074e184c2298fd90a4a00ac0ad400f80021964206804315aa249c20b841b1fba2964148853b0056234c0078f8d04a61e7c1cd400f8c26363c706833d08a63f642fb833109662e2417683cb1f02054447e40058002100420d8009008600143dc87bf0c16003c0118fed15e6113435480b71fd5008e0078001083600143df80090346015414883990126026c0bb818300a6256c0e4400f800a1efc29580090346182c23587b90c021e6c00084010836105c02182911bc2003c30992a908b219e429c8311075e215442988cd11825b542ed4005831a191c011852b004a001460b83ec800b0004200841b00860a4432c8af30c763cec00285571fca17ec3098f8e804b19640c680230a565134000840108360de40218d6b0a8616bc7f6844d007a5024a3b86c315e63e3c7f5863b01d23d5c2fd86b28047191c00084010836010c0118d6b05e600941f8975100ae18aa012cae715e5008e32280010802106c0218023001f2bcc1028f3a80130f9402182910002041c3d98969073a0d9c323841b080201cc004948900461e4c3fa8c57030a) (ReplayFast.packedGroup 6 0x5f420a841d015a09c41748029021602fe0be82e9005a15b41f5976b1ab500a608a976300521f02056c115010e049400940a98152025cbdc805303860e62054c00f0a45025e0298097019e12241fe409786e20122048d3bb0025023e08a8127202101f619e95d680b3522402c4063822a05f4838825f24b5014e194805280bf01241468231076e0efc08a806100c6383402f825714c6019c171919080c702bc048405f822a383406f802d0045014e029805980b2017a030c06d0aed017e0308487018d014e9c9835b0112014c03e80c701d2017c0e581432a32589429c819b00c604e40b587f1110a5bdca46816480fb022402984892a322c5421d84830aaa0204349827e80a75224029848908c1014616e8270809b35e40a64045811e2a5a01cc00f173d00869dd8178803b08cc007c01d291202b4117801d004209dc01c813f272612cc0074021804208ac02280bf209d0116115802115b20114026813f00a231e2026c3ab00fa0134115802101a21a1c1178049011e03dc6d5407d809a08ac01080d115b21b5c3438c491bc2162c96d82e1015231e418d8e911af9014623992a8809b0074a4480ad004208bc028807d0456013400e407d845e08ac00e9489004209dc01c813f01f24e4c1ad80490d52089a028c22b003a0084028804d003a522407c86a904ee012401c84b300a208ac010800900fa097c8c9840922ed01f68ca884907b90146083801c809b053c0e24039803a09dc01c9393027d00e600e9489067a1b64b0e4037a9121454354401d809a00e400e80bb004201140248051027e06341178185045609f411080d10b160b1c1708037038a19ec00d8c7f2d0e0e6430a884d02f501461158039076e0124026801d0176008402280d10b160b1c1708037038a19ec00d866108ad00de0728037000d013e2cd85a50bca17a408886ea809b007405d8021009e08ac827804d00823784209871a809b013c01c804d003a008402283b70471013e01c804d07760ef41db801d00420114028804f00fa063c2c289e70b360ccc319940a80fb02ec010801d007e01046d5404f8072013405d8021008a0edc03e804f031e4cbc28b4051801a014428e407d807201341dd822b00fa02f44f3800d0a3901f6026801d017617940f880e2809b00e405d8021008a04fc13e804d02461474027c04108ad01360c2822f00720074026801f0dfa4edc9799672809b007405d8021045603440c28177045e00e4022807d069623549ae92f30e42010406e40398072007613b822b027e08bc026801d03aa14b404b804f01f60cdc2bf899707860cca04bc5a70b5659fa027d2f903a64cfc7048a810451007600e8277045e08ac026804f01f6025c33d80bb004252fc477401d84ee08bc115804d009e03ec04b867b0176008400e866111dd013e1448277004208ac11780bb009a04fc4b9810d03c205a4568804925c603dc477404d84ee04fc36c833d008a013c0074039817600841158830801f09dc14389cd037604fc0b88151077a003c1d14021809a04ac036803900420ef41dd813d008a20640648755072d04f6a6880ba825704fc13e818d007201144a2404d845e00840268095045603ec036962f2ab615b424d8d6e81f70b34024404d80720084115813f04ee013406fc2f30f161054531806723da093c91c404d817652240264039845e0254016812e804308bc1158021012a025a010c22f045603ec0bb817f0072061c32b807101be026c0498020807304ac01c852901f604fc13b818f12d904ae07d813f04ee08840c6822f04560114097802d02562fa405d412b871e01c41a0812b0cfa0e6431f8452825718542ec84a881f708bc04a8735045608bc04a807107760ef4036828d01f60724180819f0a0103ee117809527b503262299519017501c609d8048808b08ac03880c900f202eca448449088a11040a39519012e05dc022839903ba14ca064c12b0886032456a8673088603ec129979681f7110c49340c98256111c33980fb027a133c20680c8827b04ac221807111a503ee0388673027a051407d821a828b01c488d841b1ec504f60958443028a04f449341458256110c1178b2e825719cc0d9407180e202ec3398095036501c604a9489015a19cc068831100e25234a2340718ce601c4a7c813f2a3210fc6a44071845e19cc08a812b00e200e4012412ba552326a08ac0bb020f522405640e3812a20c41db83bd01a2012407180db011d038e068831110620124181808e81a308bc54b40c3885a053205ec051043102764478990812b01ac3a792dc810b32a446482ea80db02543de808500da01241c4838703820a240f0828d00ea027436181d90186034405e853502e50346b0f823310de108205ec56d017a0af4337871f1172141a05ec7190d061e0204ec56d0bfe4edc29481ff013a0d64619976b0df502560368095070e15b43804095810a01b402483870a8615b404a831f017a04241468c1f07c102f60f080852f45025603683890d5102161db806d865201b40a28db90ef60d5c0378085007603f2042c06d028a36e43bd8357022a01b414681451b721dec1ab8d8f0bda0214568809680db0ca404a826704de01b405e40958652025429a803b0a5202f605e8356812b0aa41948097012a02f63bd8a22812f23c402440958ada021404a828d010a025c0618356812f)))) (q (q (ReplayFast.packedGroup 6 0x143458137037e153447088e5119a1fdc62f808b016d023e36780f9000a2caa045c64108e9021624484a680fb022c24484d280eb0214065407180ea01c403e4085891601d2037c07500e201bc03ec48b00ad01be037804880f73eec01282f480df01d403d812d00dd01ee03a832912e636a41ad80a3113e122c0454075890a02da038c48708de129409f850d016e1874024868d06fe00440e684a680df122c0344063863e00949b3405f8f4a1e7402b405b8092140c9ae8084809b153405140018076000201fc031004d0096024806b024a048c12d804d277652c4afc955301de1cc42cd803f004a5d42026c125009a51940079447291a04c2026c04d0082049402482231572016c00d92f305121aa202dc11f24610136a32806b01fe048c1ed818f267e0474092804904fa04fc7f6953d28ee00c42cd859d25c6279ca07932f0282108c28b9489072d00ee004813e804f067402680270ba64eec01d80490d5619ec4c9403b8fbe1aa4a4484d708360534062801527d1009e0ce804d27760124464803b0836009a026c19d2a7a166c9dd804d03c65224020806b008a016c092811d0466061405e8db7039205dc2e0405ba7760134a4480412a9601ac0228049031e2b740f2891c809b0114025c13f001204c2022c32903c24e4cbd183292726053462383290d5202540358049272600840258178807b142c23b403b919223a201cc0bb08b900d61688faa805304540e2858b05c22a5a012c46908ad004e08a8071012a0112008c28d0022004c08a80251062076c03580ae804b004c008823103ed004e1db80050d9e070a008c0930136004411880fc8023025402f801c8013002401282310022009411880090026000c7dd8413083a4eec91b4013804a08c4009800900524eec01c897b078900a61468025001208c400286cf001e01249dd831907fe186c18389ed02b21242012c009004a00a408a8adb0836136a014c025082e1064047402580120c242218013089a00241468473029a5224b3083988027002400983088047000c0878fba8027002400987df022a037401193bb1329008e08a80908027002408a80250462008c0098994804700245f28009022a00a40688443007a00a4012823100120454239892f049e00d401191ec806b07fc70b814c80530094118800904ba5aac01e8443005207fc70b8473029900a608a802314c500960048005127e04544c582610c6a097419d801190c604ba004c009051a0044014823110d600ec2778735004a02b2014c009002221ac024802d001e00d42e380d31af200a403d814c806b0a3400e8011001e02cc01b806300990026008828d006a00247f6805b04f6004414680050d9e01bc1a28399072204d41a1826b03ae187a037c0091fda016c13d8011000a1b3c08a845d133618fa004c05b00220a340378009013e5852004c0050d9e004403780530462045403a807d0836002203ec075009200142f98691033501d600286cf002201bc029823100920494859405380a63b22037c05b27760bea02dc00f00b6148c08a82310365016e08a829f0073045455085ad001e35e4a46814c8023004401c8b69002200e4037800500b617cc0078d79051a00143678115227e25642f3819280df045411880de80b700e40088b690072045402d40398022045401693bb106100a608a85ad12a900460088311001e08cc1e8800500220a34188800f046600940fb804906320df44ea816308aa52242458af8802309e4002828d002208c42848323024a05240248993013e00a42f981628023003c11993bb004a000c007823301c60042012c03b00de0092008c067082a4eec9124005800a0cbc00e93bb002200e4b0f8231000a031c37e403986123fb403e8011013a01d401c8231001e056c19e80be80fb027403a80390462179c03e80bf819e012204ec011046204fc0028115001e2a846bc85ad0f76053203ac011007208c409f8005022a003ca5895530b3622f403a80bf154101d6a58859d032900fe91892170592055a008c039000a1ef41db83bb002201d404e9553007e1bf44f881b71fda15c428e407580720eec03a8004802300e41dd800500ea004404ec039076e0072008c09d00720edc00287bd022a003cb0f85d50416004407281032c5e5dac10b8aa106820c8429f96a281cb00e402483b7019f234c5c482c7165d02760028039076e1ef437c86bb036e27c437e83bb051a012404e861f1ace15c427681bb2d4218ac5978115019e21844cf82c92036096486240cf85c20f3a04ec09d246100e601c8231000a0aa406740e3822a2502067c0cf01c65ee408a80e500b603a413089ca81d304541f740e5af72106c0728261081a3ce2072c115081a3f82071d3bb0071037608a861b2ec60984068c70b1365033e01c8005019e587c37e40cf8072031e01d813f005a0014012851300de16b47f640398072001205fcd7901e502b609f800f1af20a2c3c6878728aa02b49dd838f1fda15ac2d640ad86b24eec4e18fec80b3003c29b400580b20012054c415083a355a04bd5cf216610743cc4063827e09e44bc850880a752243a494770ba618a42df8619001a087cbde865507e100a6024811500aa019c0be8415083a02b40148271017e0ba4168806304aa170c903825f20b5001604b8053022a02a404f823106460124002839900ce) (q (ReplayFast.packedGroup 6 0xb4024800d001600540128017000207f409f80210466016417d8185003e2284011401580020182005c017001a012400081fd002a03ec012801b0016015200ac1fd001a000400c8014803f007c9db9672804300040fe82b4802b07f4006823300920004007809903fa04ec0c68181000f197c0034003802a000400182dd1e9d005e00680490002008400b802d80ce0b5c16591f8802f0124000800d0042018401281fd002d00ae00088490b9500860fe800d0092000401080fb2a964b8a010c00d009200040fe841b0006367416282dd0ba601bc7d48f4f004a3eac018939b29c63eb40cc84ad098d00660128017827e0bec1a54015858a0b4417a400d8652003400a8049010e005c019840d0059005e0068087002a005c0248001081e2d6a00bc00d027e09a400a8087045e01240fe802b0002105401d824d1969003600a80490002003400b805500320b2c0128fa31f5610447d740178092000400b80250042019c165920f0826486a010c017004a012400dc0012ec6105420e82cb2419005e024800100ae1054681400d802a00340178021009200b401980170822006a016c00105850086024801700420004209841d16b50086024800103fa02a4b5f40179b3e00e4a448ec8802b005400b8087005a00d200bc00d002a04fc016832f011a00843544015801a005c00a954b006b012400081fd11be340c20e8018802b005400b800d275a07a40218399027e0086010838e806700040b7401b800200d47ae4017801a1bcc00b80268033000402a82e305963d3a00bc00d1d92522400c867500de259c6cf86f300f2014cbde814b08b10036024800103fa006c00683b70a0600945e78894801b00340248017005f00941844017800207f42e3400d80920034016800103fa021c04b400d8092006c03c800103fa003400b8025070200bc20e8894803700041728032802f003400ac13f004a0104000812100d60e641c78b45002a3092006c049000207f45b24001801a005c000828d03fa0eec1de818300c61d62000c001001b19ec00680198cc20064a5f40018002005e0068017003603dc02481fd11922f3c412401b80920494464819c8003005c191801700020cf42d140178092003407b81fd0eee0be417a82e908364932006c01b0012011c9ae8017001a014402d832f0d525224098405b809207f402d8025038e0464172871c80a3011c028867b00e2246c0f1813080e3011c00b8051135e556c00d800d0a1209e40a98ec880a3011c02481fd002e01e452c800d00a200940438c1b25f2385419885ab0d02080ca3082ad069201c2023c323002f006c00681fd0466087400b80eb004a4bcc023405183fa232403f81de808b035c09f401b801a04fc1548044802f0124028800305ea0b8c912841500cd003600b80db00360bfc117807525f2306c9ae85a7067a01cc6bc818f001a00949d983f507fd01d6191801a80e7033400d407190162194401931501a2186c47580708037006c1d8801701d60094023c0490e5e0b7c001807b083a008a00dc017004a07f411986fd25e60c840c24017808e006c00b86a880e3034430d8e631af6257200bc073008e01c433d83250de25dac63f8113002e0f041ff4073825e01c6023801b1d92012459782dd11a500060ba8000808f01c41db803b008e0124039872f2d6e01d420a8413222101d616a8e1c80e702ac2078e1d15fa5f02023c071076e00ec0388049016a07f40158073045e01d41748047234d01d6024822f016a01cc86081fd0056011e02381a704d20332039cf5505d23f8a038c1fd00921ddc17c82f505d206d420a924c80df18a400c83d880af07f402b40698112012a028c2d700a101860fe836d1a85015e02b82e31ab5015e31382708043006c3a485d3002a309411f8241033100560d681b90e864eb2009c021000a00ec0308c4702aa02ec01d814d00ae00241528015001e0edc024801300d215b406d802880d31edc26c82b90f1a5652030c2310d9e055462383bb2f4600940994015829a00540a68009017600ec007815500c2032422e83050306311a030c0090076015c152800f00c2110c9dd8183106101863ef845880af221c00a860c8043002402680a1000a05542448487034a03d40108057014e1c1c46d86890335008624384890106072c01d806d01ea05540d2814d000a057c3678009001e02ec0cd817900421a2c1e980e7018651cc6c2818304a9015e2448076809b0184026850b014501360348057027e013408a804900da03e4a44808900de06449c981090d52071419e8173004a0d4a037c06100921a44051406180ae03e40028b2c80af04fc0308057022d0186030806f00e901860ae8baf00fa01840478c4700e101860ae8baf009a2cac039838300c101ce03e815d175e013424e807301761874036907901060186566806b00c101f6051815d175e013424e807306b60e1c1c48acd178a012459580830a9a03b434a816d28be540a03ac075178501c60388bc4809b0134034c09909121292026c32903c2013402fc00f021a0824094404d809a522403e805700be12745e194ef159a020c0e580491752059c051405f80de01d202bc6cf00090136008800500ae01f4367806f00be2f1424e8073159a072c041861d009a294202bc08900fa4dfc03484a30912015a034c5110146022c04280688117) (ReplayFast.packedGroup 4 0x4e000800d001600140248013002a005c0f08019199236a4078850d00be3eec18a80648033121c02e4017800200540058013001a001400b80191992031200cc50d0a0a2c7c1bb8cd4802f000400681e1002a002c009800500923eec2458315002e33246d4805f15d1005e0008b1f187201ac43a40158016003400280490d1a00549dd897b04161cba00ac01d00150036000800b00920094008800d29124e4c1cb806d001f00dc084817300510036000800b00260044062400b800204c49bf80490262009407c9489011200dc17e80a510c203b404040018092012c044948913aa0e64033800b00024eecbb140018092012c044948913aa0e64000400b8092012c044948913aa0e64012803b0a2a09c417e80ed03150026004804c800f09a41d94001800205f2001c32900d2000c0038025007e0c22003c0030092001c1188188800f0cbc013400397d2012a000c04900020034001802d009200340018015004a002c14681fd0776001c010800f0465001e024800d00060054aa5802a8007002c146800d000207f400180fb004a0112001c1fd001a08cc005828d00920eec00380030042003e02780630419000e02480250836000a003c00f0132012400081fd000e04bcaa5841b0235001e02481fd0002041401280068017003402480010016))) (q (ReplayFast.packedGroup 3 0x2c009800d000a005e18a80630181004e000801326fe00340058005002e004c00d8fbb0a1a00f200bc0130016001400680191f76005c28683f2802f0064005800500920dfc346861d002d0066000800d00160014024831500c60062009c013001f00040058011291201249c9839700da009400740138002002c01280050d9e002400680130162006c0f089731b52001c02f87350e22006400e8485095d00760058df70091006e000800b000a0034024831503c236a402f8019890a11e2009c00b000a01241bf868d0c3a004c00bc5f301b1004e000800b000a012418a8063032d00360008013001a4dfa00ad37f0001) (q (ReplayFast.packedGroup 1 0x1c00b8fba800f00040058005002614343678009001a0124012801101aa078400c8897017225cc6d480070202017c39a80c10e22007200cc0010092) (ReplayFast.packedGroup 0 0x1800d00260004070800f00290006000800b0026001400680490a1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38936 : (runProg 6 (evenMask 217) (s38936,get4 s38936 0) p38936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38936 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R (R Z6871 u68 68) u116 116),(R u1 Z4 1)⟩,⟨(R Z886 u20 20),(R Z4754 u90 90),Z7583,(R Z886 u20 20)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z5570 u90 90) u106 106),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u49 Z2719 49),Z6228,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z258,Z3719,Z6996,Z258⟩,⟨(R u88 Z1165 88),Z4879,Z7736,(R u88 Z1165 88)⟩,⟨(R u40 Z2039 40),Z5747,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2956 113),Z6486,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R Z3986 u86 86),(R Z7142 u116 116),Z512⟩,⟨Z1381,(R Z5165 u106 106),Z1381,Z1381⟩,⟨(R u36 Z2247 36),(R Z5955 u68 68),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3123 u116 116),(R Z6678 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z710,(R Z4374 u90 90),Z7281,Z710⟩,⟨Z1519,(R Z5404 u86 86),Z1519,Z1519⟩,⟨Z2477,Z6082,Z2477,Z2477⟩,⟨(R u127 Z3251 127),(R Z6769 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,Z6897,(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R (R Z4792 u86 86) u106 106),(R Z7630 u116 116),(R u84 Z950 84)⟩,⟨Z1886,Z5604,Z1886,Z1886⟩,⟨(R Z2774 u38 38),Z6312,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3765,Z7033,(R u15 Z308 15)⟩,⟨Z1236,Z4895,Z7765,Z1236⟩,⟨Z2125,Z5831,Z2125,Z2125⟩,⟨Z2992,Z6527,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z603 76),Z4046,(R Z7185 u116 116),(R u76 Z603 76)⟩,⟨Z1427,Z5190,Z1427,Z1427⟩,⟨Z2312,(R Z5988 u68 68),Z2312,Z2312⟩,⟨Z3175,(R Z6704 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),Z4466,Z7349,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5427 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6112,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z6807 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z6921,(R u65 Z70 65)⟩,⟨Z1064,(R Z4814 u90 90),Z7674,Z1064⟩,⟨(R u102 Z1956 102),Z5658,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2821 63),Z6407,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u40 Z366 40),Z3847,Z7058,(R u40 Z366 40)⟩,⟨Z1287,(R Z5083 u86 86),(R Z7837 u116 116),Z1287⟩,⟨Z2147,(R Z5849 u106 106),Z2147,Z2147⟩,⟨(R u127 Z3051 127),(R Z6560 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4262 u86 86),Z7221,(R u79 Z645 79)⟩,⟨Z1480,(R (R Z5339 u86 86) u90 90),Z1480,Z1480⟩,⟨Z2354,(R Z6014 u68 68),Z2354,Z2354⟩,⟨Z3212,(R Z6727 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z752 79),(R Z4622 u106 106),Z7434,(R u79 Z752 79)⟩,⟨(R u88 Z1650 88),Z5503,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2546 49),(R Z6159 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),(R Z6827 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3635,Z6969,(R u1 Z200 1)⟩,⟨Z1096,(R Z4842 u106 106),(R Z7702 u116 116),Z1096⟩,⟨(R u40 Z1978 40),(R Z5725 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2881 u24 24),(R Z6440 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,Z7107,(R u65 Z447 65)⟩,⟨Z1304,(R Z5113 u90 90),Z1304,Z1304⟩,⟨Z2214,Z5866,Z2214,Z2214⟩,⟨Z3094,(R Z6619 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z689,(R Z4306 u86 86),Z7247,Z689⟩,⟨Z1503,(R Z5370 u86 86),Z1503,Z1503⟩,⟨(R u102 Z2388 102),Z6040,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3228,(R (R Z6745 u68 68) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4696,Z7459,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1770 36),(R Z5529 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2610 49),Z6194,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R Z6846 u68 68),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R Z6877 u68 68),(R u1 Z12 1)⟩,⟨(R u84 Z906 84),Z4762,Z7587,(R u84 Z906 84)⟩,⟨(R u36 Z1828 36),(R Z5577 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2733 113),Z6256,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3737,(R Z7006 u116 116),(R Z271 u38 38)⟩,⟨Z1174,(R Z4883 u106 106),(R Z7745 u116 116),Z1174⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5751,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z2972,Z6495,Z2972,Z2972⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z3994 u90 90),Z7159,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1389,(R Z5173 u106 106),Z1389,Z1389⟩,⟨Z2254,(R Z5960 u68 68),Z2254,Z2254⟩,⟨(R u63 Z3137 63),Z6684,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z715,(R Z4406 u90 90),Z7286,Z715⟩,⟨Z1530,(R Z5408 u86 86),Z1530,Z1530⟩,⟨Z2503,Z6088,Z2503,Z2503⟩,⟨(R u127 Z3255 127),(R Z6781 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,Z6902,(R u1 Z38 1)⟩,⟨Z969,(R Z4796 u86 86),Z7639,Z969⟩,⟨(R Z1896 u38 38),(R Z5634 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),Z6328,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,Z7038,(R u15 Z320 15)⟩,⟨Z1248,Z4899,Z7783,Z1248⟩,⟨(R Z2134 u106 106),Z5835,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6536,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4138,Z7192,(R u76 (R Z612 u68 68) 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5320 u86 86) u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2326,(R Z5994 u68 68),Z2326,Z2326⟩,⟨Z3195,Z6710,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z739 15),Z4494,(R Z7374 u116 116),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5439,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6127,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z6812 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z6935,(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),(R Z4820 u90 90),Z7684,(R Z1072 u86 86)⟩,⟨(R u102 Z1960 102),Z5662,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3858,Z7072,(R (R Z401 u68 68) u104 104)⟩,⟨Z1292,(R Z5087 u86 86),Z7842,Z1292⟩,⟨Z2151,Z5853,Z2151,Z2151⟩,⟨(R u127 Z3062 127),Z6566,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4272 u86 86),Z7226,(R u79 Z656 79)⟩,⟨Z1490,(R Z5350 u86 86),Z1490,Z1490⟩,⟨Z2361,(R (R Z6019 u68 68) u116 116),Z2361,Z2361⟩,⟨Z3216,(R Z6731 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z757 79),Z4646,Z7440,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5507,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z6164,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R Z6831 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3642,Z6977,(R u1 Z213 1)⟩,⟨Z1129,Z4847,Z7719,Z1129⟩,⟨Z2016,Z5731,Z2016,Z2016⟩,⟨Z2912,Z6446,Z2912,Z2912⟩⟩,⟨⟨Z455,Z3880,Z7118,Z455⟩,⟨Z1308,Z5123,Z1308,Z1308⟩,⟨Z2224,Z5870,Z2224,Z2224⟩,⟨Z3100,Z6626,Z3100,Z3100⟩⟩,⟨⟨Z694,Z4318,Z7253,Z694⟩,⟨Z1507,(R Z5392 u86 86),Z1507,Z1507⟩,⟨(R Z2397 u106 106),Z6050,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3234 63),(R Z6751 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4700,(R Z7483 u116 116),(R u79 Z794 79)⟩,⟨Z1809,(R (R Z5535 u90 90) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6202,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R Z6851 u68 68),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R (R Z6881 u68 68) u116 116),(R u65 Z21 65)⟩,⟨Z935,Z4766,Z7596,Z935⟩,⟨(R u36 Z1832 36),(R Z5581 u90 90),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2744 113),Z6288,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3746,Z7023,(R u102 Z277 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4887 u106 106),Z7757,(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2087,(R Z5819 u106 106),Z2087,Z2087⟩,⟨Z2981,Z6514,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),Z4018,(R Z7164 u116 116),(R u79 Z550 79)⟩,⟨Z1394,(R Z5177 u106 106),Z1394,Z1394⟩,⟨(R u76 Z2275 76),(R Z5966 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3152 127),(R Z6691 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z719,(R Z4418 u90 90),(R Z7290 u116 116),Z719⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5412 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2511 49),Z6094,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z6785 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,Z6907,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4806 u106 106),Z7643,(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u102 Z1901 102),Z5643,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2790,(R Z6338 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z335 79),Z3816,Z7043,(R u79 Z335 79)⟩,⟨Z1273,Z4903,(R Z7794 u116 116),Z1273⟩,⟨Z2139,(R Z5839 u106 106),Z2139,Z2139⟩,⟨Z3018,Z6546,Z3018,Z3018⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4162 u106 106),Z7198,(R u76 (R Z616 u68 68) 76)⟩,⟨Z1447,(R (R Z5328 u86 86) u90 90),Z1447,Z1447⟩,⟨Z2343,(R Z5999 u68 68),Z2343,Z2343⟩,⟨Z3199,(R Z6716 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z744 79),Z4510,Z7417,(R u79 Z744 79)⟩,⟨Z1629,(R Z5481 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2537 113),Z6136,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z6817 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z6942,(R u65 Z126 65)⟩,⟨Z1082,(R Z4824 u90 90),Z7688,Z1082⟩,⟨(R u102 Z1970 102),(R Z5688 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2849 127),Z6426,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3862,Z7095,(R u1 Z415 1)⟩,⟨Z1296,(R Z5102 u90 90),Z7848,Z1296⟩,⟨Z2155,Z5857,Z2155,Z2155⟩,⟨Z3075,(R Z6591 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z660 79),(R Z4290 u86 86),(R Z7235 u116 116),(R u79 Z660 79)⟩,⟨Z1494,(R Z5359 u86 86),Z1494,Z1494⟩,⟨(R Z2370 u38 38),(R Z6024 u68 68),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3220,(R Z6736 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z766 15),(R Z4661 u106 106),Z7444,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5515 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),Z6174,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3325,(R (R Z6836 u68 68) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3668,Z6982,(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),Z4854,Z7725,(R Z1151 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5736 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2929 49),Z6460,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3885,Z7127,(R Z481 u12 12)⟩,⟨Z1343,Z5134,Z1343,Z1343⟩,⟨Z2237,Z5895,Z2237,Z2237⟩,⟨Z3110,(R Z6662 u116 116),Z3110,Z3110⟩⟩,⟨⟨Z702,(R Z4341 u106 106),Z7260,Z702⟩,⟨Z1511,(R Z5396 u86 86),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6058,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6755 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4714,Z7488,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5541 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2661 36),Z6214,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3451,(R Z6855 u68 68),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,Z6886,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z4786 u86 86),(R Z7609 u116 116),(R Z940 u20 20)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5585 u90 90),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2762,Z6304,Z2762,Z2762⟩⟩,⟨⟨(R u102 Z288 102),Z3760,Z7029,(R u102 Z288 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4891,Z7761,(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2108,Z5824,Z2108,Z2108⟩,⟨Z2988,Z6520,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z557 79),Z4034,Z7169,(R u79 Z557 79)⟩,⟨Z1407,Z5184,Z1407,Z1407⟩,⟨Z2295,(R Z5980 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z6696,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z723,Z4438,(R Z7304 u116 116),Z723⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5416 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6102,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z6913,(R u65 Z66 65)⟩,⟨Z1038,Z4810,Z7650,Z1038⟩,⟨Z1911,Z5649,Z1911,Z1911⟩,⟨(R Z2801 u86 86),Z6344,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,Z7049,(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),(R Z5077 u86 86),(R Z7816 u116 116),(R Z1282 u90 90)⟩,⟨Z2143,(R Z5845 u106 106),Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z6552,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4182,Z7215,(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5335 u86 86) u90 90),Z1470,Z1470⟩,⟨Z2348,(R Z6010 u68 68),Z2348,Z2348⟩,⟨Z3203,(R Z6721 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z748 79),Z4538,Z7423,(R u79 Z748 79)⟩,⟨Z1645,(R Z5490 u106 106),Z1645,Z1645⟩,⟨(R u49 Z2542 49),Z6150,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R Z6823 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z6959,(R u65 Z130 65)⟩,⟨Z1086,Z4833,(R Z7694 u116 116),Z1086⟩,⟨(R (R u102 Z1974 102) u104 104),Z5702,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2859,Z6434,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z3868,Z7102,(R u65 Z437 65)⟩,⟨Z1300,(R (R Z5108 u90 90) u106 106),Z1300,Z1300⟩,⟨Z2191,Z5861,Z2191,Z2191⟩,⟨Z3087,Z6608,Z3087,Z3087⟩⟩,⟨⟨Z679,(R Z4298 u86 86),Z7243,Z679⟩,⟨Z1499,(R (R Z5366 u86 86) u106 106),Z1499,Z1499⟩,⟨Z2378,Z6030,Z2378,Z2378⟩,⟨Z3224,(R Z6740 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z786 79),Z4678,(R Z7450 u116 116),(R u79 Z786 79)⟩,⟨(R Z1737 u38 38),(R Z5520 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2593 u116 116),Z6188,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3352,(R Z6840 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3703,Z6990,(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),Z4858,Z7729,(R u88 Z1158 88)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5740,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u113 Z2946 113),Z6475,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3915,Z7133,(R Z485 u12 12)⟩,⟨Z1361,Z5144,Z1361,Z1361⟩,⟨Z2242,Z5915,Z2242,Z2242⟩,⟨(R Z3119 u116 116),Z6667,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z706,Z4358,(R Z7269 u116 116),Z706⟩,⟨Z1515,(R (R Z5400 u86 86) u106 106),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6760 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4726,(R Z7575 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1820 36),(R Z5564 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2706 49),(R Z6222 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,(R (R Z6860 u68 68) u116 116),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z6873 u68 68),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z4757,Z7584,(R Z887 u20 20)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R Z5571 u90 90) u106 106),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2727 113),Z6230,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z261,Z3722,(R Z6998 u116 116),Z261⟩,⟨Z1167,Z4880,(R Z7738 u116 116),Z1167⟩,⟨(R u40 Z2040 40),Z5748,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),Z6488,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),(R Z3987 u86 86),Z7144,(R u15 Z525 15)⟩,⟨Z1382,Z5167,Z1382,Z1382⟩,⟨Z2248,(R Z5956 u68 68),Z2248,Z2248⟩,⟨Z3124,(R Z6679 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z711,(R Z4378 u90 90),Z7282,Z711⟩,⟨Z1520,(R Z5405 u86 86),Z1520,Z1520⟩,⟨Z2492,Z6084,Z2492,Z2492⟩,⟨(R u127 Z3252 127),(R Z6773 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R Z6898 u116 116),Z35⟩,⟨(R u84 Z951 84),(R Z4793 u86 86),(R Z7631 u116 116),(R u84 Z951 84)⟩,⟨(R Z1892 u38 38),Z5605,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),Z6318,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3767,(R Z7034 u116 116),(R u15 Z309 15)⟩,⟨Z1241,Z4896,(R Z7766 u116 116),Z1241⟩,⟨(R Z2130 u106 106),Z5832,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3002,Z6528,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z604 76),(R Z4126 u86 86),Z7189,(R u76 Z604 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5191,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2316,(R Z5990 u68 68),Z2316,Z2316⟩,⟨Z3177,(R Z6706 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),Z4470,(R Z7350 u116 116),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5429 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6118,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6808 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R Z6929 u116 116),(R u65 Z71 65)⟩,⟨Z1069,(R Z4815 u90 90),Z7677,Z1069⟩,⟨(R u102 Z1957 102),Z5659,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2826 63),Z6408,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3848,Z7067,(R Z374 u24 24)⟩,⟨Z1289,(R Z5084 u86 86),Z7839,Z1289⟩,⟨Z2148,(R Z5850 u106 106),Z2148,Z2148⟩,⟨(R u127 Z3056 127),Z6562,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4264 u86 86),Z7222,(R u79 Z646 79)⟩,⟨Z1481,(R Z5341 u86 86),Z1481,Z1481⟩,⟨Z2355,(R Z6015 u68 68),Z2355,Z2355⟩,⟨Z3213,(R (R Z6728 u68 68) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z753 79),Z4634,Z7436,(R u79 Z753 79)⟩,⟨(R u88 Z1652 88),Z5504,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2547 49),(R Z6160 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3300 127),(R Z6828 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3637,Z6970,(R u1 Z201 1)⟩,⟨(R Z1097 u24 24),Z4844,Z7708,(R Z1097 u24 24)⟩,⟨(R u40 Z1980 40),Z5728,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u88 Z2889 88),Z6442,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3877,(R Z7115 u116 116),(R u65 Z449 65)⟩,⟨Z1305,(R Z5114 u90 90),Z1305,Z1305⟩,⟨Z2217,Z5867,Z2217,Z2217⟩,⟨Z3095,(R Z6620 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z690,(R Z4308 u86 86),Z7248,Z690⟩,⟨Z1504,(R Z5371 u86 86),Z1504,Z1504⟩,⟨(R u102 Z2389 102),Z6042,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3229,(R Z6746 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4697,(R Z7465 u116 116),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1785,(R Z5530 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2632 113),Z6195,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R Z6847 u68 68),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R (R Z6878 u68 68) u116 116),(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4763,Z7588,(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5578 u90 90),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u113 Z2738 113),Z6280,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3739,Z7007,(R Z272 u38 38)⟩,⟨Z1181,(R Z4884 u106 106),Z7754,Z1181⟩,⟨(R u40 Z2050 40),Z5752,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2977,Z6496,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3998,(R Z7160 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1390,(R Z5174 u106 106),Z1390,Z1390⟩,⟨(R u36 Z2256 36),(R Z5962 u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3139 63),Z6686,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z716,(R Z4410 u90 90),(R Z7287 u116 116),Z716⟩,⟨Z1536,(R Z5409 u86 86),Z1536,Z1536⟩,⟨(R Z2504 u104 104),(R Z6090 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3256 127),(R Z6782 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z6904,(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4797 u86 86),(R Z7640 u116 116),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1897,(R Z5636 u106 106),Z1897,Z1897⟩,⟨Z2781,Z6330,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z328 79),Z3810,Z7040,(R u79 Z328 79)⟩,⟨Z1256,Z4900,(R Z7788 u116 116),Z1256⟩,⟨Z2135,Z5836,Z2135,Z2135⟩,⟨(R (R Z3015 u90 90) u106 106),Z6538,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4142,Z7193,(R u76 (R Z613 u68 68) 76)⟩,⟨(R u84 Z1438 84),(R Z5323 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2329,(R Z5995 u68 68),Z2329,Z2329⟩,⟨Z3196,Z6712,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z741 15),Z4498,(R Z7395 u116 116),(R u15 Z741 15)⟩,⟨Z1606,Z5451,Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6128,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z6813 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z6936,(R u1 Z101 1)⟩,⟨(R Z1074 u86 86),(R Z4821 u90 90),(R Z7685 u116 116),(R Z1074 u86 86)⟩,⟨(R u102 Z1967 102),(R Z5680 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2841 127),Z6416,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3859,Z7078,Z406⟩,⟨Z1293,(R Z5095 u106 106),Z7845,Z1293⟩,⟨Z2152,Z5854,Z2152,Z2152⟩,⟨(R u127 Z3063 127),Z6568,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4282 u86 86),Z7227,(R u79 Z657 79)⟩,⟨Z1491,(R Z5351 u86 86),Z1491,Z1491⟩,⟨Z2364,(R (R Z6020 u68 68) u116 116),Z2364,Z2364⟩,⟨Z3217,(R Z6732 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z760 15),(R Z4654 u106 106),(R Z7441 u116 116),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5509 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6166,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R Z6833 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3661,(R Z6979 u116 116),(R u65 Z221 65)⟩,⟨Z1141,Z4851,(R Z7720 u116 116),Z1141⟩,⟨Z2019,(R Z5733 u106 106),Z2019,Z2019⟩,⟨(R u49 Z2920 49),Z6448,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z3881,Z7122,Z459⟩,⟨Z1310,Z5124,Z1310,Z1310⟩,⟨Z2229,Z5871,Z2229,Z2229⟩,⟨Z3101,Z6628,Z3101,Z3101⟩⟩,⟨⟨Z695,Z4322,(R Z7254 u116 116),Z695⟩,⟨Z1508,(R Z5393 u86 86),Z1508,Z1508⟩,⟨Z2401,Z6052,Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R Z6752 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z811,Z4702,Z7484,Z811⟩,⟨Z1811,(R Z5538 u90 90),Z1811,Z1811⟩,⟨(R u113 Z2636 113),Z6204,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,(R Z6852 u68 68),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R (R Z6882 u68 68) u116 116),(R u65 Z22 65)⟩,⟨Z936,Z4767,Z7600,Z936⟩,⟨(R u36 Z1833 36),(R Z5582 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2745 113),Z6292,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3747,(R Z7024 u116 116),(R u102 Z282 102)⟩,⟨(R u88 Z1216 88),(R Z4888 u106 106),Z7758,(R u88 Z1216 88)⟩,⟨Z2096,(R Z5820 u106 106),Z2096,Z2096⟩,⟨Z2983,Z6516,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z551 79),Z4020,Z7166,(R u79 Z551 79)⟩,⟨Z1395,Z5178,Z1395,Z1395⟩,⟨(R u76 Z2278 76),(R Z5968 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3153 127),(R Z6692 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z720,(R Z4419 u90 90),(R Z7291 u116 116),Z720⟩,⟨(R Z1549 u90 90),(R Z5413 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2514 49),Z6096,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z6787 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,Z6908,(R u1 Z43 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4807,Z7646,(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u102 Z1905 102),Z5646,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2791 102),(R Z6339 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,Z7044,(R u79 Z340 79)⟩,⟨Z1274,(R (R Z5074 u86 86) u90 90),(R Z7795 u116 116),Z1274⟩,⟨Z2140,(R Z5841 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3023 63),Z6547,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4170,(R Z7199 u116 116),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1452,(R (R Z5329 u86 86) u90 90),Z1452,Z1452⟩,⟨Z2344,(R Z6000 u68 68),Z2344,Z2344⟩,⟨Z3200,(R Z6718 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z745 79),Z4522,(R Z7420 u116 116),(R u79 Z745 79)⟩,⟨(R Z1630 u24 24),Z5484,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2538 113),Z6138,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R Z6818 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z6943 u116 116),(R u65 Z127 65)⟩,⟨Z1083,(R Z4825 u90 90),Z7691,Z1083⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5689 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2850 127),Z6428,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3863,Z7096,(R u1 Z423 1)⟩,⟨Z1297,(R Z5103 u90 90),(R Z7849 u116 116),Z1297⟩,⟨Z2156,Z5858,Z2156,Z2156⟩,⟨Z3084,(R Z6592 u116 116),Z3084,Z3084⟩⟩,⟨⟨Z669,(R Z4292 u86 86),Z7236,Z669⟩,⟨Z1495,(R Z5360 u86 86),Z1495,Z1495⟩,⟨(R Z2374 u38 38),(R Z6026 u68 68),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3221,(R Z6737 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z767 15),(R Z4662 u106 106),Z7447,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5516 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6175,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z6837 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3670,Z6987,(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z4855,Z7726,(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5737 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),Z6462,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z482 u12 12),Z3886,Z7128,(R Z482 u12 12)⟩,⟨Z1344,Z5136,Z1344,Z1344⟩,⟨Z2238,Z5903,Z2238,Z2238⟩,⟨Z3113,(R Z6663 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z703,(R Z4342 u106 106),(R Z7262 u116 116),Z703⟩,⟨Z1512,(R (R Z5397 u86 86) u106 106),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6059,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6756 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4718,Z7567,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),(R (R Z5559 u90 90) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2664 36),Z6216,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3452,(R Z6857 u68 68),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,Z6888,(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R Z4787 u86 86),(R Z7624 u116 116),(R Z941 u20 20)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5586 u90 90),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2766,Z6306,Z2766,Z2766⟩⟩,⟨⟨(R u102 Z291 102),Z3762,Z7030,(R u102 Z291 102)⟩,⟨(R u88 Z1228 88),Z4892,Z7762,(R u88 Z1228 88)⟩,⟨Z2109,Z5825,Z2109,Z2109⟩,⟨Z2989,(R Z6523 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z594 76),Z4038,(R Z7170 u116 116),(R u76 Z594 76)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5186,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2300,(R Z5984 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z6700,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4450,Z7320,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6103,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z6791 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R Z6914 u116 116),(R u65 Z67 65)⟩,⟨Z1046,Z4811,Z7651,Z1046⟩,⟨Z1913,Z5650,Z1913,Z1913⟩,⟨Z2806,Z6346,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R Z7050 u116 116),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z5080 u86 86),Z7833,(R Z1283 u90 90)⟩,⟨Z2144,(R Z5846 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z6556,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4186,Z7216,(R u15 Z630 15)⟩,⟨Z1471,(R (R Z5336 u86 86) u90 90),Z1471,Z1471⟩,⟨Z2349,(R Z6011 u68 68),Z2349,Z2349⟩,⟨Z3208,(R Z6722 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z749 79),Z4542,(R Z7431 u116 116),(R u79 Z749 79)⟩,⟨(R u88 Z1646 88),(R Z5491 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2543 49),Z6152,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),(R Z6824 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3619,Z6960,(R Z139 u68 68)⟩,⟨Z1093,Z4834,Z7695,Z1093⟩,⟨(R u102 Z1975 102),Z5703,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2860,Z6436,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R Z7104 u116 116),(R u65 Z440 65)⟩,⟨Z1301,(R Z5110 u90 90),Z1301,Z1301⟩,⟨Z2205,Z5863,Z2205,Z2205⟩,⟨Z3091,Z6610,Z3091,Z3091⟩⟩,⟨⟨Z682,(R Z4300 u86 86),Z7244,Z682⟩,⟨Z1500,(R Z5367 u86 86),Z1500,Z1500⟩,⟨(R u102 Z2382 102),Z6032,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3225,(R Z6742 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z787 79),Z4680,Z7451,(R u79 Z787 79)⟩,⟨(R u102 Z1757 102),(R Z5521 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2597 49),Z6190,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R Z6842 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3710,Z6991,(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R Z4876 u106 106),(R Z7730 u116 116),(R u88 Z1159 88)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5743,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2947 113),Z6480,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3955,(R Z7134 u116 116),(R u76 Z486 76)⟩,⟨Z1364,Z5145,Z1364,Z1364⟩,⟨Z2243,Z5931,Z2243,Z2243⟩,⟨Z3120,Z6668,Z3120,Z3120⟩⟩,⟨⟨Z707,Z4362,Z7278,Z707⟩,⟨Z1516,(R (R Z5401 u86 86) u106 106),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6064,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4730,Z7576,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1821 36),(R (R Z5567 u90 90) u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2707 49),(R Z6223 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,(R Z6862 u68 68),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R (R Z6875 u68 68) u116 116),(R u1 Z8 1)⟩,⟨(R Z888 u20 20),Z4760,(R Z7585 u116 116),(R Z888 u20 20)⟩,⟨(R u36 Z1826 36),(R Z5573 u90 90),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2731 113),Z6232,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3733,Z6999,(R Z269 u38 38)⟩,⟨Z1168,Z4881,Z7739,Z1168⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5749,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z2961,Z6492,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z530 15),(R Z3988 u86 86),(R Z7149 u116 116),(R u15 Z530 15)⟩,⟨Z1387,Z5168,Z1387,Z1387⟩,⟨(R u36 Z2250 36),(R Z5958 u68 68),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3127 63),(R Z6680 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z713,(R Z4390 u90 90),(R Z7284 u116 116),Z713⟩,⟨Z1525,(R Z5406 u86 86),Z1525,Z1525⟩,⟨(R Z2501 u104 104),Z6086,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3253 127),(R Z6775 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,Z6899,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z4794 u86 86),Z7633,(R u84 Z952 84)⟩,⟨(R Z1893 u38 38),Z5629,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),Z6320,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3773,(R Z7035 u116 116),(R u15 Z314 15)⟩,⟨Z1242,Z4897,(R Z7767 u116 116),Z1242⟩,⟨(R Z2131 u106 106),Z5833,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3012 u106 106),Z6532,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z607 76),Z4130,Z7190,(R u76 Z607 76)⟩,⟨(R u84 Z1429 84),Z5192,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2318,(R Z5991 u68 68),Z2318,Z2318⟩,⟨Z3191,(R Z6707 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z732 15),Z4482,Z7351,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5430 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6120,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z6809 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3593,Z6933,(R Z87 u68 68)⟩,⟨(R Z1070 u86 86),(R Z4818 u90 90),(R Z7679 u116 116),(R Z1070 u86 86)⟩,⟨(R u102 Z1958 102),Z5660,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3849,Z7069,(R u88 Z382 88)⟩,⟨Z1290,(R Z5085 u86 86),(R Z7840 u116 116),Z1290⟩,⟨Z2149,(R Z5851 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3057 127),Z6563,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4266 u86 86),(R Z7224 u116 116),(R u79 Z647 79)⟩,⟨Z1482,(R (R Z5345 u86 86) u106 106),Z1482,Z1482⟩,⟨Z2358,(R Z6016 u68 68),Z2358,Z2358⟩,⟨Z3214,(R Z6729 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z754 79),Z4636,Z7438,(R u79 Z754 79)⟩,⟨Z1655,Z5505,Z1655,Z1655⟩,⟨(R u49 Z2548 49),Z6162,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3316,(R Z6829 u68 68),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3639,Z6971,(R u1 Z207 1)⟩,⟨(R Z1098 u24 24),Z4845,(R Z7709 u116 116),(R Z1098 u24 24)⟩,⟨(R u40 Z1981 40),Z5729,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u88 Z2900 88),Z6443,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,Z7116,(R u65 Z450 65)⟩,⟨Z1306,Z5116,Z1306,Z1306⟩,⟨Z2218,Z5868,Z2218,Z2218⟩,⟨Z3096,Z6622,Z3096,Z3096⟩⟩,⟨⟨Z691,(R Z4310 u86 86),Z7251,Z691⟩,⟨Z1505,(R Z5372 u86 86),Z1505,Z1505⟩,⟨Z2390,Z6043,Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R Z6747 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4698,(R Z7480 u116 116),(R u79 Z792 79)⟩,⟨Z1791,(R Z5531 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6196,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R Z6848 u68 68),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R Z6879 u68 68),(R u65 Z19 65)⟩,⟨Z917,Z4764,Z7592,Z917⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5579 u90 90),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2739 113),(R Z6282 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3741,(R Z7013 u116 116),(R Z273 u38 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4885 u106 106),Z7755,(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2083,(R Z5817 u106 106),Z2083,Z2083⟩,⟨Z2978,Z6504,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4002,Z7162,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1392,(R Z5175 u106 106),Z1392,Z1392⟩,⟨(R u36 Z2259 36),(R Z5963 u68 68),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3140 63),Z6688,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z717,(R Z4414 u90 90),Z7288,Z717⟩,⟨Z1542,(R Z5410 u86 86),Z1542,Z1542⟩,⟨(R Z2505 u104 104),(R Z6091 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3257 127),(R Z6783 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,Z6905,(R u1 Z40 1)⟩,⟨(R u84 Z998 84),(R Z4798 u86 86),Z7641,(R u84 Z998 84)⟩,⟨(R u102 Z1899 102),Z5638,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2782 102),Z6334,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,Z7041,(R u79 Z331 79)⟩,⟨Z1259,Z4901,Z7790,Z1259⟩,⟨Z2137,Z5837,Z2137,Z2137⟩,⟨(R (R Z3016 u90 90) u106 106),Z6539,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z614 76),Z4146,Z7196,(R u76 Z614 76)⟩,⟨(R u76 Z1439 76),(R Z5325 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2341,(R Z5996 u68 68),Z2341,Z2341⟩,⟨Z3197,(R Z6713 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z742 79),Z4502,Z7411,(R u79 Z742 79)⟩,⟨(R Z1627 u24 24),(R Z5457 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2535 113),Z6130,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z6814 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3602,Z6937,(R u1 Z103 1)⟩,⟨Z1075,(R Z4822 u90 90),(R Z7686 u116 116),Z1075⟩,⟨(R u102 Z1968 102),Z5683,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2846 127),Z6418,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R Z7079 u116 116),(R u1 Z411 1)⟩,⟨Z1294,Z5098,(R Z7846 u116 116),Z1294⟩,⟨Z2153,Z5855,Z2153,Z2153⟩,⟨Z3068,Z6583,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4286 u86 86) u106 106),Z7228,(R u79 Z658 79)⟩,⟨Z1492,(R Z5352 u86 86),Z1492,Z1492⟩,⟨Z2367,(R Z6022 u68 68),Z2367,Z2367⟩,⟨Z3218,(R Z6733 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z761 15),(R Z4658 u106 106),Z7442,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5510 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),Z6168,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3321,(R Z6834 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3665,Z6980,(R u65 Z225 65)⟩,⟨Z1142,(R Z4852 u106 106),Z7722,Z1142⟩,⟨Z2022,(R Z5734 u106 106),Z2022,Z2022⟩,⟨(R u49 Z2921 49),Z6452,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z478,Z3882,Z7123,Z478⟩,⟨Z1311,Z5126,Z1311,Z1311⟩,⟨Z2235,Z5872,Z2235,Z2235⟩,⟨Z3107,Z6654,Z3107,Z3107⟩⟩,⟨⟨Z696,Z4326,Z7255,Z696⟩,⟨Z1509,(R Z5394 u86 86),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6054,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6753 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4706,(R Z7486 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5539 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2645 u116 116),Z6210,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3418,(R (R Z6853 u68 68) u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R Z6883 u68 68),(R u65 Z24 65)⟩,⟨Z937,(R Z4784 u86 86),(R Z7602 u116 116),Z937⟩,⟨(R u36 Z1834 36),(R Z5583 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2750,Z6298,Z2750,Z2750⟩⟩,⟨⟨Z284,Z3756,Z7026,Z284⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4889,Z7759,(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2104,(R Z5821 u106 106),Z2104,Z2104⟩,⟨Z2984,Z6518,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z555 79),(R Z4022 u106 106),(R Z7167 u116 116),(R u79 Z555 79)⟩,⟨Z1398,Z5179,Z1398,Z1398⟩,⟨(R u76 Z2287 76),(R Z5970 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3154 127),Z6694,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z721,Z4422,Z7292,Z721⟩,⟨(R Z1550 u86 86),(R Z5414 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2515 49),Z6098,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z6788 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z6911,(R u1 Z44 1)⟩,⟨Z1023,Z4808,Z7648,Z1023⟩,⟨(R u102 Z1906 102),Z5647,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2793 102),(R Z6340 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,Z7047,(R u79 Z341 79)⟩,⟨Z1277,(R Z5075 u86 86),(R Z7812 u116 116),Z1277⟩,⟨Z2141,(R Z5843 u106 106),Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z6548,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,Z4174,Z7200,Z618⟩,⟨Z1465,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1465,Z1465⟩,⟨Z2345,(R Z6007 u68 68),Z2345,Z2345⟩,⟨Z3201,(R Z6719 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z746 79),(R Z4526 u106 106),Z7421,(R u79 Z746 79)⟩,⟨(R Z1631 u24 24),Z5486,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2540 113),Z6140,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R Z6819 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,Z6944,(R u65 Z128 65)⟩,⟨Z1084,Z4827,Z7692,Z1084⟩,⟨(R (R u102 Z1972 102) u104 104),Z5693,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2852 127),Z6430,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3864,Z7097,(R u1 Z426 1)⟩,⟨Z1298,(R Z5104 u90 90),(R Z7850 u116 116),Z1298⟩,⟨Z2157,Z5859,Z2157,Z2157⟩,⟨Z3085,Z6596,Z3085,Z3085⟩⟩,⟨⟨Z671,(R Z4294 u86 86),Z7237,Z671⟩,⟨Z1496,(R Z5361 u86 86),Z1496,Z1496⟩,⟨(R u102 Z2376 102),(R Z6027 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3222,(R Z6738 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z768 15),(R Z4664 u106 106),Z7448,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5517 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2576 113),Z6176,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3327,(R Z6838 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3697,Z6988,(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),Z4856,(R Z7727 u116 116),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z5738,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),Z6464,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3903,Z7131,(R Z483 u12 12)⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨Z2240,Z5907,Z2240,Z2240⟩,⟨Z3116,(R Z6664 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z704,Z4350,Z7263,Z704⟩,⟨Z1513,(R (R Z5398 u86 86) u106 106),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6060,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6758 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4722,Z7568,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,(R Z5562 u90 90),Z1817,Z1817⟩,⟨(R Z2669 u20 20),Z6218,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3454,(R Z6858 u68 68),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3527,Z6891,(R u65 Z29 65)⟩,⟨(R u84 Z948 84),(R Z4788 u86 86),Z7626,(R u84 Z948 84)⟩,⟨(R u36 Z1838 36),(R Z5591 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2768,Z6310,Z2768,Z2768⟩⟩,⟨⟨(R Z294 u86 86),Z3763,(R Z7031 u116 116),(R Z294 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4893,(R Z7763 u116 116),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2121,Z5828,Z2121,Z2121⟩,⟨Z2990,(R Z6524 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z595 76),Z4042,(R Z7171 u116 116),(R u76 Z595 76)⟩,⟨(R u84 Z1425 84),Z5187,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2303,(R Z5986 u68 68),Z2303,Z2303⟩,⟨(R u127 Z3165 127),(R Z6702 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4454,Z7321,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5420 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6104,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6792 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z6915,(R u65 Z68 65)⟩,⟨Z1048,Z4812,(R Z7657 u116 116),Z1048⟩,⟨Z1923,Z5652,Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z6348,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3832,Z7051,Z349⟩,⟨(R Z1285 u90 90),(R (R Z5081 u86 86) u106 106),Z7835,(R Z1285 u90 90)⟩,⟨Z2145,(R Z5847 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R Z6558 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4254 u86 86),Z7217,(R u15 Z632 15)⟩,⟨Z1478,(R (R Z5337 u86 86) u90 90),Z1478,Z1478⟩,⟨Z2351,(R Z6012 u68 68),Z2351,Z2351⟩,⟨Z3209,(R Z6725 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z750 79),Z4546,Z7432,(R u79 Z750 79)⟩,⟨(R u88 Z1647 88),(R Z5493 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2544 49),Z6156,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),(R Z6825 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3620,Z6965,(R (R Z162 u12 12) u20 20)⟩,⟨Z1094,Z4835,Z7696,Z1094⟩,⟨(R (R u102 Z1976 102) u104 104),Z5704,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u40 Z2862 40),(R Z6438 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,Z7105,(R u65 Z441 65)⟩,⟨Z1302,(R Z5111 u90 90),Z1302,Z1302⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,⟨Z3092,Z6612,Z3092,Z3092⟩⟩,⟨⟨Z683,(R Z4302 u86 86),(R Z7245 u116 116),Z683⟩,⟨Z1501,(R Z5368 u86 86),Z1501,Z1501⟩,⟨(R u102 Z2383 102),Z6034,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3226,(R Z6743 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z788 79),Z4684,Z7452,(R u79 Z788 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5525 u90 90) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2598 49),Z6191,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,(R Z6843 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z244,Z3713,Z6992,Z244⟩,⟨(R u88 Z1161 88),Z4877,(R Z7731 u116 116),(R u88 Z1161 88)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5744,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u113 Z2953 113),(R Z6483 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3959,Z7135,(R u76 Z496 76)⟩,⟨Z1370,Z5146,Z1370,Z1370⟩,⟨(R u36 Z2244 36),Z5939,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3121 u116 116),Z6672,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z708,Z4366,Z7279,Z708⟩,⟨Z1517,(R (R Z5402 u86 86) u106 106),Z1517,Z1517⟩,⟨Z2454,Z6072,Z2454,Z2454⟩,⟨(R u127 Z3249 127),(R Z6762 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z864,(R Z4752 u86 86),Z7577,Z864⟩,⟨(R u36 Z1822 36),(R (R Z5568 u90 90) u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2712 49),(R Z6224 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3462,(R Z6869 u68 68),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R Z6876 u68 68),(R u1 Z9 1)⟩,⟨Z889,(R Z4761 u106 106),Z7586,Z889⟩,⟨(R u36 Z1827 36),(R Z5574 u90 90),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2732 113),Z6248,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3735,Z7000,(R Z270 u38 38)⟩,⟨Z1171,Z4882,Z7740,Z1171⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5750,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z2965,Z6494,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z3990,Z7158,(R u15 Z531 15)⟩,⟨Z1388,Z5169,Z1388,Z1388⟩,⟨(R u36 Z2253 36),(R Z5959 u68 68),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3128 63),Z6682,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z714,(R Z4402 u90 90),Z7285,Z714⟩,⟨Z1529,(R Z5407 u86 86),Z1529,Z1529⟩,⟨(R Z2502 u104 104),Z6087,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3254 127),(R Z6780 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,Z6900,(R u1 Z37 1)⟩,⟨(R u84 Z953 84),(R Z4795 u86 86),Z7638,(R u84 Z953 84)⟩,⟨(R Z1894 u38 38),(R Z5633 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),Z6326,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z317 15),Z3774,Z7036,(R u15 Z317 15)⟩,⟨Z1247,Z4898,Z7768,Z1247⟩,⟨(R Z2133 u106 106),Z5834,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3013 u90 90),Z6535,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4134 u90 90),Z7191,(R u76 Z610 76)⟩,⟨(R u76 Z1430 76),(R Z5316 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2319,(R Z5992 u68 68),Z2319,Z2319⟩,⟨Z3194,(R Z6708 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z734 15),(R Z4486 u106 106),Z7361,(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5436 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6124,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z6810 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,Z6934,(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),(R (R Z4819 u90 90) u106 106),Z7681,(R Z1071 u86 86)⟩,⟨(R u102 Z1959 102),Z5661,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2837 127),Z6411,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3854,Z7071,(R u88 Z393 88)⟩,⟨Z1291,(R Z5086 u86 86),(R Z7841 u116 116),Z1291⟩,⟨Z2150,(R Z5852 u106 106),Z2150,Z2150⟩,⟨(R u127 Z3061 127),Z6564,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4270 u86 86),Z7225,(R u79 Z648 79)⟩,⟨Z1483,(R Z5348 u86 86),Z1483,Z1483⟩,⟨Z2360,(R (R Z6018 u68 68) u116 116),Z2360,Z2360⟩,⟨Z3215,(R Z6730 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z755 79),Z4638,Z7439,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5506,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6163,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R Z6830 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3641,Z6972,(R u1 Z211 1)⟩,⟨(R Z1100 u24 24),Z4846,Z7718,(R Z1100 u24 24)⟩,⟨Z2015,Z5730,Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u116 116),Z6444,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,Z7117,(R u65 Z452 65)⟩,⟨Z1307,(R Z5120 u106 106),Z1307,Z1307⟩,⟨Z2223,Z5869,Z2223,Z2223⟩,⟨Z3097,Z6624,Z3097,Z3097⟩⟩,⟨⟨Z692,(R Z4314 u90 90),Z7252,Z692⟩,⟨Z1506,(R (R Z5390 u86 86) u106 106),Z1506,Z1506⟩,⟨(R u102 Z2394 102),Z6044,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3233 63),(R Z6749 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4699,Z7481,(R u79 Z793 79)⟩,⟨Z1808,(R Z5534 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6200,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R Z6850 u68 68),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z6880 u68 68),(R u65 Z20 65)⟩,⟨Z934,Z4765,(R Z7594 u116 116),Z934⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5580 u90 90),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2743 113),(R Z6284 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3745,Z7022,Z275⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4886 u106 106),(R Z7756 u116 116),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2084,(R Z5818 u106 106),Z2084,Z2084⟩,⟨Z2980,Z6512,Z2980,Z2980⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4006,Z7163,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1393,(R Z5176 u106 106),Z1393,Z1393⟩,⟨Z2274,(R Z5964 u68 68),Z2274,Z2274⟩,⟨(R u127 Z3151 127),(R Z6690 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z718,(R Z4416 u90 90),Z7289,Z718⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5411 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2510 49),(R Z6092 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z6784 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,Z6906,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4801,Z7642,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u102 Z1900 102),Z5639,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),Z6336,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3814,Z7042,(R u79 Z334 79)⟩,⟨Z1260,Z4902,(R Z7791 u116 116),Z1260⟩,⟨Z2138,(R Z5838 u106 106),Z2138,Z2138⟩,⟨(R (R Z3017 u90 90) u106 106),Z6540,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4158,Z7197,(R u76 (R Z615 u68 68) 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5327 u86 86) u90 90),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2342,(R Z5998 u68 68),Z2342,Z2342⟩,⟨Z3198,(R Z6714 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z743 79),Z4506,Z7412,(R u79 Z743 79)⟩,⟨(R Z1628 u24 24),Z5460,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2536 113),Z6132,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,Z6941,(R u1 Z104 1)⟩,⟨Z1081,(R Z4823 u90 90),Z7687,Z1081⟩,⟨(R u102 Z1969 102),Z5685,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2847 127),Z6420,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,Z7080,(R u1 Z414 1)⟩,⟨Z1295,Z5099,(R Z7847 u116 116),Z1295⟩,⟨Z2154,Z5856,Z2154,Z2154⟩,⟨Z3071,(R Z6590 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4288 u86 86) u106 106),Z7233,(R u79 Z659 79)⟩,⟨Z1493,(R (R Z5356 u86 86) u106 106),Z1493,Z1493⟩,⟨(R Z2369 u38 38),(R Z6023 u68 68),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3219,(R Z6735 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z762 15),(R Z4660 u106 106),Z7443,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5514 u90 90) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),Z6172,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,(R Z6835 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3666,Z6981,(R u65 Z226 65)⟩,⟨(R Z1150 u24 24),Z4853,(R Z7724 u116 116),(R Z1150 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5735 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2927 49),Z6456,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3883,(R Z7125 u116 116),(R Z480 u12 12)⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨Z2236,Z5883,Z2236,Z2236⟩,⟨Z3109,Z6656,Z3109,Z3109⟩⟩,⟨⟨Z697,Z4338,Z7256,Z697⟩,⟨Z1510,(R Z5395 u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6056,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6754 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4710,(R Z7487 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5540 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2655 36),Z6212,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3420,(R Z6854 u68 68),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z6884,(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R (R Z4785 u86 86) u90 90),Z7604,(R Z938 u20 20)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5584 u90 90),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2753,Z6303,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z286 102),Z3759,(R Z7028 u116 116),(R u102 Z286 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4890,(R Z7760 u116 116),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2107,(R Z5822 u106 106),Z2107,Z2107⟩,⟨Z2986,Z6519,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),Z4030,Z7168,(R u79 Z556 79)⟩,⟨Z1401,Z5183,Z1401,Z1401⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5978 u68 68),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3162 127),Z6695,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z722,Z4426,Z7296,Z722⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5415 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z6100,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3262 127),(R Z6789 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z6912,(R u1 Z45 1)⟩,⟨Z1025,Z4809,(R Z7649 u116 116),Z1025⟩,⟨(R u102 Z1907 102),Z5648,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2796 102),Z6342,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3828,Z7048,(R u79 Z343 79)⟩,⟨Z1280,(R Z5076 u86 86),(R Z7815 u116 116),Z1280⟩,⟨Z2142,(R Z5844 u106 106),Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z6551,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4178,Z7201,(R u15 Z621 15)⟩,⟨Z1469,(R (R Z5334 u86 86) u90 90),Z1469,Z1469⟩,⟨Z2347,(R Z6008 u68 68),Z2347,Z2347⟩,⟨Z3202,(R Z6720 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z747 79),Z4534,Z7422,(R u79 Z747 79)⟩,⟨(R u88 Z1643 88),(R Z5489 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2541,Z6148,Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z6821 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,Z6945,(R u65 Z129 65)⟩,⟨Z1085,Z4832,Z7693,Z1085⟩,⟨(R (R u102 Z1973 102) u104 104),Z5694,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2855,Z6432,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7098,(R u65 Z434 65)⟩,⟨Z1299,(R Z5107 u90 90),(R Z7852 u116 116),Z1299⟩,⟨Z2162,Z5860,Z2162,Z2162⟩,⟨Z3086,Z6600,Z3086,Z3086⟩⟩,⟨⟨Z676,(R Z4296 u86 86),Z7238,Z676⟩,⟨Z1497,(R Z5362 u86 86),Z1497,Z1497⟩,⟨Z2377,(R Z6028 u68 68),Z2377,Z2377⟩,⟨Z3223,(R Z6739 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4670 u106 106),Z7449,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1712,(R Z5518 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2577 113),Z6184,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3328,(R Z6839 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3701,(R Z6989 u116 116),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),Z4857,Z7728,(R u88 Z1156 88)⟩,⟨Z2029,Z5739,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6472,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z484,(R Z3911 u86 86),Z7132,Z484⟩,⟨Z1356,(R Z5141 u106 106),Z1356,Z1356⟩,⟨Z2241,Z5911,Z2241,Z2241⟩,⟨(R Z3118 u116 116),Z6666,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z705,Z4354,Z7264,Z705⟩,⟨Z1514,(R (R Z5399 u86 86) u106 106),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6759 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4724,Z7573,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5563 u90 90),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2700,Z6219,Z2700,Z2700⟩,⟨Z3456,(R Z6859 u68 68),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3528,Z6895,(R u65 Z31 65)⟩,⟨(R u84 Z949 84),(R Z4791 u86 86),(R Z7627 u116 116),(R u84 Z949 84)⟩,⟨Z1871,(R Z5601 u106 106),Z1871,Z1871⟩,⟨Z2771,Z6311,Z2771,Z2771⟩⟩,⟨⟨Z300,Z3764,Z7032,Z300⟩,⟨Z1235,Z4894,Z7764,Z1235⟩,⟨Z2122,Z5829,Z2122,Z2122⟩,⟨Z2991,Z6526,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z601 76),Z4044,Z7177,(R u76 Z601 76)⟩,⟨(R u76 Z1426 76),Z5189,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2304,(R Z5987 u68 68),Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R Z6703 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4462,Z7322,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5424 u90 90) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6110,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z6806 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,Z6916,(R u65 Z69 65)⟩,⟨Z1063,(R Z4813 u90 90),(R Z7664 u116 116),Z1063⟩,⟨(R u102 Z1955 102),(R Z5656 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2815 63),Z6404,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3842,Z7052,Z353⟩,⟨(R Z1286 u90 90),(R Z5082 u86 86),Z7836,(R Z1286 u90 90)⟩,⟨Z2146,(R Z5848 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R Z6559 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4258 u86 86) u90 90),Z7218,(R u15 Z634 15)⟩,⟨Z1479,(R (R Z5338 u86 86) u90 90),Z1479,Z1479⟩,⟨Z2352,(R Z6013 u68 68),Z2352,Z2352⟩,⟨Z3210,(R Z6726 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z751 79),Z4550,Z7433,(R u79 Z751 79)⟩,⟨(R u88 Z1649 88),Z5495,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2545 49),(R Z6158 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z194,Z3632,(R Z6968 u116 116),Z194⟩,⟨Z1095,Z4836,Z7700,Z1095⟩,⟨Z1977,Z5705,Z1977,Z1977⟩,⟨(R u40 Z2871 40),(R Z6439 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7106,(R u65 Z446 65)⟩,⟨Z1303,(R Z5112 u90 90),Z1303,Z1303⟩,⟨Z2212,Z5865,Z2212,Z2212⟩,⟨Z3093,(R Z6618 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z688,(R Z4304 u86 86),Z7246,Z688⟩,⟨Z1502,(R Z5369 u86 86),Z1502,Z1502⟩,⟨Z2384,Z6036,Z2384,Z2384⟩,⟨Z3227,(R Z6744 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4694,(R Z7458 u116 116),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1765,(R Z5528 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2609 49),Z6192,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,(R (R Z6845 u68 68) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z247,Z3718,Z6995,Z247⟩,⟨(R u88 Z1162 88),Z4878,Z7732,(R u88 Z1162 88)⟩,⟨(R u40 Z2038 40),Z5746,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2955 113),(R Z6484 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3978,Z7136,(R (R Z510 u90 90) u106 106)⟩,⟨Z1371,Z5147,Z1371,Z1371⟩,⟨Z2245,(R Z5954 u68 68),Z2245,Z2245⟩,⟨(R Z3122 u116 116),Z6674,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z709,(R Z4370 u90 90),(R Z7280 u116 116),Z709⟩,⟨Z1518,(R Z5403 u86 86),Z1518,Z1518⟩,⟨(R u40 Z2465 40),Z6080,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3250 127),(R Z6763 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z885 u20 20),Z4753,Z7578,(R Z885 u20 20)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5569 u90 90) u106 106),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u49 Z2717 49),Z6226,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3463,(R Z6870 u68 68),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38936 ok38936)
