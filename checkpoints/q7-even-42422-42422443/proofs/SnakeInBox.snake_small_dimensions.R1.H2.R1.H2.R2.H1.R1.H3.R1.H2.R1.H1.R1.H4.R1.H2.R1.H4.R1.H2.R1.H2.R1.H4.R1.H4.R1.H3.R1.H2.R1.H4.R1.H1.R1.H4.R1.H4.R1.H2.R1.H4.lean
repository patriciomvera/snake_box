import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s23466 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 864780749122306076) (lf 155659) (lf 155659)) (node (lf 303139) (lf 9150593966940080570422) (lf 303139) (lf 303139)) (node (lf 5302214727) (lf 8560054936911655288840) (lf 5302214727) (lf 5302214727)) (lf 2056315)) (node (node (lf 9597722763) (lf 1080966176089964602) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1044909887320743944) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 909808493555646484) (lf 2039961) (lf 2039961)) (lf 8658034753)) (node (node (lf 1946361877) (lf 981863889644126224) (lf 1946361877) (lf 1946361877)) (node (lf 136901614297241) (lf 122610311200804) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876069) (lf 891816085010481188) (lf 1876069) (lf 1876069)) (lf 3506487)) (node (node (lf 85835946946058649289785356) (lf 9150666008041444212760) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806208975238779568160) (lf 1004411581708681284) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200723048) (lf 7305793462074738245692) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506557))) (node (node (node (lf 1597587) (lf 100060054863916) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 8043744299713359953998) (lf 15503646887) (lf 15503646887)) (node (lf 925793) (lf 7305793433487435923464) (lf 925793) (lf 925793)) (lf 2072701)) (node (node (lf 9731940491) (lf 963883583041880142) (lf 9731940491) (lf 9731940491)) (node (lf 4094058533) (lf 909804096918732812) (lf 4094058533) (lf 4094058533)) (node (lf 1567320846287716380) (lf 9002812830075578630164) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3195139)) (node (node (lf 12282175639) (lf 9150512881256066826256) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393243) (lf 1004403883382341674) (lf 138001394393243) (lf 138001394393243)) (node (lf 6912794663) (lf 6789203553321033809962) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 8117414157133615939732) (lf 8265006121918684200988) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 1099000917913403462) (lf 1630403) (lf 1630403)) (lf 16846315731) (lf 878287698908119056))) (node (node (node (lf 13221601413) (lf 819750800632234030) (lf 13221601413) (lf 13221601413)) (node (lf 837765199679471754) (lf 8855446079352376918102) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1810643) (lf 828739301008506892) (lf 1810643) (lf 1810643)) (lf 16980549821)) (node (node (lf 13892706443) (lf 1080983768276009050) (lf 13892706443) (lf 13892706443)) (node (lf 11363464596172407341076) (lf 1004403881905946644) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1810589) (lf 9002893894868871446548) (lf 1810589) (lf 1810589)) (lf 3408153)) (node (node (lf 10268893333) (lf 8043483061248158040088) (lf 10268893333) (lf 10268893333)) (node (lf 33539064438813) (lf 1004410480989077554) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117024664621465828) (lf 8560199070791429079082) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277149)) (node (node (lf 1826977) (lf 864791188308672556) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 1099005865245966440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023543) (lf 1080971122617221136))) (node (node (node (lf 1122313) (lf 878307492667850806) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 105012487553032) (lf 11745452175) (lf 11745452175)) (node (lf 12617996332616565440534) (lf 7305739392490930634764) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2056439)) (node (node (lf 1204243) (lf 7084234350616960499728) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1098959680724262932) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 828760191729549348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 6107389979) (lf 8265006119719660945432) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 1004423675531460664) (lf 139101174472861) (lf 139101174472861)) (node (lf 2072805) (lf 9003056040948131495986) (lf 2072805) (lf 2072805)) (lf 3277173)) (node (node (lf 6509830169) (lf 1117010363385823276) (lf 6509830169) (lf 6509830169)) (node (lf 14698537163) (lf 8117233999950018412552) (lf 14698537163) (lf 14698537163)) (lf 13872528070710259515448) (lf 963877532842246168)))) (node (node (node (node (lf 1138821) (lf 981874339434151964) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 9298023806540972556346) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 8560090965708674318344) (lf 131405532684431) (lf 131405532684431)) (lf 8255266875)) (node (node (lf 11476787339) (lf 927848738507571264) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 1099000913752653832) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 1098959680723779604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249050873)) (node (node (lf 10537312403) (lf 8264961079325340647440) (lf 10537312403) (lf 10537312403)) (node (lf 16711622809) (lf 134148203995172) (lf 16711622809) (lf 16711622809)) (node (lf 7852564549) (lf 891820483057057828) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 86322065875085) (lf 963856087935975452) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 1044942878508122180) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1974505) (lf 8560181066288524214332) (lf 1974505) (lf 1974505)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 107214866432044) (lf 1409359877) (lf 1409359877)) (node (lf 1908903) (lf 9298122896727891165262) (lf 1908903) (lf 1908903)) (node (lf 1728595) (lf 7748524298456525225992) (lf 1728595) (lf 1728595)) (lf 14020102025499227422780)) (node (node (lf 10537246853) (lf 1080977171206242382) (lf 10537246853) (lf 10537246853)) (node (lf 7852154917) (lf 1044940126306500620) (lf 7852154917) (lf 7852154917)) (node (lf 16980353243) (lf 7453313349478921994260) (lf 16980353243) (lf 16980353243)) (lf 3318163)) (node (node (lf 14429642887) (lf 9298122862643030704144) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 909832139498405930) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257831) (lf 6936804527508742930474) (lf 15638257831) (lf 15638257831)) (lf 3162443)) (node (node (lf 270363) (lf 8265069172313467502620) (lf 270363) (lf 270363)) (node (lf 1876165) (lf 1044957722653294666) (lf 1876165) (lf 1876165)) (lf 2007157) (lf 878301992559493136))) (node (node (node (lf 2617319431) (lf 878307492130979886) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 9298167939321234718810) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443400389) (lf 1044912086343516172) (lf 16443400389) (lf 16443400389)) (lf 1056887)) (node (node (lf 1187857) (lf 1080987066810892384) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 882786897200971796) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 9002956945263654748180) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 10805780629) (lf 819738698689380376) (lf 10805780629) (lf 10805780629)) (node (lf 4362575901) (lf 1044940128856637490) (lf 4362575901) (lf 4362575901)) (node (lf 2056427) (lf 6936804531906789441586) (lf 2056427) (lf 2056427)) (lf 3440993)) (node (node (lf 1826971) (lf 864793387331960876) (lf 1826971) (lf 1826971)) (node (lf 860231) (lf 630578717038575624) (lf 860231) (lf 860231)) (lf 7986667575) (lf 1135014318145765392))) (node (node (node (lf 9739988966106397196292) (lf 1080963977066709046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 1004400582565707784) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 7231970430594467725324) (lf 16577650887) (lf 16577650887)) (lf 2023663)) (node (node (lf 5570453523) (lf 9150269686876188377104) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 105015306240036) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 990889780730806308) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 14698127515) (lf 7896134288639582126104) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 1098983324787834936) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7584210991) (lf 8560136028093227171896) (lf 7584210991) (lf 7584210991)) (lf 3408249)) (node (node (lf 10805813401) (lf 1117024657037197356) (lf 10805813401) (lf 10805813401)) (node (lf 14698504331) (lf 801715503818375176) (lf 14698504331) (lf 14698504331)) (lf 136905775554745) (lf 1080971123154092056)))) (node (node (node (node (lf 1138823) (lf 1080949679992365084) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 8265069192104676802624) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998018190) (lf 7305739390291907379208) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980599003)) (node (node (lf 13624500363) (lf 1008911880586788928) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 1004393985764278284) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029609626) (lf 7453250299084138692628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018097)) (node (node (lf 10537312389) (lf 8265006115321614434320) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 860288695038050342) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443580645) (lf 1098987168514752548) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 103914654638229) (lf 1134992876326191132) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526433) (lf 1098986069003329604) (lf 12953526433) (lf 12953526433)) (node (lf 7852679251) (lf 8560181070686570725444) (lf 7852679251) (lf 7852679251)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 119857706909740) (lf 4630618117) (lf 4630618117)) (node (lf 1908921) (lf 9150593980134220103758) (lf 1908921) (lf 1908921)) (node (lf 12470512453668770955282) (lf 9003056017858387312648) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 139105067245757)) (node (node (lf 3154239499) (lf 1135020368882270286) (lf 3154239499) (lf 3154239499)) (node (lf 7852236857) (lf 1098955282677751820) (lf 7852236857) (lf 7852236857)) (node (lf 139103053766813) (lf 9002839851673342902292) (lf 139103053766813) (lf 139103053766813)) (lf 3244301)) (node (node (lf 31337759285257) (lf 8855446040869469945872) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 1044928579018416170) (lf 1548349) (lf 1548349)) (node (lf 16577781927) (lf 9002839863767970807850) (lf 16577781927) (lf 16577781927)) (lf 3162451)) (node (node (lf 221207) (lf 8265123215508996046876) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 1004423677276291154) (lf 47834057990151) (lf 47834057990151)) (lf 139104933028083) (lf 927831143100301328))) (node (node (node (lf 10134560903) (lf 1008901984982138926) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 9298276037806919712880) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810581) (lf 7231889365801174908940) (lf 1810581) (lf 1810581)) (lf 974943)) (node (node (lf 10035172900632860393480) (lf 1135030262339436640) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 1004413777510744084) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 801734195516096548) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 10805780617) (lf 1080947480969183256) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311901) (lf 860290895269298232) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 7231970451485188653106) (lf 16846250155) (lf 16846250155)) (lf 3162467)) (node (node (lf 1826959) (lf 1008911876090232876) (lf 1826959) (lf 1826959)) (node (lf 565257) (lf 8117197971152999383048) (lf 565257) (lf 565257)) (lf 16712130743) (lf 783715955561054232))) (node (node (node (lf 10268778629) (lf 1135014320695902262) (lf 10268778629) (lf 10268778629)) (node (lf 1433745) (lf 882780300131205128) (lf 1433745) (lf 1433745)) (node (lf 9076798001593970114710) (lf 8560280119092047478796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958079)) (node (node (lf 12013723795) (lf 7600761199080276983824) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 105015977410596) (lf 8120705081) (lf 8120705081)) (node (lf 1892547) (lf 882806686598234148) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 14698111115) (lf 8043744270026546003992) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 891817742196850748) (lf 516155) (lf 516155)) (node (lf 16175194319) (lf 9002893914660080746552) (lf 16175194319) (lf 16175194319)) (lf 3506553)) (node (node (lf 10805780625) (lf 8265006136212335362102) (lf 10805780625) (lf 10805780625)) (node (lf 1810635) (lf 891787497707962376) (lf 1810635) (lf 1810635)) (lf 17249018101) (lf 1134990677303123992)))) (node (node (node (node (lf 1204363) (lf 1134996726765027356) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 8855419045659984740416) (lf 12282355879) (lf 12282355879)) (node (lf 647185) (lf 7305757404690416893960) (lf 647185) (lf 647185)) (lf 16846250203)) (node (node (lf 9887580933094851559428) (lf 1116998271643877440) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107699) (lf 882782499154460684) (lf 4094107699) (lf 4094107699)) (node (lf 53332555816989) (lf 6936777493816350752788) (lf 53332555816989) (lf 53332555816989)) (lf 17248952513)) (node (node (lf 5838675991) (lf 7896134284241535614992) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 1004411579695415334) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443547845) (lf 1099005860212703268) (lf 16443547845) (lf 16443547845)) (lf 3473729)) (node (node (lf 121508719730837) (lf 7084387479601361141788) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 1044943972181205062) (lf 581699) (lf 581699)) (lf 16443662547) (lf 123156241842243))) (node (node (node (lf 9463472261) (lf 136350381572140) (lf 9463472261) (lf 9463472261)) (node (lf 25841543503883) (lf 8265123247394833252438) (lf 25841543503883) (lf 25841543503883)) (node (lf 16309248211) (lf 8117234002149041668108) (lf 16309248211) (lf 16309248211)) (lf 141304224719037)) (node (node (lf 9731956871) (lf 1117010368419266646) (lf 9731956871) (lf 9731956871)) (node (lf 4093943829) (lf 860278798225293332) (lf 4093943829) (lf 4093943829)) (node (lf 16980386013) (lf 8560136008302017871892) (lf 16980386013) (lf 16980386013)) (lf 3490065)) (node (node (lf 10330428896601853558792) (lf 9298239956233342550032) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 1004403883919212594) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121098345) (lf 8560136020396645777450) (lf 8121098345) (lf 8121098345)) (lf 3424599)) (node (node (lf 1319067) (lf 9298239962830412316700) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 1044956066809110620) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16980582645) (lf 981891930814890000))) (node (node (node (lf 11208417415) (lf 1135002774548742190) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 860264503768612872) (lf 1433647) (lf 1433647)) (node (lf 16443482261) (lf 6936777489418304241676) (lf 16443482261) (lf 16443482261)) (lf 2105591)) (node (node (lf 9731940489) (lf 1135043458626453624) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 1044940126843371540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 909820588183601188) (lf 1843297) (lf 1843297)) (lf 3522847)) (node (node (lf 1269787) (lf 7084369463003828371480) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 1004410481391730744) (lf 68723570745373) (lf 68723570745373)) (node (lf 2072811) (lf 8560172053591711318066) (lf 2072811) (lf 2072811)) (lf 3285391)) (node (node (lf 4362346525) (lf 1008919572671741996) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 6567707497755597504520) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577781943) (lf 864780748853870616))) (node (node (node (lf 2885787659) (lf 963872585778118714) (lf 2885787659) (lf 2885787659)) (node (lf 1581201) (lf 1004418174752014344) (lf 1581201) (lf 1581201)) (node (lf 16711950551) (lf 828743699055018004) (lf 16711950551) (lf 16711950551)) (lf 8658067553)) (node (node (lf 14161436819) (lf 9297861653864642740240) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719513) (lf 122608700391460) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925283) (lf 990893079265738788) (lf 1925283) (lf 1925283)) (lf 3424565)) (node (node (lf 33537050976269) (lf 9298140881439586730008) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 1044957721713770556) (lf 1564859) (lf 1564859)) (node (lf 16040911055) (lf 9002920936257845018680) (lf 16040911055) (lf 16040911055)) (lf 3375485)) (node (node (lf 15100813457) (lf 8855364996966898057270) (lf 15100813457) (lf 15100813457)) (node (lf 1613965) (lf 6936741458422261956616) (lf 1613965) (lf 1613965)) (lf 17249018089) (lf 783715955829489692))))) (node (node (node (node (node (lf 286739) (lf 878307490923020316) (lf 286739) (lf 286739)) (node (lf 319523) (lf 9150666024534118629430) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 6789203534629336137736) (lf 131405532717255) (lf 131405532717255)) (lf 8389615707)) (node (node (lf 10403029131) (lf 1116994973108994106) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 1044957718224109576) (lf 3959873587) (lf 3959873587)) (node (lf 16711950489) (lf 945837291111481364) (lf 16711950489) (lf 16711950489)) (lf 8657969249)) (node (node (lf 10182728842672787832836) (lf 1008885487811002384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953526425) (lf 127556167467044) (lf 12953526425) (lf 12953526425)) (node (lf 7852597349) (lf 990895278289027108) (lf 7852597349) (lf 7852597349)) (lf 3522871)) (node (node (lf 85837127537679366701088780) (lf 837755296490553372) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601592) (lf 909834889686761540) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175194345) (lf 8117450201319434911804) (lf 16175194345) (lf 16175194345)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 107214597963820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8265105228598277226574) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 794641) (lf 8560172030501967134728) (lf 794641) (lf 794641)) (lf 68727329235005)) (node (node (lf 10537246859) (lf 981897979403911246) (lf 10537246859) (lf 10537246859)) (node (lf 4094058517) (lf 945832893937762316) (lf 4094058517) (lf 4094058517)) (node (lf 15101305051) (lf 6936804515414115024916) (lf 15101305051) (lf 15101305051)) (lf 3227907)) (node (node (lf 12282159251) (lf 9298086833846011674640) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 882810541734133802) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040927463) (lf 6936777505910978658346) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 8117414157133615939724) (lf 8855301932278463594524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 945866978798223434) (lf 1663171) (lf 1663171)) (lf 16846315699) (lf 89619861700624))) (node (node (node (lf 13221666949) (lf 878301994572759086) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422562) (lf 9150593984532266614870) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728709) (lf 846753699786424332) (lf 1728709) (lf 1728709)) (lf 16980353213)) (node (node (lf 11745222791) (lf 1117012567442522202) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950966112276) (lf 860290892853379092) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16980353181) (lf 8560181044298291658772) (lf 16980353181) (lf 16980353181)) (lf 3424537)) (node (node (lf 10268893321) (lf 8264843990133075312664) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860077) (lf 891817741525762098) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925227) (lf 9002920928561263624234) (lf 1925227) (lf 1925227)) (lf 3318163)) (node (node (lf 1269911) (lf 1008906378532012076) (lf 1269911) (lf 1269911)) (node (lf 581701) (lf 1099005860212703327) (lf 581701) (lf 581701)) (lf 8121147479) (lf 1116982327450206224))) (node (node (node (lf 1677795335) (lf 981884785264377910) (lf 1677795335) (lf 1677795335)) (node (lf 16040452267) (lf 122604673597448) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248573974) (lf 8117396131735627300876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056431)) (node (node (lf 3422724115) (lf 8043465042451602014224) (lf 3422724115) (lf 3422724115)) (node (lf 4362543159) (lf 1099000914557960212) (lf 4362543159) (lf 4362543159)) (node (lf 1892581) (lf 846774590507466788) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 10537361555) (lf 8855301930079440338968) (lf 10537361555) (lf 10537361555)) (node (lf 105565801365660) (lf 1044940129259290680) (lf 105565801365660) (lf 105565801365660)) (node (lf 138554573144292) (lf 7231970454783723536440) (lf 138554573144292) (lf 138554573144292)) (lf 3309941)) (node (node (lf 4362346513) (lf 1080983764853276716) (lf 4362346513) (lf 4362346513)) (node (lf 15772278987) (lf 8559955857719852957704) (lf 15772278987) (lf 15772278987)) (lf 13872528070710259417144) (lf 981891931351760920)))) (node (node (node (node (lf 1204357) (lf 981891931620196380) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 7896134307331279798330) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 9002812823478508863496) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8255135803)) (node (node (lf 13624270987) (lf 963877535526600768) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 666609717040283660) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 6789149498030877360148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050865)) (node (node (lf 86321931657349) (lf 8855256889685120040976) (lf 86321931657349) (lf 86321931657349)) (node (lf 1116998273120780440) (lf 134155384815652) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852564517) (lf 1044942872669356068) (lf 7852564517) (lf 7852564517)) (lf 3473723)) (node (node (lf 103914386186389) (lf 1008892084880769052) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559225) (lf 1044942872669577284) (lf 12953559225) (lf 12953559225)) (node (lf 2105585) (lf 8560280145480326545468) (lf 2105585) (lf 2105585)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 105564055535660) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 8265123242996786741326) (lf 12416508041) (lf 12416508041)) (node (lf 50033618214931) (lf 8117459179931387346952) (lf 50033618214931) (lf 50033618214931)) (lf 14020088513050675216444)) (node (node (lf 702640716170477700) (lf 1080977173353726030) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852154901) (lf 1044912086343999500) (lf 7852154901) (lf 7852154901)) (node (lf 14832853149) (lf 7748461254658811691028) (lf 14832853149) (lf 14832853149)) (lf 3326211)) (node (node (lf 14429905047) (lf 8265123208911926280208) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 990896932791222314) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911047) (lf 7231952432688632627242) (lf 16040911047) (lf 16040911047)) (lf 3244363)) (node (node (lf 270359) (lf 8855364982673246896156) (lf 270359) (lf 270359)) (node (lf 1613957) (lf 1098989367538212938) (lf 1613957) (lf 1613957)) (lf 8389599349) (lf 837759150552727568))) (node (node (node (lf 4764803079) (lf 927837191689322542) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898341) (lf 9298239996915272777818) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443400341) (lf 1098955282677268492) (lf 16443400341) (lf 16443400341)) (lf 1056863)) (node (node (lf 1140973581) (lf 1080987068958376032) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 1004410478975811604) (lf 65424633159703) (lf 65424633159703)) (node (lf 778331) (lf 8560280123490093989908) (lf 778331) (lf 778331)) (lf 3440925)) (node (node (lf 101715094446217) (lf 864774695634173976) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389140541) (lf 1044957721042681906) (lf 8389140541) (lf 8389140541)) (node (lf 1925323) (lf 7231952437086679138354) (lf 1925323) (lf 1925323)) (lf 3490145)) (node (node (lf 1237135) (lf 1008908577555300396) (lf 1237135) (lf 1237135)) (node (lf 581641) (lf 6272523563778688778248) (lf 581641) (lf 581641)) (lf 16712130803) (lf 878287699444989976))) (node (node (node (lf 9731907719) (lf 1080971125167358006) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971407) (lf 1004403881100640264) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430036119) (lf 8117414146134136815628) (lf 14430036119) (lf 14430036119)) (lf 2023647)) (node (node (lf 10134659219) (lf 9297843639466133225488) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 122607492284452) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 1044932977064558628) (lf 1876131) (lf 1876131)) (lf 3375405)) (node (node (lf 12550627475) (lf 8265069170114444247064) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 1099000916973879352) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449731119) (lf 9002857885863061717048) (lf 7449731119) (lf 7449731119)) (lf 3424633)) (node (node (lf 10805813393) (lf 1135039055815114796) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 828737101985251336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712130793) (lf 1116982327987077144)))) (node (node (node (node (lf 1204359) (lf 1080953531236483100) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 8855365002464456196160) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 8560117987306438590472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980598971)) (node (node (lf 7453250302387237781643) (lf 1008913531800387648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177395601554) (lf 765688908842614796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 8560054943508725055508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018081)) (node (node (lf 702645114753925252) (lf 8855301925681393827856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 1004403883113906214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241477) (lf 1098989367538040868) (lf 15638241477) (lf 15638241477)) (lf 3375425)) (node (node (lf 103914654638221) (lf 8264925057125391384604) (lf 103914654638221) (lf 103914654638221)) (node (lf 17248559289) (lf 1099000917779185732) (lf 17248559289) (lf 17248559289)) (node (lf 7718199347) (lf 9002902928456405270596) (lf 7718199347) (lf 7718199347)) (lf 89619861889040))) (node (node (node (lf 2483200005) (lf 123156241842220) (lf 2483200005) (lf 2483200005)) (node (lf 1908873) (lf 9298167932724164952142) (lf 1908873) (lf 1908873)) (node (lf 14698602707) (lf 666609713080860684) (lf 14698602707) (lf 14698602707)) (lf 16980599005)) (node (node (lf 3154239495) (lf 1008923975214694486) (lf 3154239495) (lf 3154239495)) (node (lf 3825508373) (lf 1099000914021089292) (lf 3825508373) (lf 3825508373)) (node (lf 1843421) (lf 7231970434992514236436) (lf 1843421) (lf 1843421)) (lf 3260685)) (node (node (lf 84626873552489231146975240) (lf 9150593946049359642640) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362575931) (lf 1044957720505810986) (lf 4362575931) (lf 4362575931)) (node (lf 15503777959) (lf 7231970447087142141994) (lf 15503777959) (lf 15503777959)) (lf 3227987)) (node (node (lf 221199) (lf 8855419025868775440412) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 1044950569250971730) (lf 127008023109831) (lf 127008023109831)) (lf 16712114419) (lf 927848735286345744))) (node (node (node (lf 13355786375) (lf 1008913530592428078) (lf 13355786375) (lf 13355786375)) (node (lf 1351112876580225060) (lf 107764958093380) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 2007237) (lf 8117333081340843999244) (lf 2007237) (lf 2007237)) (lf 909407)) (node (node (lf 9731956877) (lf 1135030264486920288) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 945837291984273428) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 828755793682972708) (lf 1827035) (lf 1827035)) (lf 3408159)) (node (node (lf 12416458905) (lf 1116976278525018136) (lf 12416458905) (lf 12416458905)) (node (lf 4094009373) (lf 1004406083345154104) (lf 4094009373) (lf 4094009373)) (node (lf 15772246187) (lf 8117414167024857743410) (lf 15772246187) (lf 15772246187)) (lf 3195235)) (node (node (lf 8191210140627507527822) (lf 1080969471201902636) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7046995977) (lf 9002641686692668473352) (lf 7046995977) (lf 7046995977)) (lf 16577880279) (lf 819744752580083736))) (node (node (node (lf 10268844169) (lf 864793393975787578) (lf 10268844169) (lf 10268844169)) (node (lf 1974447) (lf 1004410478170505224) (lf 1974447) (lf 1974447)) (node (lf 1843415) (lf 9003056020057410568204) (lf 1843415) (lf 1843415)) (lf 9445859000902036996286)) (node (node (lf 14161207443) (lf 8043483056850111528976) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 122608163455012) (lf 8120639513) (lf 8120639513)) (node (lf 1892515) (lf 891813885987192868) (lf 1892515) (lf 1892515)) (lf 3408175)) (node (node (lf 14698373275) (lf 8265105198911463276568) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 1004411581171810364) (lf 516151) (lf 516151)) (node (lf 16175194287) (lf 8560181064089500958776) (lf 16175194287) (lf 16175194287)) (lf 3539321)) (node (node (lf 12953329817) (lf 8855301946572114755638) (lf 12953329817) (lf 12953329817)) (node (lf 14832722061) (lf 1044909887320260616) (lf 14832722061) (lf 14832722061)) (lf 141303956283577) (lf 1135014318682636312)))) (node (node (node (node (lf 1335435) (lf 1135014318951071772) (lf 1335435) (lf 1335435)) (node (lf 11745419399) (lf 8855446067257749012544) (lf 11745419399) (lf 11745419399)) (node (lf 7584096335) (lf 8117414143935113560072) (lf 7584096335) (lf 7584096335)) (lf 16846250171)) (node (node (lf 9887652990688889487364) (lf 1116999922857476160) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825623077) (lf 1004410478438940684) (lf 3825623077) (lf 3825623077)) (node (lf 68725718605853) (lf 7231925398996240449556) (lf 68725718605853) (lf 68725718605853)) (lf 17248821441)) (node (node (lf 5838921751) (lf 8043708236831480463376) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 1004423674323501094) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892455) (lf 6936741474914936373286) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 121508719730829) (lf 8264979100320919928860) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 1044957722384859206) (lf 614467) (lf 614467)) (lf 16443662515) (lf 734170311808974864))) (node (node (node (lf 10000343173) (lf 136352529055788) (lf 10000343173) (lf 10000343173)) (node (lf 58827831894059) (lf 8855419057754612645974) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569875) (lf 8559955859918876213260) (lf 14698569875) (lf 14698569875)) (lf 17249050845)) (node (node (lf 11745239183) (lf 1135024766928781398) (lf 11745239183) (lf 11745239183)) (node (lf 7852236837) (lf 860285395295158292) (lf 7852236837) (lf 7852236837)) (node (lf 15101304989) (lf 9002857866071852417044) (lf 15101304989) (lf 15101304989)) (lf 3178773)) (node (node (lf 10330428900450345598984) (lf 9298275985030361579536) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124077) (lf 860290894866645042) (lf 4094124077) (lf 4094124077)) (node (lf 16712016103) (lf 9002857878166480322602) (lf 16712016103) (lf 16712016103)) (lf 3490139)) (node (node (lf 1319063) (lf 837765192095219756) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 1044957723861254236) (lf 963883583311200390) (lf 963883583311200390)) (lf 16712114405) (lf 1008895936393117712))) (node (node (node (lf 13355901063) (lf 837769597188259894) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1004379691844468744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443285653) (lf 9002812825677532119052) (lf 16443285653) (lf 16443285653)) (lf 2105583)) (node (node (lf 10805715085) (lf 5756068777307456864272) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 1044916484390510612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 990885382684229668) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178789)) (node (node (lf 3959660571) (lf 8264961083723387158552) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 1004411580903374904) (lf 106115557187741) (lf 106115557187741)) (node (lf 16980517093) (lf 9002893911361545863218) (lf 16980517093) (lf 16980517093)) (lf 3457393)) (node (node (lf 6509830173) (lf 1080977167783411756) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 6789068426640514777096) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577650871) (lf 878307490654584856))) (node (node (node (lf 5033271307) (lf 981886984287633466) (lf 5033271307) (lf 5033271307)) (node (lf 1974465) (lf 990896930509520904) (lf 1974465) (lf 1974465)) (node (lf 15101255833) (lf 846758097832935444) (lf 15101255833) (lf 15101255833)) (lf 8658067521)) (node (node (lf 7748434236364146507923) (lf 819734300642869264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 108864469516324) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990851) (lf 1044936275599491108) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 51129237020685) (lf 8855446045267516456984) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 1098983325056270396) (lf 1564855) (lf 1564855)) (node (lf 16040911023) (lf 9002956965054864048184) (lf 16040911023) (lf 16040911023)) (lf 3391869)) (node (node (lf 15101075617) (lf 8265105215404137693238) (lf 15101075617) (lf 15101075617)) (node (lf 1810573) (lf 7231889363602151653384) (lf 1810573) (lf 1810573)) (lf 17249018041) (lf 819744752848519196))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927831143905607708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 8265006138411358617658) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 6936777487219280986120) (lf 113813078204559) (lf 113813078204559)) (lf 8389615675)) (node (node (lf 11476770955) (lf 1135009371618508858) (lf 11476770955) (lf 11476770955)) (node (lf 3691405331) (lf 1098983321566609416) (lf 3691405331) (lf 3691405331)) (node (lf 136354475983000) (lf 990873288056274964) (lf 136354475983000) (lf 136354475983000)) (lf 8657969217)) (node (node (lf 86321931657363) (lf 1080943082922672144) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711688377) (lf 127558314950692) (lf 16711688377) (lf 16711688377)) (node (lf 7047258181) (lf 1044938474622779428) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 85837127663781805736280084) (lf 864776894657429532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 990899676537126980) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974511) (lf 8560172059089269456956) (lf 1974511) (lf 1974511)) (lf 3359103))) (node (node (node (lf 1089541) (lf 102265520603180) (lf 1089541) (lf 1089541)) (node (lf 1515687) (lf 8855401038958056620110) (lf 1515687) (lf 1515687)) (node (lf 925713) (lf 9002893888271801679880) (lf 925713) (lf 925713)) (lf 14020102025499227619388)) (node (node (lf 9731940485) (lf 1008919577168183374) (lf 9731940485) (lf 9731940485)) (node (lf 7852236851) (lf 1004418175020449804) (lf 7852236851) (lf 7852236851)) (node (lf 123709890977949) (lf 7231952420594004721684) (lf 123709890977949) (lf 123709890977949)) (lf 3285391)) (node (node (lf 14429642899) (lf 8043744265628499492880) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 1004410480452206634) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577798375) (lf 7453286339975785627690) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 8117414155484147122316) (lf 9298023790048298139676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 990902975072010314) (lf 1728707) (lf 1728707)) (lf 16309182643) (lf 783715955024183312))) (node (node (node (lf 882786900221427845) (lf 837765199141748782) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053937981793255562) (lf 8855446081551400173658) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2007251) (lf 882782497342259212) (lf 2007251) (lf 2007251)) (lf 9445872513900345000124)) (node (node (lf 13892706439) (lf 1135026963804553306) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 1004406080929234964) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 9002902902068126203924) (lf 16980353181) (lf 16980353181)) (lf 3490073)) (node (node (lf 12416393367) (lf 8855139800492854706200) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860061) (lf 1004411580500721714) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181262891) (lf 8560280135584721895466) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 1269903) (lf 1080963973643681836) (lf 1269903) (lf 1269903)) (node (lf 7047012421) (lf 1099005867393450088) (lf 7047012421) (lf 7047012421)) (lf 8121147447) (lf 1116999919636250640))) (node (node (node (lf 1677795333) (lf 1008906383028650038) (lf 1677795333) (lf 1677795333)) (node (lf 11745419407) (lf 1004393985495842824) (lf 11745419407) (lf 11745419407)) (node (lf 14430134471) (lf 8560117989505461846028) (lf 14430134471) (lf 14430134471)) (lf 2056415)) (node (node (lf 5570207763) (lf 8264825971336519286800) (lf 5570207763) (lf 5570207763)) (node (lf 3825655833) (lf 105014500835364) (lf 3825655833) (lf 3825655833)) (node (lf 1925349) (lf 882803388063301668) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 10537361547) (lf 9150449835259330035736) (lf 10537361547) (lf 10537361547)) (node (lf 138551351550138) (lf 1044936275599810616) (lf 138551351550138) (lf 138551351550138)) (node (lf 1957999) (lf 7305757431078695960632) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 6509830161) (lf 1080987063388209196) (lf 6509830161) (lf 6509830161)) (node (lf 13893197963) (lf 9002677715489687502856) (lf 13893197963) (lf 13893197963)) (lf 136905775554793) (lf 1008895936929988632)))) (node (node (node (node (lf 1335429) (lf 1008895937198424092) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 8265105217603160948794) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 999912930287337614) (lf 6936804508817045258248) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980599027)) (node (node (lf 11476885643) (lf 981890282822516800) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 105012755988492) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 6789167512429386874900) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050849)) (node (node (lf 10537345173) (lf 7600923328666862616592) (lf 10537345173) (lf 10537345173)) (node (lf 1531963) (lf 860285396503117862) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 1098986069003108388) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 103914386186381) (lf 1080949679992438812) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559201) (lf 1044957722250641476) (lf 12953559201) (lf 12953559201)) (node (lf 17248952553) (lf 9003002003250161090620) (lf 17248952553) (lf 17248952553)) (lf 3473791))) (node (node (node (lf 1409392645) (lf 107215269134380) (lf 1409392645) (lf 1409392645)) (node (lf 15637733513) (lf 8855419053356566134862) (lf 15637733513) (lf 15637733513)) (node (lf 12470512453668972421186) (lf 8560181037701221892104) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 14020102025498824769596)) (node (node (lf 1171471) (lf 1117005970372755534) (lf 1171471) (lf 1171471)) (node (lf 4094107685) (lf 1044957718492545036) (lf 4094107685) (lf 4094107685)) (node (lf 16980353243) (lf 8117396136133673811988) (lf 16980353243) (lf 16980353243)) (lf 3211529)) (node (node (lf 7896026202252887867526) (lf 9150566924451595370512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 1004423674591936554) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911015) (lf 7453313361573549899818) (lf 16040911015) (lf 16040911015)) (lf 3260747)) (node (node (lf 270351) (lf 8043744272225569259548) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1099000918181838922) (lf 1630279) (lf 1630279)) (lf 8121131109) (lf 864780748316999696))) (node (node (node (lf 4765048839) (lf 963865988708352046) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 9150666047623862812768) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810629) (lf 6936723446222775697420) (lf 1810629) (lf 1810629)) (lf 1007735)) (node (node (lf 1140973577) (lf 1117015863829921888) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 1004411578487455764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 9003001981259928535060) (lf 778327) (lf 778327)) (lf 3490077)) (node (node (lf 10268876937) (lf 981868287690637336) (lf 10268876937) (lf 10268876937)) (node (lf 35738221912093) (lf 1098983324385181746) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925291) (lf 8560118010396182773810) (lf 1925291) (lf 1925291)) (lf 3514795)) (node (node (lf 1826967) (lf 1080966172666970156) (lf 1826967) (lf 1826967)) (node (lf 7047012361) (lf 6789032397843495747592) (lf 7047012361) (lf 7047012361)) (lf 16712130791) (lf 89620398571544))) (node (node (node (lf 10268778631) (lf 1116992774085738550) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959233624260750) (lf 860290892048072712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650839) (lf 8560136003903971360780) (lf 16577650839) (lf 16577650839)) (lf 2023615)) (node (node (lf 10403094675) (lf 702640709660016656) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 105015708942372) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 1098976173398310948) (lf 1925351) (lf 1925351)) (lf 3391789)) (node (node (lf 14698111123) (lf 8855364980474223640600) (lf 14698111123) (lf 14698111123)) (node (lf 138551351550108) (lf 882810542942093372) (lf 138551351550108) (lf 138551351550108)) (node (lf 16175194347) (lf 7305793459875714990136) (lf 16175194347) (lf 16175194347)) (lf 3449251)) (node (node (lf 12953329821) (lf 8265105211006091182126) (lf 12953329821) (lf 12953329821)) (node (lf 14832722117) (lf 846751500763168776) (lf 14832722117) (lf 14832722117)) (lf 16712130745) (lf 1116999920173121560)))) (node (node (node (node (lf 1335431) (lf 1080949679992627228) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 8043744292016778559552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 794703) (lf 9002839845076273135624) (lf 794703) (lf 794703)) (lf 16846315739)) (node (node (lf 1155085) (lf 1080969474624847936) (lf 1155085) (lf 1155085)) (node (lf 1089973376418857106) (lf 1004403881369075724) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 9002776801278559600660) (lf 1810525) (lf 1810525)) (lf 17249018049)) (node (node (lf 1237015) (lf 9150449830861283524624) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1004406082137194534) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2007269) (lf 1098993765584617508) (lf 2007269) (lf 2007269)) (lf 3408193)) (node (node (lf 121506840682637) (lf 8264961085922410414108) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 1004423676470984774) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577896691) (lf 9003056050843736145988) (lf 16577896691) (lf 16577896691)) (lf 89620667195420))) (node (node (node (lf 4630683653) (lf 123158389325868) (lf 4630683653) (lf 4630683653)) (node (lf 127555698213000) (lf 9150666037728258162766) (lf 127555698213000) (lf 127555698213000)) (node (lf 16309215443) (lf 6789068428839538032652) (lf 16309215443) (lf 16309215443)) (lf 16980598973)) (node (node (lf 5301985295) (lf 1008923977362178134) (lf 5301985295) (lf 5301985295)) (node (lf 7852204069) (lf 105013292859412) (lf 7852204069) (lf 7852204069)) (node (lf 16980386013) (lf 7305757411287486660628) (lf 16980386013) (lf 16980386013)) (lf 3293453)) (node (node (lf 10330320810210796666888) (lf 9298167898639304491024) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026797) (lf 1098983323848310826) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076870068535266164902) (lf 7453331375972059414570) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277139)) (node (node (lf 778263) (lf 8855446047466539712540) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 1044957723190165586) (lf 118211393151111) (lf 118211393151111)) (lf 16980549875) (lf 963877532305375248))) (node (node (node (lf 11208351879) (lf 1080959579020197934) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876580225036) (lf 127558314950719) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1613973) (lf 8560054939110678544396) (lf 1613973) (lf 1613973)) (lf 115457138689183988937637950)) (node (node (lf 9731956873) (lf 1117024659922944112) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 1004418175557320724) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 846770192460890148) (lf 1827031) (lf 1827031)) (lf 3440927)) (node (node (lf 12416393353) (lf 1134990677302935576) (lf 12416393353) (lf 12416393353)) (node (lf 8389107757) (lf 882810542673657912) (lf 8389107757) (lf 8389107757)) (node (lf 16980517099) (lf 8560136024794692288562) (lf 16980517099) (lf 16980517099)) (lf 3309923)) (node (node (lf 2214830105) (lf 1116998268757737516) (lf 2214830105) (lf 2214830105)) (node (lf 860169) (lf 666607514057605128) (lf 860169) (lf 860169)) (lf 16577880247) (lf 878301993096364056))) (node (node (node (lf 684626317392527492) (lf 878307492936286266) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12953444497) (lf 1004411577682149384) (lf 12953444497) (lf 12953444497)) (node (lf 2040023) (lf 765693303332306964) (lf 2040023) (lf 2040023)) (lf 8658067577)) (node (node (lf 12013756563) (lf 8264843985735028801552) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 107764957872164) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 909828284765110308) (lf 1990891) (lf 1990891)) (lf 3457327)) (node (node (lf 8043618171440365453450) (lf 8265123213309972791320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 1004423675799896124) (lf 516143) (lf 516143)) (node (lf 16040943823) (lf 9002902921859335503928) (lf 16040943823) (lf 16040943823)) (lf 3187075)) (node (node (lf 15100813465) (lf 9150449851752004452406) (lf 15100813465) (lf 15100813465)) (node (lf 1663117) (lf 1098953083654012936) (lf 1663117) (lf 1663117)) (lf 16712114409) (lf 89620667007004)))) (node (node (node (node (lf 1597579) (lf 95668450738220) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 9150593972437638709312) (lf 15503581351) (lf 15503581351)) (node (lf 6510206993) (lf 8560136001704948105224) (lf 6510206993) (lf 6510206993)) (lf 16846119099)) (node (node (lf 9887652997285959254020) (lf 1135012670153392192) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825623061) (lf 891817738975625228) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057693) (lf 7305712375291212873748) (lf 68725987057693) (lf 68725987057693)) (lf 9482761497348356702400)) (node (node (lf 10268893331) (lf 8265069165716397735952) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 1098983323579875366) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274567) (lf 6789203551122010554406) (lf 7047274567) (lf 7047274567)) (lf 3522881)) (node (node (lf 6936696433977169445004) (lf 8855274910680699322396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 1098987173548294214) (lf 680003) (lf 680003)) (lf 16577880275) (lf 878285499884830736))) (node (node (node (lf 13221568645) (lf 138549404860460) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 9150566962934502342742) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605092909203) (lf 9002677717688710758412) (lf 133605092909203) (lf 133605092909203)) (lf 17249050813)) (node (node (lf 13892722831) (lf 1008926174237950042) (lf 13892722831) (lf 13892722831)) (node (lf 7852236821) (lf 1004400583371014164) (lf 7852236821) (lf 7852236821)) (node (lf 139103322218653) (lf 7305793440084505690132) (lf 139103322218653) (lf 139103322218653)) (lf 3326229)) (node (node (lf 10330428900450345582600) (lf 702645107706527768) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094124061) (lf 846774592856358962) (lf 4094124061) (lf 4094124061)) (node (lf 16712016101) (lf 7453367404769078444074) (lf 16712016101) (lf 16712016101)) (lf 3178845)) (node (node (lf 1319055) (lf 1008901980485435436) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 1098999263142862940) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16980549861) (lf 1008913528579162128))) (node (node (node (lf 13356032135) (lf 878304194132918326) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 860268901815189512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098999269451923604) (lf 6936804511016068513804) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2105567)) (node (node (lf 10805715081) (lf 684626311150501904) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 1044957719029415956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 1044928579017981988) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195173)) (node (node (lf 6107144219) (lf 8855256894083166552088) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 1004413779926663224) (lf 139101174472891) (lf 139101174472891)) (node (lf 1974501) (lf 9002902918560800620594) (lf 1974501) (lf 1974501)) (lf 3482023)) (node (node (lf 2214797329) (lf 1008923970718318636) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 6936642379230459625480) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 9150697582724241866934) (lf 927848735823216664))) (node (node (node (lf 2885902347) (lf 1008908582051905594) (lf 2885902347) (lf 2885902347)) (node (lf 1974417) (lf 1004423672310235144) (lf 1974417) (lf 1974417)) (node (lf 2040033) (lf 882786895388770324) (lf 2040033) (lf 2040033)) (lf 8658034801)) (node (node (lf 1220629) (lf 864770297587662864) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 122608834625572) (lf 12416639129) (lf 12416639129)) (node (lf 1990819) (lf 1098979471933243428) (lf 1990819) (lf 1990819)) (lf 3408183)) (node (node (lf 51131384569877) (lf 9150593950447406153752) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 1099000917242314812) (lf 1564847) (lf 1564847)) (node (lf 16040714415) (lf 9003002001051137835064) (lf 16040714415) (lf 16040714415)) (lf 3416479)) (node (node (lf 8265006124671490523280) (lf 8265123229802647207990) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120959836651660) (lf 7453250292487068925960) (lf 120959836651660) (lf 120959836651660)) (lf 16712016057) (lf 878301993364799516))))) (node (node (node (node (node (lf 1106053) (lf 981870486713819164) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 8855301948771138011194) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 7231925392399170682888) (lf 131405532717199) (lf 131405532717199)) (lf 8255332411)) (node (node (lf 13624254603) (lf 927847087293972544) (lf 13624254603) (lf 13624254603)) (node (lf 3959840787) (lf 1098953083654496264) (lf 3959840787) (lf 3959840787)) (node (lf 51133398278219) (lf 1044916484390027284) (lf 51133398278219) (lf 51133398278219)) (lf 8657838145)) (node (node (lf 10268876947) (lf 7084369458605781860368) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184537) (lf 134153237332004) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047258149) (lf 1098981670956531748) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 85837127663781805736280076) (lf 927827290380140572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 1004423676336767044) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194345) (lf 9002893916859104002108) (lf 16175194345) (lf 16175194345)) (lf 3383707))) (node (node (node (lf 872488965) (lf 102259078152236) (lf 872488965) (lf 872488965)) (node (lf 1368201) (lf 9150548944137946316878) (lf 1368201) (lf 1368201)) (node (lf 7584096273) (lf 7453376393276635529224) (lf 7584096273) (lf 7584096273)) (lf 114852675792889672658288700)) (node (node (lf 10537279629) (lf 1008919579315667022) (lf 10537279629) (lf 10537279629)) (node (lf 3422855189) (lf 1004423672578670604) (lf 3422855189) (lf 3422855189)) (node (lf 1810651) (lf 7305739396888977145876) (lf 1810651) (lf 1810651)) (lf 3293443)) (node (node (lf 12282159239) (lf 8265105194513416765456) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 891817740988891178) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257863) (lf 9002812842170206535722) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 8117414157133615890572) (lf 8043708243428550230044) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459221259480481796) (lf 1004423676739420234) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9224480056519836713138) (lf 819744752043212816))) (node (node (node (lf 1105927) (lf 864786796906020910) (lf 1105927) (lf 1105927)) (node (lf 1053944578863022218) (lf 9150593986731289870426) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728661) (lf 990868890009763852) (lf 1728661) (lf 1728661)) (lf 1056891)) (node (node (lf 13892968591) (lf 1135026965952036954) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 882810540257738772) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 9002920916466635718676) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 88520954912905) (lf 9297861658262689251352) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362575917) (lf 1004423675128807474) (lf 4362575917) (lf 4362575917)) (node (lf 1958123) (lf 9003056036550084984874) (lf 1958123) (lf 1958123)) (lf 3408225)) (node (node (lf 1564827) (lf 1116992771199516716) (lf 1564827) (lf 1564827)) (node (lf 4765294601) (lf 5460866824533992112136) (lf 4765294601) (lf 4765294601)) (lf 7986896951) (lf 1134996725959720976))) (node (node (node (lf 1677860873) (lf 1008913531129298998) (lf 1677860873) (lf 1677860873)) (node (lf 16040452263) (lf 860280996443275272) (lf 16040452263) (lf 16040452263)) (node (lf 14430134423) (lf 9002839847275296391180) (lf 14430134423) (lf 14430134423)) (lf 2056383)) (node (node (lf 5570256915) (lf 8855121781696298680336) (lf 5570256915) (lf 5570256915)) (node (lf 8120639543) (lf 122606686879780) (lf 8120639543) (lf 8120639543)) (node (lf 1990885) (lf 891810587452260388) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 12550643867) (lf 9298023787849274884120) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730652) (lf 1044957721445335096) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7584211023) (lf 8117414170323392626744) (lf 7584211023) (lf 7584211023)) (lf 3375481)) (node (node (lf 6510092321) (lf 1117015860944044076) (lf 6510092321) (lf 6510092321)) (node (lf 15772377291) (lf 765686706262540296) (lf 15772377291) (lf 15772377291)) (lf 16712130805) (lf 1008913529116033048)))) (node (node (node (node (lf 1597573) (lf 1008913529384468508) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 7896134310629814681664) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 7231952413996934955016) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16980599019)) (node (node (lf 13624369291) (lf 981891934036115520) (lf 13624369291) (lf 13624369291)) (node (lf 837769598262853778) (lf 122604942032908) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 6936741465019331723284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050817)) (node (node (lf 10268876933) (lf 8043645186436697161744) (lf 10268876933) (lf 10268876933)) (node (lf 33539064487979) (lf 1004400584578973734) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908965) (lf 1044943972181000228) (lf 1908965) (lf 1908965)) (lf 3522875)) (node (node (lf 88521223348365) (lf 1116978477548273692) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559293) (lf 1098986074036666436) (lf 17248559293) (lf 17248559293)) (node (lf 1990771) (lf 9003056046445689634876) (lf 1990771) (lf 1990771)) (lf 3506559))) (node (node (node (lf 2483134469) (lf 117658683621420) (lf 2483134469) (lf 2483134469)) (node (lf 1515657) (lf 8855446074954330406990) (lf 1515657) (lf 1515657)) (node (lf 12470404365078690807826) (lf 9002902895471056437256) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16980599029)) (node (node (lf 3154255887) (lf 1135020366734786638) (lf 3154255887) (lf 3154255887)) (node (lf 4094107669) (lf 1098983321835044876) (lf 4094107669) (lf 4094107669)) (node (lf 14832853149) (lf 8560117993903508357140) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 1253401) (lf 9298140877041540218896) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1044940128319766570) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 8560118005998136262698) (lf 16577781959) (lf 16577781959)) (lf 3293515)) (node (node (lf 778273) (lf 8855401011470265925660) (lf 778273) (lf 778273)) (node (lf 5839118407) (lf 990907373118521426) (lf 5839118407) (lf 5839118407)) (lf 13724936103172250681444) (lf 878307490117713936))) (node (node (node (lf 9597689991) (lf 981880387217866798) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898317) (lf 9298240000213807661152) (lf 33538124898317) (lf 33538124898317)) (node (lf 2007261) (lf 6936741460621285212172) (lf 2007261) (lf 2007261)) (lf 1007727)) (node (node (lf 1140957193) (lf 1117015865977405536) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 909808494965243924) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 9003056024455457079316) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 12416393365) (lf 1008889885857513496) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311917) (lf 1099000916571226162) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943787) (lf 9002839868166017318962) (lf 16040943787) (lf 16040943787)) (lf 3539297)) (node (node (lf 1564815) (lf 1135009369000722476) (lf 1564815) (lf 1564815)) (node (lf 860229) (lf 6936606350433440595976) (lf 860229) (lf 860229)) (lf 16712130775) (lf 107212584615960))) (node (node (node (lf 9731907717) (lf 1135007172595253302) (lf 9731907717) (lf 9731907717)) (node (lf 1581231) (lf 882810539452432392) (lf 1581231) (lf 1581231)) (node (lf 135804116066455) (lf 9002857861673805905932) (lf 135804116066455) (lf 135804116066455)) (lf 1958111)) (node (node (lf 12013707411) (lf 7084252365015470014480) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 122607894986788) (lf 4362543129) (lf 4362543129)) (node (lf 1990887) (lf 846777889042399268) (lf 1990887) (lf 1990887)) (lf 3457325)) (node (node (lf 12550627467) (lf 9298086838244058185752) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 1004410481660166204) (lf 532543) (lf 532543)) (node (lf 16175194343) (lf 8560172056890246201400) (lf 16175194343) (lf 16175194343)) (lf 3473785)) (node (node (lf 15100813469) (lf 9150593962542034059310) (lf 15100813469) (lf 15100813469)) (node (lf 1663173) (lf 882780298319003656) (lf 1663173) (lf 1663173)) (lf 141303956283625) (lf 1134990677302861848)))) (node (node (node (node (lf 1597575) (lf 1116999920441557020) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 8265123235300205346880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 925775) (lf 7231970428395444469768) (lf 925775) (lf 925775)) (lf 16846315707)) (node (node (lf 24740957921293) (lf 1080971125838446656) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 882810539720867852) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 6789203541226405904404) (lf 68725987057755) (lf 68725987057755)) (lf 17248952545)) (node (node (lf 3691192343) (lf 9298023783451228373008) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 1004410480183771174) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876165) (lf 1098999263142838308) (lf 1876165) (lf 1876165)) (lf 3440961)) (node (node (lf 103914386137229) (lf 8855256896282189807644) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 1044943978019749958) (lf 565315) (lf 565315)) (node (lf 16846332147) (lf 9003056051943247773766) (lf 16846332147) (lf 16846332147)) (lf 10939293740))) (node (node (node (lf 4630814725) (lf 131952334995500) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 9298239990318203011150) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134419) (lf 6936642381429482881036) (lf 14430134419) (lf 14430134419)) (lf 17249050869)) (node (node (lf 9731956875) (lf 1080981571400237142) (lf 9731956875) (lf 9731956875)) (node (lf 7852204053) (lf 122605478903828) (lf 7852204053) (lf 7852204053)) (node (lf 15101304989) (lf 7453331363877431509012) (lf 15101304989) (lf 15101304989)) (lf 3326221)) (node (node (lf 10330428900450345598996) (lf 9150666003643397701648) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 860288695843356722) (lf 35738222026781) (lf 35738222026781)) (node (lf 1908841) (lf 8117414162626811232298) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 86441664369572614215221262) (lf 9150593952646429409308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 1098993765584724050) (lf 127007486173319) (lf 127007486173319)) (lf 139104933028069) (lf 981874338628845584))) (node (node (node (lf 13355835527) (lf 1116988376039227438) (lf 13355835527) (lf 13355835527)) (node (lf 1351112876580175884) (lf 127556167467103) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 2007189) (lf 6789203536828359393292) (lf 2007189) (lf 2007189)) (lf 2105595)) (node (node (lf 88520417976457) (lf 1117024662070427760) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 1004423673115541524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 882798990016725028) (lf 1827023) (lf 1827023)) (lf 3490079)) (node (node (lf 6789122479188201341064) (lf 8264925054926368129048) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107741) (lf 882806688410271800) (lf 8389107741) (lf 8389107741)) (node (lf 1974507) (lf 9002857882564526833714) (lf 1974507) (lf 1974507)) (lf 3342691)) (node (node (lf 2214830097) (lf 1135012667535654956) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 6272559592575707807752) (lf 1663051) (lf 1663051)) (lf 16577781975) (lf 837759151089598488))) (node (node (node (lf 1138699) (lf 927843788759089210) (lf 1138699) (lf 1138699)) (node (lf 16174669969) (lf 1004413776705437704) (lf 16174669969) (lf 16174669969)) (node (lf 1761433) (lf 801722100888141844) (lf 1761433) (lf 1761433)) (lf 8658067569)) (node (node (lf 14161240211) (lf 9150287701274697891856) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 107758515421220) (lf 12953526455) (lf 12953526455)) (node (lf 1925315) (lf 945857082320945188) (lf 1925315) (lf 1925315)) (lf 3391797)) (node (node (lf 1286173) (lf 8855419023669752184856) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 1044940129527726140) (lf 1581247) (lf 1581247)) (node (lf 16040943791) (lf 8560199078488010473528) (lf 16040943791) (lf 16040943791)) (lf 3219847)) (node (node (lf 12953329809) (lf 8265069186607118663734) (lf 12953329809) (lf 12953329809)) (node (lf 1810629) (lf 6789167505832317108232) (lf 1810629) (lf 1810629)) (lf 16712114361) (lf 107212853051420)))) (node (node (node (node (lf 1335443) (lf 100066497314860) (lf 1335443) (lf 1335443)) (node (lf 12282290311) (lf 9150666030031676768320) (lf 12282290311) (lf 12282290311)) (node (lf 7583948817) (lf 9002857859474782650376) (lf 7583948817) (lf 7583948817)) (lf 9298289549712696230074)) (node (node (lf 86321394720907) (lf 1135014321366990912) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852204083) (lf 1004411577950584844) (lf 7852204083) (lf 7852204083)) (node (lf 1567305453124927516) (lf 8560090972305744085012) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3162371)) (node (node (lf 10268893319) (lf 8855364976076177129488) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393259) (lf 1099000915765919782) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274535) (lf 6936777503711955402790) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 9297996768450533867548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1098987168514957382) (lf 1614019) (lf 1614019)) (lf 16577880243) (lf 734172510832263184))) (node (node (node (lf 10000375941) (lf 138551552344108) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649227) (lf 9298140915524447191126) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 801717702841630732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980549853)) (node (node (lf 11745222795) (lf 1008926176385433690) (lf 11745222795) (lf 11745222795)) (node (lf 7852040213) (lf 860288693830090772) (lf 7852040213) (lf 7852040213)) (node (lf 2072797) (lf 8560172037099036901396) (lf 2072797) (lf 2072797)) (lf 3375385)) (node (node (lf 84122774184073) (lf 7084252369413516525592) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107771) (lf 882810542271004722) (lf 8389107771) (lf 8389107771)) (node (lf 16712081641) (lf 8560172049193664806954) (lf 16712081641) (lf 16712081641)) (lf 3244381)) (node (node (lf 1564833) (lf 837769590141796396) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 1099000919389798492) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135043461982863588) (lf 1080953530431176720))) (node (node (node (lf 7305658333200028598407) (lf 864791194952532022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 1004384089891045384) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 7231952416195958210572) (lf 1761367) (lf 1761367)) (lf 2105535)) (node (node (lf 720655664502898824) (lf 6715299469142098378768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 1098983322371915796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 1098971775351734308) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 3959644179) (lf 9150404799263056248856) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021021) (lf 1004418177973239864) (lf 139100906021021) (lf 139100906021021)) (node (lf 2072817) (lf 9003001997752602951730) (lf 2072817) (lf 2072817)) (lf 3539313)) (node (node (lf 4362346521) (lf 1080981565829988396) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 7231790284410349322248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2039929) (lf 963859940656201752))) (node (node (node (lf 5033517067) (lf 1008913531397734458) (lf 5033517067) (lf 5033517067)) (node (lf 131954281660560) (lf 1044940126038065160) (lf 131954281660560) (lf 131954281660560)) (node (lf 1843353) (lf 891794094777729044) (lf 1843353) (lf 1843353)) (lf 8658034785)) (node (node (lf 1677893651) (lf 927820693310373904) (lf 1677893651) (lf 1677893651)) (node (lf 16711622839) (lf 115455096930340) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 882808885621522468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567)) (node (node (lf 51131384569869) (lf 9298167903037351002136) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 891820484734795844) (lf 1581121) (lf 1581121)) (node (lf 8855513644349823500462) (lf 9003056044246666379320) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3441021)) (node (node (lf 1335331) (lf 8855446061760190873654) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 8117333079141820743688) (lf 1695823) (lf 1695823)) (lf 9445854497302812360888) (lf 837759151358033948))))))
set_option maxRecDepth 524288 in
private def p23466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36a412b86ef0e3137b63438da89bd31b240c34de5817a38526e7c61109211d7e38e875e9b8f07e426e4db383f2366625a84dc8d83183c360495f83de13723c8c6c50e351e3e35287228f1b1d843a3478b811202446da4787809e01440e9477d836e1d5a3bdc1190ed91dd607c85a50529094e376825281db00fc076476d8992371a3b2c1d712bd1d7603f8db284bb0dd412e474d89a237a23a1c2071bd91cee1b78de48dbb00e46e743898d121b7212dc36f071108f61ba825a840b081411e43df87360f7a10bc203042d0856101821487b70e6c1ed471f86de36621c2c36f07090e0e1b7838287030dbc1c0442d873a10b2217c39d085d122626584888dab1c7c36a471d8e3e1c72387c71f0e1d1c0e38f8702836f1d340db46cd8e9a1b32388c74d0e751ae63a686b88d8b1d3436240058e220012370c7110dc11ade38886b68d4f1d0c35346b58e861ad23adc75d0eb51bd63ae86f48ddf1d7437746f98eda1be239cc76d0e711d863be877a8e0f1df438346f78efa1bda376c77d0dd91d4e3c387528d571e1c35547378f0e1cda382c7870e091bee3c386fa8eb31d643b047418eb21d0239fc7650e7d1cae3b2872a8d631d9435847518eea1d4234fc7750d3d1cc63ba87308cab1e3432a47898f2219523c2c7890ca91d5e3c786548eab1e2c32a47538f0a1952270c75309c11d463a884e08db31d5c27046d78eaa13820dbc6d7036d1b5636c81b68da31b540db46ab8da206da002c6ab00091a9e35380048d471a8c00246a18d42001234fc69f00090c4e1b88312862b0dc418a4461899a1182231c4cd08c50f661cd83d887bb0e6c1ee4431873a10c226dc4c909b5098610482609c23079c7084c1b86f2306a6ddc4d31b7537f61bb8dfc9bff0de46ff47778d0e1dda392c5450e49376e2d28dda9b970e5c6e54dc98416372230dc3710c3536be2588dae84db0df4136441389ae104a120c20904810916104824484870824121448b89a6122a1f5c3a307d527d610589f4881b135c206440b89ae102a208c4d708210b661bd82d885bb0dec16e42df86f60b7a197c379065d0ca61bc8328864f0de41934223840e088a123c209048d0a3e105828e8527082c149443f874a10fa1dfc3a1077d11c626a847085af0dec16b42db86f60b6a14bc20b052d0a461058290852b082c14a4249841209221e0c3a107810ef61d083bc87730e841dc43bb87420eea1cac377072938562b88dac8927134c249448f89a6123a246c4d309191246269849089bb134426e40c38742030a6fbc2091bed069e10581a6828f0dec0a34e138a2216fa361c76d0d851b4e36981b68dff1db437f426184c2022412245318a6214a42ff40c380ba14cc1e040bf818602fc0114e1189921a1c26d4e0f8c2212c43224e0d82b60612367c71f0d9d38260f38e089c1707c40ab4c1b8c260ca25f0c37b02420b5a3b5c76d0ed52f4660d8bd102fa05fc5e34bd197c205e45e84c1b97ba2f3c0bd8c1a9c13132434384db1baa36a2195c3790655381e0dc81c302ad38160e081cd02ad380670081e903860682701c5310a5a19ca700c1e902ad37fe309832a9bfb1a3c1ca425d815e0972196c379065937ee1bc8613065937e60b381a29bef154c04882469beb19d42d586268aef15ec2bb84fe9b670e6c2a28db30e4b081403f823c8b1b1d0c39245878b1a161c3394df38a2a19042df4df18e4e1af638886bc9bdf13b4277861e9bdb143c294860c9bd70ddc34d81fb072937a634d84dc9bcf15a41ba80af04b50e1e33c836f03ce0d3c1c34de58cf60e126f1c60d0d1219ca6f0c3a109ae13541e04ddf83e2377605e80de9bb703e421f42cd86e60b323bbc36f0eed376638986f18f0e1bc26ebc1bf039e037a364c7470c1f1df4364460d8c1e183427f440f89ae031c2074dd58e361d2e3a6874a8eef079c1c4461b8c160584189456d86f2186c2b686728dbb16e432241a78b4a03e414941a5834a06e40d346ad8dba1ddc3564dd38e6e1e1c35f4dd1819e026a1d3c397074d373e0c980d701551aa639286a91b9b1b7c10641478bb604ac16d413f828e04fc0e94dcb8a1200d41d34dc98b46187414a4dc783b606dc26d86d10f0e1d126e2c39d0b22039421847298e521dd43574dc38232170c6e0c13b1b7f178c6dec6c50e9a1dc26ddc611091d36e62f585f90ce503b6089801901d6036c05540eb81da03ac0e9440f8afa103a6dbc4d70afa104a6d3c20b1b4d36d626b840e8e6b1dd439446e78eea1b9a352c6a50e6936ce1ed86e98e5e1ba2372c7770dc91cbe354872e9b63053c08946e38eea1b8a091c1250252008a08fc1270246008a08ec11f023a008a6d7c61102d2123a6d6c4d307c2103a6d5c7050f0e1de26d4c36f070d27d6077829292cb01ac037802292bf025c068495992be259417982e712b125964af89f505ca25924afc2f105c60bbc4af4da781de166c1494da58376070c0d14da3837a07140d142cf859e0c2a106c2010419368610384ef051a088a6cfcda11b46367a637cc5918860aa46374da39b46341c14d8d569b4336841588299055a33b26d1c29f056a338a6cfcd9f1b43368415282bb19c1368667e82a11a9d367e6778d49055235aa6cec2ef05e21fb26cdc05500b2074a013cd9b1b3a009c0158c329b3b366c5ea802f178d366e014802d00662f226ccc1e70709) (q (ReplayFast.packedGroup 6 0x2cdc1fc8a5894cf0df41bb827e94b32cdc1fb8a591e5a2bec5cb850715720de41be8377044e375c77e8a6704fe157c10686df0d6a2a745868f131e5e2c340678a7b02fe29b2533cb9715723c8459383cd14cd296659b8afb15723c843338671039e197c0df81c706fa0ddc77e8a5900c23cac799824d164e0fdc1f784dd09222cac2088dd7165209fc06784010abe246c48e849712453cce52c8061153b2ae45cb8f2115393cae1fc8b3694b33cac1fc8a589e572ae477e8afb049a3caa793ca97049a2c8a59bcab91e4e2cda796cafb157200dc017802b14b20fe47964a599572089c52c4b979572089c7938a7f1e4e2ae479083cb172d2a7652c83cd15392bee7938ab91e422c0c1e48afa9e3b0ad415f8abe91f70ba447d4f078bea15025c1c07900f62c8c7948b8293830bb417a89c09dfb0de41bd837d04863c741204b9d973a141c2828af4973b2e242868b028da31bfc3684b779b7a04da5b8c4f50b7d2cde1bc83771e662cdc57a8b3f1e6a0a845c78efd16d92cde7908b3716060f1457d4b438c823c1a59bcb3716860a845ce8b771e0e3c845b84b779e4219045b8cb77078a2dc25cecf21173a0f145e04b439e663c845a183c516912cde79982a9056a089459b4f3595ea0aa459f4f3386f20dec1be8291051e13bc00982229e630de41bd8b8f15ca2cfa5a1c37906f62d0c5728b9c9e5f01e404d4f2d844e29ba36cc6d90dc20832795c22714cd3ca61bc837d0aa602441244f2784522ae21edc54507b51ab6356820c9e4b133c05a81b69e47142c5e04f2186f60df478fc53300ba088a78ec4ed0022088a78dc4651e33014c1df4f1780fe15141ee4f1580f60272789c17706d13c461a289c89e1f0de41bd80f90b4a0a5a786ca1f05da27ca782c37906fa3c1277fc9d505d2271a58ec37906fa3982588c19706c52b962cd829095732ae45724b0d80f2027255cceff161a0a9c55c829b16220aa458e8f0b86f60ddc0a78f098bee0c2a783c37906ee0d92782c08504813c0e32f866d08a617fa780c527077d3bfe1bc837b05223a8c2cd8ab9057e2c7277ec64106c93bee1a5873a9df30dc43028752924f249c21184151231249e4938419144510f621e84709cd7168c7354ef78c0a18a277ac6971b8d3bce2da85bd0aed3bc62e1811908c53bbe05381eb03453bb60b9861d091d1e3633c878c9dd702dc05c80229dd307d46cc474d83f61d32773c5d905bd399e1ac82371ccd3b9637f87089dc71c1c3c24ee18dc21b6276fc44508e13b262108ec89357108420a89aa9bd3076c0ae84991bd2136a380c1db0e013b7609584709db7125c4a34ed983c204ea76bc5c30bc13b5607b80f303a5119e233845c9da7068c6fc8165048d3b460ef834b0cf60bbc1c24a3586f2059c0e9493782ce0cb2490c9210832109451a4921926e105c4904ecf8026005400b801103d6029c4b280b901bd11860338e74885307141d6840508c210a42464e538982394c0b180229d9b08dc7604e81848a15d47404ecb882e28c2764c41514693b1e2be80c70821389e0608e269d3b046c74e4e3f866a08dc71f4ec58a8208d2761cea31b3d3b061418d229d7b0c5475e8da89bdb079c11b83350c1605846f68ebf862a3af638387148e33021437546ef87ea103a375c54d048909562b48335046e095437586ef0de21c6411e81ad12bd37666ec823c9d77079c6f649339d7624cc20c8a309d77108c20a89209d73059c6ff4e9187d205cc721832c9d1f182c747470182b6182c24c83151d22061a2e4c11b0b9206dc38082cc9d6f041c08780229d6b00e40554ea99d5205b41474eb38a2a16fa758c049042d3aa60d38ea905213abe2a882469d5b04040ea81849d57180c3144ea98b46123a753c03b00e9058e0b18109033d186e141861a9d4b0a0c1894ea381de0a3a3c6c4db0f1a189a750c43f08b93a7e1d283a309193a3e11b8de71d1e0c5274ec5c905990fa61f4817109213a6e00981129d330f8474c46c18d82060274cc6570cb63a5e2488e95838a36d2749ce41030d3a46366870c9d1f1c1c3794e8d807e02aa745c1c509213a2624b8e109cc707bc7314e8780761e1c0114e858d863a0e38b825a9d03154c6da4e7f8a5e0efa715c6111c5539f60fd869b1c3d36663468d989c87091412085531c8539ee6d481871cf31b3438d4e6582b6399273bc16302ca008a732c3451cc939d608b813a9ce705a40d14e7182c604240d04e6f891a111c0d04e6d8ba619ca735c59f0ce539a62b5823c9c6f0d4471b4e6782b6399630283149cc71a5c26e4e618a9a090a72fc6971c45397633d8e5b9b5218a4085c7610e29041608581050045396611b83149caf38541f080c50182123421d8022897b1a3425e4e5582d238aa729c0a90222067a6d9c68d1b6539460e581569c9f0e143c8813a9c9b047c16e4e4b8c3a124a724c5c90236118a723c12105b539160d3832e9c8705cc24846d38c1e1b4a720c6cf0f0538fe0b0860b0629193e37887050c9e08f271ec12105b938ee34b8db29c73046409d4e378cf636a271ac169092138ce29983be9c63059c1b24e2f838a037a716c603091138ae1f084909c5307a4086819e9c4f0f940494e2587c2103a711c1ef09761372710c1f91c3f12cc26e4e1d87c2386e0b9861d092138660ec895f8d0a36a2327c64f062912f625e895e9c2f) (ReplayFast.packedGroup 6 0x100424389a6813b00045c68a83089a2eec55681d109a207040e484d708aa2b740cf817b01be033c478841511e9000679b8bc51e9200042ef83b1025e3d32000cadd178a039c2c880010a120e9c39187590e4e1adc2d780cb09a6135c243849b175225bc1fa854b07d62ccc556807711c60272073cbc509aa134c0734001978a1354269800101cf2ed41d28ddb1696111c2c64001978a14241d387210e62164421880e515ba0004065c451177500061d88bc50a120e9c39185910e421cc4216843101ca2b7407380e1000204643a087270d6e04bc52a84c70fe2018401d8f3f022604e40bb86bf0942127c31181e116f21aac0cb8aad019602623f8c3d11505163e0298de08857135426b8f2a876310ac1d8845317190ec6215845715ba00d41d883a70a1a2c121d8c42b088a2ed43f88ba9089e2eec243845715ba00d407283b109021c8439387310d7a10c4081858f02fa37cc5bc442b900e2eec21583fb1559201e24a8bc508562ab41d883f9100e3cfc5864807978a13542698add08ba0e946ed82ab169510ae2158807088a2ed2403c44f08a6115c5dd87f11752121c1d88095039238a45c6803100f60e6c49384d509a6135c56e817b01ca201c4d381030d760ebc34f8b9b008e0eea215c979177611445e28add076210ac0bb817916f212fc4bf8e0506060db24bfc3b102aa0adc5b3497992fe25e2586c14f16cd25fe01680311e9e2b724bccbc512f211544bf8447176925fe5e28b8d0a120e9c39087310e6a1fc45d4807b0762249c2c8848707b210c407480e11696053c4bf83af173525fe0e684d50cd6135c06183b905ba13bc14949799e922b724b7c4d309ae2536048855307d5238e1268b048fe30fbc5c683c311c62e6a1d8c3b108a22b742278f508fdf0044055458d85562b72215c451089a11042278add171a2ed45e280351b9603946f843b189a207040e484d309ae2eec2c68941085625bc4bf83b11e8d10ae5dd842b0fde0d545bc47ef97761344269858d128207040e487ef0762067a085c10b0c490ec622b83b08fdf2eec26884d30b1a25047a283b1160a14540cb8add054e2d2c2cd85f70b7d0ec65dd84d109a616344a08f45178a3d4456e8f53032e2ab458282a916960ec41268b3307160c5c1b243b197760ec4215c4d10856125c4a7442b89a625321d8cf5115ba2eec26884d30b1a25047a98197155a2f140bb892709ae25e43f787f112de042458282a9005e2d2c7a08bb50856121c5d48f55052a13bc27a83eb00ee00440488de116662e6c1268b0d07623cf27aacbbb0b1a2f1458282a916963d4456e84d109a625047a98197155a0c5c4aa824d16653d4e5e28b7905762c127a8cbc51e930afc582458d960a163456e8f49057e2f127a4c6411e913d0626a84d3153d238e26a84d309ae0ee41dd84ed00220faa2c6c4570b1a2c145e288e3155a00fc08980ef05522d2a471cf451e9216345828bbb09a23d044718499129e0aa404b824d16963d4447248e389a625341548097049a2d2c4718f51966609e43b14f41927a0aa41268b4b16660e2c3b1c31706c51636582858d16960aa47a0458d9e92065c556835f0c4203bc14a858f0b362f14582850b005e3d342ef85af0ec616341d38f4f88aa2e327a6c4d11e9713542424f499e92199432e84570c893d265bc8add05722c127a2cf45178a3cfc5b34f47833e029c20e88ea928325047a38975093a25e27a3c499093625fa7a2cb67160a0acc22b8adc9cd302d47344f43953e11727a0c45717893cfe15a8b049e6f00dc5824df19be2040a493cf3709a2135c26a89269e6f09f479b4dd9816a15ac6ec4f3d8d621a8a79dc60b1dc6186a79bc4d109aa135c79b8f399446105c5204f3789aa135c79ac421082a2892799c68507053cc60f386870c06125c1a58efb0216189a796cf2d15592a7e1d28dda95232a7c0618a909e5b135426b83d3078a296c54f8f2b80a60eea76dc5c302321a0417a825b0e2e1b0c39c876b0276118c1e685e29cb719ec3018e5a9c670174719494192823b6c4a14f2185fa0b72717c1b91c5d3c763498dc6842b013410a43dd80f60f725eccbd905520aac5ea4bd997b20afc5f444df89be10c26e6c6b51b993c4e29383bc9e1f13d41234f0b8c22122a77ec507041939ee03d809a972f054c0a281d29577147c75846a18dca1a8255ac5db1db91e3e3c783a694db29b40cd8ab515760a841538ac295772aec15c8b3a956b29b40cd8b4315692d3654685e0956b2ad455d82bf16992cde2dc830a960f1aac3894ae983b239ea55ac2a9054e2b7a074c0e915691aa635483a6956b164c2184a8d8e3a1dca536c19b15d22a345368ab505462bc2536c19b14da2a345768ae915e20a947858b0696571a042f087730e3a096a593c351139d2a360cd8ae9151a0de41bb8b2716222ad2593cb4305562c1a536cae914da2a3455a837906ee0a645888af094db0a74574419b94da2a34787837906f63a8c148859b164e0de41bb836303361172593cb07156a0af45784ae587f61912536ca7b14da2b9459382bf15f62f02593c231057e0de41bd82b3164d2b9656c8ae504622afa572c37906f62b941708f1d15bd2c9e5728b6895f70de41bd8ae495730afc7984a9d86fa0ddc2c4827e94f70de41bd8ea294db0f3c140837906f63a8c79882bf158d0f7624383dc94b3))) (q (ReplayFast.packedGroup 6 0xe942d284fe9f471f343e784fe907720e441d84fe906b20cc41a84fe9f4312b424848ff882a23fa7cfc08904893e76301815d0c4e39040c24f8f8ed61d842d58f8e9f333e642424f9b888611c25dacbb51b2a0f246c94f9988662ad27cbc4b11c692dde5bb85e09f2b0c5c1214f3b89963cea7c9c12b05bd07ee0fd8d989ecf190c3a64f3b86e63cea673c42719cd33ae17d85fe99cf106c47f4b9b9736339c6758d18827b04f47b34f91999e0f3c6604f8f8c4a19342f04f8d80a61032675c2ab057e33aa7c5c3c31a15280e17a82e91405374e6e9813a9f1312741a8871e9f0f070c16f4f85822e365a360c1010d81118e1d785c308c51da63b0876899cf2e6c6434ba99752339a360c1d50d8204da7c1c037074d284620b8a109373077c0808349137204e27c0c0f503a53dfe20b842113b13df62e281171b813dee21984849ef30d2438f4dbd827636f42f04f7782560b727bac421120514860098074842b148410a4f5f81ea3d7a7b9c4c11c513aae0178dcd1e5d3a4e0ae8e931d552f660808132827b2f645f282a7181504e609e81ab02713dc60d881849edf17fc2424f6d890a1104238496582d6259250fc96305e6287a727c1df1c9d344673e848499cf344463f82ab19cd3d6e0418f5a9ed701442384f6982e60cba6dfc5c51b7e11827b3cbd917e93d961c28a8d0bc53d8e0b9816906d53d8602d846b077d3d7e18c82949ebb19d42d585e08efb171408b877c8fdf001c3f74f5b831a02aa7a9c03f1ea53d1e0048f4692930bac4a44f59863a091a7abc3af08c53d5609b81b10301375607581128e3f38446ea871e9ea7065c089801901553d4676a843e9e9f086416e4f4d80a63c4a7a4c41d13b509a6134857e939f3d241a58333139d3d264e4833f13ad3d1e00880749e8b07ac0ce4f3f80a60ef279bc08d048901a601580688b9313342e4446183ba1182748c61d1d2130b62918c2c8fc3076c3f04f2d81b23ad228dc5150a353c9601883a6978b0dd47924127824e2f125a5c5db16953c861a68e189dbb00ac77e4ed782423c8221ec5d3087938de0ec8e369c5712b47154e55895e395238fc6870e3d36be2698dae9c0b0f241e78d089be3082c1048de986ca37861b68167065d376e29185250ce536462558d909b2f17141664d91886605a4247491b9236108c20c8a2a923724ac20a891a993f0acc15b8bf4993b13c427485409263016c1dd491f838606ec0cf491d923e247420c8425145d247648f891d082e24c2616c5470a1e13fa48fc4230842105448f4c238a560ef2610c05703a52f1610f82dc977710645084b8d83d602e40e946ad971a2eec35683c918452eee5dd8b8d87a22e325ddc6ad18412ed61e183cf1b2d2ea65d482a9054e33125d4cc9d057e35725cdcb9b1ac20afc64f4b9b85520a9c6674b8d87aa0f2c6c846ad879e0f0c61640698d5a01a25bcce6b05292dce26b80bd03a52d9e0ef81369697111476e47e18932136a3efc7df0fc213fa5a2c1d903c6077c46d42c385060b0a599c57509fd2c6625183e1162f3a6426e81b9037a12443318db4962b02141234b1383d6029c6ee4b0f83da0e52548c1db0309299617582e912f9295633f8ed691e30afc1558aea91c7125c72d47518b3616fa35bca8f02f62c02355c5150a9a146a2a1c7370ecd021e3a88543010d16be33f8de889bf121c26f83dc81870f24061451d8032002c05540c38186135426b88e28187030c28e458f86be191228ec53701362a4428e8a6507a60fe426a84d70d55030e15f82b905660a9c2d78b13161e166c2fb8df309aa135c061451d88562c5a28dc6410ac508ae29b851b0a3e147435b8a650b1e08ac21888f116262d1452a48f18b1e2c52115c51f0a3a1adc5328b1911e20acc1158b12961f135426b8b0e8d6f2ccc1e986b6968b0ad44784b338a6e2c9428e851f1666114c2d74b33857e23c2592c45508612c7e2dc836c962b08ac58c40c396e6030c58a4b0f968a030c5874b17844e2c62532c4d509ae29d40618a649627135426b8b5b01862c4a548c4d509ae2a42478c4d509ae23c2586c08504892c1622b843095373cb454d408789a6135c04383ea95cf0bbc56ec13713731e441c249a7934e26e22c6c27d0ac5026e2c6809b07de2ab60008a83879e2be252ac4570b5d292e00c8112934f292c24c8a4e92ff09fc112826c813700042c6896f07de026c12683cf1649026e269858d09ae152c1f58077005e00042838dcd005e026c26884d70832108c4ec49798932278a3acc0ef022516362c684510eb1249e2a6824691e3147c28e88e395ce030c57e480783ce1a1c12d8dd51c211d662c680010eb211341e28aca8fe3055424247598b1a0004566842b14be11341e98aca8b1b1634218472f957a0aa455b443180020f24566842b07aa297a001c48707360f74396872f0d4a1b5c00184308d6f135426b851f0a3a1aae58b80c3170116be26a84d7163e030c5d0458d88aa02541fe43b19636030c5ca40e98a9a158a073c48701d102760778294800302745c68001076204bc26884d508ae2b7424285f716ce04c4541858d00a6039a2c6c4d5013a2e3426b83bb01cf0f0c5cd409d88a600060008b8d07f200045c6809d08562e6c55684d50382072426984d7089a110c22a8bbb176a2b740cf817b07de2ea424389a7075e26b2065c4d309ae) (q (ReplayFast.packedGroup 6 0x2bdc15a822f16ad00961d48024840b00ec0a6807482bf065c0a78ffe81af133c265815e804b00d427584e90a02138c26584c7099a143c21783d1079e0f0c5408a5717323cfc7b080531e3211945d98591085a1a943918a8714a602f41d38dcb004a00c456d8aab01ae0812543c14d02aa2b6c15b8b6494a701d401283a6885f143c2718b8b07920f545bf8a7100a63c6423b8a53085e01d2529c50f17160f245bf83d514e2138c78c84771e7e014c7b080bd150e037457b8a53098e0afc564803b1ba92a1e52984eb09d2131c0f581d31cee10be01d8ac9057e2bda09fc5910996133421640d781063f7409f80d71ff1081601180d701d5057e03d83d8806b057c5708205172200d41e883cf07862a1c5e18b9f0a4e3c642328bb7085e1a9439183a70a1a2c22102c15f040a2b82373c17b093d10be26584cd01ca10ba102c4cf099613241fc8ab107ee0fbc5de8bab02f601ec24f83d90e6a1cf20afc15f0dce081454346e7879e08cc5e1420587a2057e22a8b9080fb1b9c03e820502be1a7a3c5c5710f161baa829c5b10b6e2cca828c37b0ba219ca757c05d1d5d366e2e785fe9937366c1114c7d98fa0afc1548c9a9d5f14cc1de431f863e3aba63ecc7d055633922d0ce6b052116762d0859d0ce536ae6d58314a09f165c2ca8672830f075c1ac8097030d3ee630a8fb8a09b184c197504b83c60d3c6d450498212044405f50478a1e1502822c5cd0b9613fa821c54d162938f62e185e286030c0471e504183961042818c27f018e15f4818840e8c93192412d503f85ea1dda81ecc33055630fa7a2c1eb1e8a190c0cf49b985de26e281dc54b07d540e61dc8fe5206f14bc33950359bb61502819c20704d940c66fb826c80af015c1dd502f83c636a2816c12102ad40ae119823102ad3b1610384f309d63b12814c4f709d2158a75ecebd0815409e54683829f8f13cc7e3502589c613b42b14ebd877e015c6da495f8a92158a0d9c5b90bfd06b619a82370d0a15a44af823d035a06cc75e495f8de61bc43838713062a06a44af502381860002810c5231e0d400e1d09020949f2914527849b136935b66b68d6f078635ca134c54f04d13fae0ee90029f2f19f47f54f8585da3e127bbc6111f2d10f62ed8f76824b049421e4eb986be3ae272bce9f1cad3dae0298f6aa04314ac27f4c2380a6308a80fcd0518da093469c501d9bee0ff280dc3c3079e362280cc13b0f231e441c04c518a56100c79f4c45988a092c1288c50a02f07e46ee4a05a02e404a134c52d04d1266e4cd8a04a02f1d7c2c04edb83be3b6a66bc47507710f6e03f83da988b335c1278c449fcf092c5e54be7849e2f9a5ebc07902f602625e3cbc7049a2f5a7f0c11d1c1534662848d1880d301240344ecb884220da69fc3371fc1300665f83d117c52fee69f8bfb079e300269fc3d51a7d305e7658c1d079e305a765c3d507a23612337c20b0cdd281650289a09d933b2c76449c19382252a502ca05068227427f0c15b15d125264e0894912a53e6e7cd84849adb0f3c1e48d6c9d933f9c7f04a6594ca3b2417a895a9523057424c8a90a02b141c75550138d0a096a808c9ff05d225ea69fc3d11a7d28465088421082a284a508ca111435272e17a82eb0fa5266e4e5899b066a262a807c3fb01bd1606342858093970d3419b89caa01b0284052811e9d5709347554fbf98363efc6ff500b8376072c06f50098a721602765cfe703be07644a14ec994ca2802526cec91d962932803c5150ea140161b885c505ce0a0c3c487030e1e365e6cb81b1062539961ab89169c8b1dd455a4e359c8a3992252c4a51c69400e0ef81d511dd40066518d49054e33ba337c66f00453ffe0778fb69ffb3ff448a82f311c13ff617782f111d13fee2e282eb1ec93fe601c80749fef0d2c1a488f89feb06e426e4ff3876a017a7aac1d502023d527f8c41512452eee5dd89109fdf068c228819c97532ea45cd4f818842105c4b5466f8ce219bc0788f80978b2f1438d496582de25925d4c3c917513fb62cd8292940f02f4206499d933a281c19e89a29fd719fc3408a1a9ecb1a047b24fe98b862d32786c95d05d6258a501ca031e193f9e0f381db03c224fa7f2c52b07713f8e00a8011000e087c08f805e9f9f19a42388fcf074a2cca6cecd9d11360bcc3ed4fe192c207544d04add82322b724fdc5c313f53f7e0ec83491f8a39e40c0499d86920ccc4ce4fdd810602040e94fdb81ea0c641474fd980ae0ef27ebc54f04893f5604681d29fa7129c2454e459b563bda720c60309360574720476d893205743b64e439dda390c7224fd18a9e090a028c05102593f3e21a847095cb198c32d8ae49f9b125422e4fcb84160b7a7e4c42311fd3f1e00a83bc9f8b07641a483849ef30bc47bc4fc389de13d42bf4f7182020d240ea83850e2e1c6c36186cd1ee139060c28e411be9260e1a4833313053f062df8d9e9e6f0ca479b832a9f7f05bc1224fab8cf2040424e8faa9f7b198c334828d1f760b7a5a6c2f51da216ac5a64fbb83860cba7dcc43907c2122a7dbc03f02253ed62a385629f67029c7d8c4c103493ebe103820b05b12c362a78b0c9f5b198c32d84bf0c893eae0ea84db0e921d1c361860f1ee33dc409b4fa98a461502599c57916653e9e1778adc9dff0d5c4c24add83be04041a48adc9383270477f4fa58416) (ReplayFast.packedGroup 6 0x132426581f50872133451c847705e625d221cc1f50b321dbc3ad843900ee194c26581af0c96132428c90091489146634586991492146450b4599804a16a4328864b0bc114663b9871d1df510e60fa80770ca6132c0d784cd0d2e1a6c2398a15147614e450241f580ee07d426584cd099228e43498a3c83eb11cc03b8025099613242f88a4680ef1864012862308720ecc2cc81f50992132c03b88bd0c96131c32884030a3222fc2d481af036a114c23b847512ea291c1f184ff0a2201fc03082f31b7914662da85b308ee413c5248a4712ea0ddc5a68a168873132c26481f500ee188c01285a90ca206bc0da864b169627f421c85b308ee291c4ba82e708a614046de443983ea188c03b84cb099210e42cc88bd117e0094599841103960f8c27f85d71dbd10e601285190a2210e22ccc1f50992132c03b88bd117e188c01287230dce0f9c205859916651b9e0fa80770996132431180250b5219440d781b50c961b9c2d98477148e25d41798b771b7a0404030806713622c4c49546e783ea01dc39184c9099622f445f8b330dcd1c8e28a80248dcf132403b81f50996188c1d988bd117e00946da80bd1256109452285150aae13fa03bc62307c210cc03b46238c4607d426684c9099628e401283e1088a01da311c1f5099a132426584a7147107d60fa8619889e00920fac47309ba07d43a68dc7004a16a432884cb035e06d432584cd1632249450a897108fa019c51e82f51b79185626584cd142a0bd44b8432b82e6187419545df860e07cc1ca45098f061c746d4450187a20f2c5bf407f80fe1cfc5c5407f879e01fa249c2ed1b7911062bc83b3082110e628483cf07922dfa217c3a30a2a27721f9c16d00450fb61768dbe87cf102c2068669039611c21d3c40b081a198c7454077891612343318e94806b149c238403182e6392a012c3a70062133c26684c9006a01dc0128a23146610cc2548f0a804b0fb423b8475004a00c41d38077006a13247bd83f31b6a102c0e283a1091a0f9c25488d087e701dc1d38f7b0062198c7e94077874e00c403b84cf099613342648a39145611dc23a8975148e10bc6da8571148a10944d6892b04f2285a01ac3a7006a132c26483ed07e611d42d58a46885f132426584cf145602f4495842500ce110452243f3874e0fb401a84cf09920fcc23a85ab14610fce01883ed07e636d420581c508ca129c24643f380620fb433184331fa50fb626684c9074e00c42678a23081e27b42658a3900ee00941f68db50816030406283bf09da149c2538e1b141a09242808b3087db133426488b3099e288c2658a39116a198c59984391fa50e9e23e84b308e60fb40188b170062386c3a6847300ee194426781af099a289c5058a0f08fe25a417a8f65074e0ce40338a291b6624621f3c40b1b6a11941d981c5092606fe30a861909fd04fe2b88db48063133c26684c9085e0f841f38a23006211f45134031806201dc0df842f07c213341f384cf0992288c3a68a0f027e11fc5d9896908860bd45c583d1074d06fe26784cd07ce10bc1f08077006206fc1f98a270992288c3a68a0f08fe25a417a83a707a20fbc5c243f3899a13242678a231e3a246421283f3144906fe26684c9099e10bc1f083e7144600c403b8025006a11f426684cf0992288c3a68a0f0ca2131c0d78a2708fe06fc4b48a2905ea188c7b243e788e60f9c21783e1099e132423a8a3087cf10bc1f38077086604fc5d943e7804a0e8c21783e70992133c1f08473114a174c2ef8031006a16ac51984331b76070c23885270abe15020dfcd990d1a18440df855f206910be01883ed08e600c403b842f07da04fc5d98465088614265cc83c3171504fe03b8035027e1a941f783f50e462e2c55585091e4910be26784cb099228ac2178025006a1b9c26484cb148e157c2d58a48935b19440d7864b05ea178c54690128dcf29147d48541084a149c4958479817a1042217c03108ea0fb21f9c53f17710fb603b84cb099a132451c874d142a0fb451d8ef50d2e249426e81f512e20fcc23e8a3c87e70bd403383a687db133426584c914721d3450a84cf144201dc32881af07da28f423f842512e2249417a8db31eca0e9c51f806106a22c4c4d643ed899613242668a391e3a1094492403189961334264803107da12cc51c43ed899e133426484a307c2288a018c3ed00620fcc03b8b8b094e10bc1d18025099e132c2648a5308e622f45158a45084a24ac05e847903e211d43734a5380620fb41f984a708e601dc5c58a990996132413e82331256033c538447994a611e4540cfa90a82295e293841094a7132c2648a45084a24ac1198ddc88830e9c13d82f5142d0e9e32881af036a192c6e040318882114401a850907e6294c09f86a50e46372c1d380311515294e01a8ad3057e2bfa06bc4cf0996132406b473f87a22a02373c5411f52174c29386e68ba714942e984fe8dcf41047b6442f87ce133c26584c907c6035e2398a2a80ef0f3c01a8077085e01fe1ea8a7080ef0fe41fb83ef006a132c2648455088601dc399813f15462ebc5d18ad301ae05ec3968741093d01de26784cb099a132439586e715420f6403f807715261bac493840f1c3628ac2398a208dcf1cfc39584cb0992035c5d286e7159d27762a584fe8a0308dc4ee43df8b0a19ca03fc4cf099601fc2a283de885f)))) (q (q (ReplayFast.packedGroup 6 0x132c3c484c9112602d436a87451116046423f87da8e8b0e841d28ab508f6218408b87da8cab0e941d188750062223c24d815d0ad61db444d8675137609d442483750aca132c3ab87111c5a195437a87530d8e0e8444488c7112e281c3d781870eba379a2b5c3a3074a18144ba44c98aca1db444d8675137609d4424837507460e9426481db093a136c3a2874b0eae3be44ba456584ea21241d083a30aca15ac20588888edb02d423e88930cf21dec4478475111609d442483750eda046424087da816b09d442483a1074602bc05a82770f5d1dee23a888b08fa224c24e867904ea21241ba83a107460e9401884a710ea122c74f815b0cc607142098889016a12043bd87da918f0e841d1896884ef281c444427584ea40a413b89ac9017202c463881a84eb26b413a895d112625c44fec8890abe106c44b495d9b6626b2255c4ab12b927ce35486a28f73219c55a88b48f431e844ae87b893db27b4467868311ad27b633e867f119527760f683611bf926b613789ac918f234c24c88c693832f3c7f38bc8937f0e8c1d28f0a9017202c24d849d117d202e4078497101526ee1d083a50b8a170c4308ab5111526b613989ac9363397c00e839f001e0e8c05583fc935b1ebc4b88889083e225a4b8c57d12e125d643a86030062223a4b8c3a10746031c209496f838606ec0d0496b837a09b24b4c571081525760b48e9e9293397c8144925818e36da31dc63b05761a8a31dc63b19120a9463b463b85460af467646338c7618cc339491987e236d2459c82105b9209e232845c904314bc2ed8f188f1b0be45f0478386723bda0d9c68903651dce29785cf1e310df663e837c8a8f151c2a486728edf045c1768ed88ecf24147a489e48eb713945b8473f8e7e0b943ad45b78b6216dc27f475b85c6258a39fc95d05de27ca39dc1971f6d1c8e624817b190d1c7608c8dd31de11bee05e813e8dcf176c7c9437d86fa343236fc1f320591b46141861b1dca3a7235ac533044a051c11145538122154c12246b189de139c2a046a985520aec15f8c988d471a8c15382b91aad1a8e65d82a119410c062e883008d43045c3688f848d3f0cdc70c469b89363a4a34cc571076a10422efc6950bbd194e72281468c9b0ba473a464b85063522311c4d51cd910ee735829682db05b421d848c8c33280c4c046158cf6057424d8ae88b770cdc70c815b1d7d16ce3268312835f0cfc0d7459982d23ddc25883f50345090612080891fa9161e1178519844e10f2284c1390a0b077c74245019b0a0f246c044498a7614f427f439ba0760ff21ccc4f309d615020afc15f13810df663e8d5b054e3302187c5051a310a1e27684e50a810a161049032845b174416d420395ea080c1be8ac684072bd4187802f170608b41428a5904060de41bd8ea3167e0a0c410828705362d54118822f171229bc02486a115750c3e142837906ee2a5c0cd8a6d1e0a2cfc591830f16222db2116c39b045a29b2142c285158e2bd41bec2a715710a161cc8af514b2080c1bc837b06fa08b44dd8827042211245c1802f1d462cfc142829b0d3e2d5436d8231173a0832224caf5152e066c59f844905422db2224c37906ee2c42116c37906ee08b41cd8b6d16222a5a1ccc37906f626fc1cd819b07322cfa1cdcaf5012a2c74793439986f60de44df822d16da2bd41548b43171d08b657a824b163a2c8a0afc37f1291038e0ef81e311c9012e580804b0a020fe45c34085883e2762025c39b170e012c1f78ba680970e6c5c3804b0a16114c5df404b954e01ec0258a7d07362e1c0178085040208340af80e3057e2efa0afc45515ad038e36f842b172a0e640af80e30d4e0134116902287372a9c01780850a1a1aa2025caa700962efc285839b174e25bc59683b1819e3aaa1cdc04b177e142c553807b005e021410686df0d6a3742025c39b09aa135c024804b07610e6e553839b174e25bc59680790a122e1c2248bb1073a14621cdcaa7073601ec2848b870a331464071815e8a3300bc04282010d461ac46e8422d845a2c6a042c0850a022e1a284c4d509ae0f4c1e3800107e62e52280c4d7079e0f0c1e88001172a3d3453e415f88b62b5a042c453177e0214596824b049a2dd455382bf05520ad456b8b4702be2d82042cbbf057e2efc280808500020ad41188b60810b14dc04d8aa7010a249c18b82a9168d14065df82bb16e9131e28785890ac5038e07280e3168e3d045d844938cf60bc439d87171f1e1c520d7c2e70506171430281af0ece3d720d7c6fb0e0a365a06bc49d03b61e3203fc5bb0b6613fa03bc37d0af619ca012c4cd0996133c03b802501ae2882012c49309461d342498077004a16a432884cf035e06d432584cd08e611fc229847d144e283c4b482f51b7a0184280807f07e7149c1dc417182e20fca249c4930e46133426484cf00ee288c01285a90ca206bc0da864b1d5e14242328469089e11dc23a896b1462131c03f80611b7a0b84176843d13ed131e26784cb099228ac45388a5098e149c0df8541091e071c2c34493899201dc26784cd144611dc2648077099e133451180250b5219440d781b50c9625ac28c8a3108a62d2c280849313ed14662648077099e133423a8a228a13114c01244398a1218920fac433091901de0fa8077004a113c74c41f580ee07d421c85190d3611cc23f86148a33) (q (ReplayFast.packedGroup 6 0x9dc00784f7002e1e3c4694017801e02d41a7801708c61ef200bc00f0846231c20c88a6801f00c400b839f001e0e8426484fb0a7e09d425b44fb899200c424180b506fe00743ce87e9083e13ec3ee44c9803a132413a87dd04fa105c3f444f78bc619e427b86c50f821ef446384150f651b1613e85af899216ba33cc5e309ee157c21188ca89ef109427b44fb92e209fa27bc5e3004213a621087bc84eb120c01840b584ea1f6c00e87e9016a09e4212879c84ef00c424087ce84eb1204018401d803a0bbc13b402187420e8c20b8421140e229a00ec01d12e209cc01087c1082e1eca010c97108321094455401d803a0b8401884e904521b5427d8275004113a61d0839f002e003c09784b6874b198c322402180420a5200ec2e104ea19e405a82e5002e007427b8249001e04bc03a885d074a1ea442184e90ffa02ac4118237012e2f2a274c4e909ee27743b44679802e003c097807500620e7c1d082e90f521094356853f10d509d617782748bc711f401845e1897e0e222e1c5d105b909d605a82e104ea1e12267c67909b511ee05786d3030d0fb61ad8b0e84eb00c405a869504ea007427b861306ba0e540dc824506590ebe3308644835306a46d5433f8cfa0fb209bc1df202500c609b84cf0f8a00c445688c7084a235a018c137099e1f14018841d119d00c609b84cf0f8a0cfc3f6803108f6230c00b800f07420e8c25a8473117201d403383af0f92309a267c1370b86133c46745c39b6600c2267c13700620e841d18a07115a106c2af88d6867f04dc23f833f119d0e9603387a8826f00c42af83a1074a04dc2f084cf07460f9c2e14137826e178c45b85e1099e1dec1d083a3140e1db22f1c55f0061178609b803108e6178471d88c70f6a106445045e1806211fc64e8d99002e0e7c00783a103f212da267c13700620e841d287b9116a2ad423b88670fce0bb42af89ed11961d5c2f0880f099e1b143b885390bc5133e23b87e703aa0e841d28ab510ce045c1cf813b00c2133a2f0c86708f622fc265875d0f7213ec01082931d7221fc30582830f121c0c7c24137826e11fc2f087470f7a00c423f855f10051d1e2f08031084610842af87c08c1f0c0c4ee45e1806204dc23f83a10746281c2af85af8b5e170e20a8421115516be4538417119513c63468dc6895719fc3f04183897e117209bc031026e12ac0c184f10fce0e7c1d1855f07fa1fa405384270f3913c60c184bd0061060e09b8031095600841cf800f074a044c3e5845d0b52060c3f38017073e003c1d08db3136201d4267cc9d0d59060e4df87e309f613a427b84f10cfe1f8424c87491ef21dac05a8a5504f21e740c180971f45060e33f87e10e8e183c0ed849902ba16bc1578182895712fc018413782320bcc2e18031095602d434081df15ba133c74182f30d861dac09b82bd0bc1133e0ef868105e60e7c1d2838515ce1c5c38d80fd0ed61d2c2f085a908ba125426184b51c22203a25bc0750d5912ae22f8d10806300c441f803111b212ac3f982f3099e13ec27485bf073e0e943c280b50d021f540ef834710360e14573871b01fa1d2c22e8495096e3844469475586b61952255c03108fe1ebc469433f87420e8c21184150f8a281c456403180621e1405a867b1b3a0cfc27484fb0b7e1e843f68ed10e2e1c6c361874b0faa205c3aa84ab119e3a2446147d580420e7c00783a502ee3dc40898fcc8eab0e7c1d2875508ba11cc07e88b902322d9a3d0c67b0f421f548138f5c8fab13ec27484f709e20e841d285c30b8a1f7c55a87d48f43077c24943678b561c1a19fc34b016a007427b8275048a0cc427d802106ae0d5419f87f71052059c49b83270cae0a4c17b8b0e806300c41ab835506ce1fda018c0310f0a02d23b4c27b0ac50d9e27d84e90b7e04341cf83a50f4100c61bf84fb09d216fc23f802107460e943b4803109560a541b38d9f094e0e7c1d2814f08b91da627d84e90b7e0e7c1d28769092a202c086845c8ed3382446788bf0f720bc42d586270ed23d72416c0731c151ebe1d083a3082a108c3d788b09007109446547db84f602d23dcc3a1074a170c2e287b887db14e41f647c987420e94615848718511ebe50387c8868b0d1470647a189821172267c3a1074a046408b84ce8f1f1f24463841d11611e1613d90288ef7106c450476d884e1ed23aec36f06ea09d442947578ace15a4453897110a51d5625b88168e8b0d447568e791da11c1e67e8d31049a319a313c6030cf6189a073c1c90ce500de01b850d0f1e039a36ac5d105b119560b38326842f0a4c16282168ad737242454565832e02aa267c871156a22ea231ce09092a127424b87a084ef09e405ac463112609dc05a889f13fa13261d083a3140d11ee25489be88c702d444f8db304ef09d413f80b50abe227a05ac277112e118c44980b510060e7c1d188c7111210743d780a709820ff213bc463112611ec1d083a3083609da23dc4270f5d118e05a88030c42252205ac56b04ea21241ba876d113626ec33a85650992224c05a84630f0a1c1c733882c88c7132c267888f1632222205ac4c9112602d40ea87db08c611ec4454463816a06ac32a876d113619d42b2827510920dd42b589bb074a0e8c43a8031111e132c3aa873908c502d62b583a5074621d4018888f02ba1db444d8675137609d442483750aca) (ReplayFast.packedGroup 6 0x1e8c213883288c7106c3d843a38b021d7c799430186722092142c0d7060202ec142865b1c410e861d087f5066e20921d0c335069a1ffa1b8c82b113a0d0c4394345906e225419a88808603035c0d7830106221ec420b87be8623106421288a88603081c10485730d2e09b40de8e1e84af1edc01887aa835f031c2be82848303182c0b081dd0cfa1df206bc18101ae095c4288db3035e09fa12bc3a3035f157c0c0c1af109e00c406b8365030106be12b885909d613e40d7849710a2397c2b141af90b2035c4238301035d095e06b87f910b206041b48031109e035c4238301093606be72d80d7108e077c0f384cf0fa10606180881d01ae211c00d800d06e21fe40ec8311012a02ac1fd83f5074213dc1a28851109e216475d8611035e1c5c38d87151f42122c1c4876b0d9a1bb40ac843310ae095c0c0884d057e2952188c0d7108e0dc43fc81d906022074188827f0f4a162404b8c6d0abe0f3c42c8c690cf61a6c1fb884f18d6127442884191632212a188c3710ff20c04105801f09f200341d08851099a21647df884508c606bc188817b0a86338c6778c7b0506044c17e88408a8706bc1b88301103a007c104800d049a34a46d88c8e8623157c42a83710ff20c041058209189e310c1888c5888c7082c27c83a110a2133442c8fbf01ae211c1b8846289ef082c27c83a110a2133442c8fbf01ae211c1b887f90932118a1d0c0d7108e0dc43fc81d9060213ac27c83a11b6621642b18e5b1dea128c42744cd8602035c4238ebb0e2a1d8434383710ff2082c104849d003a118c300832886e313ac27c83710b1a0dc425e885104fa0e8e210885486e3035c3d2827f1cbe108c42843458602035c423867b0c2a213c01888451a7e0e8c24e88508623207406b88471e421c6c36681d90602082c27c8fbf108a0c44183c2a703010c0640e80d7068e211a161cd8d1a060aa46a941af81ae211c10382ef05e20b8c3e88857060221020c2c49b0c4d035e40e834506e2210418387d1099a215c17684f7030a035c4228283035e3e1442c86fd06c21bdc3fc810105850d161b88841060e1f44266885705da13dc06b88450416082414181af1a92338c6918859068a09344278c59072209e400d800d0b3202aa266c371108213dc105801b040e003434a830504f21e942668b0f0ff202ac04b8c4d18ba0b1c62c44cd86e2210418387d105ca09e413d830506e2210406b884504160a0c2d78ce086e30bdc18387d10416081c373884d023213dc06b8845003e082400686d505b20b5c42b85c10cd2072c1b8885913ba1fe4089881d02b604041798c790d820934646437190ae13dc0c280d7108a181433a827b10aa150c18387d1099a035c42283710efe1de439c87531de2159c1d6841110950c1e1058207060e1e3442045438cee1892183c543060e177c06b88450506061410584f904f609e42d7851b19d916be40e8185041613ac00d84f9041200342b1851b13ba349c055824d18b5150e27b818501ae211427e820b10ae0c0c14182e71a9e37cc6a44185830a13de06b8845067620720c2c18509d313ac27c8768830b06143fc85a90d1e0d844ee8e0f109e0d1606b8845060a0c0c17b88570fa22104141861b1dca3e120c2c3450fa2061442b8177003e0034179810102261324274838b18f513a6105838b0d5113261058c97055231e21a2c18510ae05dc06b88450416006c1038209001a0c0c5f08841103a0b9c1418ce11a42093462b8279015506161058185057e0aac08082b719c20c1c3e84185868a216406b884502ee007c006847d10a2061424a8499109e18441c484810fa2044c1c58542830b11f442881db01ae21140ad818509021b1c38286cb0dfe035c422815b02ee007c00687d10226150c17082fb1082045c14185b305990d1606b884509d213dc3e881d5099203f42d783450d9a1e0427d827b10a916be24e847d10a113260bb80d7108a150c1c584c88a87082c10386d510820b941418101192d13de274862109ed13ee33b8ef689ef177c06b817706d513a62d5885681af082c10487550ff213f427580d718360c9c1948859037207140e4865706ae0e5426484f709f616fc274830702021f4227dc20b0d46341a274c20b04121d5406b8c1b064e06e40e281c90652195c1ca84f710b213243fc835709d113de1bb800d06063752274c4fd09d632ec18285be89931fe41ab820b003e00342d58857060e1f4408981010d5231ea06bc20b04121d543fc8031109e0574198835d10b2126c06b87d103aa3ab40808e410d9e215c23e84c910a1035e06b84cf88fe214206bc35d10b2035c2d5848110ad035e1ae8859041608243aa87f90062213c301833101ad1326018884f0932076c3a784ce806305cc01844b787c23a5a231c8450ff212dc2318858896f21143fc83371b663824428446383b20cdc3028e5c8747076419b8db310b2181472e83a1892a3c7442b847f08e61f4476d884c873f18b4323862a85170a2c19742779c7a150c77842758bce17c433940b586be0682018c20b04121874197402183b2075c3d6401d893a18a200bc12b0bb63db2007c03108fa003c210842500421ef2007c031002e14fc007839f074235b411786ac802f0e841d185e3119610544558a0708461f02007c00f002e16bc00b800f003a13a43e0401d8846200a00bc01d04fa))) (q (q (ReplayFast.packedGroup 6 0x82c69182eb01ae09f40ed88910f3223247908569035a00ae38986090c0e1bc411e80b3016200ac14441db868209f40ad80d7062a025438081db1182095444641db8412076c66a820b1a460e1c75d871b0d9a0c1a1c3c01d095a184444a841b110e0f8474c848b088a191218ac209068209f400e83d7112a0c544468611070e106c44343158412082c691815b003a182c24c83151a6e1c3431f86cd1a760aac54843d784120d0413e815b003a035c75d8ded0e261c1418a860107ae0e1c21088c0870f313c25683871a6e05ec64743d781ae3aec38986f11cd209f421088a8870f12b474c83e106e3191422d83fc80930bac1058209003a306c40681af06e2082406b827d1026081c68d85690f2a09e4117880117f23aec0d680490e261824303802b0de202c411e4371841233541058d2305130a6c694402b841233541058d23040e346c0ff8231045e34e45fc851f0a0e00ac36b84e10d4e1b941448eb085d7006c00680ab0236061c406879f084e204c108c55f0039061e10582090682348c62780970f5a107c14187a68237007406b825906fe01f62af827e803b035c105820909d201f427b8371003a061c08d858d08520bac1c3867b042208dc30287151a460f5c66a442989d201f42c6800d0036046c055837109ee035c1048429046e313c23d8801012e1eb223dc0d7046e084438986f10e0a39a471f8e6710122c64402442989f201f41b8800d0036046c2c680ab098e13a400e84f701ae21cc3ff87ab050a08440578c6d0e361ae41ea8764870f1ffc24e887c85d7200424e8890823713ac27c856304fa13ac27c85631cbe061c24a84f709d210a408d8891092e0e1c446411b84120dc406b807d023608dc66a84f909d6158c72f820b1a4613dc30282ea885313a403e80d7023608dc104837109d613e42b18e5f19aa082c69184f70c0a0e7c175c67b05d61c541ebc761055218921cfc8910f5a1074443438782d238541f081bd1cdd046e03e84e9003a21cc27b8187092a13ac27c85631cbe21f41c385730e2e05a439c8eef0f56046c6d18e15083a21da08dc4950416081c1fa841d091a124443b84330cc2198c70a840b10f2072c21482df0236216a0c3c07d08f613a400e839f10e6061c1b884f709f20f5c681824d098e31ac6c583f9079e360a1ebc4bb07ad11ee274801d073e21cc0c3837109ee13ac27c82091a6e158c72f83d7895e21f443d81e71cb50e7e1b8807d01ae13e410482371a6e0fdc69984c7079e34e20d4c2a7191d061e00e837109ee01f427480d7030e20043ff82370c0a19ec3c181a91cb9061e1eb801d06e213dc03e84e901ae0e7c439823702b6399c386870b0e0a1b3437a8779030e13ec3d688951bca159a1cfc07d01ae13dc71b87130e2a1c147338761003a0dc4105801b001a0e7c2d4858d01560a1463743d789d201f427b8371003a11ec06b880110121ffc30182371c7e05840d6870d0e161c1440987110dea1c4c2448e6904220f5c37d880488f700741b884f700fa13a406b847b111a21ec33d82371c6911ee00e837109ee01f427480d70c06057423d8873046e399c386870b0e0a1b3438886f50ef2061c24484fb0f5a0f5c44a86fb0acf39a4443447b86e213dc0ec8e5a8593126c72d401d8b1a0b2427b867b0416082419381b90652195c300816700620dc410887150ec218a424a84dd003a202424b880c803b18a400e849b11790b261058209064e05640b3856700620dc427b807d09d2035c1ba801b040e0034446885f1002132c24d858d0f5a02ac010809708f631341648c5886e313dc03e84e9041608241a7835906e2195440044f789ee1f1c2c6c4eb09f2163227bc0d700fa13a4104889d09ee221419a82370b6621bc2d78cd50416348c27e84eb0b7e0aa469d45b381ae01f42748209113a13dc4428335046e082c76044f789d222740f180d7015e032403e83750416006c1038209001a00c4193856702ce23140ac886f01562064265834d012e313462c82c705922c1c1c0438389363ab2180c85b0b5e220a175cebb205e1eea165c2cb036d084633d902f1c6e1e7a0c2c2e905d61faa03ec4e9105620f418082110fea01f471b87150ec2082c1038d9f09ee16a436a8185103e20c42ef8031104901f671b87150ec21c4c38284fd041613ac27c84f3041208bc118807d104a00c41948327106218040ac849b0e8a37d47d1848110750846274883d060220ac33d85b3104a178c170822f04620e0c389870500fb181433d87970416081c03e881f0dce16bc17e882f10723fa43e6407d81ae082c0ff820704120a0c6918ce31a3e35541898c050476084476e802b00fa1b6a2f1c5b3104a13a441e83011056082c10384f70bbe1b5440f45df85c6192a2d9c20b04121952180c82b041608241808351064e059c3fa45af8416081c17f86d48b03110c2454301860220aa2b9c885092e21ea2b3c20b040e082419483270cc23e1a2a1c4eb09f2158a27bc4fd041613ac7e0441f8416081c17b82d905ae19640dd8394850b1ffc04b87aa83e707cc6fe41af835e20941a987fe835f0cec19e87f481af035c1428271083e06bc20e82730f7d06be0d7827311510a1614280d704e62324138841e84af1e0c72d8256899f41341b144638cf6412a20fc28501ae06bc20f84630f75107e14280d7035e109c20f88a4899b) (ReplayFast.packedGroup 6 0x54103800d00ea08d42fc85c70f56186c77280648b8f035c12c83ed04fd019608b82e501ae082c0ff820704120a0c6a78c031a42347467082cd00ca08dc11d82130a1608342e38ee088c70dfc2318481003f1e7c188801f001a1e6c0898101099232c2231c5af0f4e0b94240879a870705741c1439f8d26388a1bfc01d01ae09641c5827e86230dfc1cf847d06210e7e1bf85a900420074320847d02160e7c3e3827b0b5e0db41b287ad0f4e130470e82e31e621eda1cfc5a9003a190423e84230217007419884fd09d613e427987bb106a09ec468889105d619ec231860102150dfe00e84fd1be50c4618888c908461efa188c42508421eea010c0210622180c1bf85e304f60e7a2f1c4190bc50dfe4548895083a39f4464431180420c4430280210abe397c1bf801d06ca00c420c81e3003a0cc445288af11c6228a302c37f003a0b262af836c80430084301827b0f7d008601087ad0c121f1c3d886030f7e0b240f381df0f7611fc3cd42c98f461eb433d86050f5600c43db8257092a125c73187ba84af1eb433d801d066236a438a876104ad00863d686090f8e0074198879f00420da401882c90f6d1826301855f0f7d181600e833101ae08dc6ec8da88c07109420b87b08bc739f444345df8a1e158a2e9c05b184117260f580a7098216ee27b819e816b059c05a45b79a0e0aac671459983da0d842cc45b3818a008a2c6c4f30a52149c02f80228b0319a432d85fe8aef14ac81b4573845209b22b3c4c102d206041f080a907f9003e00785b68893003c224407f801e01fa0dfc00f037d13fe00785d282e3003c0b844fb801e412227bc00f1ced13a6007904489c3003c72644bb801e414a258c00f1fc112be007866e895b003c8064491801e2592244c00f1fc511ee0078b32888b003c6164429801e3bca213c00f1dd504160078104883f003c75b441b801e394a1f5c00f0aed0f5e0078e868743003c3a14387801e378a1b9c00f0c19047e007811e823b003c08e4123801e048a011c00f00450dc600784fe868b40f462540b18416081c058885e867f16041fe433383be406218ac48f0735039e0e380e6861f02f448c4307866218ea02ec05d0d690be6288902081671a0405942eb9be20072145c16b05150b1e0628698847b1434187421185f21b7a071c1e701c506b62538fb8817f003c12c80d7017d06a624d8f9c8303129c72b40b385ea2b7203ec3571f5500ae1b985c8803b0844059807d005606040d682eb047a0074415881f035220cc75d87130e0a3bbc0b4861b10610076015801d097a035c0598237030200ac053802b047a368c104807d0416348c1038d1b05d606040f580df045e34a4163886908422192175c1810056029c015818103d6007417584b11ce50bae175818100560074105801b09f2081c1f584c51626369411782d685d7082c103802b003a13146d281a505be19643308370851315a41d141ad84f20606059807d0056007406b820b0412076c0f689dd0b3206b420f81811d9a21a20d6c1ad005600740ed81ed0b322774059807d01ae082c104841f030208dc69182890506218a144c1611d1d06b600e802b03b6277406b87bf0ad20c140d6867d0f8506b6059802b003a07b42cc87b70c16132c4ee807d060a107c3e190050f4d02ce06b82590166084413f820b0412007460d8211110202cc3d5802b13ba0bdc182830310b6220c19f87d68167084400e820b0412306c6d980b310f901f603e81ad04f20a220d6c02b003a12f403e820b0412306c0d6887c85130a24015801d097a082c1048c1b066a22442af842106890a26015801d097a20cc2af8eca84ab09f441b423d803a130c0154185817a36d203ec07d0666061403e833b105506a600e84bd005501f61058209003a306c0c2807d10e5061613d802b0416082400e8c1b03b61a3c0c287ab1102388c0c3c42710f90616015801d03b607b44ee85990676060606b837509fa13ac27c84f3060a0c0c17b87a3106e20c441d8fa3103e02bc2b484cb030101f61a388248093272c0c2886c805701241058209003a306c03e87ff0056035c08d81870416082469181a919a9061e11b87f48237007c006847f022501f600e80d704b2046c03e802b1b66007208dc37f04f2046c1058209003a306c06b801b001a1e8c3d580ab030d046e01580d706ea13f410584eb003613e4279800d019202bc0eb804902360dfc6f5823d02b602ac12a841f060a0c0c40f883b1f460a0c59e86a084ab061c06b423d8056046c6f580490192082c104801d1836007c00d800d0156209404b8c5918860c0c08982a7186d046e10880d70192046a0d7c8990b5e217a0c3c237030d02c65f087d88093082c104801d183606ba015c02b1066012413e8eca809300ac10880b0805700ac1058209003a306c06b823710fa035c11b820b0412007460d855f016500ae015804904f209ec058c7a31066109c41b402b809220cc05880490416082400e8c1b01ae08f413e882b0f2e1fd441b83a10b7615a434f8d230056335211ec20b0412007460d80d710561fd43d183a102b602bc75d864f0e25076e06b811b84b209fa058c0490416082400e8c1b104901261058209003a306c024887d016221cc08d81ad84fa02ce21088808163082c104801d183609e43d5842704f62202024c2eb04f20824024834119aa)) (q (ReplayFast.packedGroup 6 0x33c46d41b5892a07240ed845503820fe40cf81b5019508ee0ed845508a6011c11d8ac104af0ad4571423b892a07240ed845503820fe40cf83ef08a6046c11d817b057e2e840658bac84770afc55942378e6a1cc426f41db83b608dc22b8b93008e2d6415a8af883b70f0c0ed4237808e125411b845d1e8208ec5608ae3053e2af211dcf41008e08ec5b582ab167108ee7a082b7053a2d3a11bc5f5039a134426a81c12056121210bc6410ea1084e109821715820ab4562421785660ae45a9421395de2adc1578af283b7046c57e811b008e2d6c1598acd056a115c5d0410b85ca27c2061c03b0225011e11284d109aa042c02385f70fe1011e0238a630216114c57c81db15f2298c08d83c715f9011e02382310001011e0858453046e042c26884d50cd6135c2fb848502aa0a9c023821314e6166c1e68b810776004c76b8292808f141c061822b09aa135c1e28f8307a61c8453a8a690dc60eec2cd80470026085a11bc537160a042a109caf9054e2d020a5c15509a213542fe84848237135426b83f2821708c40a580fd021612541fc811a8297042c11b823b086200041fc83cf16de0f540cb8213029629ca11dc3f9057600041e78b92846f042c1fc8aac84270e2c1b1803f0cca07247a98759065e09c438c411b88ba3d0408d410b8002042c109822f07aa298a109c00104260f541178a8884270afc592410b8426125426a84d3046e2acc04d80fd1e86042a11bc2bf01362a6a109c49516162a3c04d80fd055611747a08aea83ff23e4479849711e9076e1e98000836b1adc55b41af953e2d7a0c3c3f908b9046e085872f15c5042e4788b4f054e2c2a068c16903020eac2b340b18b160f7a057c5570aba0dc204bc5590ac213a2034c1df0d023df2032c0c1018a107a018c0ef0e75008621983be803f082c10382fd17c1006e00d820b040e007c170827b004200c403280b105e21fac5f0886c80cb0b141738186806300842d7848106cd008617982e505de06ba00fc01b04f6007c032801d06be035c00d80310662397c01080af00d22244468810b03c60e042d5871b119a1ae424080d100ce1f92034c01f003a0d7c211802080cb00741b2855f003500c600d827b0062025400f801b003a0cc42af82eb06ca397c300832108462244468810b03c60e0472e85ab0e2e125446686c31c5216bc3f2846110c900c600f801b04f6157c010c01b0f5a00743e383651cbe00c43dd87b703ce125c12b401f803a006c13d82c88037025c188801d01ae006c0ed838b004220dc2a1823706ba220200dc01d03b6006c1b08542803700741c580d70ad201a404b801f0622006c00680ab0236150c1ae82cb036a20941428065188106d601080d7041607fc10382370476097440f87970fea0794141815b19c2315c68e81b5005e142c10986070db10b2e10582091a9e1c1c40f82831049046e00e838b00d2025c18884eb09f21a0c12e8563003600340558311003a082c104835d104a21f4142870700ca046c1a2425d8042035c1058237103e20cc141811b1a9e3384129c2bf192d06d606b80af003a0cc41ba83130e121c34385870f0dfe1bd412e8253036a1944166425385961e22034c2c5012e01a418880d704b2007427e820b09d613e410384f3041209fc2d7838b1076008416c82d7046e19840e1832f0601025e03484fd041613ac27c820709e608241708097058a1b5416c82d711aa19840e1832f0602094c41d409780d2007427584f9012e0b94177885f06fe0d6c180437f812e0b9440f825310d1025e0348311012e0fb424080d7041608243e6837f0fa50fb606b84fd041613ac27c84f3041221b441d837f850608dc23182b519a1094e00f8311003a0cc406b82371bce118c37982b504a50d9e3ec82e30fa5061e43682e31131025e06b825904fe01a400f801d09d613e42b1835d110622043eb8483030d01a600f801d01ae082c104836705c20bc417382f301620e3c1f684cb0b560ad414f82b719a231dc11b837f099201a461f80970ff5132e1b382e105ce0bcc17880b107da007418880d709d613e4231823709920d6c42d44c98416081c10482d917c20b5c3308fbb0fad118e10582091a4e0a6c66f43ed8416081c40f8be10f990d9e1b381db106e39f4266437f803a006c006856486cf0c4406b8259003a082c00d8209001a09fc1c583671a9e33f438382a70156065c658436781ae0c4400e825904fe0e2c0108237071e13ac00d84f9001a16ac032806901563104142835b86ba158a034c01d07da0d8444240658622008400e820b0036003412682a9057e315c2b284c88043082c1048d2119a60aa4698401f803a0cc406b83750416081c10487bf0ad20dfc03287c30cfa007c3db84cb00421e9c16c82d70b8219840e1832f0f56182c0b087a31dc63962010c01f0f6e1efc03287c30cfa0dfc06b85690622007419882590036082400682e70b8a3cec3d5827f0f460d6c1ae80ab06ce1f1a00fc0650f860dfc18880d70416081c10480310f56007c0978be10f4e0b9c1418d4f1a42347467085ad057e08dc03484c9029a300a00fc37f00ca1f0c01887ab0042082c103879b08c60bcc3d3801f05b2198472a406586fe16bc3d3806500621eac24084638506035c10582090f360b9469082370f450196240879b06fe1edc23185af0f4e1e4c188801d0662) (ReplayFast.packedGroup 6 0x3e2c68741db8c66076a332c5150eb6158a32ec5610ab2175232ac2151d65182600886088ca30f946da43218d2a0c82327c001077d192e0f5819e8403052c100463b8baa012a319c66106360b6a155ccfd19c20aac63c462d80020eea315c68903b5042e08589608c531524313c61706e1188e31185d706e10df65cd83cf06f90bb64f882ed143918960f088e08c37169c0e0843502591866115845c8c2b003c2c045f39d8e25322eac5d90baa0dc20b1c1bd02c517a62f485f3009518361be813d07a62e6a305c54d06e1182600c812c8c0f190c1b6460580960cbc0e685dc863b0c7404689268c0718d431e804a85070a0c18585fb8bda17ec02544fd98da13f463442ed85da25822f1c35912cd0f1e5e68c5f078e31821ebc05b07ad174e5fb83d11a55171e21e8484832b06540f788270909140680d85008b8b11ac02345b79a560f3c69745ad8b6e16b460e45b78b5a0f2c6c445ad87920f5460c45a189d217fa2cec6450cc214d41b9459389f2158a16ac20f14b2073416a82c906e115de23a8e328adb2eec20a890c834307140de81a08acf198432b85fe8acb15945f783d51a1515961e783d117e50be633182f90c89151e6b582bf194513f61e98bce89f313a408d44eb8c6e085226fcd0507a62fb226bcfc30889050e0a18151008d135615b8d0689a7052c11144d189ee011a266c0db01a6011a265c04f1f1911be0e281cb01f5118e23784628093012444c87d905da217a241c421090513265018f0d0c31120e20a89f888df3f2420c89d888c723fc481443b805e373421d44618a9a3e5221dc02f1cf510c60e682928857105c4d443ed87da28cc20c893487db108c7f843df8eea386c54f416f82de05ac01143d788de39fa1e2c42701bd0e860de8e50873b3784194439793e616dc63d43878866129c77640bf817e09b202cc05900aa011a1bfc0dd008d0dd65bd82a916750b2e01d82ca86cf184c1ae864486c3044448f435b8ae236d42078f9e868b023402343218ba233aa188c1d905de2f62180c04709ee0b2a175c50f0742257a000c0010ba50b9e0008576816300040584275800209d2166c0010b410b2e0008dd4859300042a342c5800218ca142c0011b710a0e0008b9684830004120425d800210ea03bc00100ed095e0008b78848f000481a423980023f72115c0010b390856000904e8427000481c42018002326a0edc00120a1074e0008b8c83a300046ed41cd800239aa0e4c001146907060008ed4836b00041eb41af80021e1a0a5c0011c05046e000838681db00042b640eb800203aa04dc00101d9012e0008672808f00040e94037800216747a84033800206246ea4031881e3a02014c001040e18bc31b85591c060dc2002c029019e2f5a000c00500961144018811b000217f414140018002046c01880050096134426a8485089a055457c83c714c500060008031057e026a000c00500961134019811b075a00c4000814b008d000601b8001078a046e0e081b5023610ac00081af03920f4c01b41c9800a113402541c1800a012c57e811b0856000453183d3089a2be20dac033159a0afc5d041af80662a2415f8a5e806f00cc5c982bf159500c6018803316d62bbc15f80371581032e00c8246813708c42184087800e3a6a026c8df05c62382023ca8917260f1c5d04031800a012c0198451006100de0028451009500ce002844f009500c60188b0b056e2ada018c2b304ad0016002812f09a200c40e48f4a8063001409781b508a600c4065800108620acc5414031808e00c45ac80cb00020f4c53583c503a100c6002812f0196011c32e84d109aa19ac16240058062114c02381af04ba032c0008031204600dc1538b3901fa141c26984d5153e2d7c07282130cd6073410782dd0b360a4418b8b21073a00cc0e08a6b04022d647c1842b0e421c9c5ad86e30dc2013410a820d0472001201bc1af008e19ac0e680cb0062408c10782dd000209742838201045610c404d845b0896369c54a8b5916be2ce41cb8f83006e164c390808716b906be065803105962c12018c25d035e0acc0d7825d0382032c218809b056a0ab414d8a8915662d3c5be814d006106be065825d0382011c5358b6b035e2a540ed8431050a0aa459c4285808e2dac0a682bb00622d4a0edc047050a125407e81db08ba3d0459c41af8196000412e8507008e0a145ac8f830e4e1af40d7809a850b011c164842b059a0a145ad42cd8196115421882cb85660972164c04704ba070453582b515110b162298f6e850b032c141c3c9000106be02384d509a605ec016810303b603940d78b3884bb0974065804715de2be42298b0b07f22a3c15b809a84bb032c00081c114c610ac1e28afc83b7011c14e82ab16d507462158b5a8393032c023865d0cd6115c2ff41c180c2011c0659023041e08d20dac0cb008e197426884d50cd63dba065c047092a07440e684d10382072426984d703b61154119815707f2067c06f81b501960a0c4a0823b8abe2472065c1b5092a07240ed845503820fe40cf83ef04ba08cc08d8a7514ee032c52d41b583b611541f7825d02362b34568823b03690a0e24a81c903b611540e083f9033e0fbc12e811b008e04c45ad8b5d152a032e0bd80ca84bb076c22a844315aa011c5af823314f204c40e081cd02ae12540e881c907f2067c55280df02f6))))) (q (q (q (ReplayFast.packedGroup 6 0xf9a3f4c3a51f6905fe3ec817f02fa30d23f3cbe717d9068e27b81a286a736ec1cd433b86a61bdc19d89988fcb08943c0827e8fc7002452547e182ca3fba3efc77d00950d561a3833b06aa28223eec1110212008a2efc51d1f6d152e2a585de89f713ec13f47db8a9a09823eccca31ace05ec62e45a381de27d42d1828e8faf103c13f47d58a9a3efc73047d38196012a388c30303e51b86149829101ea37ea2a3c21904fd09ae1358f9e89ab1b8436b42bd843210f2158c2bd0fa60ac426a8c7a85630ac41578c88857b151c3888cfd057a31e2336c6590cd918a6314832c8fa70acc15682b5197502ce47c891711d602cc49d47c38816103432d87c2839f073c3388db4867f0cfc0b68dc88fa30dec16982c88f9f36d42068579077d16962d280f90f55132e26580748f5716cc23d8db4827b2e6c1ea813c80cb01946da47498322062c0d74521879e1d22281c00b0a4108f63d5823d1a1a140c68547cd85a60c6c02547cb8b6610423e4c379051d194601185b30ca114ae2958f188c5b2dcc31644df89be33fa3e0c7c1079e0f4461847c788e63a823e1c1bd09b91e560c78794865f18a43e1828d065d1f163178637048d1f0e0e1831905bd1f0661283d51b291ee63dc804a8b6703042d947bf886a169a1d2c65b07490ebe32c83ae8f7b0ecc36047bb85760ae47c8437586ea2bc23dcc14b0afd1ede1b986448f6b33fc6a882a91b0d168e2d189368f67047c16f47b185220c1a3d7c17918e11eb632b8ff48f5708f428585071b291ea630982cc8f4f03c4218470d834a37e404e42c38e1a0b0a152cbf5054a2fa2386c70d1a2e0a846af466d8cc219a433686228d731ae414947a185ce0dc212ecd0318f605ec62140cb8aa20c94065825c868b01941d0408981120d12379c7a10de62fba3d0c3c307a22fc20a0c1410bc708e4746434d869a1e8449f434d869a178a3d2c58904691b6636c85b90eb91e7e3cf88dc887319ec21c47a38aa60ff23d0c34f128d187e192861e8f3f23ec47e479b82521e6a3cec3c3185d186623a86191d411e6e0628ff28f333fdc73288ee8127072c04947978f321e5c4b0479985e60bbc50e479785e225f23cac109031200040114793854e352a2dec5b50b7a0dc23c7cc15057e2f6a30fc5510c3d1e0e7578782882703c414943d787ae104a3c6c5270c9d1e263018dfc8f0f07441b847858baa0b723c1c43d077224c429782dc8f0315f4063826c8eff012c17385dc852f03c414b44b7894e12da04dc0d301351df61318fd68937126c49545478a8e33ba14ac0f105291dee34a8b0e8ef311ec205473189ea1cc23b4c769077d1dc63a7810108551db65088349085504ce3c881328ed70b4418c8046872f0e5c15d82a11ab50e5e68682a519c90c1e18383968ed337bc17347658c6e18bc31d476193ca10544ed475f83260634023470b804603c6078870a8adf02bc2b785348ebb19b432f85fe8eb732bc67d82a71a991d5e28a82c90c5e158a3aace1b0ee91ae607a80f10d720a420d4cfeb03511d4e34485fe8ea32844177874f9f0225b420a897a8273040409c407f80fe16023a4c3c319851d1e7958f190af206123a2c11b0c0600720d4c1010351168634485a08e871a24322463b86f618ea124c16704911cee33486630b4e11ea215c9ab085626d2398c4e70ac51cbe21783fc8e4f11ec2084721889e0ff238ac5d509c1189e26c862680531584014406985ea01a20c0c71303011bde1a389828d4f1a9c37b44d78b06135a2b9c57d0ae51bf62d186fc86cf1a3c1b340af815e1c4e13e801a8297083c0a5471185720aec658470f82b63ab2386c2bb054a33a216bc2d705ba082c2ea44e19f5e1382176ca6505d9042e08582ef05c6256a2c6c5250a4e12140918471086e1632385c0f5008d1c1634885fe8923124412447039e3e11c2124c08d04911c06091846500bd188e311804a8dff1bfc4a746f78dee3bfc4eb46ff929625547c4893c89270d2c24946fd86360a42335c485088e2ad21a8c3511295039e0b480e6866f0cdc593435192aa0d4449e40e7838e039c0b3866a8df707ac05380de8def0d2c1a48990899f133c1b646f58d8e0b72379c3cb1a1105be27b816e829729640a546f18aba03b2354c1eb1c5e1aa20fcc1f901bd1bb600e81a3034a00ec27b417182e21232372c24d17f11b8e623824f19b51b86128824b18a5024e0e18093023d1b7e60b856504962fea36cc55b0aaa162c2c484e90b4218bc05846d79a6e31ac1268d028da70dec08f8023008e03d416f4683a016382a0e9c0a703d6375c8058e2f01be074c34146cf814e1b2e717864a8667045c19946c7895a402a362ce2109091b062eb85348d7b34ac62f824d19e11ae61bc804686870d0c1ea83d11add0d0e60783cf182505be0b7836886831544121433586820cd44cc834313491ade23b8f188d6b0f2c67946a9889a067a109c5671b36084a1acc5250bb90cd619a834f133d0d061a6835906822822353c34706a60d544d246a38baa391a2a4c5490c3d1a860468f588d3f175416f4619842a186234dc50f0ce512c605280a109611a66314832e8d27143c82390250c7a18d41234683816e106a313c9a7093a125c4d940ed86f2012c07686268cf3050c7a346779f363db41fe46758c821454339c2c90ac519be30e8f688cd70b2430f46339c0a) (q (ReplayFast.packedGroup 6 0x265206dc2e104f2190c1988e2f04fa036c09c812d142238ac00f827d027a10843b18a1912c6126408081c1190a093461c412d84fa38bc198813906621c7c24c801f1d920e0413e813d08420a043b1812d0e9e38ac4bb40db85c209e413886430662007c06d817312c204f40808763059e0f5411c8cca859f2f1c5ea42398e460796649824d187505ce00f82791d920cc417083810e2e1ce413880db04fa04f41408763025a25ec00f895705c215a41d183c90a7225f417f84750c3d04b638d86cd0e2e1be4361812c81b7007c13e89d1137a253c4f286850ad2036c4dc4139884210544e989db0e3e38ac4bc412d82023d5409c82c107aa093464940db87aa0e8a05cc0db005602e413c819d0d4e38bc13e812d182d057600f827d0ee104b6398830707ee145c20f85630fd2257c31287d10bf61a7207ac421131902e606d802b04f207e405c9017033a1a9c13e9025077a16b206dc02b04f2164c1b6402b814e00aa020cc170dbe273a015c02b008203d417f868901a6036c57287a7060d03d6020801d0056007c13c822501a6036c18580f501e20b442668239014a008c1fc812d02e60a340ae87010305057621f818282b30f4c69c412d82ea1dd4254845c81eb007c185801d095a0b7c25f83ae808300ac13e80f504f20bfc344836304e2034c06d813d063203c402084310142029425780010fed03d6015801f04f2089406980db06c60c2c3b5864309e20c2c3738484805709e40f2827d00560bfc06980db0e621ae2015c0a50142079404a82e1003e09f418582cf05a20b4c26680d301b6056401580f50d3a007c13e86c50f361dc40ae40f5814a028413e83f9025a03d43ba817509461172096c3f507f604b20f2c1e5060d107e81280e9083d06760f58e2f033918a631e86350ab2188a30fc9731c92256a2f0d0250a2e150c07486988b27130436541c19a8a0f545ff412d88ba386c0e087310a8610fc380802280b7016c096457f85a2043c02344d788ba11941ef433b8dee0cec31644b1839a187c02544719e22275a213c2e7077d0f063738ee70781107e00e8628878b15fc3a24327899e0c9a191c50f04fa09c429d84d70b25083e1078a5905920a9631e86350c06099c3dc41f1803a0dcc3a1410f811a0c8c787829480e719b423840658b361b82020c0f10789007e039801f014e007c7178f72803f010406c801e80573f2c369401f80560dec0f8801f02420bf4416810f020e109c0208239083e122409386690f060fd4032402b8082036401542a1854a0a8415d8c0a8653184c2f0402b8d520ca422b814f090211dc015827d09621ac436b44b1846a38cc356432980821aa400e84b103e200ac02086a908ee11fc0a28303012a29b411c827d0462034c13884cd182e1a9c19487bb933a10844cd43298d5a184c0b587bb1fda0ca479b8e810fe91eee2b287bb182d1aa602080d904f21aa401584810ff11fee3fd8c09079e301a3fdc3d507a235623fcc36306f209f43498271046a3c7c35647f787ea281a354c14f071605540158041012a1aa45368041028a13323a5c6eb099d1aa613e8481038e00ac349836d1fb61904306415d82ba3e5c52646838b6a1c9a209c7d501d10f162098fc308610106039804083cb09e41b6404184f21aa40f88041021e041c0f283c48083010434146a980e638ba020c073029e0102316c9c9067a26121e9cbf907a634ca255ce3304da1e047f24041808212ac1c5801c8957010400e820b041238bc26741b180be05ba0abc6610cae1d5a020c23108ee377c015804107761ab2020c1f10056011400983c48057010405381f100560104039810d02ae113448f404180e6010208ec4771e5501060d8804103e200ac0ab81c304f20794050811c83cb082410584cf003906c60f8802b2016055e22a8156835738cc11a402b80e600ac053802b021a1aa2015c14f005505765088fdf085503ee4ff80ad882e27da015c231088605540a2848108fe11dc22682e106060bf413883f903e209f46eb8ddd01be38bc316802b0eda16b2015ce2f06da36ec19880ad04fa0eac07d8281149a10ac5088f9703b23f1438d874b02ba0794526842b14223e5c7e2871b0e96057438b873900560f244ff8e49148105762558421082a28b207dc0fb099e0824213402b82ba14e40d581b1140200ac52147f589da0ee23e4cc3117c60afc5f9415d8a72287452389b713de28c4799815d03b22f120f2cffb13f63d92071c0e303c91ec607187b103ba24423dac1cb01f616ca3d8c0e303ca25821cbc3970f6918961b287b083cb079431244f78036008c27b80aa88631f2421847a185921e823f9cc4519fd1dfe115877e8fe315642de47ed968a24fa3dec14b04451c166b483cf1ac502ce059892888df13a438240bf84da11bc05f47138e261b5c6cf8379039913de27b80fa813b0ac404e8d9e8067071c01947139d860ac2068c71301a10d561aa89ce8ae715e43de454f818e15ca135c54f04d5182e104860a84ab095400d461b8396186a2c6c4f30b1918161bc8604832b07a40ca4701800e1c023aec52719ad084e3ae821285f3196c17c42d584160b52019c1b900650cce17483328efb1df43e947eb9cc20d9c07447679a66093463446e385621d646cf46d7856227d46cf45a581261e12042c76719ce021448144d589aa1b8c36b43e78b4a) (ReplayFast.packedGroup 6 0x3312017c3f9007a0ef4029802f07de11dc3e7811c805f0fdc01e83bd00360fbc6668c89187a00bc029803d0466333c663847708863cac2958cc90ca2103c06080e10dd608dc64a86db049a3bf20dac55f0b1209ec11783f70982181c3538c16832f07140de819e8283051c16a843c80af38cc3c080570955044e0cd803f032e14740a08112832f0dd40cd818f0312006c05187dd00b211440cb8e71036a1e9418e803f0f2a043422385570aba12a424285fd094512a60918072894711543564375863a066c00d80a3007e1e541fa891d06ea103218ec19b031e062400d80a30fba016401f879508a2065c73881b508fa1d3425e8e6308b60c7411a449d8c4e293a18ec10d003613ec18e449b893a126a1bac01b033606f40e58081018a1f742f141c78a7e17e429d87b708b5066e2288455012a066c0e3845708aa02540cd86670cbe19141bc837706aa0dd20e3cf05038e0ddc0cb84ce891309f43a78a11015a1422160c51505821f1222dc50f204a0f5c2a0441f8ce2196c33485830d3509ae205826b0819105612f823487af17e42f5869a87a700bc1268f2e8123082c79480910e150e8e304808881273364049822f0745024e69682b51a860e8c00f8b2905660ab414d8c9101b2035406e82cb1a6a349401d80eb0e92082c7f6809306010f062888f0687472ff41ea8d41046234b41d18d430566324422d83d11a790eb62328f0087470ad469641558a2a257c7da85e90cc905261d68d6102aa05221ccc7eb04fd05561d18ced075a35841e783c91ab6357401e83bd029a05541cc8ca0877b014c03a43a3875a35841d183c91ab90e8e1de83a31ab50ef61d683cf1ac10e8e00f83ad1ac20f5460580c907460364117827104f2316c6a783bd12b2208416c43bd99da0eb46b085070666154c7558d26875b08cc60583ad07a2356a1d6c45519da328415982311a9d0e8e1d182291ac10e8e113814987aa302a0a0c14902810e661598d4e80bb0174719439780c6177a1c0c5d10ea50dfe0cb80631ea5050600f814086b7021c02780070066063c0d7434781aa0dfa199c03d00a611d4240874700e90c9e0478678863f188c213426d843a09b210dc21b04fd0c76244830a84cb09fc132823486330fac13f42f588fa1a4a174c27f060a277216fc1cb07ad0b46181827e859f093469742c586920d1c07a428784620a1a160c68b0a2218bc2aa858309d61e1a148c1a71dda3aa207ac0f5127a007c476847f0846262a143c2290f4903d6143898b01ea0a1c14842a1837a3662145c5ff0b9617340574287850e11f44c74287850e23b4212898d08e6262476d82a0850f11cc4c4828704fa263423e898f0a7219f420b898708f20eb41608276850f196c14582871316261c2b8898d084a388447642c185ea0b02143c419082e0a1a160c27913090a8613d898485170a2c07a429193160a2e13e842311d90a1e4c6827d11d908f600f827d14221d3c526842b1f2e26e211ccdd7000908ae22a83fc841b0a3c14880191e1d079618f87de8383023c1cd419d858a0ff20ccc01f0562367c3ac84c11ddd02b600f827d0e9e28441748483003e09f43a782e9015a404201ac399050e143c82384ff006905ce28784f9208d0566017820c827304e4320864308ba05cc09c831d0c86373c31e86350a9a2c7410486290c0618ec0ac80970efe006449286ea82e704e4321857d161a0ff20acc22b0c4610fa09cc54d06b603a202dc46b00b504b625f836681ff119436040b98d1a12e42b087b6813727043f382510dc901062358484800b08c404d801d03a6001400682ff013609c402084bf08aa03fc1cb8c1707a20a82020c01f0fc61bac13c827d0e6227d40318e2f064e1154020409b800a003417f8279017218d4321809b014e2c4c0c586fb016e1154096409b800a003413c82ff017209c431e8635003e021c23a842700c638bc04d875900861ab205cc27d0e620db41b289f5014e2c4c0cc818b04e21bec2f083fd016e40ec2a9866e81371f8c3a5400d8462003400e81d3001a09e400f800504e2026c3f186eb1c5e007c3f1827d0192115409c80b90d4e37ec3dd40b9847a02e209cce2f202e38842598657025b111c18a40b982b213f475584de801b09e400f830b000a089404d827d001a2c4c80581d31d9e082c2a183c11b6619aa006c279003e0c2c0028271044a026c3f1836d06c6181c3758db30ab218d42b0863d0516044c00680430c763ef423d90031f320e6a04dc0a7000a018e00f809a805715441224005846202e4015800504e209e4031830681ff1a241d287a90e85018e6d9819d1c5e09f425f85610fd2018c1f7818508561db407f8bd080c712fc1fe845d0aa6018a07fc3ef030a057406dc3d51971018e6fd8774800b02e40158005098a1b2a002c02b04f202e46d9833104fa036c09680050842268a002c01f005609e405c8db31d920cc417083810e2e1be406d812d0d0e1c7c13e80f508560d8c805813d08420a043b18811102a251403183d5000a07941604005804e001409c4063803e09f44a2820b06620b841c087170d86158431e8613066638e44cb89af0cba0a343e687a11f9d001607f87c900c605cc66e80791e7a00120b9c24d057e351a09cce17057e31cc1ea8bd2825b09c413c82e1003e09f44a189a1136a264c2b483a307aa14e419989b705fe))) (q (ReplayFast.packedGroup 6 0x82c1f341a3803a068a065c663019507561a68350834f14543b240d583a6035400b8dad0cc639520cec61309860d7c1c44199811209120bfc51d073505e62398a9e81773ba405d413983aa075c0ec88e0817711f425c80510e9a1584018854d041202ec2ea813904fd051e0a38d730796304a0a3c3c907aa304209cc30b082902ee01884b90e9a1a3402880bb04fe2c74131804a817715842a682090cc2198c3098373048637dc493840f002211cc1dd825f0a69014658e82f509721a3458e854d04120be40b981d10a4a184c3ab805108aa023611882b0806309c40184051a0864072018c0310aa61c64074851707fa1534122808d001200c438c80bb033a04e411e81f70472014209cc54d048a02340048279045e01461b681988063067400f854d04122c741228e610aa600240088019011a184c0188051027236cc0e7848502fe05e47ca8147068e037430d87ab002d05e60bf801f0062014409c8db3090a1534122819d097e39841b380190022154c38c80bb04120e943ea80c3034e10f44ac818502f1069e6d0837104420a4a0bfc22f006104e60288031097e067405d85170a9a09140468019163a007c061801f068e13c4233848480a3007c018854d048a08cc046819d00322c74344822f0702366c02883468063398430985530a9a2c7425f819d041204e40bf86890e86093c0d3850f050a17ac0e883c5006209aa0d3ce61033a184c3a1854d048a004458e820e801b003411a417f9b66153412280111f3e154c38c801f04121214805817f0a1e2a0427f8f130ced05fe58e819d097e398438c800d2016007c6d98485027215341228011041e0ebc0d387d482f310ac0bf87d918c605e465641a7834e1c0c11a420f8c2618f42698234827312fc278819d0492007c12783810272176c24241399cc21534122808d0176007c3f1824f049208d411085530ac2184c0ce854d04120dc41468dff0b4e18f410784430271093e0ce8b1d000909260ce8b1d000a154c2a68db30412143c2ea8e610c2609140088f9f163a007c12484ef0d620a341e281470f9d09262878209088a182c31585290b8d073e33684e9090902ee2a681eb039e02ec38c82491cc23d141af84511bf102ee0e784c3049e02ec00f81cf163a12f40f5854d04b618d4350804702561214131862a849f073c05d801f163a07ac2a6824f04b61a841af8047124e0e8c23682630c05096e0f5854d014e3b4a127c4c3039f09c40e7423d8a9a098480741cf8e3203a426085530a2e0ff20e0cb1d09d6166c13187d4833b09c42a686ab0a2a03a42dc86370c5e2c7400f8209082609142cd80190b7a0a4c1738b4b0d8906067b38dea827711343a6412982521fcc1e781148267132421082ec825304a4622824b04a20f3c62a4129a03e0f3c3b34017845e005a08acc4919ba093c80f40fb9efe1d8200bc19d08ea04540ce801f01f60dec09585db0f06005c7cc801f01b20d1c0e08676822f0b3c67d40fb84fa293400f874f00c209e45088f97015a077c12d87170d8604ec08b80fa822b037406c819d04fa007c3a78061047a04540948279039e28440c081df08561304376891f066203f4099423d803e0674199803d00c20d247e3805304f2115423a85c904790d2623a8f9a81f7120c07d4333845e06742ed833304f202b2199c27904fa06742eb8f3f0b9e29342ed85c104660184070801f04fa1d3c50881df1f2e122415f8b2a833b073c0ce431184fa007c3a8419d84fa067400f874f00c209e450881df1c721b0c38b877700c209f400f874f033a09e450881df1c721b0c38b813700c209f400f874f033a09e450881df1c721b0c38b86bf0e6e046451786491ead073e00f827d0e9e0bbc13c8a10833b3cd479c418183be0d243c88310820f2f8c1e78bde820b15e420581050666041c2bc8db50182102c2978185039e13b4271818103390c7665983cf1971067675a819d0ac5060608281070af236d4060840b0a4e061427984ed09c608bc2378eb50e41041e2bc840b076e061408281070af2102c1db8db5018206f40e284f30835041e2408ff8820b08bc2bc840b081e073c0c28db5037a14bc27684e3020a158c3c4827e820b138c27684ef09e615e420581cf030a0edc29783b31b6a030429981cb0f0a07142c580b10abe041401e8181004601d43b4810708a6110c3da831b0dad041627184ef09e615e420581cf030a149c1db852f076636d4060855f0162162c18e8ff91d6a0fec08281a101a21da418d85bf06f90c762bc840b076636d418e81c507fa12140a68f73089e0dd21d6c03d08fe01d218ec5791b6a06f418e86971c3d0dd613d836d05610c762bc8185081e39f413f42d58a2a158a070ccfb079233ca017c02f01c23302017c3ef005e0b541ba8cc50eba0ffc18e823317ca2b7c66383f9187a033c64483ad192a082428985270eba17ac2fc844d0592158c3a2803103e10eb61ed872907a500c6204840f08c200c439d801107590dd6017823307962f9216ac02f04662f9418e85130a82149c1e58cc4805f0b5401780c906ea2f941f78ccf1912141c56f8eab192a035406e82090a9a0f24662874704e212442e2402f86ea00bc5f2437587aa333a18ec589199e0c741ea8be4863b09f4070802f198103861e883cf17ca08cc667402f805e038216ac3f9187903861198ccf0792) (q (ReplayFast.packedGroup 6 0x7428a862f0c6e156432e83130052029c05180a90cda0dc401b81ed016a0a5c58a84f7017e017c13f822f072907b632085590a2a007433685950b7219741ac862f06260fe40f481ed0b720c2c4ac8d6c806f2a7c01b8eb903da2c5410e42598c8218fc7bb8daf08960fd40d240d784b2035c1f5425b84c63f420dbce0112de068412d4025804a06da100c6390c62012a0c5c5590c7a062c0c8863506a2197410043e783d2067c48f81c504b6381a1eec6130b1d036e06d8423084a27921edc63b09d20c2a1e2c5590abe149c0b943bb8ace1d0a10fc21f0f650d3e2cb80b0867f0d3c16a4327867e0da2040c08101060f1218cc4731e550c4e28a86370ab20b9c1b8430d8e7a127a049c08b064d01e603c807b01250bd6763827e84b7007c00d807100da096a175c00107750aae30a82f4854f0cf438742a58c820074160426d803609fc1f5897e84cf099c13f405188a60142134c63b0861014623f805084a733d467b848719f1091e625817b1a2d0876136827e81c30aac070802f054e0522070c2a904a501460288db303f611f42af847301c2087412180bb00ae09fa10ec68d097213740dd81b91b66006c32e855f07de15641d484bd03f61f0c10e86450c760d8c123869f051a0c62123c63b06a214b413483eb051a1a6210ec635043903863468db3003619742af855907560ea41238fa90c260bac11880e08483056c18940e18e2a0b6400c825680a336cc25e84b903f6014410e8363061a0fe41f7855f054a110c117824308fa11544ac80e104821d8c5d4424187ae03d412082bf02020b3c6bf4241991a32b46558c35048232a21ebc707057e32341268c34854b12e434681fb097a014410e836307de36cc2af827f081e13740de81b90ab20ea400d80bb209a09b41b8859f054a0f5c11a426d8af609b210ec3a91b66006c25c81fb0d1a02e42af83a504fe137410e81bd0b3a09b412180ba80a336cc00d84b903f61a341ed80b9074a1624028852904fe25ac26e43db8b1211f418e43d788fa0c2a04fc1051e3225a204ac095013d093e04a824e823f025408f400d812a003214bc095052d0f4e04a83d6874702541d143c5812a19e21dec09508b50b0604a82c0838f02540e343b7812a1d221bfc09506fd0c9e04a832681130254044431f812a0c7a1a3c095068d079604a81e480c702540314173812a05ca1cbc095084d0e2604a857e86fb02543b54323812a0c8a152c0950549043e04a810e86f702542584379812a0f121bbc0950f990dd604a87a086b702543be4355812a1f4a1a8c0950f710d3604a8618819702540654295812a0a521a4c0950f1903c604a80f0868302543394157812a055a19fc0950ebd0cde04a8674866b02543014333812a188a197c0950c9d0cae04a8654828702540a1431d812a1a4a141c0950505080604a8200860302542f442f9812a17ea17ac09509f1016604a805885db025418042cb812a0b2a01bc095006d00a604a80288003025400042e7812a0b9a058c095016109d604a8274859b025416642c9812a0b22142c0950509095e04a8256848f02541234215812a08520e8c09503a1073604a81cc835f02540d7411b812a046a075c09501d5012e04a804a808f025402342d58ada108c5dd42cf92a614e44a842af856a00ba135c33504d50a660ef864c84d703d419b8470818303043ee425f8fba069212dc09503d213420d3c3bf09e6008a0aac09502a9003e04a850f0bde179429d82c9001e19ca0accec70aa609aa06dcf751209023606d8bdd011a097c12d83ef02b2069c4b481050d6e090a0d3ccb9079232d408ec11d048505660d380db17ba096c1f78cb704be30dc63d808d1972056464787db05320f2465a429980a6090c1d6891d050f11dc3e7415982b2405436d873508320f6a12fc1a7186e31ec0468cb9019200c480a8c8e84b7023418e41a7811a0fe418e414182823c7a06dc08d01b5066e0d382d4811b08cc0468cb307a22f72046c4530119001604a8004833302540cc40cf855a0a641578c76812b025422a8453019e0de41bb819b06ca0d545bd8ac3056e2d420cdc19b003e157c533419b812a1154229819b06f60ddc4ac80cf15da2afc15f8b688337033c0cd8f030129033e06784530129033e14380cf04b608bc542425b84b6025458e83f9166a0ec455740cf850e096c0cd825f045e29fc0cd8095163a0fe40678b2f1d562aa2067c19b012a0fe40678aa884bf08bc14383d504be0b3a16fc50516cd0b3e15f8a5c850f08bc530819b07aa2c0a12dc19b0a0e3c8a0cdc25b0466066a12fc4550129096e1fc809482b3141c1268158827304e47f587ec840701b40388022812b0254101825b14fe2c0c12f8ad914f608bc5a4829b16c5097e12d809516060afc5e08afb054e2d22101c3d10405096e1e78202812b08cc04a819b9bae2a7204ac095033629b2120c5450e4a1ba41ee417d848205f40bd8c6c84831ebc6c5423987f20fdc0d28bd101e9041e60083d5020d06266fb8553065617ca08fc55304820d047e882390095027e04f8189023e1332127c2ff0dfa17ea124c01f0d89070632081c0848b066c1ad40cb8cae032a019c1c50065090e01e83bc847b08cc14342398cd20b7a071c7b109b2038a018c27d0061083e0cd839683ef129c19f41a989ce0cba0cac3570351063e0c7819483af) (ReplayFast.packedGroup 6 0x9044e282810b72025c17d82d904520e02066c07d13d627a400680f501be254416289e504aa033424c89e30c2215841e080fb035a11ea042c0df12a2040401989df03c204640428134819b078426d86c9054d01f6162807d13c9003616289e5001a27ac03ec0df00fa2542006c0cd004a1a5406f803313be003426285b913ba16641ee82fb13c6273436889c4819b009419883050ef500964e982c513ca037c4a8802505de201a012c02506620b2c4e982c5092a03344f181691dde03544f58339139a104c74840d58d1216e470740cd85960b144f289d30d0e00cc4ef80df12a2046424b89eb001a0b7c06d80fd1f65009616582c513ca274c343836f0066277c06f895103c204647048da9092a1c6c06a89e3092e27ac0ce800d139a0b7c727816101fa018401286cf019a241206ac2c50596095406a80da85970b144f289d30d0e00cc4ef80df12a204647d380f4858b037c4a8803313be39f44e98edb08fa27a2042c0670109037e23f801f01b500ce019847712a100ce162803304f2274a019c47313ca11d44f4903f0e2e1b0c01980df00c2161c3b789c4858b2414239842313c9037e58980fa806711cc019408584f22412019c9e5006601f44f54033806609e423980da806711cc4f280f5020204bc4e982ef058a201c24a849913c618441c3843306c6123c785808d0372071401983e10596037c04244139c4a021214fc38d04fd03860708149056a0a7a1a0c5dd0681102e61982b718950f362c486d88707111414242878226115c1434357981a35a41e68d6483eb139c0fa415b867a056a176c35707050a5e2b88296838f1a14176410f838a043a019c03f006506a628781c6832b13bc0d4417782ee0652202c7e10fc502e600e80b8821f06e4087429f853e0adc63b43a7800633ec15f8d7e853b153413086a1028505260178149053a03821a7c595069d07b60f68425093907d627a859b0d45008600d891d07c20e9c20284e307520ff40fa86631caa122c3f7802083eb0f846d68ebd038a07d2202c1ad08f612dc81281be842b085421743ff85660ab404643eb9212108448543c58846286a178ca1f05de0bc44c041dd83c607744b143c18d12025c025408f8b66008c0478db4877708bc1198580876303142028105820a0efa145c69105150eb62f385f10681023e0478046869717442704079819201e404c407d80fa136413c827b01b501f6211807d05de10841d840d1817a049c03782270b0e13841f287ce80fb01f407a842109b20ec41a5871f092e03441d643b193a609f447e43ad93c609f448040d184aa035448280d108c50116054804484a30c1c07c845c82b7056c752424b8d62384a08ad01f022a092c1288c5484bb023412e82b30fb10e6622a8453045e0ac21cac01712390dd6046900105660a74671416d82da15aa168cec704fe07ec1ba8ec70ac2156400d82d10b6a11ec0e7818a86eb19042b0801b05ea37f40de868285830dd46fe81bd003612fc1ca800f05810e5600d83a5078a10421bacdeb1239062e317818a85a3007c168436b871637a21b0cd051a020f345f6435b8a1e08221acc7d71239047e347835d023d0c8e2dc83ba863713b4272820883a30a140e8820885db1a0433d8a50811302241ad42dd98ce0afc6204295891a1eb4245428781b2001212bc04b0636095a12cc3930d39090e0ab8637042a0c4a105d0250e621cba104c23d0a81034e069858c83ff110c39d41eb86360da20b8c36b1ec618741f48e42825700b40bd81fe8007000c61a81710255000e0f5800317b507ae0b88ca507aa32bc63c85890a260f2c653844d0a4e411c1e0875d005e142c1d88c8d00620fbc207839882e305c41e88bda831718dc0254003800632940b8c3cf046632ba001c03d046632bc63c850707920fe41f78ca707ee30d465484530886014c656802f1956089c24385911916147c0018545191a082401887db02e2090c1d68287123505962c2858b065504ae1fc8ca4816f02dc0d0878e816f2fac64f8bd4814704ec48e403b84b20f443ce400d801a16e417084bd0abe15642b0803b00360ba42d080970a76046c2be891c807715842ac800d0b720b8401d85a104662c4c191403b8abe003417089dd097a081c10586d5002b042c210873e801b0b844ee8359001a02a405180a70036157c32e854709c100361708359097a003433485db0bb2157c32e801500360efc762803788f2005a006c00d05c20d6401b812b097a121201bc165001227740938faf098a3d3c2af827f03d602dc176864a801b0b841ac8faf006e13142af836104e200341138b1303161b2a006c1eb06be131416e84e105b2072c48f803b0c820a54358800c86c30b841ac89dd0abe131413f85471e9e0d842704037898a007401b8da5034a049c16e87dd098a27740b28eef0abe151a01bc037075d0d6617089dd12b10aae2b0855905550d4678d845c855f044c22e429784fa006c32842599b260f2c61241ff846e1abc78a41ed83fe126c4978499126906be7a380391ff23d6c36e81ae83430acc15740bf84f2007c2dc830b05a6166c105863f0c6e145431783751b8e2d2c242405f8c8218fc02f862f0c6e00dc02580b10a2a029c320801d097a24742da847a816b007c307827e806f00dc320863f00bf115c0d2403788ae190431f896f034209642af85950cd2)))) (q (q (ReplayFast.packedGroup 6 0x115c083402b800a09f413d807d045e051405c81fd0116157c28b8273047a0b8422a836d011a155c03b804105fe11d4015814f01ea040437f4041800a1134045855f00fa09ec1b68455045e08f42d6827d028a02e40fe83f904e602c40208199013502e6045800507de157c117814504fa01f41fc8517044a16142c5827b003608f41b68455089a110c23e84dd052a0c2c0dd80b10aae092c0a740b1811a03d408a8bd0811700142af807d04f61a9a043c0c50182065a03ec005045e0fe42c2823d08aa11340d2807d049e17dc09e407d87f211542268197000a398c03e83ef027e09ec13e822f028a038c49982d509260fb203ec55f000901de00285850b1609ec13e801b07b602c2002c0b9010e001403b827f00fa0226377891c80fb0014044807702aa18fc03e83fc8113022c03b8005010e247405c822f044a08c43f29031062e022205cc077000a247404383ef0fad022e043800500ee022c1f78358811701dc002891d010e001400d8077045e089413f87e504c61f6c8188ec7047e022c17f82fd01720b4c1928389009607a412c84c501aa063c3cd825e81731b9c06a408b810e00143f287db000a021c13f82630116043c0658282811708c411780898ff6159415487c0810f001400d8077060a0bdc181822f090a2474043845508a2115c22380ff019a1cc401083e513ea0e2c16181ed0fba08943cd40878716001403b891d06060c1424282f70036021c0ac804108d20ecc0458155060e0e4c1c88088810f01dc002808701b608bc11886de81171fc407f4087800a01dc28b83f9089a114c0d280ff004207b407484d501b501f60f0823a800b08bc0028279003e0554320801d00fa05f40c5865d061501f6117800500fa05543208279017e007c00e82250cd2029405087b31e1101f611780050a2a402c1128279003e01f43208559017e007434f8b3680ef01dc6d9807d845e05540024077810e07ec03e868d1dd217dc2ac8157003616f418585d900ee09fa043c15500fb01f4028851707ee1d347da80e907f2021c03e80510a2e0fdc3a6856308fa0c6c398902501d2257c117826d0fca07147ec836d065a09ac2d6408788aa065c4bf402b874600aa03ec4b3003639f423f847d01724094043807d1ea60c2c1b2836d07fa11cc223816703de388c08481111dda0cbc32b865b0f960c544a6808b06fa0e7203ec08708fa11fc05c87311cfa12cc22e815307ea065426e865700fa12943e380f302f212cc26e86571cfa061a03ec07d06d106560dd81bd03de0c9c03ec51d00f9054e73e847f08fa02e4043836d03de054a043c195022612cc00d847f08fa02e439881950346094404387e30735021e23f847d01721cc423981950036068c73e9025010e0efc17a41a388fa11fc73e84b303de388c08882870346101418586590e1a087a128c47d08fe02e4812835b163211cc128419588fa11fc05c902506b61cc42398195163209461dc815a832b12cc12887c68173158407f80b9097a006c117822504fe02ec12a866901ae0c2c0ca836284ab08bc05d82a112fd02e625a80ff075e0e9405c822f0462089413f80bb0a6a11cc02b40ff84aa0c0c1828279071608c41c882250ac207ec34784bf006a19141d28611090a15cc07f845d019a044c202903a84ab0e2c22a868f07ee0d9c17b83a5059a0c1a0ccc54d0331092e2ea837b0d3d07a61c881fc8393014c1cb418786d60d942a68261039105f60ab830082cb0cec30986a6829f1b7c1fc809a828b09ec0a7814502ca157c0f4823d08ee13040a983f5030e0f7c09e4165828a0c2402f816482a713040cf8e311f6105162af814f04f61a9c1b6808d04e608f460b83f90aae0fdc0a981450332026c11c80f5022b0f540be409b81360f5408a42418d6202143bc41e180360b442018242833b00f4265400f847a003c2fa824a801f08f41528641003a003a0b4c55b0aaa13a419a415b8c661ab41178d6d0d5a05a4159814d02b505a607e86ad055a0acc28080c302b714840ad4161840a0534043415b997a0f2465f41198286140a07ec6ad04fa08bc07e83950d5a08bc23e811881fb09f423c8a070cb615e42ba83f11b8e03f42c085150a3604d62b1801d0555046635680d90c6603f46b6827d1b66150c259820b056a2ed207ec01f04fa35b407e8279026503f600f84850a321ab207dc0e5090e08dc18640df81be108c212897a81bf239c21088e48187140c75383b70185035617e82ff090900d600e87b6800f001c1af801b0d1218d41738475079a0efc1748011124e015a003c6890c6a0b9c321803508ea001c7198f19046a0efc14284030fde0ff2003c68908ea38cc31a82e7077e0044003834b003600d428b82ab0abe0f042be81ff1fb60a7c1a44035806a1a243ae8212806b03546118f3f0a5e0cd418c803481ab02147578234806b00d411d40cd855e0ff2042c52706b500d625f801f006a12141f98322806b3abc13e847508d6119401a8395046901f670d87c6806709f400f802585e210843cb400d801a037c4a882f3001a037c4a882c513ca078401989df004a0f541e4871c804b0b144f2800d0cfe00cc4ef80df12a2078413b83cb1b8500364f4802500fa27ac00689cd06ba0ca2006c9e9001a03d401282c513ca03343618084819b27a400680f5067a0334323807d13d6009412a870902b6) (q (ReplayFast.packedGroup 6 0x3f4029812902de0d1c7138122809b40941df4045811e08cc02280fc809709e4020808f046603f400f815f008b20840684041811e08cc06c804104fa0034047823301b2032413c8271008a33ec6328d6f0a1a3aac21d85b70aa635da021c0d904f2012c026808f046609f402080430019010602083cf00621af2021c421009a018400f80450085013600f827d0265012e00f85870909011629c89d5003e09f416781370e2e1b0c0ef853900c20a6471c89c70b0e2782021c9c313a2253c03489e6808331940188116807b007c04a820e8073000408681b6803300046b48d0500320ffa015c009000d00666b482b508ae363a008c2190f09002e00c817e80131624004815b0b0a162c00581cd0161002e2c2827b0b1611542af808f07f21624004827d000202bc0058e2308fe0044330856f044202c41aa81eb005607540a3809b0f3e019c11c402b811a0d8415983568023162c04785890002052c11a400b8b1609ec22a808f0b12157c13e800907de25a41f6800b07ee0fe400082350296180405c85a9051616ac499400b80160fb2004c01104fa0004015823d1d5e1e0c2c2858b04f6084c11a8053040a023c795802308ca11dc22e800912b213040b28704805700442af80011d5e1e942c2858b1e5611d419540118022089c008823d04fa014c10285710abe006c000827b0b1609cc3c58023011e00ac1df809f076213bc04983f51c2a0fc42a4803908ba00f4101832b0cc209f423e8041123e069445982570086000c3ad83cf0f2633c2021c10b0846013417282ef120d010658f81650252097407a403d8a0605ac0a14039887e03dc08c402b8056004411e8573000210f42c5827d003600f4020813f0b6600e41fe40418002004411e858b087a15cc01e84650ae209f402982050036085422e403d8ae20044011866104f609f42af801b0002113c378803c8057004413e84770a05008e025846903910046000823d046a38cc2ae802a80170cfc23140098cae157c0048e2306d900262af836d04fa002c0008589004600240088f47052e1e9475786ac804700042c4800b0046010c260828b0cc60e6c02084848087157c30e83648083130413e801b058e021c14b87dd082211041a88044804709f400d81af0152064c0c687a500b2008a005c00104fa140c3d280190016198c32b86610aae157c2ae801b06da0d9472f80ed0a6214cc2428437095100f61b28712805714cc00085850b1609cc0a040078036145c000804300a20fe411d83f707de156420780db007a09040078689012e14ec22a803502360eac24081ff01be3e5401582290b4a001c02083d70d69010617280a2807b010c028823b07de1564000801b0a2e114c2d08041007a010c028823b07de103c28b801b08a6156400085a10082115411a802b04fe3c7c10880df00e6068409883d5190d01ce00083d5074d010622184530a2e115400d8001081a0104030802a808701cc02140a387d6108c21289fe8087114c0214073875601cc000813b08fe11f41b686650dc501ce1fc83ef0036145c7da902507ee0eac060891d014611cc0f784550772067c2dd8073011f01840474073834a006c10d80728183021c6da404387de006c28b8fb50e620fdc1fc8043075624743d581631b69010e28b83ef0e6202c402190250ac63ed400083ab123a3af415881d706da11a41c782c88087006c02180ef0f56247205fcbcd17ee09345f540b980020b541f6843903b2038c0f181e707ce23d205bc375019e000c15c82a319c102c6229800108aa038204cc001012e06ca047c453005501d603a845c8117143c29d85eb06f101f621e8381090901ee2da873080eb11d454f402f8a4a148c19a9024805b1c643d1402b800201f422a802d011601f401682bf08aa110c03a808f005a0fdc000802b005e121c0d08d7c805f00040d08d7a805711540178443000200ac1598d7a8057115401783f7000200ac1598d7c80571154017839907de0fe4000817b005603ec0d0814907ae13640fb8031053a02da016c07508aa110c1f7808f00f60fdc1fc80010162345c0178d15048e00b424380e501f6052411b84d903ee1abc35d80990206032409780b7833a246a058c07b07de08cc221845507ee02c46428c83190e164424380b90e5a1a94216845f016e0f2463f40b988aa0fdc64284431906121c1f783d91e2e100463a8c7f006200f2058c3f7000202c415b8cf8816f1d1c01e40b1805a01ec22183f707de00040bd82b719ee094c07d80e51b8a08dc39986af0e56026420e83d8811f0fe4000808f08163102047c3f90002023c0d08c66811f000415f808b8342000a03ac45507de000403a808b057e0ad4001408b834235e203accf519020adc689403d80a600f403a811d08ee041203ec00108aa02da03bceb3069e1992039c1c3038a06c202dc4bb023501060e583a100e61212015c0e50255001625d8200800300140da80050abe0004020822f000a051411285850b1609ec015848506160d941bb86e680570104002827b1cc60db2000c475000a01042c2827d003605a413d836d005608f42fb822f049e0004084860c800308bc002802b028a01042c2827d003605a413d836d0b160d9417c86170bda039c30e85f705fe089411e834d032204442b7805b05d60004047404180560014117823d0aca305c15d82b90f82) (ReplayFast.packedGroup 6 0x240ab8515019e02cc148800a809700240ab85151f6a09d480340498002056c1a1805301490116000805d046900e60048001037a031c6fe8040801b0114227800d00121cc4812804508a2012c01c808704660004024804106420242024c04507e201c2022c04b0072021c0068233011e002402283bb009e02f4061902500da0104024808880db09bc1c6838f06420d340b88f63033d013e02280010562011402780a4808b012c00680090089013e02583bb0012013c029805b88220142025c00d0012012c332806c8097023c01c804b0126121402d80a5088e03340278053048a3dac33086691b2210441cd406d811e00e40258093044e0004242843d010e117421a806c812700042278451056101c6044840f1e7d01b600080908097012c00680090e62089c0008039090a10f404380c30121012e0068009007202f4047844f01ad00e6006822700120004036851501264094398848108ee00e410b838f17c20d0201cc00d00da00242278071011e00e402580d681270024028800d00da145400480e9044e1e040204089801201f6763805080db0544004800d0e6240940a68233011e000415880e11ebe11dc197815a801b15642b082270466023c000800d010e02ac036809b00fa12140448447086a024614980e08113060c7b580a480db15842ac800d0156016c25f808f0012017c0c58f2d07fa31440608050801b000425f8227011e0024036807102a2022402f8641009607cc1fe8041001a1e04028400d8c821564004800d04c202440c4408980e20024049804b011202d2049c14d097e023c1fe809301b2039407c818281cb000407040a9801202a2071c0090b6218bc05880c080ab0f3c02a40df80121994022c515075900de3aa816c80570f1401b400d801a0112002c00500550376002821c81b700341a24099801a0262003c005000d002e002800a802300340084089800a022206cc00d0405035e006820a81ab00340fa40c3800a030a069c00501bd03460068382819f00340cd4021800a0082066c00502c1032e002829e819300341e040a3800a028a062c00d0485030600282d0817f001416040bd800a06ba05cc00504cd02ce00682688163003418940af800a036a056c005027102ae00681ce815300142a340a7800a044a052c0050409028600681a881270014049409f800a099204ec00d063d026e00685a0812f00340b94095801a1cea046c0050165021e002850281030034336407f800a1e6203cc00502ed01ce006872680df003431d406b801a0cca034c00d037d019e002903080c700147fe4061801a11ea02dc0051e8d0166006842880a3001448e404d800a2482021c00d06e50106002827e807f00341b8403d800a248a01bc005122500ce00288e8806300144774027800a23da012c0051271007e00288e0803b0014488401b800a245200cc005122d005e002892c802b0014487400d803600160008279001a009401b800d04f200540028279001a00dc1884005802e16bc363827900322c4c11685af0ba20db41b18689000a0a340ed83810aea112200cc019003a010200cc01f003209e40068037062200942e881b3003a14f429d811b00b63eb200fc279001a00dc00a401984f2003401b8019002b007c13e80148033006413c801d001a005c01286c70b86009c13e854b083e0612013c04d0aee11e2012c03700650066013800d0062009400b804307aa0062012c03704f2007400f827d045200942e88050806309e400680370159009e13c86a6801b003401e83a9002e38bc13e844308aa11342298003004e192c16e803f00b205ec07a803107de1c1c03c81850d663ed43a08621057e094c250405999f20afc6be403f802e38bc3258003006e057201ec3f9001b09e401e805900ce00341fd801f06fe0fd426b80e0807b019c0068031003a0ac46cf803f00c600f42d14059801a018413e8037001a007c1fa8a070e9e029c02c842a80cf005c007834280c300741fd8037002e007c1a1800f0a1e06a405280a101a60822006c031006e005c13e8e2f001a0cc41a183bd097e37ec77787ba801b005c1388031068614dc00686bd07a202fa006c03704fa003421089d1051226f202cc10106fe000a02accf1057e35c201bc4b309e200dc23e805504f2081c020801f04fa083c1b687311d660ac202ac47d006e005c0fc805504e2016432c86610492176c3de4059806e005c0fc805508fa36cc805827904e2081c13e8e210cae409411182db008209f43988031002e38bc1b6832d200e0272028c0170de900de23e8db3006e0c6c263404d8aea15e403f404b802e0204055404582ae0704189404397da01140258045056a010a025c23118190116022804b006200aa025c045003a0004004854d181a0ad414d83ff183e30146d3851508b2166c0cd80d70059011660b8bf9003200ac06483f9202a2f3a021c00f183d010600b81d2806f08d400bc22f008201ac0378043002e02f406e8045006e06141f2804b009a11d40d3404d81d603c4070404b8086005c022818507c6010401b877301b209f41f7851b061e062c00e820a809311d478c40458086005c020823304fa19a432d85810aea15e419b85150269010e23e80418082023c0218233063203f2020c0d90082010c047801f00de09e40258045009208cc07e805304fa36cc02680310466))) (q (q (ReplayFast.packedGroup 5 0xfc004807b000a000c004800b0ab2158400683b300860ed4347809d08ca000425f84031e1610244ee803f08d6020409686450b4e0e34078804702ea020c00383fc801b00140018561097e002c0048ec701820104347800d006a00e4220400d80020014001800900163b1c02080c1025a194c2ac8561010218d419a8061024a0a3c3df40058006003c31a8641001612fc00280090026003424280c9080e005400384bf00ea039200ac37f04550036000800b0026003406d40138002003c3208009001600542be80410af2004c1df80cb023e00343e783ef07ea1bcc01d82b50ba60f1c12680ae8027002400580150afa000425f800f0c8201041b385610cd2004c093828f012a111c0724015801a003c31a863d0016158400081d103561042007c00b001e00e42b08559000212fc071809b03e20e9452b400f80160024000800d090a07cc0208ec700ae0214004800103e610540204005894e0024002850f001e0c74017806907d217ac2fc81e5002a01042a78050802b00142878009001e00bc034831d07a61564068826f035a022a007c005001e129c050850f00120004042831b0ac602fc03e8040800b001400a80030e2202642424015800a09bc00684a70002005432085590ac2026c005848507c206b401b80db008a01ca00ac009094e0082002c009001a000411a809f1c6602e402d4003800639f40028009001a037c00b4003800a00240008003001e00540068343003200ac21284210039006628a800900020bbc17180d30146035409085bf0152170a00ac47d00ee000e004801500320e7c23f83bd0012006c00280010092000c02a83a680370bc42128062803300340048005002f00041de83430f820ad42b24015802a1a9c006800500120ef41b68c16802b11f4004801508fe0bc42399025000a00041ad815b1e320d0a00ac00b084a005c00d803100322c6433e85ab002a01e423f801e802f109403f800b0012071c23f80ad00c611cc1c2808d0e36124c58c86cd004e005c176803280170024028847f0012014473e803d001200b4026800b000a0004025806300a616ac014802480a735c41e183d1079e35d460a8f4d1afd012e00484250832077451b8493142500f6004802d00161992016c00908fa0142014c425082e00f2005c053097a001425f8d991dd206e400580a70fc6111c1a9400b80a636640de800b000206042ac8561000a002407082b1009603747d281828017014c3468001000a1454320863f09ba06ec22b80b70b361564014800b05ae0164016806480a70024028404f8b3618bc058404b8ab218d431e8317041a096c037400b8096156402f8637089e) (ReplayFast.packedGroup 2 0x6e425c81fb0d1a11cc005800d0c2637ec6ff8645009e0562006c00b001a3b1c719800e80130024065400f8012019a006c0090081001e00480bb000b001400185590ac2002c0048001001a11941d98043000e01042be840f057a0324062809707de11dc0c189590091001e00280030ab21584005800d0766)) (q (ReplayFast.packedGroup 1 0xc0068d9903f61a3425e800b0c6a0004064857d001100061b186350ac215640058001037606e400480111d8e15f4173806b0046001c302400d9b32) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23466 : (runProg 6 (evenMask 217) (s23466,get4 s23466 0) p23466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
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
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h82 h84 h86 h88 h102 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23466 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4146,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5648,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1978 40),Z6790,(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3124⟩,⟨⟨(R u65 Z221 65),Z4502,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z6019,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z7045 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u26 Z471 26),(R Z4794 u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1430,(R Z6220 u82 82),Z1430,Z1430⟩,⟨Z2541,(R Z7239 u82 82),Z2541,Z2541⟩,Z3578⟩,⟨⟨Z692,Z5054,Z692,Z692⟩,⟨(R Z1627 u24 24),Z6536,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7688,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4263 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),Z5823,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6839,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,Z3177⟩,⟨⟨(R u102 Z277 102),Z4628,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1293 26),Z6071,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z7106,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3319⟩,⟨⟨(R u79 Z544 79),Z4881,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1483,Z6304,Z1483,Z1483⟩,⟨(R u49 Z2610 49),Z7411,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3632⟩,⟨⟨Z720,Z5144,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6600,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2955 113),Z3980⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u86 86),Z5857,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6905 u82 82),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u118 Z3221 118)⟩,⟨⟨(R u79 Z341 79),Z4698,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1309 26),Z6124,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z7136,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3433⟩,⟨⟨(R u108 Z595 108),Z4916,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1508,Z6412,Z1508,Z1508⟩,⟨(R Z2694 u100 100),Z7465,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3746⟩,⟨⟨(R u79 Z746 79),(R Z5341 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,Z6706,Z1817,Z1817⟩,Z3018,Z4040⟩⟩,⟨⟨⟨Z141,Z4428,Z141,Z141⟩,⟨(R u88 Z1158 88),(R Z5962 u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2211 u44 44),Z6973,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨Z406,Z4740,Z406,Z406⟩,⟨Z1394,Z6167,Z1394,Z1394⟩,⟨(R u49 Z2524 49),(R Z7215 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩,⟨⟨(R u15 Z634 15),Z5008,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,Z6480,Z1542,Z1542⟩,⟨(R u118 (R u102 Z2796 102) 118),Z7631,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3847⟩,⟨⟨(R u15 Z765 15),(R Z5406 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1899 102),Z6744,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3094 u44 44),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5662,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2022,Z6815,Z2022,Z2022⟩,(R u63 Z3139 63)⟩,⟨⟨(R u65 Z232 65),Z4524,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1247,Z6028,Z1247,Z1247⟩,⟨Z2319,(R Z7052 u82 82),Z2319,Z2319⟩,(R u127 Z3291 127)⟩,⟨⟨(R u106 Z492 106),Z4834,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u84 Z1440 84),(R Z6231 u82 82),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2549 49),(R Z7248 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩,⟨⟨Z702,(R Z5082 u86 86),Z702,Z702⟩,⟨(R Z1631 u24 24),Z6558,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7702,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4268 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5827,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2083,Z6850,Z2083,Z2083⟩,(R Z3201 u54 54)⟩,⟨⟨(R u102 Z291 102),Z4638,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1297 26),Z6090,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u106 Z2380 106),Z7110,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3326⟩,⟨⟨(R u79 Z556 79),Z4893,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,Z6318,Z1495,Z1495⟩,⟨(R u113 Z2624 113),Z7423,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3661⟩,⟨⟨(R u15 Z726 15),Z5168,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6620,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2965,Z4000⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4328,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,Z5865,Z1075,Z1075⟩,⟨(R u106 Z2170 106),(R Z6914 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u63 Z3233 63)⟩,⟨⟨Z353,Z4710,Z353,Z353⟩,⟨Z1355,Z6131,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7162,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3452⟩,⟨⟨(R u108 Z604 108),(R Z4939 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u26 Z1512 26),Z6438,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7567,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3760⟩,⟨⟨(R u79 Z750 79),(R Z5352 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z6714 u82 82),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u63 Z3037 63),Z4048⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4458,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1168,Z5980,Z1168,Z1168⟩,⟨(R u108 Z2223 108),Z6982,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z426 1),Z4749,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,(R Z6182 u82 82),Z1400,Z1400⟩,⟨(R u113 Z2528 113),(R Z7223 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3524⟩,⟨⟨(R u79 Z648 79),Z5030,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1550 u86 86),Z6490,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 Z2815 63),Z7640,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3859⟩,⟨⟨(R u79 Z785 79),(R Z5415 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1906 102),(R Z6751 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3101,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4177,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,Z5728,Z934,Z934⟩,⟨(R Z2028 u104 104),Z6820,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z239 65),Z4538,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),Z6040,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2345,Z7074,Z2345,Z2345⟩,(R u127 Z3295 127)⟩,⟨⟨(R u106 Z503 106),Z4855,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1464,Z6246,Z1464,Z1464⟩,⟨(R u113 Z2569 113),(R Z7264 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3613⟩,⟨⟨Z709,(R Z5087 u86 86),Z709,Z709⟩,⟨(R u88 Z1649 88),Z6567,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2920 49),Z7738,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4294 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5833,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2108 u42 42),Z6882,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3210⟩,⟨⟨(R u15 Z314 15),Z4648,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1301 26),Z6099,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2384,Z7117,Z2384,Z2384⟩,Z3375⟩,⟨⟨Z579,Z4898,Z579,Z579⟩,⟨Z1500,Z6339,Z1500,Z1500⟩,⟨(R u113 Z2635 113),Z7433,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3697⟩,⟨⟨(R u15 Z731 15),Z5183,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,Z6660,Z1783,Z1783⟩,Z2992,Z4018⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4354,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1093,Z5872,Z1093,Z1093⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6936,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z374 u24 24),Z4718,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1370,Z6140,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7189 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3460⟩,⟨⟨(R u108 Z609 108),(R Z4949 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1516,Z6450,Z1516,Z1516⟩,⟨(R u113 Z2744 113),Z7578,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩,⟨⟨(R u79 Z755 79),(R Z5369 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6727,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R u127 Z3051 127),Z4062⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4468,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5991,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2241,Z7031,Z2241,Z2241⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z446 65),Z4760,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1407 26),(R Z6190 u82 82),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2532 113),(R Z7228 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3536⟩,⟨⟨(R u79 Z659 79),Z5042,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6498,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2840 127),Z7651,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3863⟩,⟨⟨(R u79 Z789 79),Z5604,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6755 u82 82),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,(R u108 Z3109 108),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z5744,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6830,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z269 u38 38),Z4546,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1289 26),Z6063,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2352,Z7096,Z2352,Z2352⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z519 15),Z4877,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,Z6260,Z1479,Z1479⟩,⟨(R u113 Z2575 113),(R Z7291 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3617⟩,⟨⟨Z716,Z5127,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6591,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2946 113),Z3959⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4306 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1026,Z5853,Z1026,Z1026⟩,⟨(R u106 Z2115 106),Z6897,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3216⟩,⟨⟨(R u79 Z331 79),Z4688,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1305 26),Z6106,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u102 Z2388 102),Z7125,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3397⟩,⟨⟨(R Z589 u44 44),Z4902,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,Z6404,Z1504,Z1504⟩,⟨(R u36 Z2664 36),Z7441,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3719⟩,⟨⟨(R u79 Z742 79),Z5191,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),Z6691,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u106 Z3003 106),Z4032⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4366,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z5954,Z1129,Z1129⟩,⟨(R u106 Z2181 106),Z6960,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u88 Z391 88),Z4732,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1389,Z6158,Z1389,Z1389⟩,⟨Z2454,(R Z7194 u82 82),Z2454,Z2454⟩,Z3467⟩,⟨⟨Z618,Z4980,Z618,Z618⟩,⟨Z1520,Z6456,Z1520,Z1520⟩,⟨(R u118 (R u102 Z2787 102) 118),Z7594,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3823⟩,⟨⟨(R u15 Z761 15),(R Z5393 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),Z6735,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3062 127),Z4078⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4490,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z6008,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 Z2274 108),(R Z7041 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z452 65),Z4767,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1426,(R Z6196 u82 82),Z1426,Z1426⟩,⟨(R u113 Z2536 113),(R Z7234 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3566⟩,⟨⟨Z688,Z5050,Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6524,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2849 127),Z7666,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3873⟩,⟨⟨(R u79 Z793 79),Z5629,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6782,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,(R u108 Z3114 108),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4148,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5650,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,Z6806,Z2015,Z2015⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z225 65),Z4506,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1236 26),Z6020,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2287 108),(R Z7047 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z481 u42 42),(R Z4795 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u84 Z1437 84),(R Z6222 u82 82),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2543 49),(R Z7244 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3579⟩,⟨⟨Z693,(R Z5076 u86 86),Z693,Z693⟩,⟨(R Z1628 u24 24),Z6538,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 Z2886 118),Z7693,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4264 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5824,Z969,Z969⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6845,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,Z3196⟩,⟨⟨(R u102 Z282 102),Z4630,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1294 26),Z6079,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u102 Z2376 102),Z7107,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3321⟩,⟨⟨(R u79 Z550 79),Z4882,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z6310,Z1490,Z1490⟩,⟨(R u113 Z2621 113),Z7412,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3637⟩,⟨⟨Z721,Z5145,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6607,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2956 113),(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4320,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1071 u86 86),Z5858,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6906 u82 82),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u118 Z3223 118)⟩,⟨⟨(R u79 Z343 79),Z4704,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1311 26),Z6126,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u106 Z2393 106),Z7142,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3434⟩,⟨⟨(R u108 Z600 108),Z4917,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1509,Z6414,Z1509,Z1509⟩,⟨Z2700,Z7467,Z2700,Z2700⟩,Z3756⟩,⟨⟨(R u79 Z747 79),(R Z5348 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6707,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u63 Z3024 63),Z4042⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4450,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u88 Z1159 88),(R Z5964 u82 82),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2214 u44 44),Z6978,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z414 1),Z4746,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1395 26),Z6168,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2525 113),(R Z7216 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3498⟩,⟨⟨(R u79 Z645 79),Z5009,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6482,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z7633,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,Z3848⟩,⟨⟨(R u15 Z766 15),(R Z5409 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1900 102),Z6745,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z3096 u44 44),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4172,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5681,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),Z6817,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z233 65),Z4532,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1273,Z6031,Z1273,Z1273⟩,⟨Z2342,Z7056,Z2342,Z2342⟩,(R u127 Z3292 127)⟩,⟨⟨Z496,Z4835,Z496,Z496⟩,⟨(R Z1443 u90 90),(R Z6232 u82 82),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2550 49),(R Z7254 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3594⟩,⟨⟨Z703,(R Z5084 u86 86),Z703,Z703⟩,⟨(R u88 Z1643 88),Z6559,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7727,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4270 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z5828,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2096,Z6852,Z2096,Z2096⟩,(R Z3202 u54 54)⟩,⟨⟨(R Z294 u86 86),Z4640,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1298 26),Z6091,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u106 Z2381 106),Z7112,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3327⟩,⟨⟨(R u79 Z557 79),Z4894,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,Z6334,Z1496,Z1496⟩,⟨(R u113 Z2632 113),Z7424,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3665⟩,⟨⟨(R u15 Z727 15),Z5169,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6627,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u26 Z2978 26),Z4002⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4338,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1081,Z5867,Z1081,Z1081⟩,⟨(R u106 Z2172 106),(R Z6916 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u40 Z357 40),Z4712,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1361,Z6132,Z1361,Z1361⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7167,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3454⟩,⟨⟨Z605,(R Z4941 u86 86),Z605,Z605⟩,⟨(R u26 Z1513 26),Z6440,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7568,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3762⟩,⟨⟨(R u79 Z751 79),(R Z5359 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6716,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R u127 Z3045 127),Z4052⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4460,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1171,Z5984,Z1171,Z1171⟩,⟨(R u108 Z2224 108),Z6988,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z434 65),Z4750,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z6184 u82 82),Z1401,Z1401⟩,⟨(R u113 Z2529 113),(R Z7224 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3527⟩,⟨⟨(R u79 Z656 79),Z5032,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6492,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u63 Z2826 63),Z7642,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3860⟩,⟨⟨(R u79 Z786 79),(R Z5416 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z6752 u82 82),Z1923,Z1923⟩,(R u108 Z3105 108),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4178,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5729,Z935,Z935⟩,⟨Z2029,Z6826,Z2029,Z2029⟩,(R u127 Z3154 127)⟩,⟨⟨Z244,Z4540,Z244,Z244⟩,⟨(R Z1285 u90 90),Z6043,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,Z7079,Z2347,Z2347⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z506 u90 90),Z4856,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1470,Z6248,Z1470,Z1470⟩,⟨(R u113 Z2570 113),(R Z7271 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3614⟩,⟨⟨Z711,Z5098,Z711,Z711⟩,⟨(R u88 Z1650 88),Z6568,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2932 49),Z7740,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4298 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5834,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2110 106),(R Z6884 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u118 Z3211 118)⟩,⟨⟨(R u15 Z317 15),Z4678,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1302 26),Z6100,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z7118,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3376⟩,⟨⟨Z586,Z4899,Z586,Z586⟩,⟨(R u26 Z1501 26),Z6340,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2636 113),Z7434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3701⟩,⟨⟨(R u15 Z732 15),Z5184,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z6663,Z1808,Z1808⟩,(R u106 Z2994 106),Z4020⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4356,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5915,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6942,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u88 Z382 88),Z4720,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1371,Z6147,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7190 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3462⟩,⟨⟨(R u108 Z610 108),(R Z4950 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u26 Z1517 26),Z6452,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2745 113),Z7584,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3767⟩,⟨⟨(R u79 Z757 79),(R Z5370 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1834 36),Z6730,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z3056 127),Z4070⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4470,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5992,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z7035,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z447 65),Z4763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1410 26),(R Z6192 u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2533 113),(R Z7229 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3538⟩,⟨⟨(R u79 Z660 79),Z5043,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6500,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2841 127),Z7657,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3864⟩,⟨⟨(R u79 Z790 79),Z5605,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1959 102),(R Z6761 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3110,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z949 84),Z5747,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z2038 40),Z6835,(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z270 u38 38),Z4548,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u26 Z1290 26),Z6064,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2358,Z7097,Z2358,Z2358⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z531 15),Z4878,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,Z6280,Z1480,Z1480⟩,⟨Z2594,Z7296,Z2594,Z2594⟩,Z3618⟩,⟨⟨Z717,Z5134,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6592,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2947 113),Z3974⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4308 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,Z5854,Z1038,Z1038⟩,⟨(R u106 Z2116 106),Z6898,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u118 Z3217 118)⟩,⟨⟨(R u79 Z334 79),Z4692,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1306 26),Z6118,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u102 Z2389 102),Z7127,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3412⟩,⟨⟨(R Z590 u44 44),Z4903,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1505 26),Z6406,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u84 Z2682 84),Z7443,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3739⟩,⟨⟨(R u79 Z743 79),(R Z5315 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),Z6692,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u106 Z3005 106),Z4034⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4422,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z5956,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2182 106),Z6970,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u88 Z393 88),Z4733,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1390,Z6159,Z1390,Z1390⟩,⟨(R Z2477 u44 44),(R Z7198 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3488⟩,⟨⟨(R u15 Z621 15),Z4987,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,Z6460,Z1529,Z1529⟩,⟨(R u118 Z2790 118),Z7596,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3829⟩,⟨⟨(R u15 Z762 15),(R Z5394 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z6736,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3063 127),Z4080⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4494,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z6014,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u108 Z2275 108),(R Z7042 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u63 Z3268 63)⟩,⟨⟨Z455,(R Z4786 u86 86),Z455,Z455⟩,⟨Z1427,(R Z6198 u82 82),Z1427,Z1427⟩,⟨(R u113 Z2537 113),(R Z7235 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3572⟩,⟨⟨Z689,Z5051,Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6530,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2850 127),Z7677,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3874⟩,⟨⟨(R u79 Z794 79),Z5639,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6783,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,(R u108 Z3116 108),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4158,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5659,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,Z6807,Z2016,Z2016⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z226 65),Z4510,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1238 26),Z6026,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z7049 u82 82),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u63 Z3273 63)⟩,⟨⟨Z486,(R Z4796 u86 86),Z486,Z486⟩,⟨(R u84 Z1438 84),(R Z6224 u82 82),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2544 49),(R Z7245 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3589⟩,⟨⟨Z694,(R Z5077 u86 86),Z694,Z694⟩,⟨Z1629,Z6555,Z1629,Z1629⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7694,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3880⟩⟩,⟨⟨⟨Z35,(R Z4266 u86 86),Z35,Z35⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5825,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6847,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R Z3199 u54 54)⟩,⟨⟨(R u102 Z286 102),Z4634,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1295 26),Z6080,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2378,Z7108,Z2378,Z2378⟩,Z3324⟩,⟨⟨(R u79 Z551 79),Z4889,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,Z6312,Z1491,Z1491⟩,⟨(R u113 Z2622 113),Z7415,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3639⟩,⟨⟨Z722,Z5147,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6615,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2958 113),Z3990⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4322,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1072 u86 86),Z5863,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6907 u82 82),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3226⟩,⟨⟨(R u79 Z344 79),Z4706,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z6128,Z1341,Z1341⟩,⟨(R u102 Z2394 102),Z7144,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3437⟩,⟨⟨(R u108 Z601 108),Z4918,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1510,Z6416,Z1510,Z1510⟩,⟨(R u49 Z2719 49),Z7483,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨(R u79 Z748 79),(R Z5349 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1821 36),Z6708,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u63 Z3025 63),Z4044⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4454,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u88 Z1161 88),Z5968,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2217 108),Z6979,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z415 1),Z4747,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1397 26),(R Z6170 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2526 113),(R Z7217 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3500⟩,⟨⟨(R u79 Z646 79),Z5010,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6483,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2806,Z7634,Z2806,Z2806⟩,Z3854⟩,⟨⟨(R u15 Z767 15),(R Z5412 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1901 102),Z6747,(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3099,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4174,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z5694,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2025 u104 104),Z6818,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z237 65),Z4534,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,(R Z6034 u82 82),Z1274,Z1274⟩,⟨Z2343,Z7070,Z2343,Z2343⟩,(R u127 Z3293 127)⟩,⟨⟨(R u106 Z498 106),Z4851,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1447,Z6242,Z1447,Z1447⟩,⟨(R u49 Z2551 49),(R Z7256 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3595⟩,⟨⟨Z705,(R Z5085 u86 86),Z705,Z705⟩,⟨(R u88 Z1646 88),Z6560,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u88 Z2903 88),Z7729,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4272 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1006 84),Z5829,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2104 u42 42),Z6853,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R Z3203 u54 54)⟩,⟨⟨Z300,Z4644,Z300,Z300⟩,⟨(R u26 Z1299 26),Z6092,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u102 Z2382 102),Z7114,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3352⟩,⟨⟨Z562,Z4896,Z562,Z562⟩,⟨Z1497,Z6336,Z1497,Z1497⟩,⟨(R u113 Z2633 113),Z7426,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3666⟩,⟨⟨(R u15 Z728 15),Z5178,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z6628,Z1765,Z1765⟩,(R u26 Z2980 26),Z4006⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4346,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1082,Z5869,Z1082,Z1082⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6921,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u40 Z360 40),Z4714,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1364,Z6136,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7169,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3456⟩,⟨⟨(R u108 Z606 108),(R Z4947 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1514,Z6446,Z1514,Z1514⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7575,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3763⟩,⟨⟨(R u79 Z753 79),(R Z5360 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1828 36),Z6719,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3049 127),(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4462,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1181,Z5986,Z1181,Z1181⟩,⟨(R u108 Z2225 108),Z6989,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z437 65),(R Z4752 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R Z6186 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2530 113),(R Z7226 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3528⟩,⟨⟨(R u79 Z657 79),Z5033,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6494,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u127 Z2834 127),Z7643,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3861⟩,⟨⟨(R u79 Z787 79),Z5495,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1955 102),(R Z6753 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u108 Z3107 108),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4179,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z5738,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6828,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R u127 Z3162 127)⟩,⟨⟨Z247,Z4542,Z247,Z247⟩,⟨(R Z1286 u90 90),Z6056,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2348,Z7081,Z2348,Z2348⟩,(R u127 Z3297 127)⟩,⟨⟨Z512,Z4857,Z512,Z512⟩,⟨Z1471,Z6252,Z1471,Z1471⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7282 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3615⟩,⟨⟨Z712,Z5123,Z712,Z712⟩,⟨Z1655,Z6588,Z1655,Z1655⟩,⟨(R u113 Z2940 113),Z7767,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3903⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4300 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5835,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2112 106),Z6889,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u118 Z3212 118)⟩,⟨⟨(R u15 Z320 15),Z4680,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1303 26),(R Z6102 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u106 Z2386 106),Z7119,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3378⟩,⟨⟨(R Z587 u44 44),Z4900,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1502,Z6346,Z1502,Z1502⟩,⟨Z2645,Z7436,Z2645,Z2645⟩,Z3703⟩,⟨⟨(R u15 Z737 15),Z5187,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,Z6664,Z1809,Z1809⟩,(R u106 Z2997 106),Z4028⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4358,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5942,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6943,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u88 Z385 88),Z4722,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1382,Z6148,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7191 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3463⟩,⟨⟨(R u108 Z611 108),(R Z4951 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u26 Z1518 26),Z6454,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u118 Z2781 118),Z7585,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3773⟩,⟨⟨(R u15 Z759 15),(R Z5371 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6731 u82 82),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u127 Z3057 127),Z4072⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4472,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1216 88),Z5996,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z7038 u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z449 65),Z4764,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,(R Z6194 u82 82),Z1413,Z1413⟩,⟨(R u113 Z2534 113),(R Z7230 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3540⟩,⟨⟨Z669,Z5047,Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6520,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2846 127),Z7659,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3866⟩,⟨⟨(R u79 Z791 79),Z5606,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z6763 u82 82),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,(R u108 Z3111 108),(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4254 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z5748,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z2039 40),Z6836,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z272 u38 38),Z4550,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1291 26),Z6066,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2364,Z7098,Z2364,Z2364⟩,Z3316⟩,⟨⟨(R u79 Z539 79),Z4879,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1481,Z6290,Z1481,Z1481⟩,⟨(R u49 Z2597 49),Z7320,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3619⟩,⟨⟨Z718,Z5135,Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6598,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2952 113),Z3976⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4310 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1048,Z5855,Z1048,Z1048⟩,⟨Z2125,Z6900,Z2125,Z2125⟩,(R u118 Z3218 118)⟩,⟨⟨(R u79 Z335 79),Z4694,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1307 26),Z6120,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2390,Z7128,Z2390,Z2390⟩,Z3420⟩,⟨⟨(R Z591 u44 44),(R Z4905 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1506 26),Z6407,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u84 Z2688 84),Z7445,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3742⟩,⟨⟨(R u79 Z744 79),(R Z5323 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),Z6699,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u106 Z3008 106),Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4424,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z5958,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2187 106),Z6971,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u88 Z396 88),(R Z4735 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1392,Z6160,Z1392,Z1392⟩,⟨(R Z2504 u104 104),(R Z7199 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3489⟩,⟨⟨(R u15 Z622 15),Z4988,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,Z6464,Z1530,Z1530⟩,⟨(R u118 (R u102 Z2791 102) 118),Z7604,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3830⟩,⟨⟨(R u15 Z763 15),(R Z5404 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z6737,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3068,Z4092⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4498,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6016,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z7043 u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u63 Z3269 63)⟩,⟨⟨Z459,(R Z4788 u86 86),Z459,Z459⟩,⟨(R u84 Z1428 84),(R Z6200 u82 82),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2538 113),(R Z7237 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3574⟩,⟨⟨Z690,Z5052,Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6532,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2852 127),Z7684,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3875⟩,⟨⟨Z810,Z5643,Z810,Z810⟩,⟨(R (R u102 Z1972 102) u104 104),Z6785,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u108 Z3117 108),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4169,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5660,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,Z6808,Z2019,Z2019⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z227 65),Z4522,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1241 26),Z6027,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2300,(R Z7050 u82 82),Z2300,Z2300⟩,(R u63 Z3274 63)⟩,⟨⟨(R u106 Z489 106),Z4827,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1439,(R Z6230 u82 82),Z1439,Z1439⟩,⟨(R u49 Z2545 49),(R Z7247 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3591⟩,⟨⟨Z695,(R Z5080 u86 86),Z695,Z695⟩,⟨(R Z1630 u24 24),Z6556,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u88 Z2892 88),Z7696,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4267 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5826,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u40 Z2050 40),Z6848,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3200⟩,⟨⟨(R u102 Z288 102),Z4636,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1296 26),Z6088,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z7109,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3325⟩,⟨⟨(R u79 Z555 79),Z4890,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,Z6314,Z1494,Z1494⟩,⟨(R u113 Z2623 113),Z7422,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3641⟩,⟨⟨Z723,Z5167,Z723,Z723⟩,⟨(R (R Z1737 u38 38) u42 42),Z6616,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2961,Z3998⟩⟩,⟨⟨⟨Z88,Z4326,Z88,Z88⟩,⟨(R Z1074 u86 86),Z5864,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6913 u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z346 79),Z4708,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z6130,Z1343,Z1343⟩,⟨Z2401,Z7151,Z2401,Z2401⟩,Z3451⟩,⟨⟨Z602,Z4920,Z602,Z602⟩,⟨(R u26 Z1511 26),Z6436,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7487,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3759⟩,⟨⟨(R u79 Z749 79),(R Z5350 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1822 36),Z6713,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z3031 63),Z4046⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4456,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u88 Z1162 88),Z5970,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2219 108),Z6981,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z424 1),Z4748,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1398 26),(R Z6172 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2527 113),(R Z7218 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517⟩,⟨⟨(R u79 Z647 79),Z5011,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1549 u90 90),Z6484,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 Z2814 63),Z7639,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3858⟩,⟨⟨(R u15 Z768 15),(R Z5413 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1905 102),(R Z6749 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u108 Z3100 108),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4176,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5726,Z917,Z917⟩,⟨(R Z2027 u104 104),Z6819,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z238 65),Z4536,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R Z6036 u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,Z7071,Z2344,Z2344⟩,(R u127 Z3294 127)⟩,⟨⟨(R u106 Z500 106),Z4854,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1452,Z6244,Z1452,Z1452⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7262 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3596⟩,⟨⟨Z708,(R Z5086 u86 86),Z708,Z708⟩,⟨(R u88 Z1647 88),Z6566,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2912,Z7731,Z2912,Z2912⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4290 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5832,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2105 u42 42),Z6855,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u118 Z3208 118)⟩,⟨⟨(R u15 Z308 15),Z4646,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1300 26),Z6098,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u102 Z2383 102),Z7115,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3372⟩,⟨⟨Z565,Z4897,Z565,Z565⟩,⟨Z1499,Z6338,Z1499,Z1499⟩,⟨(R u113 Z2634 113),Z7431,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3668⟩,⟨⟨(R u15 Z730 15),Z5180,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1770 36),Z6659,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2986 u42 42),Z4008⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4350,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1084,Z5870,Z1084,Z1084⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6935,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u40 Z366 40),Z4716,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1369,Z6139,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7171,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3458⟩,⟨⟨(R u108 Z607 108),(R Z4948 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1515,Z6448,Z1515,Z1515⟩,⟨(R u113 Z2739 113),Z7577,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3764⟩,⟨⟨(R u79 Z754 79),(R Z5362 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z6720,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R u127 Z3050 127),(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4466,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5990,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2235,Z6991,Z2235,Z2235⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z440 65),Z4757,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1406 26),(R Z6188 u82 82),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2531 113),(R Z7227 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3531⟩,⟨⟨(R u79 Z658 79),Z5035,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6496,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2837 127),Z7649,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3862⟩,⟨⟨(R u79 Z788 79),Z5504,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z6754 u82 82),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,Z3108,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4184,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),Z5743,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6829,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u127 Z3163 127)⟩,⟨⟨Z261,Z4544,Z261,Z261⟩,⟨Z1287,Z6062,Z1287,Z1287⟩,⟨Z2351,Z7095,Z2351,Z2351⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z518 15),Z4858,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,Z6256,Z1478,Z1478⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7289 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3616⟩,⟨⟨Z714,Z5124,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6590,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2943 113),Z7795,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4302 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,Z5836,Z1025,Z1025⟩,⟨(R u106 Z2113 106),Z6890,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z328 79),Z4684,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1304 26),(R Z6104 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u106 Z2387 106),Z7120,(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3380⟩,⟨⟨(R Z588 u44 44),Z4901,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,Z6402,Z1503,Z1503⟩,⟨Z2647,Z7440,Z2647,Z2647⟩,Z3716⟩,⟨⟨(R u15 Z741 15),Z5188,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,Z6671,Z1810,Z1810⟩,Z3002,Z4030⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4362,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5943,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6959,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3248 127)⟩,⟨⟨Z390,Z4724,Z390,Z390⟩,⟨Z1388,Z6156,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7192 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3465⟩,⟨⟨Z612,Z4962,Z612,Z612⟩,⟨(R u26 Z1519 26),Z6455,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u118 (R u102 Z2782 102) 118),Z7587,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3774⟩,⟨⟨(R u15 Z760 15),(R Z5372 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z6733,Z1871,Z1871⟩,(R u127 Z3061 127),Z4074⟩⟩,⟨⟨⟨Z194,Z4482,Z194,Z194⟩,⟨(R u88 Z1218 88),Z6000,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7040 u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z450 65),Z4766,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1425 84),(R Z6195 u82 82),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2535 113),(R Z7232 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3564⟩,⟨⟨Z671,Z5048,Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6522,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2847 127),Z7664,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3868⟩,⟨⟨(R u79 Z792 79),Z5628,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6781,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,(R u108 Z3113 108),(R Z4128 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4262 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z951 84),Z5750,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z2040 40),Z6838,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3175⟩,⟨⟨Z275,Z4552,Z275,Z275⟩,⟨(R u26 Z1292 26),Z6068,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z7104,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3317⟩,⟨⟨(R u79 Z543 79),Z4880,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1482,Z6292,Z1482,Z1482⟩,⟨(R u49 Z2598 49),Z7321,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3620⟩,⟨⟨Z719,Z5137,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6599,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2953 113),Z3978⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4312 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,Z5856,Z1063,Z1063⟩,⟨Z2135,(R Z6904 u82 82),Z2135,Z2135⟩,(R u118 Z3220 118)⟩,⟨⟨(R u79 Z340 79),Z4696,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1308 26),Z6122,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7134,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3432⟩,⟨⟨Z593,Z4910,Z593,Z593⟩,⟨(R u26 Z1507 26),Z6410,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u84 Z2691 84),Z7450,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3745⟩,⟨⟨(R u79 Z745 79),(R Z5340 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),Z6700,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3013 u90 90),Z4038⟩⟩,⟨⟨⟨Z139,Z4426,Z139,Z139⟩,⟨(R u88 Z1156 88),Z5960,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2189,Z6972,Z2189,Z2189⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z401 u104 104),Z4738,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1393,Z6166,Z1393,Z1393⟩,⟨(R u49 Z2518 49),(R Z7201 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨(R u15 Z630 15),Z4989,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1536,Z6472,Z1536,Z1536⟩,⟨(R u118 (R u102 Z2793 102) 118),Z7629,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3832⟩,⟨⟨(R u15 Z764 15),(R Z5405 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,Z6738,Z1897,Z1897⟩,Z3071,Z4098⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4500,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6018,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z7044 u82 82),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u26 Z462 26),(R Z4791 u86 86),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u84 Z1429 84),(R Z6211 u82 82),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2540 113),(R Z7238 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3575⟩,⟨⟨Z691,Z5053,Z691,Z691⟩,⟨Z1606,Z6535,Z1606,Z1606⟩,⟨Z2855,Z7686,Z2855,Z2855⟩,Z3876⟩,⟨⟨Z811,Z5647,Z811,Z811⟩,⟨Z1977,Z6789,Z1977,Z1977⟩,Z3119,Z4142⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23466 ok23466)
