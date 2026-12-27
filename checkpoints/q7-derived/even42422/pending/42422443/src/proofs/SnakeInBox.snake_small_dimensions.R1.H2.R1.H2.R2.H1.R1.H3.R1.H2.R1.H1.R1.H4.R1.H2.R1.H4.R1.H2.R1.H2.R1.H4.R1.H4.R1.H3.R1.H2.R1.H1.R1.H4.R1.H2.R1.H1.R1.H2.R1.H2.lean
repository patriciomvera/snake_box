import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s28283 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 990907372917112892) (lf 57349)) (node (lf 720662262378037388) (lf 11275468816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 131953073193006) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803303) (lf 765688909715030028) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1188963496369373188) (lf 3244411) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8486285992611741450374) (lf 8855139800492854706200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192721) (lf 9150593980134220103758) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124957392) (lf 828743699323617300) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 9346855575561) (lf 981891931620196380) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122137102) (lf 94568469331996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761433) (lf 882798991828877354) (lf 1761433) (lf 1761433)) (node (lf 16846119099) (lf 8560226089090658467876) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 1116994973108994106) (lf 12282159251) (lf 12282159251)) (node (lf 3825655833) (lf 16912810108) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695200) (lf 666607515668217864) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 909828284765110320) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335431) (lf 3277139) (lf 936857581392625734) (lf 1335431)) (node (lf 1826977) (lf 8264916043329066860560) (lf 1826977) (lf 1826977)) (node (lf 1630345) (lf 9298276001523035996206) (lf 1630345) (lf 1630345)) (node (lf 7315742763) (lf 891789696731414540) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 92369916657680) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468488) (lf 9150359763266782461976) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222074355730) (lf 630578720997998600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 991347) (lf 936830093601931284) (lf 991347) (lf 991347))) (node (node (lf 114909770817677) (lf 113262785265742) (lf 114909770817677) (lf 114909770817677)) (node (lf 1466419) (lf 8855256896282189807644) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 882806688410271800) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 91266713255974) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345582600) (lf 1008919579315667022) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94902964506261946789871642) (lf 95669054717996) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 801715503818473480) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 936856480001851440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 10805780625) (lf 9297978747454954586128) (lf 10805780625) (lf 10805780625)) (node (lf 58829979607051) (lf 138550948364346) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429734148749317144620) (lf 738671705970737172) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997286160605188) (lf 1134996725959720976) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8633913991695749628042) (lf 116558433779736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933445) (lf 76972189679628) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 891802890870849572) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 11543273516) (lf 14161191059) (lf 14161191059)) (node (lf 499763) (lf 9298113862040845713436) (lf 499763) (lf 499763)) (node (lf 68725987057749) (lf 936857580520210502) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034801) (lf 93462515286058) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 1135030262339436640) (lf 3959644179) (lf 3959644179)) (node (lf 8389107757) (lf 9150422824656682041388) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 74774038937608) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 114356457701424) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 9298113855443775946768) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644900102929465358) (lf 119861129461846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 801722100888240148) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 1080971123154092056) (lf 3154255887) (lf 3154255887)) (node (lf 59927477755949) (lf 9298167903037351002136) (lf 59927477755949) (lf 59927477755949)) (node (lf 121510330671253) (lf 891794096455729172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712016057) (lf 882795691481989156) (lf 16712016057) (lf 16712016057))) (node (node (lf 702645114753925252) (lf 837765199141748782) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772796967) (lf 11678318638) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008927827197329564) (lf 1044950569250971730) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3285391) (lf 8117504234619358806058) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 8264825971336519286800) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 9150548925446248644652) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 738667307924226060) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 101162318004280) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3457359) (lf 7453376426261984362564) (lf 548869)) (node (lf 990879889489035404) (lf 1008898685172187152) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503843527) (lf 9298086850338686091310) (lf 15503843527) (lf 15503843527)) (node (lf 16175145189) (lf 882782497342357516) (lf 16175145189) (lf 16175145189))) (node (node (lf 11342520455) (lf 3359103) (lf 11342520455) (lf 11342520455)) (node (lf 92919941079177) (lf 11275534360) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396716473473078771728) (lf 8043744303011894837332) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1990771) (lf 936830091722719252) (lf 1990771) (lf 1990771))) (node (node (lf 18143082815497) (lf 1116999920441557020) (lf 18143082815497) (lf 18143082815497)) (node (lf 96218677297294) (lf 8855211860285916020764) (lf 96218677297294) (lf 96218677297294)) (node (lf 1745049) (lf 101159298072624) (lf 1745049) (lf 1745049)) (node (lf 8389500989) (lf 8560280132286187012132) (lf 8389500989) (lf 8389500989))) (node (node (lf 14429905047) (lf 13826023502) (lf 14429905047) (lf 14429905047)) (node (lf 12416639145) (lf 1117009267095699540) (lf 12416639145) (lf 12416639145)) (node (lf 17248821469) (lf 738665108900970504) (lf 17248821469) (lf 17248821469)) (node (lf 3424537) (lf 1044936275599491120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3473751) (lf 990906274479308880) (lf 1597579)) (node (lf 999887088542466190) (lf 95667175669776) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14027366537) (lf 123157516910646) (lf 14027366537) (lf 14027366537)) (node (lf 16040943819) (lf 76973062193164) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 878296495001272336) (lf 11476787339) (lf 11476787339)) (node (lf 58827026554891) (lf 95667712540696) (lf 58827026554891) (lf 58827026554891)) (node (lf 120410819158163) (lf 74773166522376) (lf 120410819158163) (lf 120410819158163)) (node (lf 991333) (lf 1044916484659019796) (lf 991333) (lf 991333))) (node (node (lf 936836693155233928) (lf 131952670957680) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 133603213631667) (lf 8264979100320919928860) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 114355585286204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 936839987327369254) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349909) (lf 1117005970372755534) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816351084699) (lf 9150368781461153497132) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 909801896485978120) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 107759387836464) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 1843361) (lf 113259361976336) (lf 1843361) (lf 1843361)) (node (lf 12175328519691862294538) (lf 9298276008120105762874) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 7305649324896429572116) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 878296495538143256) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131661) (lf 136349643374616) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995510293) (lf 882782499154460684) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147449) (lf 1044925280483147812) (lf 8121147449) (lf 8121147449))) (node (node (lf 14161240211) (lf 981891932693938220) (lf 14161240211) (lf 14161240211)) (node (lf 4094107685) (lf 9298239962830412316700) (lf 4094107685) (lf 4094107685)) (node (lf 12839492374438441861204) (lf 108858899685446) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050865) (lf 990885382684278826) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 1135039058432458864) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 131952938975276) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 936823496532164616) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 1044956066809086000) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 8855419019271705673744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912858300559) (lf 138552827412566) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 891794094777827348) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 1134996726496591896) (lf 5301985295) (lf 5301985295)) (node (lf 59926403915789) (lf 774711505353801756) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834326425623) (lf 990873288258060308) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 945846087204700196) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848892909928580) (lf 878304194132918326) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 1135002774884286510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 127550597431391) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 828760191729549360) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 6346382602065745772560) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221260487139394) (lf 9150593961442522431532) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911015) (lf 8560027917512914272268) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 1044936275868319800) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 8560226106682844512324) (lf 77978150488493595035746308)) (node (lf 221207) (lf 6420241635954756255760) (lf 221207) (lf 221207)) (node (lf 14027382981) (lf 9298113871936450363438) (lf 14027382981) (lf 14027382981)) (node (lf 136905372803241) (lf 945832893065068556) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11342651529) (lf 3473791) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402121) (lf 6715389545532692463640) (lf 128104447402121) (lf 128104447402121)) (node (lf 16175079633) (lf 9298276022413756923988) (lf 16175079633) (lf 16175079633)) (node (lf 8255332403) (lf 7748515297854340235284) (lf 8255332403) (lf 8255332403))) (node (node (lf 44533509398537) (lf 107213927809068) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189365777) (lf 95667980976156) (lf 26941189365777) (lf 26941189365777)) (node (lf 1117015867253227672) (lf 114355585286192) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17181942010) (lf 765703203366191142) (lf 17181942010) (lf 17181942010))) (node (node (lf 18143619751945) (lf 15033983072) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297257) (lf 1080987067146436704) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 8117306057544056471560) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 111055640952880) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3244381) (lf 1089541) (lf 1089541)) (node (lf 6509830173) (lf 9297942718657935556624) (lf 6509830173) (lf 6509830173)) (node (lf 1908945) (lf 8265096208204882935862) (lf 1908945) (lf 1908945)) (node (lf 15772246187) (lf 8560181039900245147660) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 13087408144) (lf 13624500363) (lf 13624500363)) (node (lf 96218878664843) (lf 8855220865286147522584) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056162730178) (lf 936823495659749384) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 765702099828031524) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 138551552704636) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376620322978) (lf 119857237147676) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 891820484734795844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 7674737338654227218470) (lf 2056431) (lf 2056431))) (node (node (lf 12416393365) (lf 1117009268907638868) (lf 12416393365) (lf 12416393365)) (node (lf 137451504222362) (lf 7600878308063751618604) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925315) (lf 1044909887320358920) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 990900775847247920) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 131951059927056) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 136353267253326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 747678905225494548) (lf 7449731119) (lf 7449731119))) (node (node (lf 6346382602072256233604) (lf 10939990040) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 8265096191712208519192) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916741) (lf 990868890211549196) (lf 14295916741) (lf 14295916741)) (node (lf 8121032761) (lf 7231925407792333471780) (lf 8121032761) (lf 8121032761))) (node (node (lf 1946361877) (lf 1008913530458210348) (lf 1946361877) (lf 1946361877)) (node (lf 466981) (lf 11544100908) (lf 466981) (lf 466981)) (node (lf 12839492374438441811996) (lf 1044946171204460618) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105593) (lf 828755793951522858) (lf 2105593) (lf 2105593))) (node (node (lf 14698111123) (lf 756688309945827344) (lf 14698111123) (lf 14698111123)) (node (lf 17181376672) (lf 9150512896649229615148) (lf 17181376672) (lf 17181376672)) (node (lf 15638241477) (lf 1044909887589253128) (lf 15638241477) (lf 15638241477)) (node (lf 3473719) (lf 882803388063383602) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 9298167898639304491024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8191291231262545068174) (lf 131956428636256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926084186161) (lf 990873288056373268) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13892722831) (lf 774708756574732316) (lf 13892722831) (lf 13892722831)) (node (lf 95119165653132) (lf 963862689703706652) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134423) (lf 90166329212964) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 7748515306650433257508) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910023) (lf 1080963977066709046) (lf 1677910023) (lf 1677910023)) (node (lf 135802102669479) (lf 1008908582387449914) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 630578718649188360) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 909824986230177840) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 7822122127965194256400) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940565910645915652) (lf 9298276000423524368428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 7305658327697637818380) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 107759387836476) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 990899677409542212) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 7600833256674315042832) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1712327) (lf 9150593962542034059310) (lf 1712327) (lf 1712327)) (node (lf 1925227) (lf 801717706734059532) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 878285499884830736) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160329) (lf 7822194189957278826520) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033618214931) (lf 9150666047623862812768) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 891794097328144404) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 1376291) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369121227842879504) (lf 9297942725255005323292) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 67626072629275) (lf 7248273456) (lf 67626072629275) (lf 67626072629275)) (node (lf 17181941980) (lf 891803990382477350) (lf 17181941980) (lf 17181941980))) (node (node (lf 10330320810210796666888) (lf 16107724912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1116994424628641944) (lf 1135039058768003184) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 942187) (lf 765686706665242632) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 127550328635440) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 7896026197850478526480) (lf 10805813401) (lf 10805813401)) (node (lf 1044949476048404616) (lf 116560715481146) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 68726792478765) (lf 8560226075896518934540) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9887580933094851559428) (lf 1080953530431176720) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 8855256894083166552088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 74774039224328) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 801730896981262372) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 837764099630121004) (lf 5570453523) (lf 5570453523)) (node (lf 4094107699) (lf 138548935098396) (lf 4094107699) (lf 4094107699)) (node (lf 53332555816989) (lf 990899676537126980) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 8560226090190170095654) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 1135024766928781398) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 9150404810258172526636) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 891787497708158984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 111057922768944) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 123159530176596) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 765693303735009300) (lf 16175194287) (lf 16175194287))) (node (node (lf 774704907278172292) (lf 963859940656201752) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538393350181) (lf 8043744270026546003992) (lf 33538393350181) (lf 33538393350181)) (node (lf 117112149942421) (lf 81368088707092) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 801730900873592868) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704491029) (lf 1116999921515298860) (lf 5704491029) (lf 5704491029)) (node (lf 499733) (lf 1008900885806055468) (lf 499733) (lf 499733)) (node (lf 139103322218709) (lf 1044949469739343952) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162371) (lf 990885382684377130) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 83572547584016) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 7231790286609372577804) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 8117450195821876772914) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 6346382606463792283672) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 138554572243056) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991999184976) (lf 801722101559345172) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 13892706439) (lf 13892706439)) (node (lf 26941189349415) (lf 1116985077034582044) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843415) (lf 936838888822538276) (lf 1843415) (lf 1843415)) (node (lf 16846315739) (lf 8117459195324550135844) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 1135014320695902262) (lf 5838921751) (lf 5838921751)) (node (lf 1107986675685277846) (lf 14631108698) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827023) (lf 630578721870413832) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 97863783039024) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 9150287701274697891856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 9297978763947629002798) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 6789167508031340363788) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293511) (lf 111057922768956) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 1044956066809086012) (lf 90117)) (node (lf 990879889489084564) (lf 927833891879370768) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106338197510) (lf 136351119769646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 801717702841729036) (lf 16175145191) (lf 16175145191))) (node (node (lf 1188963496839159812) (lf 3375485) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 8486322021408760414342) (lf 9150287705672744402968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513271053890756686) (lf 9298167932724164952142) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663541456) (lf 882786895388966932) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 26939175854093) (lf 1008913529384468508) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218744414351) (lf 7600833263271384809500) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843413) (lf 909820589593149482) (lf 1843413) (lf 1843413)) (node (lf 9298289549712696230074) (lf 936838889694953508) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 1116999922454822970) (lf 14429642899) (lf 14429642899)) (node (lf 8120639543) (lf 1008919577503727694) (lf 8120639543) (lf 8120639543)) (node (lf 106390194929471084095471648) (lf 7231790284410349322248) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522833) (lf 936849882931986480) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597575) (lf 3342675) (lf 8117504252211544850506) (lf 1597575)) (node (lf 1269911) (lf 9150359758868735950864) (lf 1269911) (lf 1269911)) (node (lf 15637995657) (lf 102266795671606) (lf 15637995657) (lf 15637995657)) (node (lf 8255266891) (lf 909804095509331980) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 92368640958480) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962452104) (lf 9297933715856727310360) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 120410953392339) (lf 666607518017028104) (lf 120410953392339) (lf 120410953392339)) (node (lf 1024115) (lf 8117513229723985657876) (lf 1024115) (lf 1024115))) (node (node (lf 720655664502898824) (lf 117660831776854) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3959873587) (lf 9297978754052024352796) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 107758515421244) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 801731997163995174) (lf 974943) (lf 974943))) (node (node (lf 101715094462613) (lf 1080977167783411747) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665770) (lf 7822203208151649861676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 828737101985349640) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 945863679390810160) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 1319065) (lf 8264979093723850162192) (lf 1319065) (lf 1319065)) (node (lf 12175328519692063694914) (lf 8265123232001670463546) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314407980) (lf 6567779561946705330196) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 86321394720907) (lf 1135014318145765392) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 119856968712216) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 801717705861644300) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 909817289648767012) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 3422855189) (lf 8043744272225569259548) (lf 3422855189) (lf 3422855189)) (node (lf 53332555767837) (lf 945864779774967878) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034785) (lf 882798990016774186) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107127819) (lf 1135030264486920288) (lf 6107127819) (lf 6107127819)) (node (lf 8389107741) (lf 113261241024556) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 7748515291257270468616) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 990907372917112880) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 125905424130181) (lf 8855401004873196158992) (lf 125905424130181) (lf 125905424130181)) (node (lf 100949364644900102929432590) (lf 123159664394326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 828743699055116308) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 1116982327987077144) (lf 5301739535) (lf 5301739535)) (node (lf 59926672416781) (lf 9150666008041444212760) (lf 59926672416781) (lf 59926672416781)) (node (lf 990909030104334484) (lf 909808494965243924) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186360) (lf 891802890870947876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7822122132367603810436) (lf 1008913530592428078) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93694038668630720082395158) (lf 954858789789138990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9298167940976811344028) (lf 115455969452114) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293443) (lf 8560226092389193351210) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 9150269686876188377104) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 9298122878036193493036) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 738667308729532428) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 8117504242315940200504) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3490127) (lf 8117459212916736180292) (lf 90119)) (node (lf 270363) (lf 1080956279210246160) (lf 270363) (lf 270363)) (node (lf 13893165191) (lf 8265096203806836424750) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388457) (lf 891789696731316236) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402149) (lf 1080956279747117080) (lf 128104447402149) (lf 128104447402149)) (node (lf 15101206735) (lf 8265123246295321624660) (lf 15101206735) (lf 15101206735)) (node (lf 942163) (lf 990873288056471572) (lf 942163) (lf 942163))) (node (node (lf 26939175837705) (lf 1134996726765027356) (lf 26939175837705) (lf 26939175837705)) (node (lf 130853629149350) (lf 9150359765465805717532) (lf 130853629149350) (lf 130853629149350)) (node (lf 2040033) (lf 4228350000) (lf 2040033) (lf 2040033)) (node (lf 8389369917) (lf 990882085223497764) (lf 8389369917) (lf 8389369917))) (node (node (lf 7896026202252887867526) (lf 14228676692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1135023665605214292) (lf 12416639129) (lf 12416639129)) (node (lf 15101304993) (lf 6567779555349635563528) (lf 15101304993) (lf 15101304993)) (node (lf 3490073) (lf 101162317971504) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3490135) (lf 1044949470007853136) (lf 1335443)) (node (lf 1318945) (lf 7822203192758487072784) (lf 1318945) (lf 1318945)) (node (lf 1908933) (lf 131953610063926) (lf 1908933) (lf 1908933)) (node (lf 16040943787) (lf 8117450174931155845132) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 819744752043212816) (lf 13624270987) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 7822203197156533583896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 882780300131205128) (lf 133605361377491) (lf 133605361377491)) (node (lf 991317) (lf 747687701318516772) (lf 991317) (lf 991317))) (node (node (lf 936836693155217544) (lf 131954482937968) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 133602945163411) (lf 9150422815860589019164) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 115455096930364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 990883183661121574) (lf 2105583) (lf 2105583))) (node (node (lf 10805780629) (lf 1135020368882270286) (lf 10805780629) (lf 10805780629)) (node (lf 102816283967642) (lf 9297942734051098345516) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990887) (lf 936823494652854280) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 909835981346619440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 116557896908816) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 116562057658446) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 7674584206371291693076) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743109) (lf 878301993096364056) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416811) (lf 138548666662936) (lf 59926672416811) (lf 59926672416811)) (node (lf 6241820693) (lf 891789698409218060) (lf 6241820693) (lf 6241820693)) (node (lf 66528440295481) (lf 90167201628196) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161436819) (lf 1008900880973791267) (lf 14161436819) (lf 14161436819)) (node (lf 4094107669) (lf 9298275991627431346204) (lf 4094107669) (lf 4094107669)) (node (lf 105181121531399715726983196) (lf 936859779543466058) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050849) (lf 1044928579018031146) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 1135039060579942512) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 136350985551916) (lf 516143) (lf 516143)) (node (lf 827461) (lf 8117513223126915891208) (lf 827461) (lf 827461)) (node (lf 3359031) (lf 120953527566384) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 1026913085091496068) (lf 9298140877041540218896) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405532717255) (lf 123159932829786) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 909808493555744788) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956875) (lf 1134990677303123992) (lf 9731956875) (lf 9731956875)) (node (lf 59927477723149) (lf 837761900137103388) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672278) (lf 1044916484390510612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255266907) (lf 990882084149493796) (lf 8255266907) (lf 8255266907))) (node (node (lf 954848893111279748) (lf 13087719478) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 101717107957927) (lf 12215189558) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 5460866824533992112136) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 97860561813552) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 6715317483540607893520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459212463387459588) (lf 9298167914032467279916) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577781927) (lf 738667311950757900) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 936856480001851452) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 936856481880997956) (lf 1106053)) (node (lf 221199) (lf 6715389541134645952528) (lf 221199) (lf 221199)) (node (lf 1630405) (lf 9150548926545760272430) (lf 1630405) (lf 1630405)) (node (lf 16175145129) (lf 990868890009862156) (lf 16175145129) (lf 16175145129))) (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 6862963498122637312024) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101206673) (lf 8265123247394833252438) (lf 15101206673) (lf 15101206673)) (node (lf 7718199347) (lf 8117450179329202356244) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907356971112272592904) (lf 95668787241006) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62125695688749) (lf 8264925057125391384604) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 120952655151152) (lf 1794139) (lf 1794139)) (node (lf 140754468946140) (lf 801731996492890150) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 31337759285257) (lf 16107044899) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 1117015864165466208) (lf 12416524441) (lf 12416524441)) (node (lf 876645) (lf 738665112927502344) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 114354578489392) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3277149) (lf 872488965) (lf 872488965)) (node (lf 2214797329) (lf 100065222246416) (lf 2214797329) (lf 2214797329)) (node (lf 1712265) (lf 9298167919530025418806) (lf 1712265) (lf 1712265)) (node (lf 1126030764498567338) (lf 891789699281633292) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1155085) (lf 927831143100301328) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 9150368770466037219352) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043744303020015894674) (lf 945830694914506760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 765702100633337892) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 783720904101576748) (lf 3422740499) (lf 3422740499)) (node (lf 1089971177395601554) (lf 123155772080156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 909834883244310596) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 8117459196424061763622) (lf 2023663) (lf 2023663))) (node (node (lf 12416458905) (lf 1135023667417153620) (lf 12416458905) (lf 12416458905)) (node (lf 4094124077) (lf 7822239236948668891180) (lf 4094124077) (lf 4094124077)) (node (lf 1990851) (lf 74774038839304) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 108858899480624) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 136349106503696) (lf 1351843) (lf 1351843)) (node (lf 1053955576127045770) (lf 138552290541646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 747678906030800916) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 10201096216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538124898317) (lf 8855392002071987912728) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916693) (lf 1044912086343999500) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259417144) (lf 7305712384087305895972) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46731190542357) (lf 1080958479508570156) (lf 46731190542357) (lf 46731190542357)) (node (lf 466965) (lf 927836092513239084) (lf 466965) (lf 466965)) (node (lf 139103322218715) (lf 111057922941002) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248952545) (lf 882798990016872490) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 6346364587667236257808) (lf 12550627467) (lf 12550627467)) (node (lf 2097312) (lf 9298086849239174463532) (lf 2097312) (lf 2097312)) (node (lf 15638241445) (lf 6051198665889813790732) (lf 15638241445) (lf 15638241445)) (node (lf 3506487) (lf 936846584397135922) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 9150666003643397701648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092566125297806) (lf 136354475212896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722499121) (lf 1044916484390125588) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 11745222795) (lf 11745222795)) (node (lf 11611226252) (lf 981877088213221404) (lf 11611226252) (lf 11611226252)) (node (lf 9076798001593970114710) (lf 882795693293994020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 8117450188125295378468) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 1080971125167358006) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 13825802318) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 7231754255613330292744) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 936846584397054000) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 8043483056850111528976) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674949) (lf 100067235512366) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642343) (lf 8560036924712169029644) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 990900775847247932) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 1044942872938086468) (lf 1597573)) (node (lf 1319067) (lf 7822194185559232315408) (lf 1319067) (lf 1319067)) (node (lf 15638077639) (lf 9298167915131978907694) (lf 15638077639) (lf 15638077639)) (node (lf 7449976939) (lf 828739301277106188) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 734172510832263184) (lf 5033271307) (lf 5033271307)) (node (lf 828755251310133384) (lf 7895981166252251250712) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438020456222141603906) (lf 9298240000213807661152) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 909808495837659156) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 1376419) (lf 114908697059469) (lf 114908697059469)) (node (lf 11216124826914795126800) (lf 6863008536317934354460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 104576584825608357357895706) (lf 7248535600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 936839987327270950) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598996) (lf 16644595832) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 1135043456814514296) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 765686707470549000) (lf 876579) (lf 876579)) (node (lf 3490079) (lf 7248248880) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 8264961079325340647440) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 936825695555420172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652990688889487364) (lf 1080971122617221136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913991695816810658) (lf 9297978751853001097240) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1744981) (lf 666609717040283660) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 828752495148138532) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 878304193461829676) (lf 10134659219) (lf 10134659219)) (node (lf 3825623077) (lf 8265096193911231774748) (lf 3825623077) (lf 3825623077)) (node (lf 68725718605909) (lf 1044942872669577284) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067577) (lf 936839989206581286) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378259) (lf 1008926176385433690) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860077) (lf 9297978762848117375020) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 936823494652952584) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 945870276460675120) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 8855364976076177129488) (lf 1351717) (lf 1351717)) (node (lf 44535523139655) (lf 131955623329876) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 765693304540315668) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523460) (lf 963877532842246168) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055082509) (lf 8855401009271242670104) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804037) (lf 81370236190740) (lf 14832804037) (lf 14832804037)) (node (lf 17249018089) (lf 828752495416639524) (lf 17249018089) (lf 17249018089))) (node (node (lf 117108525670547) (lf 1135001675037114412) (lf 117108525670547) (lf 117108525670547)) (node (lf 303125) (lf 1080958479844114476) (lf 303125) (lf 303125)) (node (lf 139103322218653) (lf 114356457701439) (lf 139103322218653) (lf 139103322218653)) (node (lf 3187075) (lf 1044928579018129450) (lf 3187075) (lf 3187075))) (node (node (lf 33537051025421) (lf 7600743184681767469072) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 8855392013067104190508) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 7674512144379207122956) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 8117459203021131530290) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13745036271623) (lf 3506553) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005338443943) (lf 6420169582758764707864) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192783) (lf 138555109113976) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991998988336) (lf 7305712375291212873748) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892968591) (lf 10940022812) (lf 13892968591) (lf 13892968591)) (node (lf 26941189349391) (lf 1134999475544096796) (lf 26941189349391) (lf 26941189349391)) (node (lf 16711950551) (lf 945846088077295652) (lf 16711950551) (lf 16711950551)) (node (lf 16846315707) (lf 891802893421166628) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 13087752250) (lf 10268893331) (lf 10268893331)) (node (lf 1107986675685179542) (lf 15033761888) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843297) (lf 6051198663690790535176) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 101159096746032) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682645) (lf 9297861653864642740240) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687948871) (lf 9150422825756193669166) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361843598311524) (lf 765688906493804556) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3342663) (lf 990906273405468732) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 120953527566396) (lf 155653)) (node (lf 990879889489084556) (lf 954855489643642896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504384708614) (lf 138550143057966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 828739301008605196) (lf 15638257833) (lf 15638257833))) (node (node (lf 92918464454791) (lf 3391869) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486322024707295297670) (lf 9297861658262689251352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513262256791076880) (lf 9150666037728258162766) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153054011731804368) (lf 891794094777925652) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 26939175854089) (lf 1080953531236483100) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384971431) (lf 7822194192156302082076) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950549) (lf 1044928579018416170) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 8117513238520078680100) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 1135009371618508858) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 1080977171541786702) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450596896) (lf 8117233999950018412552) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375385) (lf 945857082320945200) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1204363) (lf 3359063) (lf 8560226109981379395658) (lf 1204363)) (node (lf 1269903) (lf 9297933711458680799248) (lf 1269903) (lf 1269903)) (node (lf 1712325) (lf 116560447045686) (lf 1712325) (lf 1712325)) (node (lf 8255266859) (lf 936825693676208140) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476770955) (lf 107213659176976) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 6715398552731947221016) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 738665112055087112) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389599317) (lf 8560280123490093989908) (lf 8389599317) (lf 8389599317))) (node (node (lf 7674566190327676371080) (lf 119859855032410) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7717969971) (lf 102265050841116) (lf 7717969971) (lf 7717969971)) (node (lf 138003407855819) (lf 108858027065404) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 882796790993616934) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893333) (lf 1080977171206242382) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 7895990184446622285868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 74770817613832) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 990899676335603760) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 1319057) (lf 8855274904083629555728) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 9150566947541339553850) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788191944845590572) (lf 738671706776043540) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95117487743115) (lf 878287699444989976) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131685) (lf 123155503644696) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933397) (lf 828739303625916428) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 936838887815643172) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 927848737165393964) (lf 14161207443) (lf 14161207443)) (node (lf 417829) (lf 9298167905236374257692) (lf 417829) (lf 417829)) (node (lf 68725987057693) (lf 990900776048754758) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 891806189405732906) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107389979) (lf 1117024659922944112) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 116559775957036) (lf 68723570745373) (lf 68723570745373)) (node (lf 893029) (lf 8117450172732132589576) (lf 893029) (lf 893029)) (node (lf 3309873) (lf 1044950569250865200) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 774711505958748292) (lf 9298122862643030704144) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912858300615) (lf 131955757547606) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 81367887380500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723147) (lf 1116999920173121560) (lf 5301723147) (lf 5301723147)) (node (lf 33538124849165) (lf 9298239960631389061144) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 936830092729516052) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 909817289648865316) (lf 2056315) (lf 2056315))) (node (node (lf 954848893111279762) (lf 1135002774548742190) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 93696104730989123407855654) (lf 1080959579355742254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135030266232520860) (lf 1044956066809110620) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 936842188229836842) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 9297843639466133225488) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 9150566939844758159404) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 7231862344203410636812) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 8560226100085774745656) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 8560181070686570725444) (lf 155655)) (node (lf 270359) (lf 1116985076229275664) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 8855392014166615818286) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241449) (lf 909804095509233676) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268844169) (lf 3408255) (lf 10268844169) (lf 10268844169)) (node (lf 101716168335497) (lf 1134999475275661336) (lf 101716168335497) (lf 101716168335497)) (node (lf 16174948559) (lf 9150593983432754987092) (lf 16174948559) (lf 16174948559)) (node (lf 942131) (lf 1044916484390223892) (lf 942131) (lf 942131))) (node (node (lf 44531361882121) (lf 1135014318951071772) (lf 44531361882121) (lf 44531361882121)) (node (lf 130853629149326) (lf 9297933718055750565916) (lf 130853629149326) (lf 130853629149326)) (node (lf 1843353) (lf 107756703440944) (lf 1843353) (lf 1843353)) (node (lf 114852675792889672121417788) (lf 1044925280752042020) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 1080981569588297814) (lf 16711622839) (lf 16711622839)) (node (lf 141302345474257) (lf 738665109706276872) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375389) (lf 107756703416368) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 2214830105) (lf 8264925050528321617936) (lf 2214830105) (lf 2214830105)) (node (lf 1613961) (lf 136351656640566) (lf 1613961) (lf 1613961)) (node (lf 16846250187) (lf 8560172032700990390284) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 878301992559493136) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 8043564126041450856472) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953375891) (lf 891787499385962504) (lf 120410953375891) (lf 120410953375891)) (node (lf 1024085) (lf 747687702123823140) (lf 1024085) (lf 1024085))) (node (node (lf 1204243) (lf 136352529449080) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 113260167282716) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 120952655151164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 91266713354278) (lf 2105567) (lf 2105567))) (node (node (lf 101715094446217) (lf 1008922875703066708) (lf 101715094446217) (lf 101715094446217)) (node (lf 137451504287914) (lf 6863008545114027376684) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892547) (lf 945830694041813000) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 936857579513495600) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 119856431841296) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 123159127523406) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 8560027921910960783380) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293082253) (lf 878304192119652376) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538124898341) (lf 8855364980474223640600) (lf 33538124898341) (lf 33538124898341)) (node (lf 5704818709) (lf 909804096918732812) (lf 5704818709) (lf 5704818709)) (node (lf 8658034793) (lf 6789203550022498926628) (lf 8658034793) (lf 8658034793))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499769) (lf 783720904437121068) (lf 499769) (lf 499769)) (node (lf 12839492374438441861148) (lf 945866978798223434) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105597) (lf 93465736511530) (lf 2105597) (lf 2105597))) (node (node (lf 14698127515) (lf 1135043456478969976) (lf 14698127515) (lf 14698127515)) (node (lf 1507488) (lf 138550008840236) (lf 1507488) (lf 1507488)) (node (lf 827429) (lf 8560280116893024223240) (lf 827429) (lf 827429)) (node (lf 3408183) (lf 127550597431344) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 1026915284114751620) (lf 8855446040869469945872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813078204559) (lf 131956025983066) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 936830091722620948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 1135014318682636312) (lf 9731956871) (lf 9731956871)) (node (lf 95119232770189) (lf 11275567132) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248573974) (lf 81371108990996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 1044925280483246116) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 927848737836482614) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 12483625018) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 6051162634893771505672) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 882803388063301680) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 85771570872336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 9150666019036560490540) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 747674507178983436) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 990899676335603772) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 8117513256112264724548) (lf 1138821)) (node (lf 188431) (lf 6862963493724590800912) (lf 188431) (lf 188431)) (node (lf 15637995717) (lf 9150566940944269787182) (lf 15637995717) (lf 15637995717)) (node (lf 16712016041) (lf 1044912086343614476) (lf 16712016041) (lf 16712016041))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 128105521160357) (lf 94568200896536) (lf 128105521160357) (lf 128105521160357)) (node (lf 1080987069898670224) (lf 9150566962934502342742) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880275) (lf 8560172037099036901396) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072140) (lf 107214598897718) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 62125695688721) (lf 8855220867485170778140) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398278219) (lf 127550328660016) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946140) (lf 91263492030502) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 31338296188937) (lf 16107462768) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622825) (lf 1135030262674980960) (lf 16711622825) (lf 16711622825)) (node (lf 876647) (lf 747672308155727880) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 115454224334896) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 6509830169) (lf 7600878292670588829712) (lf 6509830169) (lf 6509830169)) (node (lf 15638077577) (lf 9150666024534118629430) (lf 15638077577) (lf 15638077577)) (node (lf 68727060930667) (lf 8560199054298754662412) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15944059559941) (lf 927848735286345744) (lf 15944059559941) (lf 15944059559941)) (node (lf 102815948431499) (lf 9297942723055982067736) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929188018558074372242) (lf 990866691188293640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 7674611236765148987428) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422773267) (lf 819749701120606252) (lf 3422773267) (lf 3422773267)) (node (lf 1089973376418857106) (lf 131951865233436) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817045) (lf 936856481008582724) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 891803992932794406) (lf 1958111) (lf 1958111))) (node (node (lf 12416393353) (lf 1008923977362178134) (lf 12416393353) (lf 12416393353)) (node (lf 4094124061) (lf 7896026213243641315372) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 8117369107938839773192) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 990902974870536240) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 117661971955796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 7231871355800711905300) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 13087473688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59927477723179) (lf 9150539907251877609496) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330785989) (lf 76973062479884) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130793) (lf 7674647265562168016932) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677893637) (lf 1080971124496269356) (lf 1677893637) (lf 1677893637)) (node (lf 4093943829) (lf 954857690277511212) (lf 4093943829) (lf 4093943829)) (node (lf 139103053766869) (lf 945870277333106768) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105585) (lf 891806189405831210) (lf 2105585) (lf 2105585))) (node (node (lf 14698111115) (lf 6420151563962208682000) (lf 14698111115) (lf 14698111115)) (node (lf 17181376672) (lf 7896161321232462676012) (lf 17181376672) (lf 17181376672)) (node (lf 15369543845) (lf 666609713886167052) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 990889780730888242) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 9298239956233342550032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092566125265038) (lf 138553498501216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084153393) (lf 81371108605972) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 13892706443) (lf 13892706443)) (node (lf 11611177100) (lf 1008898685977493532) (lf 11611177100) (lf 11611177100)) (node (lf 15101255893) (lf 891802892548751396) (lf 15101255893) (lf 15101255893)) (node (lf 16980599003) (lf 8560172045895129923620) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 1116999922186387510) (lf 5838675991) (lf 5838675991)) (node (lf 828762948696850582) (lf 14228455508) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827035) (lf 8117197971152999383048) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 990889780730806320) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 8264843985735028801552) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295801989) (lf 7822239238048180518958) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860044900) (lf 747674511205515276) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227975) (lf 108858899480636) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 8117504250012521594950) (lf 1138823)) (node (lf 1319063) (lf 7895981161854204739600) (lf 1319063) (lf 1319063)) (node (lf 14027382921) (lf 9150666020136072118318) (lf 14027382921) (lf 14027382921)) (node (lf 8255283307) (lf 828739304498331660) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885902347) (lf 878287698908119056) (lf 2885902347) (lf 2885902347)) (node (lf 1044936279962468516) (lf 8043555118842196099096) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 102158438002440724053245970) (lf 9298276029010826690656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 8117504222524730900500) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 1376323) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369155862660497424) (lf 100066027552796) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 121510733439179) (lf 882803389875388466) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 990883183661023270) (lf 1007727) (lf 1007727))) (node (node (lf 10330428896601853558792) (lf 16913031292) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 6715398563727063498796) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 8560054936911655288840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 891820483057057840) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 1319069) (lf 8855256889685120040976) (lf 1319069) (lf 1319069)) (node (lf 58829979639883) (lf 131953878499386) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 990868891083964428) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997286160605194) (lf 1116982327450206224) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8633859947400709554314) (lf 102264782405656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995625029) (lf 738667311078342668) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 90163980402724) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 11543085091) (lf 10403094675) (lf 10403094675)) (node (lf 466995) (lf 8855392004271011168284) (lf 466995) (lf 466995)) (node (lf 51133398294557) (lf 107759388057668) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067569) (lf 1044926380263669798) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 1135026965952036954) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 102266124582956) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 990866690986704904) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 990906273405468720) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 9150512881256066826256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 61028197556295) (lf 136353669906516) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 7231889370199221420052) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 8855446045267516456984) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832803989) (lf 81370236289044) (lf 14832803989) (lf 14832803989)) (node (lf 141303956185273) (lf 7674674287159932289060) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525703317) (lf 1135014320024813612) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363464596172407341076) (lf 1116987276863143980) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 139103053717661) (lf 114356457824336) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195139) (lf 93465736609834) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477261) (lf 7822104113566684741648) (lf 33537319477261) (lf 33537319477261)) (node (lf 680003) (lf 9150539918246993887276) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 666609717912698892) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 1044932977333436466) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (node (lf 100616656707719) (lf 6862891440528599253016) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412305) (lf 8265096221399022469198) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991730552880) (lf 8117369114535909539860) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7600842263877932630150) (lf 13087506460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189316623) (lf 6715389547731715719196) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101255833) (lf 990882084351082532) (lf 15101255833) (lf 15101255833)) (node (lf 16846250203) (lf 909817291930681380) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 963877535123947578) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 16107503728) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12987084341976450695248) (lf 666607514862911496) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326221) (lf 882806686598234160) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682637) (lf 774711504548495376) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834057990151) (lf 113261375242286) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621361844068098150) (lf 7674611223571009454092) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162443) (lf 1044949469739221052) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 127550597431356) (lf 286725)) (node (lf 990878240020267148) (lf 963862688898400272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430101703) (lf 7822347324439237607470) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803301) (lf 76969840869388) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (node (lf 101716168335525) (lf 774711505085366296) (lf 101716168335525) (lf 101716168335525)) (node (lf 1513271052884099088) (lf 9298239990318203011150) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663492304) (lf 909808493555843092) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 44533509398543) (lf 1116982328255512604) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403384971407) (lf 8264916049926136627228) (lf 131403384971407) (lf 131403384971407)) (node (lf 2040021) (lf 93465736896554) (lf 2040021) (lf 2040021)) (node (lf 8389501021) (lf 945846088949710884) (lf 8389501021) (lf 8389501021))) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 1080980470076670036) (lf 8120639513) (lf 8120639513)) (node (lf 15101305041) (lf 666607518889443336) (lf 15101305041) (lf 15101305041)) (node (lf 3408153) (lf 990893079265738800) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3424599) (lf 8560280156475442823248) (lf 1335435)) (node (lf 1237135) (lf 6715398548333900709904) (lf 1237135) (lf 1237135)) (node (lf 15638077637) (lf 117659958689846) (lf 15638077637) (lf 15638077637)) (node (lf 7181262891) (lf 1044912086343712780) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 774708755769425936) (lf 13624254603) (lf 13624254603)) (node (lf 32438747504683) (lf 6862972505321892069400) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361361107) (lf 74773166424072) (lf 133605361361107) (lf 133605361361107)) (node (lf 1024121) (lf 990873289130475540) (lf 1024121) (lf 1024121))) (node (node (lf 936836693155233932) (lf 123158389915744) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 102816619585683) (lf 7822257242551085383708) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 111057050353724) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 891803990382575654) (lf 2105595) (lf 2105595))) (node (node (lf 12416393367) (lf 1080977173353726030) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 8264925065921484406828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 882780298319101960) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 1044942872669356080) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 15100813457) (lf 9297996761853464100880) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 9298167921729048674362) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314358828) (lf 7231862348601457147924) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95118293049483) (lf 774708756306296856) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538393350187) (lf 131951596797976) (lf 33538393350187) (lf 33538393350187)) (node (lf 6241820741) (lf 76972189777932) (lf 6241820741) (lf 6241820741)) (node (lf 8121147497) (lf 990882084149395492) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013756563) (lf 963877534184423468) (lf 12013756563) (lf 12013756563)) (node (lf 417813) (lf 9150666010240467468316) (lf 417813) (lf 417813)) (node (lf 68725718556701) (lf 1044943972181205062) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 936842186350526506) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 1117024662070427760) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 123156845821996) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 8117504215927661133832) (lf 7315693637) (lf 7315693637)) (node (lf 3326257) (lf 115455969345584) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 1026915284316102818) (lf 8265123208911926280208) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 131405666967755) (lf 136353804124246) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 882786895388868628) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 1134990677302861848) (lf 5301723143) (lf 5301723143)) (node (lf 59927477723173) (lf 9298275989428408090648) (lf 59927477723173) (lf 59927477723173)) (node (lf 65426781003847) (lf 945837291984273428) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 936838887815741476) (lf 8389615707) (lf 8389615707))) (node (node (lf 954846693886673028) (lf 837769597188259894) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 1116988376374771758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232471708) (lf 120953527591004) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3326211) (lf 1044928579286925354) (lf 3326211) (lf 3326211))) (node (node (lf 85835946946058649289785356) (lf 756690508969115664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 7674584201973245181964) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 936849884811231288) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 8117504248913009967172) (lf 155659)) (node (lf 778273) (lf 1134999474738790416) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 9150539919346505515054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 936825693676109836) (lf 16712081641) (lf 16712081641))) (node (node (lf 11342585993) (lf 3441023) (lf 11342585993) (lf 11342585993)) (node (lf 128105521160359) (lf 6420241640352802766872) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027448465) (lf 9298239993616737894484) (lf 14027448465) (lf 14027448465)) (node (lf 7986896947) (lf 81371108704276) (lf 7986896947) (lf 7986896947))) (node (node (lf 44533509398541) (lf 94569275613228) (lf 44533509398541) (lf 44533509398541)) (node (lf 130853629116558) (lf 6715398554930970476572) (lf 130853629116558) (lf 130853629116558)) (node (lf 2039961) (lf 107758515421232) (lf 2039961) (lf 2039961)) (node (lf 140754468946140) (lf 765703200144965670) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 13745439023113) (lf 15033720928) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107875993) (lf 1135024765116842070) (lf 101717107875993) (lf 101717107875993)) (node (lf 9445746397716005126304) (lf 7231862342004387381256) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391773) (lf 108856349261872) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 9150368766067990708240) (lf 2214830097) (lf 2214830097)) (node (lf 15637979273) (lf 138550679928886) (lf 15637979273) (lf 15637979273)) (node (lf 16846250155) (lf 882782500026875916) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 837759150552727568) (lf 13624369291) (lf 13624369291)) (node (lf 102816082665643) (lf 8264925054926368129048) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092909203) (lf 909801897895477256) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172049240148) (lf 747687705345048612) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 3422724115) (lf 138549740404771) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 116558702215196) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 7248535612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 8560172046994641551398) (lf 2056439) (lf 2056439))) (node (node (lf 10268876937) (lf 1008922877850550356) (lf 10268876937) (lf 10268876937)) (node (lf 137451504287898) (lf 100067101294636) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990891) (lf 990866690986606600) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 945864778902454320) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 131955220676686) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960495) (lf 738671709997269012) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293049477) (lf 10200834072) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 9298086838244058185752) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804051) (lf 945832893937762316) (lf 14832804051) (lf 14832804051)) (node (lf 8658034745) (lf 801730897652367396) (lf 8658034745) (lf 8658034745))) (node (node (lf 1220629) (lf 1008900880973979692) (lf 1220629) (lf 1220629)) (node (lf 3825508373) (lf 819749701456150572) (lf 3825508373) (lf 3825508373)) (node (lf 12839492372788973043740) (lf 990902975072010314) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249018097) (lf 801734196187250730) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627475) (lf 1135043458626453624) (lf 12550627475) (lf 12550627475)) (node (lf 2097336) (lf 8265069181109560524844) (lf 2097336) (lf 2097336)) (node (lf 6778560549) (lf 990866692060708872) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 828760191998033970) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 9150593946049359642640) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 138553095848026) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 945837291111579668) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745239183) (lf 107213659275292) (lf 11745239183) (lf 11745239183)) (node (lf 11611226276) (lf 954855490448949276) (lf 11611226276) (lf 11611226276)) (node (lf 14430134471) (lf 90164181729316) (lf 14430134471) (lf 14430134471)) (node (lf 114248065300118170422165562) (lf 90167201726500) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1677910035) (lf 963877534855512118) (lf 1677910035) (lf 1677910035)) (node (lf 101717107859607) (lf 963872586113663034) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 630578717843881992) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 891810587452260400) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 7600761199080276983824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 9298239971626505338924) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 747674507984289804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 1044942872669356092) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 8560280149878373056580) (lf 1204357)) (node (lf 778263) (lf 94567664025616) (lf 778263) (lf 778263)) (node (lf 13356277897) (lf 8855446057362144362542) (lf 13356277897) (lf 13356277897)) (node (lf 9150666052579048063144) (lf 76973062094860) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 734170311808974864) (lf 1812045835) (lf 1812045835)) (node (lf 128104447385737) (lf 7600833261072361553944) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 9298140915524447191126) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 882786898073387028) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072136) (lf 107214867333178) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 62125695672337) (lf 9150368772665060474908) (lf 62125695672337) (lf 62125695672337)) (node (lf 67626206978075) (lf 127550328922160) (lf 67626206978075) (lf 67626206978075)) (node (lf 16980590812) (lf 882796790993518630) (lf 16980590812) (lf 16980590812))) (node (node (lf 84626873552489231146975240) (lf 16107044931) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711622809) (lf 1117024660258488432) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 747672308961034248) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 120952453562416) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 6509830161) (lf 7822239221555506102288) (lf 6509830161) (lf 6509830161)) (node (lf 1908873) (lf 9298239977124063477814) (lf 1908873) (lf 1908873)) (node (lf 62129722712109) (lf 8117504218126684389388) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 24740957921293) (lf 1008913528579162128) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167038635) (lf 100065759117336) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206032956583854226) (lf 1044909887320743944) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 765702103854563364) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 878301994438541356) (lf 5570256915) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 136349911810076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 945863680263340100) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058960071049438) (lf 8117504232420335550502) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 6789122479188201341064) (lf 1117010368419266646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107771) (lf 8264961094718503436332) (lf 8389107771) (lf 8389107771)) (node (lf 1597603) (lf 882780298319200264) (lf 1597603) (lf 1597603)) (node (lf 3244331) (lf 1044946171204288560) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 7822347307946563190800) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 119860995244116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 747678909252026388) (lf 16175194319) (lf 16175194319))) (node (node (lf 774704907479523466) (lf 927848735823216664) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926403964941) (lf 9298113859841822457880) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785941) (lf 738671709124853780) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775456441) (lf 8560090981101837107236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704458261) (lf 1116987276527599660) (lf 5704458261) (lf 5704458261)) (node (lf 499749) (lf 963864889532268588) (lf 499749) (lf 499749)) (node (lf 121510733455517) (lf 990906273606893648) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105569) (lf 909820588183748650) (lf 2105569) (lf 2105569))) (node (node (lf 14698373275) (lf 6715299469142098378768) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 8043735273822407524396) (lf 565315) (lf 565315)) (node (lf 127558718357668) (lf 666609714691473420) (lf 127558718357668) (lf 127558718357668)) (node (lf 3359035) (lf 97863783120946) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 9298275985030361579536) (lf 100617059377319) (lf 100617059377319)) (node (lf 8781650092016033906830) (lf 136355548954736) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 6789203541226405904404) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 1080956280015552540) (lf 1433647) (lf 1433647)) (node (lf 1761493) (lf 909817291058266148) (lf 1761493) (lf 1761493)) (node (lf 16980598971) (lf 882795694166409252) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 1135007172595253302) (lf 3691175955) (lf 3691175955)) (node (lf 1107986675685277862) (lf 14362673238) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827031) (lf 8559919828922833928200) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 1044932977064558640) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 8855139796094808195088) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 9150404811357684154414) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196226605860044900) (lf 765688905688498188) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260743) (lf 990902974870536252) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 8560226107782356140102) (lf 1204359)) (node (lf 1319055) (lf 8043555114444149587984) (lf 1319055) (lf 1319055)) (node (lf 1908935) (lf 9298239972726016966702) (lf 1908935) (lf 1908935)) (node (lf 7315742795) (lf 882782497342455820) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 92368640696336) (lf 5033517067) (lf 5033517067)) (node (lf 1044928033423917192) (lf 8264916047727113371672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438020455122562727954) (lf 9298276037806919712880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1126035163082014898) (lf 8560226080294565445652) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 114908697043081) (lf 1597608) (lf 114908697043081) (lf 114908697043081)) (node (lf 1369155862660481040) (lf 7822239228152575868956) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 138003542139091) (lf 936846585403932722) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 1044926379994775590) (lf 1007711) (lf 1007711))) (node (node (lf 10330428900450345598984) (lf 963883583041880142) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67623924949019) (lf 6862972516317008347180) (lf 67623924949019) (lf 67623924949019)) (node (lf 1892581) (lf 765686710691774472) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 909834881834975280) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 15100813469) (lf 9150404794865009737744) (lf 15100813469) (lf 15100813469)) (node (lf 50033081278475) (lf 136351925076026) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824881924623630630956) (lf 1044912086612508684) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652997285959254020) (lf 1116999919636250640) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8633913990596238000266) (lf 113259898847256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6241820755) (lf 765688908842614796) (lf 6241820755) (lf 6241820755)) (node (lf 16577880247) (lf 882795691481890852) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 4094058517) (lf 9150539909450900865052) (lf 4094058517) (lf 4094058517)) (node (lf 68725718605853) (lf 909835982755938374) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 828755793683021866) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 1117015865977405536) (lf 6107144219) (lf 6107144219)) (node (lf 4094009373) (lf 8264979109117012951084) (lf 4094009373) (lf 4094009373)) (node (lf 860261) (lf 1044909887320457224) (lf 860261) (lf 860261)) (node (lf 3506479) (lf 1044949469739221040) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 8855391997673941401616) (lf 95119098552453) (lf 95119098552453)) (node (lf 43435743043599) (lf 138552693194836) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 765693307761541140) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 1080953530968047640) (lf 1140973579) (lf 1140973579)) (node (lf 33538393350157) (lf 9150593950447406153752) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295802005) (lf 882786897200971796) (lf 14295802005) (lf 14295802005)) (node (lf 17249018041) (lf 828752498637864996) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108525670533) (lf 819750800632234030) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 1135001675372658732) (lf 1499191) (lf 1499191)) (node (lf 1135030266232520916) (lf 990907373118521426) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3219847) (lf 882798992701292586) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 7895891089861657165840) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 9298113870836938735660) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 6272631652368769122316) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 936849882932019256) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100617059360903) (lf 85772107743256) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 8265123242996786741326) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 8560090972305744085012) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1187857) (lf 927848736091652124) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 6862963500321660567580) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2040023) (lf 90167202013220) (lf 2040023) (lf 2040023)) (node (lf 16846250171) (lf 8117504231320823922724) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 981891933633462330) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 16644374648) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600452128) (lf 6567707497755597504520) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3440913) (lf 891813885987192880) (lf 3440913) (lf 3440913))) (node (node (lf 121506572181645) (lf 783718703803252752) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854511682) (lf 123156980039726) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361844068098148) (lf 8560054939110678544396) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3195211) (lf 114356457701436) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p28283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x163a894c3e12289443612b910c8b6f16dc89447bb84a61eea8afc23d21e142d612c90b4a2bb1094095515b825201b414051598336455e41d878990f21e228aac7071d8d20ae3e9884110551f3e43c87cea2a7196433f5151855e0eaa120c2410251453e0e58200a29b077c6bc514b8fda21c28a4c4dd02c9451e12183d2a28b01d42f6840ea28703dc079802e87df0f5c1f751419ce23e5c0ef8e12a08b074c82244b587ca12d289fc2530096447c2cf80daa27b06f40f55015898a405289dc7430a8644cc3cac231108607ac3f18794a2731bdc1d645858ad6161289bc6550ca616e289ac83b10ef21e443b51338ad608c42a18580a263179430b47818baa1e0225ac69d096944be0e480c7040144b63a48710896b052c25a512b966e150c63951298b5a008c1415127809601a4049512580b20fda891c141096d448600f8092a23f01a414145e98bd617a439b511d85c20bac6f0511b87ca050425a51198dee0eba88bc621049e0b5484f43d18e9a0f4288ac3e50969444e4298771906a1dc2888c0e10601443e37b83b0a21b18c405882bea21708f41e65109a21238046fd82cb1c51380681782c71c0144266fb8e0705aa385a826c2df209909d6126805f04e9441e2e085faa20b198432e85b887d70f5c1f55103849e02641565101870243fe1c18ac8a1fb17041f750fb80aa05826e5c03f07e3171c1f847ed906a1fb23ddc5d500b209aa3dbc05104c909b6028826c8f03016406d47159b9613046e247038b5216ac38146b58eae42da1cdc74d0e2905de24082370e8a15ac32683cb01c20e6c41b883d111621a43cb87bb11121e0443390f50602045408b867b0cfa0a942ee805f013200cc31085bd055a1ee43db883510e61d8c42487ad0022167413981770d6a086439281b90dca0ec287cc75721ef09241e950f58c9a0f2c18a80e105fd43ce0778126a1e31d341e950ef8ad61d142408582a1db09141e94719819a031c38c806d005d43ae1eb85c707d942960868a4e9043026485242698b8a2082123c24704d11b5e36b86dd0e6d43a604f82aaa1cf2f1c31d8c74a1cb094c02a826aa1c717342e28ef6a1c3052c25c436787920d9a86fc76d0fcd43762e980daa1b700e41f650d987c201bc07d840ea0b70dac82d432b805e06041958378a1af014406d50d5839a072422850d38aee061c868c02f038e08a2524c48108f62922867c88b0f7543362b5858303d2432e41c9077910e1e3a379c67d20ee201a378c6f30de216e2864c24504d303bc09440db84a609a206bc0d7002a036a140c2550501431e0538452a0b7095482d50c58ea20e341ea50c387c20914094806f01e2103a095c245025543060538454a17f1be4253852c907f210441f50bd848a04a285dc04f20d600ba85cc6ed038a0e9285bc24907a942d634e814b066542ce0778209848a048a103c2070436082284fc59d213e1912858c5df00c61012857d041215b01fc3d0876d90fe1db2855c6590d0542a642d87a2a14f1c1c32250a58066043405d50a38eb61f92850c59d213f215c43e8844a13b187c320509b8c420b5c32050998e12164a84bc0d103e607e4114509587da424e32290918fd2216e439885a8ffb1ff443e87e484bb00fc12782cf0b9e0972847c5cb008613341f8508d8b66168c1fb508b8d361c0419a5089846208642c08797111620da843c7fd10fa1dd2842c78b108221ea841c6570d0541fe10f821d061e1ccc1bd46db8cb20c3a36ac3c902e61acc1b486d30f96222c43a416b8ba6099a0b2c16b002e0592343c0a501a1191e36a86db0e6d190e1f1907e8b27191c2c986428d031a043958686a103187c322507f8c6202c4229507d9fc20a1c79650718b2a17e2835c13d027608a281bc253050e09923d4d0710f511ec62bc866308ed1c660f981f9018e08a409d87b08e2f1c5c39387188f630954069802f03e607e481b40098012000c83544738af211ca3b4c7690f6141ee3d787f9906a1fe283cc7250cfa222483bc88b10c541d643e87fc8fe31754832475b8eb61fc2003c0070002177413850738fe241c643e884c8f6721f43d9506f8fe61ffa410c7090c891d863b08820a0db0024000884f8bb6100a3afc75f109d1fce3af87f2a0d7187c22348038c8a1ff443e88568f5721fc3d547658eca200a3dac7ab10fe1ed2834c87d0f51419e43987b6a0cb094c13650638bba17ea830c83d20bf21a43c041878306061c0174181830a0604017505d8aea03c4076802f095214b4295862d08a505ee0be817b005d416e03a8282a0b308f41e948838fae222c4415057827e0cca042c085011600ba82ac2b10619414e8288df705d23d32828c2dd05b60b14700504f9bc23b2c16b8eb0a09b0b8c1648f5c9fd319dc3398fe8a09707240e68454a09316fc36886aea08f087c1128204a083092c12e503d84aa16ac19482849d9b3b34820903ca08b1c9c15a83b09d9b0d34766503f869a40fa821c72703960eba820c33d06a23b3a81ed03d1d9b0d041ab8ecca07f0d5c75d503d9db60d147e7503ba07619cc3368f98a0773e6c33b90069fbb40ec7bc86771fb940ee339866d1eed40e6036903780e208a281ac28705e940ce02983f6a063013c0b44d6ba06235ac01980371ba535ae8188d7b007a35aa818c035007601046b6502f85d60b8416a8df6a05b0b5417082e71d61) (ReplayFast.packedGroup 6 0x34228dc5450f1d0e9e1d3851b0fc21f72422c75f1089480e13b830f044e0dea900c2af22c303ec8b051ff817647f63be87ee8f730ab402f87630f7147ee2fd91f98ebe1f9a8fbc07904de47d62f882a0a3e7023c094475382b6144211fc23f0ea547c63ab8572a3df0124866802ea3db06b402491eba19a024a8f4c22502514746118815323a244ca8f3c827107547960718114a3c7038c3c1455b8e96156a8d9c6130cae1a128d8d1b3055e0f4c10d821f2361478610f83d2a3bf209441b8584a3bb1d5487651af837a46ba0e4c1c7039200ba8d7c3bd235d476e12290f0a3b30734102437386e60cca8ebc8630cf547560e3815b0405474e2c291d1a2ae06828e3c64d01c220dc41e90cf20be219c87a91c70229473e3be885ea39b1bec1d786978d2e1cda8e5c23d23931d541e946518ca20bfa8e3c2d70cf5471602a9064a3871d7c3d051c18e560c3a37fc6ff076146fe15282f2a37b0abc8c68225221d46ee3a491b98c26454a8dbc5450e7e160a8dac74d228d46ce15787270e560ec4112918c82ef0c540bb51b1a31a1cc41d851af8dd20e9a3a9c7530ae51a163aa8684a35b1d5c8ce419f8b0a455c0cf486f8e8a21bc87751ab8ebe21628d4c309061e197415f477f8f121dfa8d3d077107215fa8d2c7a70fdd022e04580cb0255468e2a29170a3431c04298519f8c261a128cec24307260f528cdc08f219145c61188481062e02dc8779171107a084c82f8114a333032c062802ea32f14c429784a30acd45b6325916ca32b005c19951938b460cca8c8c04f01a5463e0768128a31b0abc1864247811e091a8c5c08f025546263098680a30f03c40944dfd85d237f28c2c1c50dda0e9a8c1c069050146064378582a2ff1794140455b847e156c2b9517d839a14ba8bdc64b08c145c61189170a2cf459c33d5179880e11c28bbc83f0b0945d6077830ca2e7012c1355171a1de432c0f6516f907e1efa8b6c0e308c145ae05380d8a2d3012c87e4787a0ee1e1a8b3c58522cb20fc43551638cb20c328b0c663061945163b087ea90df1c344378838a23b43bc8308116a2231fb43cd50fd8ba609aa874c767106d436e11e83d4a19b01940338228a15f1d8c3cd486d8432212a3c1c1150cf61e0c43650a781a2425e00e8092a12b012c13250898e7e151489f505d8982399a700c8670cf522563ef88429127052c34e83349123004c00f81688e33013c38c488f81d64172446c04f212d222e2b59088910f0f5c84a48858462433243fc037215d21f616f8e008b031d0c2c048798b8a429a36ac3850da921ce01c90fc90d30b9c88e484f879644421f8c3d707e121061eb90da906b189c874482185ae2082416c7550d051f8e1ec884e85ff0f2c17f42ad849e0ab2155c24f0555160e2b5858287ff0f641ff440587b210121b4c3c906d109ce126827284e30934138430187960c02223c3db088d0d961e4836486c70f241b143a3878e0e8a1f6c3d707d90fa61eb83e8893b0f7424e440187b21002201c3d90805126e1ee849a89430f74250451b8ada146a230c57108c11e663f187988fbf1f8c3ef47d58fc61f523e0c7e30f811e0e3f187828433210410c479390821e4a405c84110151f86420882c8f1721043c540118fc200423e3c7e10f8d1e9e3f087a68efb1f843be47738fc21dca3b1c8350ec5205e41a88168ef720d43bd486790d2219a404c86910111ef643487bc8f9321e43e4482790f2209a437c88711091f6644387d8908f222c423476791161d9a412c88b1049201e44588068faf222c3eb47cb91161f2a430c86110dd20ce43088328ddf21cc377483190e620c2409c8731025200643988008f8721cc3e1477990e61de2408c87f10211e7643e879c8eb321f43ac481b90fa206a392c8910e49222644a872491032234392484b91261c92424c88f0e49211e44487248ddf2204377459d90921672422c8470b391e76422859c8f37212c2ce42198f3608623ccc79d04311e5e3cc82188ecf1e5c10c40118ece00423b1c76300211d763ae80108eb31d64008478f846215ac2c18839110e1e3c0de81eb0dd220dc44587d7068e0e92270c05709c20fda1d0c3c707410e961e383a4874f0f1c1d344eb8ade13aa276c56f09d9118e2b88462888b0f6c222444987b61122221c3db0885127e1ee849ea27f15ac2c0457d8ad615f22bfc56b0afd449e144913ea24b0a24893511f84aa447a819c3df2065448e1ef9124a1e70f94891505b8bda416a136c25304d91ede12987b6a1df08dc87750e1848a43ca86ac3e321a9431e34e90e0a1830f8c860508f87ae423a845c259211542e61e390b882d7094c0b550bf87c6431a858c3d921614236029908ca0af15d485f503780aa40da135c25304d50996129826484cf094c13344778af211da15cc25705710af612b82bc8577095c15d504b87c640ca294c5750a510fde1ef83f688af0f8c22b445187c61142227c3e3089d15de12c905688e315e4238446f8af211ba23ac57908e912c61f284b085070954141428584aa0a1215fc257057d0cbe12c832e8667096419944b987ca12e2259c3e5096513ce2bb84f2866f096419b433184b20cc219ac25906690b0612b82c0881f0f84207445387c6114a22ac3e308a912de1f284b68a6315d4298452d8aea14b2295c5750a5514be2ba852e8b1f0f8c82545738ae6)) (q (ReplayFast.packedGroup 6 0x7b292bc45b189d477e3a1823523be495a9a6c53715954d2e97893498ff21e92953c035254d4d1e09f8168a68b0a1c3dd53438fd2216c31e511f851a447a9a0d0690ed54cfe05282bca67b1dcc3fd5309897a4c22837c5c320dd4cee30f879ca52f093c2de9296a32704fc8c991c48bef21142fb5339a3f2441a99bc7070d5d4cd68fc83ec991f1aac647431b85f20c6a999c02502c14cc609f8160a2471754891532f88b64c928fec3ef23fa02fa996c7050ac54cae2ee805f04e120364068460893312641fe8758a65341d43f283eca2cb459433d5327827e0cd2992c0630bbe100a991c80125e54c868ac913ea63f02c4318845681cf11ec56340e581ca039c3ac531d90ee1b4a570c05709be059a56fcae10d4e2b7a328c0e90ca14c6e3a2848121de4c668b2867c91031bb4440921ca3c71fbc3b991e325554c5e396822107a54c5609f90faa627050425950c787ca431a96ac5f925aa01fa8f1c7e70ebe1fbc3b987e50eb6176c96292f100c217e403f864b062e08cc8f153118e02075c1d852cb8c3e171c965439784860e5c1ea530f87d24c368fc85f8a617018c13845e58bca4bb26c5c7d9074935fe6bf8345068e35ea6bfcd7f06b6362a984c51518ad4c1e2e19040a60b0af42d48280a60718c422a53018b7a4b0c97fd1c320814bf604d80ba826f0f7409b92fb812e1d620d9c1b3034e08a297cc55f039a159a97bc55f0ace4bd60e68530a5e7026c30f8446a5e3176c0308402a0db176c83652ef8c420b5c88152ed86d60a0a975c6f70e214ba62ee9230a5cf176c2fd52e5a5ba41023d5c7ab0eb94b8e1b58332a48f1b0492348038136187c4018446a5c300f401b8d72856b0ad40e983aa863709c418d87ad8f861eb296fc02501b14b763d587a0a5b7147487952d9908e21d436952d7804a0352349c1390d26127a96ac31504e1380626e8e008ed31da43f752d3a0d209c2968c6210c814b3e00e80d4a59b005c01280d2a5970fbc8488640a593017c95a52c785d24102962c5db00c217e403f847f080542a68548640a0db018483652c38bb64b0633685f8a57f176c83752bd80fe444c2fc506f8cee17e2836c45b0805002622d800920de41b295dc5db0bf1296e22d8a5aa57341bc22352b78b5e0b0295ac03907de437c03f52b38ff21e6a958c0390fde1f9c3b9875f01020e1488348298f9e1e5a404c80910514abe2c38494a55b04e43ac5085a10a066a955c06101014aa6009801f02cd4a9e030819301014a96198832f0b56007c14252a3814a0b02950c2ef01a94a7e04c80baa53b1fb41f6529b8c6202c416052998cde17e294bc6210f39189e3138446a52b0a1c8725177a2ee1f4a949c49d25231d843fb528f8bda01d4142528d803a034a945c5db07fd4a2628e90c0a50f026c05f5285899a0fba941c14b0d3a0cda940c099017d221e2e38886a06307fc818527f8bb649f60308404a4f713bc88d52798d2604e424e52778282059a026c04d07ed20ae35b817906d220ac27652278c9a489a93ac04507d246968d29040a4e7095c12a830a895f12bc27952718eaa467234bc69b0d2d0d96359832307060d92386c6e90e194156017914320a909ee186830f056609ec2dc521f846e038c90f8584a4df090c1e6526d80be00e404090df07d549ae35881750e8608d40cd87850f121e2c412883b10f613b42c286d307f211e42f88438a4d3075c380852ca4cf03ac076802ea4cb06f437483a4a3e309248f852638e7e14dc2c151e5846e11f48f243698d6e05e41b45261848a497e1ca9252a4bb0c3c92dc72b20b149662a281eca4af05d435884ea8fb71f3c3ed48818fb2220292ac2450799494e3a883d4a4a30dfc1e647d58b0a492c3ea8842a49f004c06c50bb814a095c85d524d814a0362922c3852489492e1c281730d660da26f4cde905d20b8c7644de99c2a0b746f452499e1a3f3416d8e3ea1cf439c6385247831213ca5dac17302ea2ed2922c173247d05160a481450451490e565854514fd4906859843321c1309e0b98175184d48fe3a1819f846a067a81ec013003a0362642c1cb045132060e583b086e740f41b94a5d94ba3264539847d1909297652e848108fe320252eca6f08f6297291ec66301f611d28a5d14b0d5d48ee75e8e07059e3d02906c179241947ee8fd83eca46f48dc52952398396446291bcc73090231da8ebc84723ad48d68db9061a0c20452919c1790d6e08643e98366a1d3011c06841978ad605d48748584820b06f41e3822f020a079c081810b0f2e1e240cb41058f221e343c48767020a065a910d22103a20cba918c05f04e548463319210a44342d49108330a45f458407d8663221a48b620c8476a45707ac1088196a453054411681eaa44f0c5433d52258f161f4a903d20703d5488e6398545166d422e19a908b0d3a14b2910c69b0a59487e23088091079487619190b8a43704fc1975219862e2d728c0c73f230109fe187827904fe0e6290bd143061d48561f283e30a55484e1918f6aa42303ec187520f842a045a906c6b706cd482e00f81608f0f1e1c0f347838e7a08bc31d80b70f0520363cc880ca41307441144c458dd21b9c622520387120f54394872b2405481e3c987dca40b1e243cb4e0183620592437c63b062e120439f90ef10de20f438e8e00a15f017c2ee90ae8fc3013c343478f809e) (ReplayFast.packedGroup 6 0xe5487c83d3071208ac3848bf117d62eec06085849e7b1acc36940c190761acc98e40bd8182000c05e4b9f85c21c245af4997932e3bb45cf8f3d27313ca601c8f289e7b1cac1e99059048a035a5cfcbc90ce62d262188ee6932f1cc439587110b4616842e9899716920b8c17082cb1c4e3d6c0528b9f26a93ca603f8baba1be21025a4c7310e561c444cb837f16924b5433986710e120d041ca839321f20f4c1c48bf115462fac1158bbb02e645dc9b64b49932e0a4c2e9872b1b7e0f4c82c8245142e042c06b8e26932f174c4cb82e305c21edc7134997a73e174c39583d3048a09943db804b1c4e4e946df42639326001c4cb8b4904c618347864b9f8e621cac1e990590712086c12280d1232a0eba33cc6790da621dc43242638e621cac38885d304c62e7c16f82c71c7e3d9c1e99059048a1a1a5cfc5d30526374413182870e560f4c82c8245173e1a1c71f810b144a0f0c4f44b9f843e086c79e873106123d9c1d882f9173e0edc5d54b498e621cac3888007132e4e540038b49132d219e41e88670cf12d26398872b0e224e7a4cbd0070ba63bba4c9c72b079d001e39583cf0be216849c38b490cde41f417082cb000e4e6475980a5057a198c1828643053e3b949d493771dce495c77145f781de08ec0944007a70e2d2483e85d5050e0a4c13185f70e621cac38882e105c616ec9ce8007275e3ca22fbc2cb05c20b8c2d085f70b764e749aa8d9b1fd63c3a2fbcf5326aa387a003c2cb05c20b8c33785bb18f2264c4cb939d0c724e2c00385f6a0fb19bc5e445f79e4a1a8c35385dd0bed2d269d093870be216942d087310e6a1cac3888b491dde4e642eb82c700a63adc9aa80a5271a035406c829f0232021408e81cb190a050c1d74b4986fe16ec39585d5050e0a4c13193b9272e4ebc83e82df169237d47178d79062e0c4c9a053978baa1cac9cb8b490cee0c5c18990131b924d0479d53b985260a1c2ea837f0b421cac9cb82df058e2d2418b831327724d546fa8e2f268235e29dccf111ebe4d046cf53978baa4e5a9dbc2f926814e869d09386a76b029406a538d8e62014c9c693aaa767086c1128122a76343e424a53af8b46168439887352756029415e80d901aa0c1c0e58121275d4e86398872b0e224e829d7c3af190a0db49d6c14306654eae1d88c8103a603629d0cbcd0d4e0e545e553978b7641f29c3d3a10e621cac5a88711270d4d0601c805f26564d0403f5387a70e4e5c77753a9823e4e9e02380d4a74b042c4fe53a3847608029c3d3870cee2df29c3d387274319bc5be538988ce42fa9c3c7310e561c449c49387272f1cac9cacb490e5641649ca5387a72617542dd8fff1fe23a3c02184cd07de1f943f390690ebe4e1c79685dd272e0c4c2fc53898e621cac3889389273f1cac5af83c320b22ba29c4cfff16b617547f8859f27263a3c02185bb099a0fbc3f290690b424e1c796939705ee0c54332848f13f94e1e9c98e8f27124e1c1a38fd6800f19dc2d085bb1fd6001c6cd82f7267d4e2e33b85a11e4a365c787811126f602943f782bd0f8e0bdc18e40078bba17e4426885320d21fb400383eca713168c2d0873127164e241d8836b028e0cca9cece1f1bde3fac6b84b4987820efc82c8b48a0fb3fc483e8feb1b814e6e98683eca5ab1cc4395871125a93fae2ee8feaa5ab4b545f75399a7320b8416f8deaa733378c1718eeea72f4cac9af8dc100c610747fa538b8b42167c9c55395862e0f4c1228a0f078a279a9c9c05504c94e4611d8122a71f086c1e9538d860a4cfa96ac3c320b22c227f5c03926f6017c3f287ef0fce41a43b9875f25a93ca62dd8ee71ffe175414382931fd63ca46dd85dd108247e494c538b860a0a0400e82bca7131cc41d683af060a02b415e53878b46167c1b592ed003e0cda38cc2550e31223e112888ea0ab49cc82a427ba20a09ea919c56f2465474e11a91d2832f08d40cb427f81ee09fa8e3c317238d0cae2d9832aa66f171499b52c18b7a4b0294cc5bd2531487e23e921e86e701c41b952499bd2492292cc23124b1146e1db851a91434df445048db8462236a830c23720c14d3e29c934ea58f00f49635385807e0fba961c5bd25854e0e2e39080a3470f148d145818ad616029c0c7430da94dd62e79380a6c70b5c9ba5307830a4d8a970c037260d49ee02292e0895f1af42575265877a49928dbc4d324f545a611891b69b970f5c6e5487387ae21ca41ac24f10690a5e14b9168a1bb012c86e5381808a0fb29bfc21b044a049a9bec311121d4dee2e08840a2d7014c8b5537996e611f45bd53778b4e16942cf804700d6036406a840f023a046486953758132188415553738a3a11529b8d1a9057105a68358168a6df01240d78166a6db1acc1b342af855e4c429b5c0a501420c329b4c025002e04840fe80d2a1bb0a5c86e5367839a14b29b2c7330e621a7c89b406f80de08a29b1c27d06f54d8611d80ed04513a9626384cd1d494d7e2ee82709cf70d141ad8e7a9cff0d141ad8e7e8af315e4078822891b714e489f48d991b2236c2dc4b3f9062207a541ca8302ae2cfa9aece9d06b63bfa9adc65b0b71418618a80e109024184877535981c611fc3258462a6af02bc2918454a6ab029415f52098e561cc438745758aea48221cbc751072d4d3e0df934ea6a708c40f55351846e11f4931534f8462))) (q (q (ReplayFast.packedGroup 6 0x5449c691d30422079e08581e68b3b0f24440439f82a2038c23f85710d6605cc1e483870e82066c33c86a70f0a17cc3e588070ece211c9b68461073e06fc348859c906b05cc9c647958f2a160a10ac74527a227ac51a8585106a05441df883710724e348e9880720ee0854108817508c6079c0198c169e5f2d3476bc389079d29b65368be69407280c18b8b529da74f5c90c4b3b8e862e5a58fcb3b27a22c7a6ffced31bfd305e030927f267a01fa536ca6d0622305a769c34706b63b5a73fc72b0e660e5437146ef8dde28be1898317145d289e9dd8313062e289a516ca2d062e0c545d34a2d945a0c4c5104e7ba7824692726c78b10f63cf2724c18d02a22a0a71cc23b0af120d611a8834910b08444424e3582e64db23aec76d0eb938ce29987129c631d0c3ea478782e605443c347d5846a1f52716c7450b0937fe73f8e4c9be739ec7244787845a1e1c0cd46798e8219e26e8c5530a5d37262aa87129b3b01846bbd2572575356e835818a90cf1acc1c286d2906b1d144338584800f169c0f880068f87161441d88370f9e201c231924b17a11b2e902819a8c4b051c114448b8f66440a0d0c1d7039e12da081c03725c201848564007800e4f949f681a1000e4f940818bc888d72134105d0692349040e9f6872b02060f3c395919d0cc6082c03c84590c1a16ec1468389072a4eec377848b0c4a19cc3378f391c724b1c3cf875b20ea4c94979901f08d64092245c47909164c2c18a89d3248a2882312c5bb0c4a00f4820879f0eb61b2c0878a168d97116479d932508424082312ce3f0cee38ea105c4590c1a096c2d185bb0b3e0a8c14f8389050a004c00f840b0666175c1f9820b02ce1fec6b587a72081082e1f98167041639fc9788e7a820718342d085bb0b3e199417b8d77020619cc3378625051a0c1435a86cb258e1e7c3d99363092a3d8a365c4951c7118962dd8625007a4b1c3cf87a520d21fb4365841d0852083479791a520191b2e2dd8f39234a407c20b83ed202118962dd8e391be610742148e311c5a4b748d241039aee16842cf866505ee1834395825b0b7619246ce829d0d6a0f54182822b273e00f4820879f0f461e843d987c30ebe0c640878103092a40ac7f28d5d1ab63d9433a8099106a0aac2ca86250bf61b2c425883f101616142308bce9b3b0bdc30685bb051a367401e90410f461f0c18c810f1b9210749e34dc98b7641043d287ed0f3e41a417b902b1e763b4c8108417202536762dd8e3f1bea19dc71d841d085238cc71792e51da535de2d0859f0cca0bdc306825b0b760a7c1828dc90cde35dc3cf87a30f661f0c6ce8dff0c4238d26e4c5a10b3e199417b85bb2742374482087a30f860c649d88dc8a497492c5d850138b760fb48094d9d85ee0c1418c9363021636729e3d0410f3e41a49e393ef086640aa9f7ced308663cea9e3c43320414e7e71f8677086638ea716d041258e01147164d77a0824b1c01b8d769c6b4d8c41a82ab273e38d29d0c037007a35e2985ca8f248a2e9a106c0450419404e80986772035374633b93c71ba14b9602292e4a34b177c985420da34a4dd20d0c72b21da0682105c25b1afd07c639590ec83df07bc10581f08343001c9f293a0833b0684106819ca45708bc2a2916927d620ec41c810b0f1241dc91553e7842207aa9d0c72b079e0dfc5a686630e621cac87c83d320b21c44115824327da27f45ad93e716b22a1c5748b5f0e8a05441e193a127d54fb616c82dd05b638a29f5c54522d2432c0f853e982a227429f3c9fd08fe2d4a9f2c72b27c7416406b512993ce0c5c5744b4d93fe2d345ad451b8e7e146a86cd12921b20c228fcd10723f20fa261ad3df062e30d29f0cc1d062229ca9efd3df070e0e0c4eb53df947e0e044f153d7941a0c5c5cb4c35986a0e1c1c18ab8986b30d41c08ae2940b0c5c5024fe99416280c7f3c47b14113f967f48fe70cde3f926f5d3d71bd53b4e031935e9c9339241a38ed296cb029c06a49ff96ca0c5c18989fea7bb3c0c1718de6a7b70a4c84a50df98b618ec62f407580ea0a02041d0df01054efe03893bea7b318ec5c0539780be3ca26f5ceb7059237aa079c0f3272d1ea62ee932b0f5217e29ebc2e30596377a9eacf0305963ad2647c6a7191d2d96505831116c94f4e59093d1846a05cc3a1858510764f3e3c487cf1d434db41a3819a9d3f3a8474f53cd86464db2754cea51d293a8633b86731d513a7e750866f1d3d4f2e359817310d9019e034806706f94f263a182350b094f1e0888a16a78b05cc0cf53c3a1220fc23dac7b504e14f063d787f921611eb613887ad06314efe1b78282969b27f418a8b4c9e034efc3398f00a77f3c3433b8f029e0319bc78053bd93a60c5454753bb973a0c5450953b980c24ad29d7c42502514e9601a8d8ea743042c8e9539f812a114a9cec7c30fd14e5e0528308a72b05449c6d1590b09486690c8a22a717066c10881e6a70f17742fc5377a0d6058298ec55d01ad4b561138122a4af444c03f5177848a0f5283ec66309293fae0a8926a8ddf288c18a8ba88b3b188c377859c9b9338ec0858dc8973f123c0944b5597be1a9c5ee4263804a0342060c50716a9001e395800704c603041e74997831209dc1bd467188ce190a060c7310e561c444cb82e101821c245f740c18e621cac3888997173e0b841bf86730ce2) (ReplayFast.packedGroup 6 0x27a6395905913d22a52509d37d126527a61bf82fd14262c2457489e90cae0e245818a9d15f9284e1bf874302a21a9c5128a1507122e8c11a913f107620e43c49077033a066c108817303d2042c5094a1586fe01745a683990caa194c0a88235000e1cc48e4821b1746252c89f83b5107620e43c49077033a066c10881e9021628549fa88a897471cc43958e32944b0dfc17e8b5f144a2fbc1c4865717762f4c54ec47d27a12a6e20c84f2952f06f45d84a79846a055c2a09320945b066c912936c944f08d40b9874127a2054433b8e4d0335287e2a2894a943b013c0b049d384aa09641bb494f8c564cfa4a5c22d227e20ec41c878920ee4f9c0cd4881846a05440f5821124091bbe0c6857b0a21145e93283bd037a481a17ec1f11102141c440805d0e56199c5a6919d277a1924377874114f228b44a7856b046a274c50e86b102ea252c51383c9070a28649f888490cee120441d86d51e7a284489f887b05fa14cc10c81b90a2e415c50f4a798a06220250ecba5062a28724a7c05d0dde1cac3338b4d233a4ef40038a2d129e286476b8a2694330e149e8494f88f612044a78a188cbf197c9ad49d389ee220602e872b0cce2d3418c8880929f197c32d88a89103017437786ab1101252e02e872b0cce3cba440cba3062a286a02ec05d0cb22f223e2c01b005203623e1c24924bd1eb6253936682f705ec86842478926091a02ed0f900b919860b9823507024e5232ec04f02c51466398872b0e210e7e12c83e50d3a16e202ec72b16a20c6402e43698e560c661ca83ce80bb22043318b51132e1cac8ce805d153e2f3c5db8be91fca2ed418c90ed14410c66395919d153e192411987411296253c3538beb22be2c1c0a8819b0d521e2c1cf887b0cde3cf202ec8810cc62d445fe89970e56467417b86490ad61d1402e8be115422f445dc8175046a0f2435b8585107620dc41387cf108e13ac276849707fa0fec18c8a230f5a45dc1bf8368863315ac398864901c6487c3b3843b0a3206e42988be480bb1d14440866316a22ff44cb872b233a197433082f7000e19244e980ff22ee0c641bf87c50ee2017454893f915361a9c9f88aa31076457c716823114f1017611a8bb5033e4e3401a807f00ba018402f87c293a71d14440866316a22ff44cb872b233a39ec2b587310c922a5c54889d315360f240bc86b3046e038c2c2921f107620dc21d8827108e1d9c27585190372125c2988a9c9cf722043318b5117fa1cac1e78b51132e1cac1bf8745046a2ed49c683591e71265e1c4920304ee41fa440c4ff11021ccc5a889970e5646745508be917721d1427b81731ec62f748ac9059161522063318b5111022ff623c8bfd179e11fc8cd8a2097fb11e423d848123362862440c88127f52ec61908bfc8fab1f5492291f71e7922065a8872b233a13dc856872b09ee43b45a88741046a161441b8807107621dc73d8733132e198c440826f1762491403c9359070a47d479e535997620dfc9e84bb194264d645d84e7b9cf64fee27b86ab17b139ee27282f71cf613dc3a0873316a2265c395919d215a1f543558bb291031ccc5a889970e56467444090ad8d562a62440c7410faa284c5d990ad11014fe646388c90b714fde4ab89590b7125464a689510b71265e1c48996a7e31adc0bc87310e66209c3e793f0a2b308d40a9915922654fd619483aea7e708d49d0883b104e1e24358817509da48fc0cd83fd006a01fa9f8c4eb241a125c190869ea7ab1b841e748a99152229c2dc524ba4964f529f7c1cd096d4fae07e822897171aac3538b8a800f1cac8a38006a6c74d8c50b53e581520af29ebc6ab18f54f1e0a88b0b27a22bf29ddcc7b27a230ba9cfc531044613ca925c2dd24954b7660d8c2127a22fe2925cf65058a3c0a8d4c6e90745456e8618438a0a313dc5bb502b98064f445f94deb899e14c25fec3af177d182e8c1915a800f001c8ee860a962741446f54845908a4aea305c0072056182c9cf80072056492c5898a5321f22c4c4ec8b1320561cac76b8a4f070e4f445194b13a3520c440038b130cb2195c87c8bff08fa2ff2589d1a90622001c5898e7f8cb22aa2589c007239639fc8d48311000e196406b8b13016e2c42589c0070cb24b7487c8b12a5bb054496e8bfe9cff46a4815800727760c4430586591cfe300a9ddc007239646a48158311000e1964395838727a219e476b8b0e8cf30e1c3a18678a7431d0c2c251a9800e40ac30591a9273f11e43405379a396035a9b1c47d178546a68d48a94a67b009400f80fca35346a4815524b8c1639fa8d4c0072352182c925530b8e563b5a972c78503354b7624891f12292376a925cbc72433124434051a9800e182c39591a91cfe2f2a8d3c211234e07a2902d1590afd46a61c393d1079e0e245d7510382a208cc1e193eb02160662856c54304660e1c3a1888502164742442c151070e1d0c442938c831306241be419982a20f0c8b48545107620e43c49077033208449a9502b800e19645a88a0106222d82812c531099e159a810cb690622283a80fc57b26f1404e3959146a023124c8f849d1950e0c5c4e8500d81e646a259ec15102ae2cf27f2cbe9070a2eda7b1c37f079d3cee23e8b8496431d0c9e88b210cf30efc33c4215846a1cac324905904293ce69e88a130cf2220682c8afc8cf308d42c2883920ee)) (q (ReplayFast.packedGroup 6 0x11c245dc8bb150512a629784a90acd25ce31582c091c308ec066812291bf087496a48c38f2e0a7a45fce81068e3f3a45dce4902b22b5245cc6ab0d4e2b5a195d307065522d610e8a20916700d496548ad84c2175a455c25704a60bc244fc13f113e499a452c53f18d5228e2e38f28913f16cc19947978e621cd43958796913718a42294897814602841144883a03e2802060c72b228e0302424c62b0579209e05682288f2f17a4142470d83e60362115c21b23d103060f880c083d300940b140e98e7e252a060c0e900ba030418889d88183030407489d500ba0c5c73f8ab081d303a402e81e904550fee441870c845703a40608c0283d30c4452940e9a1f207a48ed822b0cae194c0f4805d112e0c4406083fb14b215c4074805d062228248af89f5077e05441e587310e560f3c1e98389043628ec3cb882714860a9c1918e5b24363d3a3cbca3b02e60e1c11683b122320af40588321216a14c471a8a670fa606fc10c43fb912e07a48af805d062227b41c387430e621cac0a883bf1c66252a115c1e900ba225c18883fb23b608aa2cec0f1011e2e7a0f4c89703d216748ee805d0622293a2cec1e907f6030439590ed14d907a606083fb112e07a444f86530cae19548ee87430ad6017418880070e621cac3248797079e21241c486a713f623044618a47148216e41d986b30b3a1aac53583fd14c1212635390208f2f1d0c11a856b06220f2c395864920b2226c4fd89e7113a27bc2dc83870d5a03a445289f113d61acc0b98215107621243cb913f0dce06e4299905713e5227e39590ed00ba0c44395905913ed07a644b872b21da07a2445c539037e222a0f4c05d06220fec395889f1ec60174188800703d2228a452c72b0e660e2419483d5043a0de2451c7430e560efc0a886a71296298446088c30a6614e489b8a6b271e415a44fc6a714e9225e28c872b21da225c1bf8992912f0fec0608897113e2ffc45186a71461228e32b86a7181211f496e489f8d4e307a44cc6a71835225e3958ed70d4e2da2440c6a7182107a63a181e8904f18ac15d43fb81821cac876805d062e0c4c51441e9846a150c1fd81532266456416f8839042241dc0f447d5a10a1b4a060c0c10cb21f5441390f91931209e39590ed00ba0c5c3ea80c121f229ba3eac5190faa030432c88270a06323a413c65918e11f5639590ed018243e402e83170d4e146453847ad85963aca33cd04d221111063a2866087f7456410883fa87fb155c3d640c18e5643b406043fb82a644ea072c3850fa903064c9857b0cb2198c02e872b06fe03940608a5d14e62b8c82c8b47077e05449158519193d0306072865901822942115c6a70a3229d210ac173279d030607280c106fe225c32c8663042a2ae45668743152e20ec9f88adb0d5613dc56942158cb2198c02e821508fa1a9c28c8c86842b0dfc32c93d11642457c3538c3681cb03042bd86590cc60174395831701ca29744f18a3f0e8a198482c89f881cb1d1402e831701820dfc44b866301ca276c23d89d706fe1cac10a89df27e220ec2c2822b07a5085635584f713b9039618b86630e56039410a847b146a289c82c89ee842b08d43a283170cc64e849e8883b147221dc35886d30cde0852072c4f7062e198c072847b0d56295a072c31727a21aac51b40c1932e19641bf80c115160174331865906fe030435b8a0b1e7619e457b915f0d4e0d9a060c05d0cb21adc3a188970d12198c32483171406274444f88a308f608d49d0883b106e209c4038881018213dc50386b102ea477c9f984ed247e4e34098876b07f60ff43548035103603943ce8759093e110423048818d6e08d49d0883920ee1ab41b3915f22520efc2a18880912f22940f886590cc60174003872b132e225c88288ab13260dfc44c48ab938e0c5c45f4899913225cc45d88e1153a269a44cc317115a22d45028898912f095c12a8309043e22ac1ea837f112d22ae4e283171179225e44b89a5117225c454e88de912f0c5c45988ab112e281623d93d0914b07c445248a98a66138a452c0070cb20174452872b04ae09548f08308914b4414412c8a5062e24aa371d12915ed1ade7698b9686cf2e6418b8a0e818328145c3405d86ce0da41b3850f0182477402e42fd8e7e29e2060c3670182142c5ac40c1950e0d9c17e80c10e560f3c5a78173046a0dfc0ab819b0f0a1f2c412837f00ba22a42da85b306ce001c27f8b570d6e483451284ea85fb01741b3872b0e660e3430786e280bb017417e836724c22d6a02ec36700ba1cac18c8b4c952f08dc23e858486cf404c1b346658b5616bc3324a138c264862454c91111510d9e87c836691531954329805d000e22a45099136944b125c190936481b7435c06d804b02550d9e0f8836694471cfc0a88a1e9443089c0944a1582ea1b2a3eac235274244d43ea49e9a5c24d2493f43678e560d9c5ae8a23079e1cac1bf838920b22a845dc817317d20bf45f6865717a211f42b582370ca601749e38b0b020a2f0439583d3043627a2082c3b5020927a65858aa117d24f1c5dc81730e620ebc1d890b5057a02c42988be50a7248121b3c72b13d228845ac83cf0e5641641c48bb70d662a7c1bf82fd17ce195c5e7857100ba2e9c07083cb04662c1c0a88a9f02e61cc439583d304364b943e58767152e0d9a4f4c72b13d20f3a3eac7430fa9) (ReplayFast.packedGroup 6 0xba751c6731a1d39362b6856f09821a2c72683f09d270d6c67084d31d0305049b74e7f8e0e152273dc4c7099a35146708e6f835e2a72726d145093538d60868c469c6702840538472888715c42b6861f088537f603f87731031379e2b8856f2515374604d84449b9341d44174d8b8eb649fa6bbc061080132762b8856b26ea2f865e984848f67122440987a2855b15c42b58be083831ecc04e82ad03821d62648c74d079d323e00f827d065d320e30f8448988f00cc03f47f18bba017c3f292b120d248c202cc0590fe113b671691e709d930de38485c50c7d30ce8b9859f2305304694d8472981309142ce4bfd81624c0a5f7c01725ad26ce81c82848d2f1a5c19849b1936226cc35589ce93631ab435389b08d2b1a6434a873697db12fc7784be789823c125f2cc5f0d4e31725f0d37509062f4e40987e8979f08bc1e280b703d92f0e30986848cf7192c23f867a976b1d448bb4b8b8e8a08dc24085848eaf1d5c82c4b8997162e225d8d273005e450c034830e97132e243568b9a836f05fc0db4afd95fa3e942668e70974b0ed49094ba38e621c9c33f46f18c0618243784b9f84860f425b9d2a305dd2d6e81d8f928c0f1cc439386828c03181c30086f096af018433785bd1aed2c4e0f081e51cc90dce0a18372859f2c4c1674acf8b9e2b3a54ec1ff15392d3e37a8dd0968f0e1471a4b218b924b1a1fec6f907f901d62f68074895f18a49c44183830612ba406c571101912661ec849895d342441f44add823e1a0256dc4370d01288656d8a20859f413c56e9053059e385a571cae315d238ec1678f029617047c17a4b0997862f1c23d8bc895b72b6c17582d505ce377a56dcadb1bc60b446fd4adb85d22b6a581c549151720c43f449e39516278a56bcad716f92bf626584c71ccd2bde40888590b252ba65718f6495cf03bc091457f8e8a15fa572c4d107ed2b8e57182d11bf92b8e6f382d71d692b7682782d120a52b6e16b82eb1d652b5e5bd847b16e52b5611a92048c4f131c1f7409f813e189a569cc5b18b211ec6254acf8b8e17047864acd8b8617242e7901a9577133473a4ab989a6275a557c66d1b652a7602784d713ad2a5e7358e711cce4c247374a8b898a13347d14a87802e4b7a541cdb31b120b446cc4a799f820b447a34a778cb643044c94083908200e4041462584b2189253ac06100be3cd2539c06100be3c6251bc69d146d29c60208d8294df171c8714a6d80c2017c7984a41a7ba0b7471d82db27b928b65208a2c948f3d0c1688ebe94873b041688f44948340b47a682cd1d9528fe7a082d71f3528ee169902f1e9928b67a08f9b05a23af2512c53918ad28867148f5d059e3bba501c019004e03624fdcea309823a4a4fcc1bf0a724d4a4fac5cf041927ae3688e1493c7417473749e18e8a459a2bfd1650afd049610e8227024922568b48895235d23ae911912b192112a60e884a891cf136c89148078c52119c22740e98e56467407447358e6a18ac1608973015208a2074c72b20b2146487c80e88d5305cc08241078a060592074c0e915be041c07486a9100e21163538c72900f195c64e8b45190615c49858151070e08cc398872b186605cc0828c4707a6086c1d7832114591aa607481f108c7280c53740e981d2118c311c6a71591118e4f0872b020e195c3338ae7156a2b3c4f583cb01c23d8c47388eb0e5619242318ed71575118e3a18a97106e201c231883b10ee487c2b586b31e7a211c2ed86230d421aa442249e183e22762074c9e10d4e03a4083865713c627ae23e8c5293c727843958387079e0e249dd49e181d2041c32b8c7b1482440c59b40e983e203a43538a5481d31cac0f889f914ee27ac1e181511ec603a244cc06304e5041e3959059020d222e1b582a2820f1cac76b81068f0b0e1c511471f82a205cc1c28323037a041471a871f1b161f321fdc3fb235d041e87c872b1ec6278c3c281070a322262083c9e30f0a291c3c289e3020e08dc9d0883b0f121cc49e8902b062a4f4c0a886a7033a066c61b810b073614cc8d3478583e21cac9ef888b13f627844fa83d3045a086c3c249fb911607c49ef89fa940b101c279488b83e2222a3c2ca3b02e627d40a88a0303361e143e58e3506420c8c88c8a4293c707c44f1888b144a2812445c9e314e629bc51f8a2113f1041e08381110902222c56349fb93f627623e8c7bd0fa129ae02380d294cf02941774a5d8786311a52cc2a306de0a7a52bc22d0a2f054428b4a47948e1a9c28c8ae4948f0c5435385191569222e39590590e861cc46158b35079205cc35391d1111631e462d8dc918d927ee4fd8a508c4b18940174a4188fa3142512c57b03e21cac1e78389246e15ec5128c7694734b3450e4a37829612da51ac533073528c610d85729133226418a89de944b0c5460c8b1708822fda510c745246e1982504c22d02a24e2a503c32324c9281660c83151931280e3538a7093c72b8c559831513c527865578add062a27824fdca33144e27b24fbc019004e034a4f9c40b00ed27c633b938093df004c94649eb94de29dc2a289f893cf1cc4399939e8a2f0c8c28b46258e6a050c31249df8d4e326a4b9c0ad12e527769118c7a93b73b9c1a28fd293af05040b149d582e60d8a4a5c1511295179e2f3840e93a33ffc3378ffc895312a429849a59c9e0d1c76c499381e2)))) (q (q (q (ReplayFast.packedGroup 6 0x12262b8856d0ade15ac649840718fd12162218dc90b4d05f60be85d5090a3b4c3d98ca919e216ec2ea8c651da61ecc76c866d0ffe1224970835706b60b0c693916b03fe3372244ced30cda1ffc63280530b7615c42b5879f0f4a1e8c3d0875b1036205c42d875f1bce12242ff85f901fe165431f84131a7d18fe2d085bb014e4a2406a82c30c7e30dc352849b1a553b6676c8d128fff15c42b58443090620443ff4ed98cda15c42b587071a2f120c408881710b2214c31e8595258132a60be84850baa3b4c3d9842d194d1ece33685710ad610b43d98ca50222345c24447b38cda0b743d9835719511ece2b8856b02221ecc9704ed38baa33fc1ab8d2e9d4704fc0b34c178ade10b42098cb91a9200dc60b4c6598ca19b433b8d1a98cb17542dd85710ad6120c407875b1bce3194749c4131a9131962b8856b0906203c3ad8de71d2620046324e93997a0d5c6634d17901e1d6c6f38c65882633d2400c5710ad619b417484831022205c42c88530ba319042c985950d4e17d2242c17d0ba235a423c86811a2e15ac339856f18ca13e4638420d8222343a0bec801041a15c42b58d3d090a05f44078ea309053406173826882fb168483a881b088634cc0539289217e115469b852302f91216106848519912bde1759098890b083424285d3103333cc1ab8d22890b083469e856b0ae22bdc242880f20ea110c69988190efa206c3ad88010b4215b42b78d3b1bce34c42108cab104200cc68080b126e634dc34584a1001e02ec6e8c2eb1a452bde1068ed2900308344008d3b1a7a174c6798d390e0e2bdc6874d518586035a57bc5710ad619cc16e8af70905200610685a31a72200469e4d07a692379a681c4f918b120062b8856b0cda2cfc2418d37101e20543ad88331bce169c69884cb236e337a106c5bb041a200468180431a0e131c1f487e519f6206c24d4d078b4616ec6b38ce919ee203c408875b0fce379c1f48d45098246dc6af4d038b763bc41f68cfb8fca1f9c3ad88111bce33dc6b38d631a92131c2778adc99ef15c42b5866d0905335e9ba83e9098e33f256ec56f15ba315264ec50319252b762b7856b0a06318a400c20d0b4616ec2b8856b100200fc77883ed0fca1f9c3ad90751022379c12e84830cda358c6a48d530a3a13bc26784b0900316ec56e84c109361d84222c7eb07d1000e3fa875b10021f94222800307d92b761068add0a6615c42b7856b19ae379c64e84cd211e1f9c40884830cda358c6a484ef099e315266bc5a10b7615c42b6856b0fea1d6c40988010fca120c1f6866d000611147824c9d8b4615c42b58c9d090619b46b18ced236e352264ec5a30b4216ec2b8856d101e204483a87e726f60fb400184451d2632746a691b71a7d32762d092891a862f862108cb295bb168c2dd85710ad633543368483101e20443ad87e71bce423c1f484c11aa109762b8856d1ba108362d1825d15ba174c68387e5193a41d41068cb9194a110c0228e4d195e32cc28e8cd706b6328a106c7e710221f9483a85a10b7615c42b580391de22f842218485021a083465e8cfb251233da106c0ff0fca41d422185bb00723bc42d185a1041a0b0c168835b1a06333c76c8cba9a07340c749cce32512339a681ce93014e02946814ed99cfe3332749c1ff0f1d35466678cbb236e332a683c5bb108232e4652804521d532763f58833193a32e465a8d05898e169a64ec7e50eb6168c2dd85710ade00e47788c9d098e13346af8ce9236e35dc6a24c9d8fd620cc2dd8be10b4e34140888d1297c33b6464e81111a352b762dd8cb715ba35942638d050222345a56ec5bb00723bc46b085a3055a335c67584cd099e2b72156c51d1aa221043f29075088635a212ec5bb04ba0ab42eb804b17c212ec26684c119d635840d7927697c315c42b583e90fce204424186731a2d2b762b6856f0ad6322427c8c8a855b09742d185bb0ae215bc56e805b00d62f841f487e50fd61d6c83a881b10661004221849b0b4e350c69f8d451cfe0ab266bc4d721e52f8656e806b00b6174c12e85710ade131c26684c119ae1f943ad840117c23a4c6a14cd7a6ea43ac67e8cd719f600fc0d78a9d19792b7656e82ad009206bc6834e7f89ae4b6a683c60d01250ab612e85d30ae215ac1568cd7211e1f9c40884830ce633c22d3c56d0ad639fa156c25d055a19cc1ad8cda84bb16ec76c80451de24dd43f287ef20ea1e9c3ad8d631e5e09741ad8cec84bb169c2d285710ada01240a0802f012a11146a980a70162335412e8d069e5f15c42b7805b00d63cc2778c4c11e5d3b6676c8d6895bb03fc56e805b00d63bc2798c4011a913bc62b8856f0ad63274242880f0eb610045f0cd470ba633d256ec0ff0b4615c42b7856b1e6213342608be1193a121440788110eb61f9c875800115ba10042e98cf519ae46dc67d4be181fe16ec2b8856b1de22f841f64f3181fe16ec6824f2f87de451424d4f059ace33546a992891ac5126e2b6856f0d16126a778c04515ba3b662e98cfe9a0b15c42b5848517a60fa256ec043007e169c2d2856919a633ac08e81191ad22b7468b90bb20d619cc682919905962f220bec68b0b4e16942b6856f0942126c09681310976337c02781ff005e034c0b1817d035615e2769c10f1a1d2cfe2b6856f0d1612fc7698b3f09353b4e2b6856b0e0e12fc2a44eb5814e) (ReplayFast.packedGroup 6 0x43b23fbc75107a51fce02f87d58b824ad23e5c75120b11ed61e0886e842f1d4410b47b3857202a441347ab862a19343d1c7451716120498c478b8e8a2e2c24091c68e470e1c5bf471b97ca1ab49eb471391aa234401746fd9ab608a237cc5a90b42185a35ec7ab04e118fe2e490a91641178631086448ad32c4c6ea81e31c0d156e5978c5f0a8a31622a9c10b16ad15368ff884089c302949d444a382621314345849e85571ed415544a18b864b848e192e689131d5433f4483843a0f520eac24523e501360ea804c889b011c75a444b8a22101c0be8474842f0e3486d41d183ae1c041d74125843a080202bc05707ed01360e8802e800315c42b6856f0ad611e40008125009a324c63f821709de0ffe2378471055b1cac8f0421788f2000409285710ada15ac0268c7f0ade324c244846f08e21ccc0bec22709e50136000804d08f20ffc0be844b08de11c439882250a6105f61ff800108f2085c23783ff07ca04940be856b089a12ac4c7865e842f085c026841f0826108469d8cb70b96131c1568d64889b15bc2b58c62881b1bd4298440183ae46821ffc5710ad604946264217824a00040be847915ba15c42b6856b09ee31f44d68c8b135e101c10b89e70956197a092c50b09f201342b6856f08f214341ff8c95103a2b643528c970ab61d2c5a18153024a0dfc85b43ff8a0613e4000856f08f210043a583fe8803319c63486a518a90ffe2a98a31169d085e237847309de10341128531041b1be437e85b88003085c27c8217000201342b5820d1aca0ffc69d84c708990ffe000804d041a35940be856b07fe35842688c5907ee132c02b8cea87ff15ac000804d041a359410b84bf08990836215817d07c6085c2b5800108f20ffc241820d0801113627b8c58841b15c42b58c4d0ada31ac226898f042e00041f1817d0ad211e427784ad0a4e128c2558c590cbe0834263847519d2334410f80f1214a47bc65a44838ae215ac626856d18d6263c24184ef095a128c2558c590fe60834263804f19d1120e2b5840189ee316426084c71abd0ffe0008d390ad615b46358d230e1631d437a839a842f15bc2b58c6308f200048f8420f8dea1c4a106c4cd099634e2092c723041e085c38d87d4801b03c423a400188f205f402681250a3a120c21b842b089615c42b780011a6e32cc6a1803900c210043ad87e521d6358a000c479009a049428e844b02fa120c21b842b0ada15bc34583ff00021fec3fb87730ec2126c25084c1000a0034655820d00fd0ffe6988139195900062b8856f07fe10042c8800100c23bc46554483889615c42b78d471ac213842168d3b0b961304778849b0002120a270cd610896351c2b8856f087232dc27080610936120e94884008897104c210841f196e34ec6b08139807204b62e58ef0824b04942b6856f18c1049609684f909ee120c226817d009a112c09c851d09f613342608ce71ac2178466783e30ad6263c2a684790c7e101c21b81248c7f15ac8528437196517860ff804f0ace476c06944fb8ad631620f4c01503d104e6241817d009a147427d84e108960f8c226813889c313842158d61098a33aa09cc407009a05f42b8856d0ade34ec69b8d31086e1a2c2628cab19be018420087fb0fee1dcc3b084a10272347412c854d09e6061c0278e351991049609284f289f7147427c84f709f515362f086bd0b7113ee27f85710ad631f4026820f042e1c6c6468501080e2b449238c3110ce0e1443d88750f161f2c750444b825a112c241c5710ad6313427a855309f6312c62986a518a104b627c856d0ad631aa026c7b30f461534026863f0ada15bc2418cc90ffe34cc67b880f1036200469b868b0936128425d84c5025a40c466f480189de305a3ffc66d0ffd120e3d9804d0c7e19b42df85710ad6120c408881710b2214c40085951ba21902400d2991a1d1ece209854c8f471534209804d0c7e34e402687070cda16fc2b8856b1a2d1536026863f0cda15c42b5854d102634c22a6c04d0cda1ffc3d1817d0ae215b42b587b30906203c40a875b1066379c6a28d3f0e0e412c2a68ccb03ca34923d9c04d0cda15c42b584bb09a21ecc40784828f47013431f85bf02fa2a7469884db0f46448c4008cf4953b013433685710ad6204e6f387f51026120a3d1c4e12066448c3d1479f80a6029c069463f8cda16fc67b87ff101e20443ad87e71bce423c1f490eb1082131c2608031007e1e7c31f83e90982210454e8be1014e0f8c1f484c71082423c2778c1719ae33a465a8253028201ac0174c178ada15bc28e8c60953b13046a18e7b195920762b6856f0ad6327464440038ae215b400147f38cbe11bc23a80a701f200ba3d9c75b1036379c24d8d428f4732ec1ad8cbc809b1e8c0be804d1ace2a743d9881d0fe6379c7494a9d8976132c1fb805719d91ece24d8d6309a21eca026c7a302fa136c8919033009a33fc60b8cd5021a32e23d1c5bf0ada15bc69e8a9d007e097477883ed1aa6358c3f287a30eb6359c6f3851d1a9213bc6304a9d9a7a16fc54e84c11de2126c01c881d19721fcc6f384211a912a7666a85bf0ad2358c3d18d67099e1ecc2668ced009e07fc54e818d035e06ac0d28cb9112e034c07f80828f6715ac6818adc8f4716fc29984c719f60fa212ec03f265209723cfcccb0842328231fcccd1a9e35346578e6f19c5)) (q (ReplayFast.packedGroup 6 0x6e40df81bd12fe23342988727228d13f62b5856f0ae2268446b84fd133d08868d8822f195a088442186c3072e1b6c0bc85b7072e43e435389bf100226a236dc3c904321f4c3ee86db130e1a9c4c146db940e273c1c193cc8d87235c47690f910022372110c3c906be46c41178cad0b66008c2d285b10b5a0f841f287df0f3205b40bc8221050616dc36188cd11b246bc27982a50e660c2a361c3970a021a9c4db45b791da14044dc42218b6e088436190f911b91b0e1f083e5235a467436189b48b6f0f841f288ed13721b0c8ce42218442235c466847d0a3508861f083e524e246744d3872909e6146c4be41ed916208bc65685b30b4a16c42d683e107ca07b44a2895d0ae2038c1108997126e0f2487c895108fa45a441b88430b6e205c3b388c902da05e48ce89470d871ca427945b787c60f940df81bd1292100449d4221922207b64588cad21f208844938533124202dc117847d07c60f9449883c522d220e483b81ed269e245c200892484431e0c45880b703b200a400d80d113320c5c70b863b1339065e0ec81130052006c87c819701a21b0c36d892711620764014801b01a21b0c11086db0a660efc2db46db8b6600b42d280290b62006c4cb833320ca240415f82ce8d8722c487c822119220dfc3a68cad0b6616942d885ad128a25544a8847f1222265c1ca919d126e4fdc9e893f88b6f45c4495422190261d342d9802d005216c411089970666240436142218e9a0f4c32c821f0442337436d873706e216da0cbc74d03b21694014801b19220f4c10f81970db6454c147826b159d065e08991b5236243e44588533195a08bc01680230052006c1f083e5133226244c8897b0e261d1423d857101c643bc1e381bd032e210c4c68817248e25aa361c2bf23c2458a089c113116114563a88c9482271ba48af8cad193214544cb823d24be442c67a83df07ca16cc2d284e323960e4c016833307a6410c4de872d0e561ce487c86c306fe1b9c4128d1705ea02cc0f984951322053c01184f70226037437e411392d632b41ef83e1046e269c2c2883b107a21dc82f811300f210e42f88f3d106a2b2268bc2ed252a411c187482585de4a5418546e78b4a00a42d8801b07c20f9483282bf061a089c27986e7145a0c5c35389c68dcf252449d89370fb6251a361c23d24be16cc2d684f70d8514568e58c99195a0f841f2851520b246c487c87390e521d44490892b1262249448b8927125a15c4071864b26a21b9c1e381c5046e20dc41f884b0ece1ac40b684f31245145664c83e307ca24ac49889251222209431d8fb91f8e14547e54d03870e49aa67dc23d24a533de11e83d0937b272c4c389ab137a273c47689790c961d041e381c50ae2038c3768233279533d682c915f0ea226c2374c0290036034c37449a788fa12044d34cf18e4e0f4a675cf75068a3b1a66ec0290b621cc437b82bf0619335e32589e08dd31ba448f4a9d816e381a374c6e913321e0e3aa91b88dd3265c3748783133a32443a6839b206a0f4c3988a9c820b0c8c486802d003623b40b0817302a20e040828e6092870c8c3c949018e9a4e3c88c47838b6600b42d2801b1286267447e83170e9a02dc8328333233a380c6f0834302c23752374ccad0dd2250c4c488fd062e038c23f864b0f051ba639e8667132e32b48d8897b131223f44b583c7037a1ba42b880e308fe192c1178cdd1202335a66ec02d004600a400d91ad0f861c4c9e5899a99af0ef424a8ffa9203335c48185370d4e240448492150436497a66bc53f0a8a26ec90a86a70436497c4df4117846e045c657d05f107a2e2a656c66307c20f8c07d84769953088c10e8202993b195c2374c99839a48523d8c0fb0f61325e8219058992b0e341e746bb871a1aec1bc821d2189324e11c8c84991b151c5994c899d1e0d6c7774c7f86ae0d641a08e4287f70ef41fd4bd397a6121a57dc6a715f531f62a28231230102be057845698cf2dd43568b8098cb15045c04c63912e4faa630ca9d07a531562e7927487ab1ca41ea4a81967a05645404c538e4e1a7a628c1c9047608a409380c30301305e908889b182d30de5c2847d172130c610f872b0619305e321830a959f034c17a4acd959a2b3c77b85bd1de92f96240851a93bf277c64c4be187022fda5b3d2110c85274681d89d0941b2d9c18a8a0c969f0f4c39383b096871d349754b13857a0ae456ec62f075d2b6616180d495a300fc1f64abf890e116432144a98952159254ec21f061d299e9b580d49477010c1f64a3181e203ac22949af807e26b62e085dd2735263e06381e891ab196407448d194ce0bd2404c2ed267d160e077830e89d708c429c858288c31ac40ba847f0c96038c230880909d521f6884887d147521a643482d9273121a64348ecb05ca385a360c05d0cfd0626360818890f74ce49bd48758a3a28da3edc3b7064648743ed920c90df4bc483d932a8aa700cc2a945218c5a148422a4867815611a422845238a4607d42b048298a3a12da413c34506ae0d6c73c479382e620a45a343a5872649ba0f6c1bd077a07b21d1c4c727090d8e8d781bd112a1f7423c8793024e02cc92c4211864620ec41b87cf0fae0e941d18211054a0d8c137830a903b08ec1014817879205cc3cc40e7958a039c55f4815877e381a18cc7510631204e3aa83ce900311f48b447ff8ea2) (ReplayFast.packedGroup 6 0x14fe4a1895687730ee4161825904ae00ac89c8377004e00643da80d1115e1f7c1888df68773095c129853f07723acc16187c514061e2a3e2c2570a7e0ee47a047b5a3b600aa29fc53f0586096412b802b22720ecc1bb91dd120a0c4c12b8f408a7f0b0c013801901a223ec1dc8482878f14fc91443bb86ee094c12a82571d7a3acc17c8eac870b0ddc12c825504ae3d3c7b582f91e450a9e0008d2880570e143cc890f054e0e1401591dd12510e1601591dd0f3249841c2802b23ba1e644e482a712b50e1641a8995054f0ddc1298257062628b2015c37704b2095c48d8375070a00ac3da89710f8a0f1c4b38799126a18ec1dd82a71eb91f161c2802b12360dd4129825705de23d4129802704ae00640688935078a28823dac37523961f7447a87c5126900ae412891b07260964015825304ae006443b8c7f02c20f1c17787b490ef246c1c28393072a21dc1bb8899062a096412b889d078e1a9c12c92131301227612c802b04a600640b086a7104e241c47181511c89226635388bc8f8b0f143e2487790ee1a9c4e2487784b200ac129801923961f740b08c7f0f8a20d63538956870b246c1ba88c112ee20941c983851392472c3ee890b12b60efc3e2482584b2094c766437584b209541c48374870b23a418c89cd070a43e44e0848127a1200611e91d88fbf23e405b88ae8b0b1cfc2c247dd8eaa416435d47c58586009c00c91cb01a2120a1d9c3b312720efc47c43b387660ed447847b58f6a0edc1e089388f6b256c1d989848f5b05d41a3817e86ef0ddc12a825724e60ab418447958f5a3bba241c25304ae120c3c58de305923aca3c5c2c505b637ea241c25304ae48ea1bbc3770f3224ca1bbc37712be1e543c5896104b2094c12b83231d9e3d3c1628f6a86ef0ddc1c4891286ef096412a837586ee0dd439484828f2b1e2c4b083b5076e1e544b2479984a6095c1774795a2be23ca3c6c3471d9d1e2e12c82570f0b0eac10d8cf107591e0e94e87ae8ebb0ebc1d5862f267d1cb60ff8713814e464218dc0610bbe0c6a37bc2cb06351ba62ca93428dcf17742e185fa8db7120450b46cb843e089410146c38072221a2b4c56922811aee4fb88aa8d7314c429586f50acd16de3a2817e853b0e54308829c8b671d3c8a945b1a31a08948a8401b80360c6448f42178072085a00dc99b00361aac4c545818dee44b22aed10b24aa034a1f2c75d01010f8646a8489086220b200dc01b13350f7e3a6919c82ff08d49c6401b89ee006c4c641058486472200dc509003500b63a188da8053455c2c0402384760334573401b804615748af801b005a05842ae810507be0f9427181510e0a00a2082d1db0b62006c016816102ea0e1c2b783df07ca066c3c4883b21f204144548580820b476c2d885b3020a22dc1f086cb037206fc0bf45b38e9a43dc48145b1845a08cc44e455d8aba26722d6c2370f1516961b888728abb1a9c4cd451786fe13f63aa90da87c3038c07083e0881b0ef489e43e39d7627d47be4105879604144b143e1934232b44b1402991fa15744ce4023805a008c014801b0e250f5622d8ad10ffa4bca1e3c1cb07550e2e01b85c9215241021b8cd8b0fc90d8e2e3884085af171c16b86412122210210bcbab010105fe0bf89ba8423177c44c41f18e5e1c420bfc3e307ca1032089c237090215fa082c10502260844016801b048a085c0bf816107a61d441b181f112110d8e12283d30e5645d415287510e7243e48ee91b106e20d8c4e186a7137d0dc61e183b5130d0d8e8d88363130e260c3c288cc86c708c412280ef195a0f7c1f281bd06c626ac47689cb08f626c40a888a90f2907c6353890c82ff16cc016821723620cd407780230b5a05fc1d2828303e20c3a10bc7c5248108468ed81048227044c0824197992e0afa089c5a50036044c4cb826b032e033417a41978226265c11d80ef004600a42d885ad24ba496c8ba82bf192e4bb41e641138b6600b401485b10b5a0ccc0898c97057e496c8ba411381de43b4470910b0e56447c1874105822604140cb837111fa0d7c4588533195a0f8c1f28757042e46c4885915f20b20dfc393872b0ea24bd41088931074a26f2108c6a7138e26fc4c18c4521de0edc1084217847a16cc1af802d0666085c488915f24be25743538958842f169400d90650eae32b401485b1071648e415f849501aa085a1c5c757116214cc4cc89910f6a26721b8c8b1195a43e48e588ff120623bc23e9271118a2864484822f872a204a110c751079d065e0828196842f2b8c4c88a49133107ae1b88282832f065c0f5899722be23ba0f5d15f11ed065e0cb81eb132e23dc4ba81ed847a497a0f5c8ef125a085c48a41978d4e0e2a082c113116214cc65683e107ca08bc0cb81ed23620884082838b07aa25b44b4857101c60edc0a883c7037a07ac3c6876702da05d4353896f12ea1ae427943d58b6600b419a822f195a0f841f29247132e1aec4968921122e248c1c3857101c60f1c0de815114290e2e4bc89971261041611081ed236222c4656802d0b660d7c19b818d03b20e2c4d589870ae204121c5c97b045e14cc28b4221916232b411080e31356235c1cb86a7135108860f691b1116208841c588cb11da16cc01683350d761a9c472438b8b6600b419a896b02ff090c1c5817f07aa0de2110ccad09fa46c41f183e50442))) (q (q (ReplayFast.packedGroup 6 0x26cc4da80ff116a08ac1228897045203b44d493051b823ffc8038f2d006e170c2ee805f24ae25e24dac2c326f227fa4d9c2dd05b20b0c2108243023a477408c83d30e5611d44d488f51ff23ffc7fa845b20762e124d8c45b1709090e02382c313fe47248e58243214d103e27f840e824f091409349ab80be01fc3b587730eb61fbc9978ff5082a4dd47f849a985ba0b1416c8f5c934f0dac94749a180be177495e499d909a214c3ad87ed265e3d5420b93751ea5266642688530eb61fb49978e21082e4dd470f498b808e4ed23c7d2550f1d1e5620f8ff48f1f1e544cc898b058626748859399014a1e3c1a98e44933b266416182dd05b6442c06b8e288f2b26744cc8794933f10ac770499d93320b1416e8f5c933349544cc499b912e03524ccc2df058e0b644cc8ddf0586442c06b4999a4aa0b0c43480a505c20b644c5910b0f1e0d2c7274995902627fa4c5c98b05b20b8476f4991839208a24c6c13f005d262e76d82dd1fc116d61ad85b485cb29041724989809a14b2172cec51c1e0b947c949878e521ccc34149858286062a4c1c5a905810d2612683489303290c7d9497f829a0ec41984005800a127e2cc8619093e144c22b42cda4960b324bec35b1d1125ee106852e8693187c1ed85c50d16428484e433b86920cec7b541d383a6255e0e7802e904f255c81e46118e9e18448a9478d904e1e3472249798be240ec2fc497780e201b4114465b844a43542c7865b08e925d62df92848d3b052c34e92e292e3135c98949058d162412490c039124125b62df906286873bbc1a18fd706d625b24b7c3a9045125b60a78c89051a447c2cf917292d700940b3416982d207cc114496993f612fc2638e9092cf02b41144965847a453a4b1c6731791258622984510c5a14b24afc121117901be98b806e92134c5c4844697a62e1a5a0bdd31702f5257698b8c6292b74c5c649401ba62e006a37ed3170df9191e98b864683674c5c0d947b3a62e1eca44bd317112d1a5698b869492b34c5c4d94169a62e05a24abd31726c1255698b8c84917b4c5c45e4145a62e0512458d3171161254e98b91ec92a34c5c8e6494da62e4332446d31711191c6698b87188daf4c5c36b4949a62e41aa39bd3170e6d08a698b8228928f4c5c0f99376928b116c0308dfd090d0e2e339838a800b003c00280ba928737bc1448d708b2f137c89144478b32165c223800b080524fe336909a927712045c149398bbe1e7249bd073265d24d6997845b26461fd23d0c7a10ebe4aea499c5a30c2d24c6176933f0b4209b2496c2ed0f6d12663459296887f19bc37b43758eb60934992843f0931070e0e1837492570ba44fa45e5851e1792494d33b0fc9249e009920a924b13749b749238ba60a2c872438b85ba0e2a0b0c04902c12486086854c923f2e3c9358a8c8fe31fc49bd491b907a417c47f4917949238b229bca550a6e293229dcb810a6e2de229ac53518d631d429d8c588a6b245c2a0853518dd245e62f853718ad24560ba817e92274d345614911921e2ce429b8b30921f14e42a28c6e921b24342a18a24921b2cc429a8b2e9217004c9674909808e47aa471c5d311c5241e2ea91c4920b04c4261849c8e03075c3809311075e23d485a8400920702dc91a46578cae12348cf43c78eea4a020dfc1bf078d23fe11b811491fb05446ea48fb907e2e2a47cce61068a39022ffc17302ea17fa47bd077179d01be039806e91eb02c431882bc8bd34c5c2f440f981f200ba479c0cf018e061a478c481046e4472477c47f1fcd23b62e1803711d301840889257257d239616e89f491c70a5487248dd8cde19b47c948dba566100a46cc6f50e211c36051870c91af42fc20048cd89ae446a2ffd3c1042117f62ff85910bf9006e00d8c509197006c90b444d80361132106c01b0419013600d804c9193006c5d841c980360722300c01b0c011bc600d86f08c4b006c312465f8036197a463c01b26c9231600d90549183006c933427b803609ea45ec01b217522de00d91049163006c8f748af80364662454c01b226d1c6600d8718914f006c869418180360602447c01b111d061e00d8186810b006c042402f803600ba2dcc01b0b7122861db921c913f28bc9f0417b80364dac0bd90e8913b1c1c2c945b5868e3ae21eac5c707a90cae2da832a8747172c1d148998eaa42aa442c289186500060008ce490ef00046884835800234d2412c00119611f7e0008d588fbb00046ab47c58002347a3dac00119f11e660008d5c8f0f00046a5474b8002355238fc0011a810dde00d82f706ee450a35fc387163d1aee1da871e8a7f0e1c5134215870608520ccc2310331120e1c08786877708d444243b994ee0032195c6bf06550ece12c889e870b0f0c5114375879248ca17dc0f913e50b4e8b090d8859b29e4762429d85f23d72015c0f108e50066015915f003103460da8092804f1d2c87b4019a1f21e6412c8257005644e400c8939004e0e14191893506ea243a013c25904ae00ac89c83b280330a741dc802b04a6009c00c82fb059a0b4c8ed80d11bc10bee5018482853b0ee414e82c7058a0eea14ec37707720bec12c8257005644e449c88f1129a06f4118856b053a476c453429d84b2095c015913912720ddc1e5825304aa03fc18a88a112a60dd41d2829d126a14fc46343b980560ee48ed86bb127d) (ReplayFast.packedGroup 6 0x1c1d7832d116d05ee01582e1063a011c120800900320b0c034848701de0474210923d02f602940178f031df605142708efd08b6164421b8f008b23476c1e08c86890f0c7402382c3276a05ee01582e1058e090475b402b848205ec18e811f0055108e02185fa82f72b6c18e82411dde0b2c75980a5008e002400c82c302f6121c077811d010e4034187802f039e1cc42114487848200ac18e4447808e2b620bdc24102f610dc776417b863a011c00c82411dde0b2c75980a500d200bc00483031dce19cc16185bd02f603fc08e814508423ba491e8ee307ba176c2708ee50dae187c4d18487101e1d6c83a84470f3913860528631221a235c22b417b863a00641208eef05963acc052806900120c1418182c321d205ec146910a82f7011c161817a868719649b593a6863b09049cc42dd80fe3ca43b5859125a50b6e5e9937a85b309bc5058a63054609dc1bf882b14790b162608a5e85231fbc3e3831c8483002416182d9058a0b7416d8e291eba138414883430481108e31283ae848303bc1878731014a4dc42118ff100a6109c217822b025209041d7823b26623222211cf2d242203fc17b85cf08464e5c6e04423823e108c7ff8ff5234a1ebc3fc932f0c863fe2148c4e105ba0b641628f5d05b638a400482c3052210c47ff878b1e5a173c4c58dc100be04447944291886200640528303060a0a446e08fff0dce1e2e3c58ff08dcf04442e78f2900c21e52148c047052201a4874817b82f6024a270c2dd05b2002417b82c3200e0d0c79684e101de0c3c06086c50f1e41a442686e68f1f4cac8d28dc108423fd2270c2dd05b20d0c7968009200e0b147ae82db1c520bdc161878b1fe213846e0834f84960c5c9a043438f1e0b7416c82c51eba002416d8e2905860c0c1a78342917b013c446434f824202941a780c9191222364af870d12ed0d3e06c804f19110d0e864830300d2047445e8e8f06860d3c7f0417b847205ea3c7c2dd05b20b0c16d8e29058a3d74004830301ae322436ec0a5111a07e403888bc89c31b7416182dd05b20b147ae82db09c238a236ec2d905ba401c7ff82c51eba002416d8e2905864ed40298ff10cee0b7416c82f7008a4dd42fd87ef0bb61f1c7fa84211b821a1e088831c882b176c2fd420b865a16e2044c74d18c1002610591dd04161a1c00480890f1e0b0c12283d30dba4e6420a82c705c23adc99f86f9051e253a20ac08927321e3c004820b048a0f4c36e80ff0d0e0b0c6c68eef05963acc47a933f014a0ae477285af0df20a3c1c48ead00be105421388a31dc110566c680ff04563b9c3ae86730aee228c7228ee1006a10544a28ee2929f10c46c98eaf00be3c0c4a7842b1ded082e00480890416184c4da939884170b0c004868701121e3c4ff828f2732082c16382e11b263adc757805f0f163bdc4a7899988623c0a4a7c11106211e2e02993b48623172c794420b801227fc3c7828f0d0e02246c68ead1dde017c3c58ee7084e106c7708ee306c6228c3f2831104151e2e08888a3133d1a1e21b800880570b0c77782cb13163aca004c08927321e3c161878b0012266416382e11d6e253c99f80a5057216a4244802b02421a1c5be831316c12666004878b01124e643c782c31dda3bbc33782cb1d66253c99f80a5057216a4244802b02422df4343c29f071217e61428959039640f2015c2c3267e16bc2d480a5057227fc14f8389050a004c00f868725c6325a004c78b01124e643c782c30d0217e41158009058e0b8475b8f0311ea253c99f80a5057200ac2d4875d13320a7c87c8ad693330dac4ac82850476493a004c78b0bf208ac0448f010d024e643c782c31dde00241658eb3014a0ae43ae89a712f30a7c5be45f981123c04340878f058627fc14f8395071203049478009058e0b8475b8d931e063bec47a81111dfa11bc52d400981120b0c7768d8d1dde3b9c771811105962d5c75980090bf11e2e219808927320b0c3408f010f16023c08e842107a61cac0068979058e0b8475b8f031df623d44d88efc92f310840448f010d020b0c7778ee705963acc47a86d717091e2e0449399008e0b0c3c582c705c223b69da8eb68f1702249cc82c31dde0b2c9da8eb28daf3b9422d8ee28bf717049cd45f991ea3b92125c05f0bba00e42e085f8848717049868ad081130224218808904861e3c147829905ba0b6416189a911ea3fe47ff8dc11e5a00dc08889aa84871e3c04493ed05ba0b1416c82c31eba253c99f85a90b4218bc36b861723ba26d2044c2dd058a0b643c782c30112090c1c493ed08660a7c7ae933f014a16a42d782b9050a004c00f8333192e0362121c08905ba0b1416c824b0f1e0b0c12193ed1eba370480388f5129e4cfc05280370b863fe424486190b520ae41ed8b4d01fe091408d878b1e5a177402f807f0ed61dcc3ce88550d4217ea3c5d3bf0502255481e45f98f5217e4188925684874fb408f824281130b7416c878f12f20e24044829f251e37047ff900711da3fd2044c78b05861e3c4bc839501820064023808f051a02244cc88f5014a1a1c21082b9005e325c11e81c908de050c4ae4999808e0b1416c82c324963d6c7878b650bba3d5c4ce906e8f171e3c4bc838905b60b64161878b1c4a389c47a8e2313320a7c6b8928f11da38824ccc28d1bde17744cc906e92f30b7416c82c327da)) (q (ReplayFast.packedGroup 6 0x2bb444a8b6c86cf13344b4436380a24ed21a7c14522290d0e2ee8df086270134297430f8c5a1cda171c4cd09964062170c1450d3d0b7e012818a859727c471842c7967a2a0456042b98db21b7c39b429d815203f2125c2390401036e2e592b4801306940d58228800f002416180070f021edc84a816b049503061e683cf043e4702003c0c12216002416182950526016412582c300120164149829501b6014413685a1000e0a7415c933e858b08ac40e42b98b064ed20bdc43909de1442060c0db00120b0c1d2817b0ba60a54309861524aa0f341e780c10436087410f87290e4e0c3c1bd826d20ca005400b82b9186a0b1215cd371057a0ebc148c5af066505ee1d280db02f60ae41638813079a0f3c10e87290ea20dec61a8290858f0b0c00480590526092e06d82df069e0d0c18982e3200e092c7f842b980120b0c04790b324aa09149d9838907a6048c39380eb0cf20ae415e83af0b4216bc8ca906482f70b0c0bd80d6853b036c1638363053a0d9c1258f5b0596401a0bdc00901b60b0c07f808f24c2030402c826d0b06168499f82c706c60a740bd8366858f0b1c1708f111ece367c1258f5e884710c4095429d9b820b2c6cd417b80be05ec451829c86cf3d4c1658ff0869f37041718d708627389c1258e1e85930b2471242df85c20b7c6bc8e3f1bea38bc125c34f0626092a1b1cf0f05963cb21a1cdef05c63cb216cc0a50eba0ae215fc5dd0845036e00482c301b60a2c0b5424180321d24378871081b70b6406d824100120b0c33c826504ce005402a85a112ca0afa18ec28722150b4e39383ae8593043c0858dba81b7090406d800905860b6416489ff132a19e424482d3003a2122164c2d90482036c164865909110b2616186e3068632441e783670ea20f1435b829105920f1418e434380120b0c33c834306ce09941338013002a167c2d092ed12020afa141c59f05050d0e00482c304ca099c009859f0506145435386b683d717ac0f542d98482036c00482c3050e0164148834310260f3c3a8889f069a0b6418ec2e30da2401a16cc2410012036c13782d906390d0e1208009050e0a4406d8277102649bc1e7875118690b6616c8008863b389c71489431c4a19bc0888a5085b3389c71489431c3e19bc01c85fb0bb61064710429185220b8416f8e1c85931b4471342c585920b1c16f8df88483002416187b700120a1c8858d5101b7002416180db04810a4670d82e31fc109061618241058a0a4412282d9024603ac07693050cf10b2670d82c91ea10c5e2b28567041a37aa16ec6b90ac10b6600482c30512425206dc5d3051610c406d42d3850e0a04982859f002a4192162c00905861edc148c2910011090616284330586002416290b300320484148805101de435c2cf85a1000e4dac8ba80d9057e09040388954858b0024162888500120b0c16982910f010b4e00482c508720a4403a42c581de049c077800900320b0c02882c50512449c08e80db0b42001c9b588c922ea06049aa81cf04510b1600482c300b20b0c21c85ed058a45d416984ff01810b162fb82c3001201449264291850e4952120c283039203ce0c082288063087c101402b83fa07dc114400980120b0c18e937923ba0026015831d00120b0c01880f30482014c06a80d901de0a42120c009006200ac12082f705b236347708ead069e0b145a48eec85b30024018802b04820bdc1708ef71b263abc1a78f0d13320b16088817b8072017c16e403180560c741208009058600c407f80ef02f6014c1628d8d1dde0b2c75980a501b208ec0948343084e104416c8eed1dc600d45ab42c5863a014c00480ef0056090416182c705c23adc05280d9052308ec9d7417b801200c407f802b04820bdc0bd8d8d1dde3b84162829106c50b162e3824100563634339866f1e523b9c776806108363b8a0bdc03101fe00ac12082e11b2605ec18b843105c23bdc01c8acd1e1a36741624343824222f218bc02b00124324018417b84820b840158d93063a0b1c75b8009006203bc05982c3062e08ec0648129111a05ec16c431784820b840158d93063a0b1c75b80a5001200c405982c301b2013c16c90c902f710c477b8acd1e1a19d401c84191df6478c4ba403182f610940bd831d00120b0c18b843100610c5e02780d5276a4dac8b080c10a161252018cacd05860c740bd802b04820b64223831706864ed4018848705c2364c77b8f0d08323bec2ed806125762134429875b0fda100c1f78459099212542c38f0a890f3b847768419082a3b8a223c2d9159a05ec0158241088e0b846c98ef708323bec030845b899a4ad2223ceef1dda19bc5284343801245849d842d98482393c1708e44858b106477d417b863a0024161817b00a603549b580070182141c1fb417b85860c7406b802b048200240bd82e11e06364c08882c514020a3c88542c59b263bdc01c82c482f70b0c18e817b01ad0b1677b8f031b2604447868f01159a10e447482d909de13dc1628f0682f709040158d8d0586002418e8eef05963acc18186dd1c8a00d4773867305ee3b8487587ef0f8e3b9c3438d8c80570c7400482c300560d0c08f8ada805700ac17082c7063a011c12082c302f6047c476417b863a011c0048019058605ec079844701de021c806802f039e116a223c31d001205ec079844688b70064806830f0e62) (ReplayFast.packedGroup 6 0x24a4b4c66d1ce915d63a8905913dd006e00d839924aa006c1cc806b008e2704043d10b01a5019e22c9324803701ac02380790036108403391dd023e021c08e8119018a006445781810aea0ee487c8ad7159d019e00d806b008e024c00c89c10302272c03389ee91df39941a38f6a91930d64720406780ca011c11e905912aa1ca4395806711920cd42d785a3058245cc177401b803201ac4778119010e047c3db804700362a1c4b44a25824e00ba4e4c187084213ca4b4c06b008e00bc0528968937719b47c54969938a2d42477c9bb00d520a64a4816686cf0d9c26589688753477c5bd42e5a6e616bc4144199866a0ea41794143954a39a2093c147028608a2035c433085a01ac09380eb163e06645968a2480d70b94035829711dd01ae512804b012601948b985a113820b9421081991392114c03584750e5641642008e9f16f9289647782e493a7176c12142e593a649544e9812701d643849bf80ff151a3e840cc82e504a6012c84a917315b22892172ce0f007e3b14172877d0fde4dd2172ce0f05ca0bd494f88f51e8d274e4e08a8d1f42383c01f81991f82171c1f687e50eb610847d689d322e644942d08f1b264a116422949d3951a3b147d08e0f12563f02486cea91d4a274a314c2450af105863a6890c80d701240b0806b01250c3e314830e951b2ba45468b1f81e2049a546d0f9151905864e5804902c2024c032925b08e92ba687c819915d2049c0758b1f165b45cc2d08452963f06644e48643059e0bc45844ae9939228be5248a2e95cf2b9c57e4a15858628520cec15103392b9e28e89e295a339a41ac8f8e93ff147425943ff93fe010c01f8dd483330ffc4e4819900f22b4435a8bb5159f2a243918ace95a343e41bf83ff15a12b662d08ad895c7173c5634ad985e643b41608727075e1ffc19383988b9f31c463c838516690ffe87c89c90842173c0ccc07907fe2b641bf86b516f62a248858c9115da06645c04ad9a1f22b6256dc4f715e12b661ff8ad1939201e4567cb7b15122df43a291d3033e055c0ba905116e929265248a5108fa313a477c2f513ed0ffe87c89c908420ffc4774aa586b63b02546c9c913e52a0e1a083571da92a062e192fe94f3298c7644a2d945a3b123c7c78f1d7929de238846f247a087c1138734945b0d6c7364a1b945a286a531c35b1ce523e64ec8ac709022b122dac5b511f128fe51f88f4947b011451e4a5f982e289a52dc1d117f9291e39483ce94870ea495b83369483458488687b093f701144fd4a3fa47a190a45ec03f117928f601e80411bb128be5278c4d08fe31c24c9c1cb13251b6e5e486db178d28b65ec848117b5289e5fe81d12535289646081268e671ccc398869f0cbd288e73284cd1f1928863c08b50942b23d416749338b5624ca506cc591496120462d493b941a2e5a477cfe9186e3fa4477893a9407197c23a49ff9c1200ec73349fb807e37824fbc00716a127ce5be8a0109022dea4f8cb35165a11ec59949d38996405a2f4c7030bd1273e7b983471cd927362b38afc9397005c89049c988662b6a476c61f11d9271e5e68bc71602146c5de4981800e260249fc5bd127d0f263a183c889930c0c26448cba4e6232a360c0070d8127160038a2c84f7006413d431f800e0c7a4d4c05513511b5e3a086d686c70bb41b149c3846242223d6c47f22d91e4e28e84d50b42115401285a3096d1af612686bc8a9b00e42a643c9870e1eb216bc62105ad093e1e487928383093c0e0463f85d218fa02ec00700b9220e4418b7a9383005484b49bf9d7e3ea41748e08937b001c7208e7505d237524ddc047259e024a4dcc0a5254600bc105c1cf041526de62c8c4b08fa292a1cfd283056e0e7a4dacebf13670d6c7334447888e2dea4d8cb7f13571a9c5c0437986f2274c0c049a9a64e168c13549a3856e0bba39dc73b1591082e00c820b0761111e2238b80933f4bf48e7909c8def017c2ee86f691b31c5c46c8560933b306c3538c1884170adc10583ae93334a3c14f4601803218048964995966e31ec28d8c3e932702b4160431b9f2e3fcc6de8f2b06363d621b3c367202a25a24afc57b12bd262e812856492eb061c277807692bf156c2a085431671253e06180c9005d251681f8f7b12870d4c732490d8dea1cda476c5c715d2190203ac18900ea491a026c04d0a5517d62e093350be914f64868c6b18b214f459948e995122dfc5bd926b16ed22f60218dd2916f01144d6489f8b8600dc6ce475d800e1d7244acec51f260b9c7e0488d8c5e0aea43ec06100be3c9a434c0071e7e3e2c16a8f7a905738147c582eb1ef5203e43e8007147e44223aec75d1f511fe60038a828f2b001c70a82eb1f991e3e1ad8e648f174dcc4f14781800e21a475e8e0705d23e6a3aec007148d1cee3538aca8e1b17042de8fa88dcf23049c846e380863902042c11d010918c6318838717c118c63188ab28dbb021c8c746d38e821b4a36bc7430e76326a042c1191292021235bc5d3238907be86581ee8d0f069406c4679809e1c3233ac145097118c61c18aa48c4b061c11445eb8e9219fa2e7c99315ad036644b80d885bf007416f459187120a8a1d9c055076514be26891228993087c26444e18242046c11444c9a7ca16a44ac44019512054457642838ace1594267840084cf099413380130505121e5438a1c888f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125c5448b7707522dfa6c9cbcb178e2a5450c8bae9b2343e42884c4d81ae07f44cd4125824a31326a0c3671a81363653992b49b171a9c5f44d7b9baa0d1c7014d7997de255a6bacd7515292eae06b804f175535d65e58baf1c622f1a6b9c75507a6472c10d8d4f0f2e35c64b0852a9abb369c0868e08835b06b400d4d5b979a2f2c3528bc4897312e4271424b8a12092a6acc019062f47248e5821b062d355e1eb83d9201135366c883451b691e863d090409a4f4e741f74957809e059a488c425082611c22f7c7290bdd1e5e3cb891116650ad61d582b512ad14de29b8a4e9a2f345c74549e593da27945274cf98216376a521ccf91a9a349a4dfc16724ee3372487c4c11f850a76181829c894340746e38eff0942409a481c007137d209e413890a914b001c4814797921e2292315c7b10f2d02b60568a4281f315ec07c44c9844a1322183c62b060d263612c898c9373095c4dc4975802625d246dc3d911b51bde33786f682d3013c0b449478436251a5edc7470e212eee01c85fa960b001c5608bdb160a2f745ec853f17652d2e8238829040d2a8e5dd8aa292f725ec2d1911a94cb0efc1e08a651695324e649829e8817102c5a24c31879e30c41e6493ba36224ea64ac4d31929355605b8e049aa336442638d8e97e307241024bbb97e22eec50c8bea9a9f00549994a8782be056c0174a7d86662a1c1984569840e15a4477897d14fa297225cc203038e073425c4d4d8222043c6ba4cdd827613ca520ccdd03a229026a0cac117b22ecc7188bdc986b1d3476b4307860e4f920dbc38f036d2b3e567834d06a23b9a592cc350ab52b3e5678edc946f03841274943885610b415148bf9286350238aca370e290ac61588b248dff1bfc45f4d4b9ef60d047b44943869a250a6a0cf7b06b2398a69ac127065d22964528c749a573a2c1ad8eea860b0c148bf479788de11c403687969a5339441ad8eaa9a4f36bc0868e1292f74c4c0e6897a9a4b056c38c49e99b563b147d689e91f7d348e00b8d1fa5c616ac97647358e6a11da5bcd0f90acd1f6e5c08b7916ee2dac3ed8b6c97a717048fc4b4581ea11d235fc1510d7e3922532ca6516892e6673983471eed2da67d389f51d91113607a844d08e12c6e0da801a811f023c046c08d003529f653283b714fa286458d4a0f96d22e6418a8a0e970b1e141d886fb06650c2e088810f1ae50c260fc8b84855b0c24156830a85930b245e94a77a53629da018c4750cb600c25b3cf9306ae3b12595cb6725352bee0858a0095f32bec57c4b2387122a164ac829e94cb2a1450c8b2293cb1a9c5328feb13c92ca61bb830892fb25f45a583b71655297659483b514b92c9613c802e933309bc16546d78dae2c9248dc389133115f648d857c9a3b0d0473e4d17868e3f52688c6a718e933e67de8e370216371a461c389118533d600a826a99e3278c85a85b499cb3e8c25f8fa499bb45845fe87b099af00e40218d7a8dcf4ecc37393a2944b095c181827905622892658c0c7019e00ba656c36b2549327e50e8a39027604f42704c9ba56a363264cce5b1d063a346c093b71ca50ae615c851092f7446c98985ab12f5325627784b499274a3c21c4c8d93ea3e72644c28720b5321e0d88ea2990b3b144fa8fa08ed348b424a43918ed24ba2140c28507220a0263fc225043e0802637c29f07222562373c15b02be1b9a632cf971e5636f47f68f59276e400a186c3770619318e76389f51f49310657683c317012c9659c83b716491b5e1e183b5188103e636b873f0e8a327a07ac0f501f1315e20088e898a301b423a4c4fa01e315477f45ef8e5617ba125c56725f206c41254a8387d6172c8a549db9506276a0fac1fb03ea08a24b5c01512d5313677083451fa1312690d8577188b1a6c6404bed83020df22f4c5e905012f9e5f384c717d92c9e59383b7168130de00f92ec986b2bb42a38b8097cf2f9c7794a37898e12fc6e141a1a62228dc1d683ab0d320682619c1cd0a55224e51b931111250abe51b82af11252ca65a283b7165111ee23d835706b2392a5d5c1f9133519065d5864095232a441c083871771306e1068530982f2dec6328b7492bf293c05b8b32920708dc481495192be323463a46ff86a60cf473c42b792a20adc37f4be1808600e46c042c98592043c0888d7097a7381c7c9810d1b49259e9e18592815302a44b346ff92a21bfa131c01704c52f3e7cd87071f2d2a46548838315412ec66ea810d1cd9297e0588a5e88ab07fc8c843498bba0d22055c0ab08a92eae84883ec972f4d8c5e349858b4641924b7c98512dd2e3e1a083591ced2e160ad81f300de00ba374c3ed0dd217ea575d0b915d52e0e44b80d2856f0adc2dc4b4996da2bb45c0851b16f52cf602890fc96632cbc05b8a4a965b43fc55b49cb824e0cca415c0071055270681f89cb13811bfe37f85b8963f001c7d48f8d05d63822574cdb31b120ba46b74ad992921972567c3571fbd2a964bb917e93c319344f04a8d81de4f92543c1470761272e1a88ebc866b049c19a49c1a07e3dea4ddd3d916f925f61da83c318911e3632f846e8ceb159433a84e288f725f477342239de60d147ec415988f6335a0abc15902ae29fa092c35706823b4208ecc7f0f19024e111812480d726ec7c4401b8126006c035811d0fed15d63368fca8127006c03580470aea) (ReplayFast.packedGroup 6 0xaec3f9849682f7073c212811b019a05ec36b42c78cde37320e7c425038f12ec07f8419087e21f46cb80631b7105ee98880c5019a15942718145115e25d433a90c70d320eb206dc18300a20a1c1298849048a497c1c490f907a61c9c395858301b608ac45a81291182071c02c90650b42168c253817a838f08ac12283d30e4e476c87c80ff019a0bb489185670c0e0ec436b8c6481b709141e9872b0b061c9c8ed90f900a2094c07f84792246036c83285a10b46202425381cf058e20742c781c7039a12dc1b38749000e1bc41ac8a96858f476c87c884901fe0b1c57e86f114ca2d52163c84923ba001c5828541058e345a0e7c84925f2159c27080c3030e144206dd12308f2476c87c825301fe033417685670c0e036c57e8fc91f4a36bc78e870d2591036e07f90f923b603342b3860718ca09141e98727016621241638ac105c60ec40e788af00b61afc34380db1b090b8e593897d07762972163c84923ba24341b382e3112619bc1638d1c8c0f23ac355855a894b12948ad417b82f605321a7c4f1069d0eae3848fca830745740c14209800e400c79590051fee08248004349a63e0eaa104c66f0691060e0c184bb02560a1c07f860703060824271871704a61b9c25d812b08f24ecc1438007048a0e2487c83d3024642d43938419075e1a7c447825f138d08260c184bb02560a1c07f82090c0f1bc430385cb083219c45688d8d00c63652104c12b0b0e060c12986e708f20a1c003820900ba160c1c491db0c12271a104c12b0b0e060c12986e711be4ecc12f82f3048a476c1e982090af21c9c460864309510aae17c806305551d76019803b1af91a7e07f879711d21d742e5869e91d336d41a38d848d0f1a1c6c142738bba09ca34fd2b500c2017c79946879cba1a7c74b4183a7664e8c0c1430f861e28c20c1c12b092610640c1926110921444095847911be4ecc12283892166476c1e981230ace1ca439384f3216a0ebc3d9880f16aa2a8c2a08d17076e0f0c57f4183a4c204ac24782f30c86097c13082870832124c9d98253109214448ed8389041243b42b388c10e4e17bc0c1868704160cc429e86d71a2d231e584847a918708ac54248b3850e1eda456c22512e630423d9d3e515ba1eca34dc9d116b515de69a85770d3616bc15e83b0915300640e889831835226e56b935c90930e9428491db18cd20b62cb89428da744d4369475d8eba3e923fccfa5202e19bc80c475d9b8a402c71590170aa6406235cc09b19051a1e25686b88a8f0d047bb4543809e1a1a2a0c5470a86150458647498e2e0d9c5aa470f802e2612380d33f05b216bc4e546f78b96438a2a3cbeb0a8e2c1a171c2e31d4d19562e585bf0b8a406a21fc6550c9210fc95a87d50b8e401a21fcd971b7e366c6e085dd087d19263248ff08de3369478a805f0ca91b061ac8d868d3f395437b8e948d070d6474b46718c0e172c1ac92b51af919567c68da50faa3e62329c5c50c8a424484746499fde36dc79286f71ea512be3ae87f927722602111c4af1a9a01841118d4d18aa4ad45378f0a8c132d0c38085648c0f0d6473345cd8b9a21fa301c5cd1d9616f476445699e120d5c80144af9fb60d1477c40ad8452049c05644a793964f9453e448d9ef20c5e1a38e7485af0d047b642bb86823c4a141c2830032137415d87490e1e1bc45d142bb8576184c3408317050610cc24682bb0c26134c26e85030a12199c3aa91cb091235cc8a986c11a9e28e442482d6862f0aec3098283062e04fc24684d309ba140c28385090586472c2448d7321f6235463142d79b5e3f2c7d28e1305ae3d2218bc48d0576184c14184d309ba140c28483170eaa35cc36083299f2e0d047ba43178c260a0c2698019115a2d4a15dc28309a6137428185070a1213dc25d82bb00321d5434086830c12231c1cc80190eaa1a0c340860911520ca409f801b210641648e4821b21160c5a15dc5090a0e0a0c28184f70866053c1bf88e885070a0c15d851910590aee3aa905905760a0c28385090d02184c3aa9083086e140c27b84bb062f1e5c2b28317167a220c06b82c3189d0c5e1bf8a4313c90aee00c82830d02182428385090c261d5430389870e6e22a428184a707fa138c15d816b01ae1e04178cbcd0d4e2f2a15dc6810c260e644c380190c121d54303873711521a7c194865311320aec59e8b7285771a0430987552106181c4c387370576190c44d82f1002a43f215dc6810c12180c6ac42838eaa0a0c2188ba30e210a0e3aa831727c61d542189153062e1b0420c85070a1213dc246849108f2199c14183890576259438087970aca384c7e48fb113a63e9215dc47909220c5c218875522a6122432982bb20b20ea640789c685070ea427184af12ca0a0c2b28643262112be3aa90590eaa454c2448653057619245d191c9101e086c4fe898a873f01441354317a39610c421985070a120b0c2488667097600643aa8ba30912454c28c865516b223541cf84af13de230c130825f062e0c4c3cb8e711b5e3f2c7d288b31f690e7e1c484890caa14645d1856923920bcc17a867104360984271839f075d15a624488d5071214645d184790ce2138c85a85688ce34724179821b0ce2262a5acc4330a0e142427b849106fe315a4f2c9e514a52d4e463848893fb10ec5ae89fd16a62d643a1921e892f36941a08da08753)) (q (ReplayFast.packedGroup 6 0xdb462444a9909206ac0d28b82894f312498a44a5851a006a230d2e725764bc493f8461255512660038a8120dd125e0308c46892706ac2a1448fa4de006a0e3c10d038d121e14a90fc887f14745fe44238b8e19021dec66f0b7a001c5dd85950c810ece1498b1a875f0a3458d4065924e0194009894703f2253205fc09920ce1de442d92ef017e0ef42f043ad8526008a1d4c78f06ae23221b9c0f522f10dae00c86e686cf07d438b434f8a3217aa198c30305dd00c601890be83e31ca40f8431f869e08a218dca8b07dd0b8e67284c7121d0b8609d84e08093008c02442d98e56436a16bc5a30b3e30dc97142ab8cda190212ad0b524d24882091c3dd093103ce8ee828281db07fc56c40759092462c12a404980320124122884900360f4c3a880f3024603ac07680ef118226340a080748247091409180c303e61892079c24507a61d44424801b0032012416b88c1024607fc07982aa85af09141e9875121f221243a9407580ea0e6215dc849003604a2155c8492022144214cc2990e8a2cea14ccb910e822e4a014c2350052066a12cc84904ab006c095415b89a649da079c0191092006c12280f30fee0e62024c04f00aa0bd4024804f00aa2882024c049004503ce0ad815f048a21244608123128e030c0794223947a22f2105c5df055508265d18bda840b477450041cf861a0a120e5c2990359062e14681ac83074a3c628828482f711dc5208a2682cf2a6c288415593762d4206dcabb1f51032626f816480474984011408b80fe444c973405b8e52314a011c02300b6108a011c05b0256008c02d808b1092036c0b2823b0926032402a906524ee4e442d08a311696476c1e9872725ed036e011847900b6022c00c8493048a0e248ed83d32166048c9d988df0dce1c9c06483b30f660ebc1d440c980b6124c1c4802308f221243c0829f04de35d2056c62f057901ce2ac87168047016c9d9808b10920bd481a82f300aa0984039816512d649dc751823b040a008c52f88a9015a476c2af40ad84764ecc2c3820480e722ac42486e721f64c5424991db05e6050442488ab0dce353c25d842514be4ecc07f824507a642cc39388a9075e12a43cb86d704121bc202dc15500b622d4115828f0116238c00c804f1092477407f8073090e209c11d80c303fe17dc4c6894f150e15e438b82d90282271430683f70dee2d5487c871517ce2c2420f8a6d10fd01ce0aa805b0456022c471804f10920b0c0668a1d02ca4cc40a084bb21f2476c60480ac80b70554147808b11c60064027884901fe11e408d8121193e109c4a38229129203340618181030e059c4a780730976016c87c91db07a6497439380c90e021bdc25793ab02f6036a0aac1830032022c4248155090e19e406181ff0e2e22d44138a870e3505560c1808b109203140668a1d02ca04940c5828705da43e460491db028208ac07f8e010b2e35c43cb815518c9062e14f85ed0315060e00c808b009e212407f84790236048464f89470452252406680c30302061c0b3894f00e612ec02d897721f2476c1e9925d053e1c9c3808577120e41949d585bb087e05ec00384971b1a0b5a092c4df0871036e0928c55193502b64248d4f01fe3804215841f1ae21e5c111408b8116108c1c4808b015a036c87c8605051e0a548ee80ff181210ac37b8183000e271451686431a5233c44da8ad309ee0fa486187e515a236343ad932f1b51060e8ee88c681b7022c14a82ef019618143068019015a09141c483d3217a432436e8727118226e410585af06620472056c431011702b4045812a819334d44e581cb0df61c041d8408b81160334064823b015a036c11585f7103a0e24649829f04aa04a446088b50456230c26483d30b3e16ac393818312fd062e115824521922c8a045d1db015a036c0c5808b048a0e241e990c9217a0a7c1158727254a13241d8408b8316096405680db01160a7c11588b506d61a7412290f907a6432485e85790e4e4a9446082ef1346190c46b84a90f2e0dfc42491dd08f615a40e78ae28563215413dc7c7063d073e33b85748317036c08e407380e6062a0e3c66d1341060e26a83f6829b31ec31d8c76815b10641c4824501b60a7c07f80ad03064ecc6b590b302461324167814d169e32b20a6c14d0b69060e0568389048a036c14f81830236047469a89cb0b5617e20c1c24507a61cac39391db21f202b41c4925f01b60a7c13c9175084a046c137825508f2212408e869d1a6a049c4b7894f091e13dc321860725ee060c5328d2a815b036c17a8389048a036c14f811b01960bbc1e987290e4e10942eb81c7023a34d41b980ac838f095451282b105c209ea0c1c4e31a8105366bf8dff1be6040c5ab89a481cf161c57e40db83060144143825301b6091492f838921f2476c1e987270e56160c073805920ca167c2d085a31012129c3c281c7045622d409488c1094a05320e3c4bb01fe11e40e3817b000e073a0bdc84915460edc5498bbf175a28645e040e7848a0f4c39391db21f2014412982c3019a0bb40bd822b116a04a41d885790dae039a0aad1db048a0f4c393822b07621b5a073c4bb1092477407f82bb05c63e4c7cd8f151b4a3e64732903b01ce17140aa89a085c7274407f84db0826223c3cb831a85771bc44e88c990c920c7c02185cb1a4d05ee12291db21f205ea0e7c2d70a8e) (ReplayFast.packedGroup 6 0x9b42e983ad054102b6161811901de03ac8ee89c5060e2a3405683090b720894011829a844b03bc1128309043e2a9414783cc86130b0c4e28a8d0b5203bc0038119023603ac10f822506123b147658ec90cda2c4c2e182bb111613222e1c11923ba25e2184c0070b8604641848db305ce36922e1c5c90b863f32184c2c3138a2a342d48007023203bc08d821f0c161834303806100be3ecc79083090575181e08d8007138a182c3068fc1006e03fc03f86070ed51836003811902360b9c7c982e7006e0b0c54685a9000e03bc075821f044a03fc33689a1113e2c4c7c78f150576269c151460b800e3f341738f988c0f1d6c01b82c3138a2a3430c80ef11ea001c07f807f0ede1dcc42d87ef10aa182c3038fb920da104c7d9460785862a3430c86068c174dd47d486078cda18f42f2c6a70bf916e632386f88b632e046208aed21f204143aa83cf16f62a24200837f0e7e287a2a6c65920f9125e2ea9032891317048fd445ba52649f21fcc6d125cd0c4646a8488860b03d423842599c2e04347e040d1809603420f5c39f05e5077e14a87bb03be238c3418ff083bf0a5c0ef88e30d8237020efc41f090e004c00b829503d6347c53a81df167a1eec12c8e290b723e6c266810b256909661ac81de83c3078470b810d0c15092e8af89ec83d70a5459e81df04b21b8424380130ba6092c0f5917e84b30d1c70c424b883e29d40ef88e3091a042c2e5845a83d744c4218889883bf0a5c4718d87052a2cf46ee81df02d60b0c73a810b017a1ddc20f876d092e3a620efc295167a238c14b81df1b0e37740f5810b1ce907ae47181df052a1eec74b82971b0e07ac72b805f062107ae47181df03d6107c74c41eb91c6077c1258e5f052a05ac243801322fe0c142f285b103d61eec14b8d87167a37747478e9703b20b0c1fc82590c863a6c04d85cb0a9909663d88bfd02c21b5a125c295167a46fc0b541e1886218220efc607052a2cf40f081df0862096430493e921f246d4125460b88623f02304c10b022238ea303c295167a0a5c30341df9f36077c70b4607a29a3702302ca5b221917e68e58aec840b081450545f780a20bb492645ef81e612521bec4cf06f917b633792d123564a622f5c66d021a267a2ecc5d90c36427a2f0c4130e3d078e9bd87ef0ee61f9483485dd00be4cac9748bd324da28dc03f41e183c2078c0ef8e3c83c338a40f09004840308f410045b98b8a172c7f8408b80c2022a2bcc78b15f9019e03386428ad310c474444238ce6108a2acc68116f91356149801a894f0f6449c440b8aa639921fbce6505aa3962180c64d06010dc66d18f7d1efe3e241b8937a85cb1e4c26a83f7002a005c17243a7961247745cb42e181a6234406b4087804a021a09ec04f03fe102c1d3813d05c24b32205c1ff009e12a21eec01d094d0aee15d860a838b1bb40e2420d87ba08321f3c5c721390a762e092ba80430084205422387ce088a036c06d05390f6e1ed8d568a6f31bc151444d8b7a1ba2184c91b0545011e023844c856f013c184419980320ada0a3c1470331129e01089748817004c205446380322fc2225c4db23e1101e6a7898c875736c40868fbe86fb4a2428e85af10ce12dc9b4814486f30e1c10b436f80163ca21b6c03908450ca602285c3000e1e82141c5c30cda41c431f417d93ce4bd423b872f02f90986086939680e327bc03680710055057606b84dd03f247540ae826109be13dc281850706520a0c27e4329921607e40f98bab044e1bf402780d500b6053c1b6836f0712242482c872b06510db686d872b1c6628bc5674261809e2d941bc80d7083210c428180a109be134c13090db09fa1cac3b4426183f2028402d801905060db42eb826109290de602780d486531c5c1bf88cb169a059c5ca891f173509863998476841b09449564167979e1c2c1d5405b86c6016c0b381a5175505b6149910a82cf059c0fc805b0f6e08340f690f907a61ca413084f702ce07e402d87b7009e04540f9816d04520b7c06a4261809e25ac41492a90a2203f420389be841b0c74156416d80b6089c5d5416780b6035a09dcf6b067a3dea02dc04f06fa0e942ac815b009e0df402d8115874a0e248858d4f262a045202dc2ed06fa0e94253805a822b0e24523837880b70bb409d837d06320e9487c82610ad2006402780b3029e28e40f981f9018e442c2bc91d506124164692837f11c617bc39c87270e56016c10685b90c66258407a8b45045211e40b6871702ce14dc2258adf133a0ca411980e1022a1dfc0cd444b82fe244a194c99d062a277a0b3c7170652059c4ce89df062a118a0b3cad50e7504ee1be8319074a43e4176804f02ca255c93b92a903e607e4885905902760a1c394872b055a25740b3844a8a6307fc38b420d80320834298872d0a5915e60fc81ff009e34948ea8b2883d313740f4437d8aee0df42bc910b0f960e622dac48114310df62bb80190b6a28e4176804f018e41640c087290e4e0df464089a88b6b14542bc8d250b57457c38d45798aee28e21dec039077915de0d8926e8aeb0d346a54569902606c48e58a388ab307fc26e92cd20610e9e26e8162838b07141d340cb97da0df406588de8a8f00fc8fe42bb81de0aea2a1cf6d068e399a2a0c05316c914ee29d8b7a89c711bc183847089c3008c15144af846a05621b6c897014a))) (q (q (ReplayFast.packedGroup 6 0x30bc17a915f0e2e02cc58e853307750b2e51982cb14a50aee3a2810f149248dc240867724220aec5194401a4aa08e21f0c247021e001c02e8bc9152a2ebc5e38bcb1332160a11cd10b04710b4636d8d9284731ad4077810f132e054c11c91b119220f3c3a8873b07f60f84077810f132e1ad411c91b1079e1d440a98c910e760fec88082d1149248dc908826f0596173a1fdcc29149e2ccc63986bb18750f865198c2b184630bc5f28b1c85a303bc072899484731ad4077810f132e054c0038bc9152a1b6c5d78bc708822c020f3c2391321054e1d280ef82a603bc104925513e6043c0778c31054a27dc8d8910b1922111c0a9c6b501df054c07791b5135503be1bf90f9000e2d4408791b10036079c50080ef23b6238486484791691079e0a986c5000e2d4408791b116da079c158d15f1361079e5bd820916fa2e2c41c907710761e24544823515da10040de83b503ce0672104c755021e196433f81ef8eaa043c21890aa82a72dfc0a981ef0c1e2dfc158820913ed07be0f78b8085632dfc0a986e11769054e5bf81ef0a160ac44248a890036043c077800716a22384576822d170247745bd854505a2198c2838ad716ea45a40a9883920ee10341b5d1b116d90b465c088490036043c077800716a223845768b7b0a8a47745be873d22ea46341528b6d088e19cc1fd42b1821e27dc5c085b3041328040878b7d0f9646c45768b6d17ca1ab45bd850516e907be0f7810f16fe476c8af839713ee46f487c8c910a2a0dfc5008a8915da2db45bd840116d615ac35441ef96fe1cc45ed410f85a207bc08782b116fe180410442b183de043c648837f21f22dec16882b1080a1d548ee874306d619fc340920908f2054429991d315f60eea1b5c36b021f07bc0878b8086d7090416842b186d607be168822f07c20b42087c2d1020a102c087822f0c45043e20582d1045e0b4408791cb0d4e2cda087c2d10562102c20881510a8a0f0c88189c3021e07ba208d1dd0d4e08bc529440b85a2472c38285b0880b0b440828a8886d717e416842b186d60ac42858b7a86d70ac4184c6a716fd0ac6168822f108a0b443aa87c301d20ac2168c30916fa0b4463c86a7063231da168c30905a229445be91b51922457c18c8ac707122cd463b8c2b0d762d0c61e430986122d841b58c0521f246d4648915f06322ffc55483891622300c29f8bf286d70c245b083190d4e300a184c2d1062a280418489ed0632294c1d289d921f2293c353853f14aa30d4519430985a2457c3e58a550d4e294a168c00705a20c2458089f703da0914424800724aa43e41c48d930b3a0e9a184c2f9061210140b6c0cd06d605b417a440586120b44047824521f2101423c918713e110169308b37109229fc92a90f907122ccc50c8b1c86130b4417c884900360c241b58aec85a30b441f3d1db17021a9c3ff8b7e85a30b448ed88491596498431142d1a3b6498412282d118f643e4639925107090b468ed82d1077b1a9c63c42d185f2140c8ed8d1123b60914353853f05a230ba1c5d2610e350c96192838b22160eb417a438ba2be001c9308d5a864b49845978b3723b61a9459c430993ee033457642f9a3b61ffc38d42d783b205440ab8ac085a30e241e642bb84de1b5203ac47900e90ac6248919e853b1a04517429ba5361cd2147c50109690a0e1af90b484f70bac134426b8362056a112c1f925362cac18189490e31081614382d704d5045602a8114820748f447a84e281a30a0c8e18b2080d301a4741827b01a23a2403482ba81a33994747866f0b7a01a474180d11b0204442098e8505624afa068c069085a3a0a034c1031d1e0a6c6c0822506123a3414e8e890cda01a46eb80d105123994087820481a3034474740699d1e01a4068c28f1c8901a614d8d81044a01a4081828901a20a6c6c08225051222144968c30853b0a6c2198d8082f3177c0318045049a171c1eb9375116e12244fa87e50c6e0b443ad90690f3a1f8c20291a5042219441c1832502f21f449b642259cca0a6c6c08e5306123a3411284211d090896747866f000e018c112829d05f221344288e5b0eb6216c3f183e708b2190c7434309853610dc6c0429b9d1e399414d83bd1d190a6e2b48e8f00720a6c73284230c3e3a1c3108e5b0222171c42087e7102219cc55f429b800e3992147c8e51cc9040e73281031d060a3c72288e51d1d0a3e0818e831d1e0a3c7468e6505360ef46c0429b9092006c1d69254851f1ffc0478d810ba647741458e5300be023c6c081031d0603fc4518e8e85170a2c8984103820609ee2158e8c82070a6c0818e8900f204ac7328e8f0cda09ec722838b006e165424c427b851e3a3c2de82c301fe0bb472d92d104f6217a081ce8f0b7a0a3c161810308223a142ed83091bae0bb473285ed1cb50c262088e85085236042058e8e82070a3c16180ff1c8a2c2c6c0810308223a1215dc4251d050a3e147829b811e3602147ce6505763a0c14d8e891d1e0ef41474307852a05aa15dce65000e0a6c74491dd1d1e109c5e4866f1d190a6e73291dd1d1e001c4b1428f88623a32112c46b053904665988bc481d7234453582f48197087c1e6825300a2230409f8119023603ac10f8023272609ac2cf82bb10921ffc87683990e52032a09dc575027502b610f82c3015a089445983cc844b0b0c05681190f6e) (ReplayFast.packedGroup 6 0xb4421982d104d204b400184190341000e134812d05a2161c001825d06fa339a12ec4cd211e097415387e4800709a409682d10b0e172c00184cd211e13ec3f284cf054f1d6c1258cb28007328c671800304950686168858719c2350c6a484cd04ba068469f42698072010c65140f1800233240788cbb0002010c26682d10832332c14d843119a509762b6856b099e147464541a188861ff41f840f18002335412e8cbd04d2333c0d08ccd0c3e110c83a885701e109a602280011c9a335212ec00104ba333c0008cc70982126c3b087eb00020d341a08cc51986238c09f8cd310e62494650425d8002068412e8ccc8343000466384d705a215b42b5851d087e21d473f8807197e06846618695073a1634621425d8002335430f844320ea215c0008cd5198e0b2c13440f1800233546808cc680af03c485e400184ba1e64191874b064a1f7438382bb106a0a9c00084d906221ed42ea8056854f0d64153431186220d6c00043118e0e0aec41a85e106461d2c38382bb106a13642b8842b1d021f7c1888824864b09743cc83230e96133c2e28571054e0bac38488030f0e21d41a087c486470c8c41a8b3f0fba10ac21688e70fbe20943da841305f2341c38f4323807e3932188d34b05f1097612e8425086210642198d3d1a6234ec65585531a1d0be617492e084bb0c4420c82f90b96097401f83231aa6352414d84bb099a131c6768d67028214742c389ff10ce157c2b084f106cd0c8e2e5825d007e43ac3f287eb0eb620cc6f38d3f064634146a243238ada15ac28e858718d50c4620c803f086210cc6a38d69196e43ac851824a85f300fc0968d6321d61f943ad82f90832350a17ccde70496358421a8cb285e3022468742d1811221da165c00719810b1e0448cda857715b42b583a3098e2c0a156c43319690a6e1f590a31bcd07960f2854684ef131c2668ce884ab00fc875424b8ae215bc6bb42478cde0ca2094c849003608ec09442398a5611a46b8422d8f620a6a082cb63063208e41168105155508b611c822d181609248e4422d8dde063411c87550496303c17c8a2b09f2302c5b186130cae301c23e822d0622091a125c37f102608e2123cf83084a10c420c851108663df47c48f7f09ca16946d14239981a2d8c11c83a5155508e617c8a2b16c6303c87c8c0b090208b46488880845b0e2450c8bf4825304ac0568128841f00bc25689888413373c1638dae83df0b5c59741b9800e18ec2bf419d82a201a20a9c5af1405043e3328694815302a416041079b66064c73a40fd9fc61284368902681df4aa407e8828811b001c76482e71f990216042808c805b1d34876802c81cb08d41168b32805b0e541c9838906fe03940168a33185a30ac55b81071852457c06b8b1d016e140c077410789024f2441d88390f1241dc8af8b1d016e0efc504402da2be0e4c01689d9072a2b1c1c480e5011229fc06b80b7077e03bc2818ac5090245c470785330a72125456182550b5a2aa4480922e81df0e4c044816505ae3752016c38907260e54072837f011205cc0168a5322be2cdc06b80b702a237540b28503166e054463b8c73246e16da016c10f07120e4c1ca80e501de29440838c710e86085441d913f0a6600b48af8b34805b02dc1df802d090631b40dc81bd04aa446461e410781de29441c48393072a0394044915f01ae054c05b8151020e3752077c10f01dd054e08780ef1669043e119822d049503be1c48393072a039435580ef22be035c281839301122cbc598816511f903be087817307120e4c1ca80e506fe1d348af80ef090227b410a83bf02a21e444fc8029149a14cc107410f87120e4c1ca80e5143203be044915f01ae2ccc4af881481cb2f2c3558bc50a060b42044c00701de0224072810f175e08245e48153152a06741ca915f17962c0429f86ab178e140c5e2419d833a022400382f0833b03941ca80ee821f03941c480ee81cb0394077810f0c221002072c08902a60174077810f01ca08e42c1827707c103960448007179607bc003808902a62a5402e80ef021e265c35a8685175e2f1c23c80e482173444639408981de043c4cb91b102a602248ee91db24c21cec085819d055a31e463d8c2f0a7e091c63a42ada4c2476c0ce873b055a1a9c61f42ada4c21a9c6168a5721f2488a0cecb3702db1a9c59c410b811203bc0ec816d019a0c92044c10f01de46c44cb83a50632042c55b8abd15921cec8af8a7f076a06f46488323011209bc143836505de1f3415287d90741042e08791b101de0c64085819d21f20e944cb83fb055a0aec5288c3d185631dc35d8b34857703bc8dd810e855b03bc0878997055a102c61642ada2020ab461f8c7b166e277452b42ad81de043c50c85cf08f219645e1419da396457c1de8c76821743e40778319021e46c44cb810b18e60fec353915f18e9042e077866704720dfc87c8319021e46c44cb82350e8a0aec16582ad24220a9448b883b10721e2483b83b722be042c50c8661166d042e5198c23163a06740858404876f08d448b88370fae0edc50c840a876f30b461f8c7b06460edc8d440898a320222165c66701de043c4cb831904720dfc8d8826f05960eec6168c3f0646275447d87d2881b08f406788a6877703bc3338239050e09bc0878997063243e415d8e310775102e3538c2e880b0ed450443bb8d4e)) (q (ReplayFast.packedGroup 6 0xa7c00c82ef0d9632a40a4851103ce256c13c92a280bb0a7c0f981f9036220a41778511060614da012c01d085603b405180a5014206cc11382ef047a035a00ec42b01da01c487c80e9014602840d98591014e02940518025003a1394215829f0032014c20984f7206610941b9859f04820a1416689e926d601743989209018e263c8cb853d26b903a627b8053085603b403890f9082640cc21284ff0b3e16842c880e901aa034c14f862b00320bbc036840d04f2264c11e895881d31a0406a82c301a6457c272829f00324304229923d0296060c0748167077e27a20a5c27d248e14941074071a1f203b400c80530856104c47384db084a40cc846829f0b3e168403881a7036e034c06a802f030e457c0fe81f705de00ac2af814b060612b40be828505a2289a0dbc4e5053e01c400c8025014a029c1828241059a27a44688c4d00ba29640e741a7836e009405180a70142445416e802b0366069a0dbc29f00e2034c22a81fd03da0a0414281b70a2107b606980d505de07dc14f8303036607b42884227912e069e52c82de8297266c114833112b903b63dd842b084a03b40d8850d0d0227cc23d40ed8f760b8407681498dbe416207bc019112e266c01782ef00ee03dc95140ed834e40cc2d187bb05c203b421280530856104c87c9059047a144439484f3029249dc340915f0032080c2af82e5029611ea0a4c14927dd069e3dd82e1084a0064029841309be136c8e59059047a1cac8ea8b45064e11ea076c7bb05c203b426f84db195103b63dd82e1034e089c10e84250032014c21584132066167c2d18681277e0ff40768401014e0c7c0c093ac8803089c23890f9145e11ea1fec1a7044e08744148ca887f70cbc622833287c33a741a98fe287bb276c6438ace8193014c25480c8829728bc23783050e624bd40a5811c87a3220c64e89f2877f29541decc79090231d21ddc24d215d0ede934929b115a14aa170c05305c10e86860855707fa197c018439da47a29da105c61f04150df63e0826886cf4ae497843658112398a1a7c03f007201146b643298ea24f52193c44b145d0c96248851086471b447e6415f8476475400c894f040e057c231416d95da05b48ed8b390d4e0c8a0b6c323064a2c741c48c9102d90c964f68325166a184c3aa8323074a29fc32b8a131666090450c432586460e9453f90f9166612043538a19167230d458e4249849200b41e843238646088459b4323966e0e54576422f845e1d3c307867f0a0e1464633412d814204b44b5431f814e297c9504003809e000c51c431b806e29c212cc60904b104465d8811119f1098e0ae82630cb90c460038ae885e3172c31342d1804a0c9c16042cb93ea3b2a163ce411cea0b9c034400180024b620f1c00103c50aee000886c855b00048eb424f8002093a153c00120f10a7600088168433000410c429b80021d9a13bc0010e4909a6000888884bb0004425424b8002211a120c479053906a60d486e31d7d06a602280411ccd032e82380cb0d95068e309834e834319b401c844c82d312cc38784b0827309041a740cb8196016a096c1a3035205a2090c15d1af1047e027814123221c6406a40f1a10e4a1a000c2d1084a0002001c0d3034606a444b40018002000c08f80f10242332469c84cb19be016c40c412181e2047c0018001098e09dc15d8cd081e3048407880390342000c0788121007209a408f812d00b60a9c09c41a18b960fbc3f588330ada15ac12e85490e1634ba096c00301e2048401c81a1025904e667e825d19fd04b6674825d19d903c608f8003000215b42b58cc91a7a34e438384851a66029c096882f0a96076438980d319be0144078412d8eb60b44090824b083234c2090c121027232aa090c00305a2048426382ac8243048408f8003025a32d414d8ce90577016c67e82a786ae34b214dc00305a2010c20e8d45053610d46b2412d825a010c12e8cb9027310cc168412d823e0484096813900b60b1a09cc2d108663292096c2d1008a09742198cb88243172c001800119aa334426385a71066111208fc121023e00040478ca0823f047c1684121825a212400182d1000201e409c8cc91a7a34e466f811b0e0e013c687800702420aec1538d3685771c1c168856d0ad6126c40f88310a96076464f42a790922ae426988e10e2e2f7a090c003025a04e416880011992343c0038cdf023604844a48d3d1a721c1c03c88490ade12ec25f801915b234dc0f988e1129e1c5c4bb83dd17c504e603c884905a200042b78139054e131c260827719a2357c02781210236006455c81451a2607cc470894f0e2e001c696897707ba1c245f142a780720b4412e84191a8a092c85183ea84bb172c12e413999da0b440008cd51a36001c6b384c7009e046c0908079109215b42b781391ac62ae426981f311c20c7c5eb84ab17a9068617882a7057504b61a981a100f2477400182d1059634f469c8d210996008c687812d0ade15ac3378b91170e13d45c642bb85760b42178c24b2146423a165c2d1006a053c13b85cb07de1f943ad824b054e0aee20c8d48854f172c1f787eb10660b442d384191a8906860a7800305a2068413b804304d2047e08f8089194d09a62e5800119aa334412ec31b0b4d068616880011992047c655412d886234ea001c00305e103c61ad8cf2800703c4168813d01e2) (ReplayFast.packedGroup 6 0x224562915f009605b424a81571552265c2a68b2d03462a5401680d71aa9068e5448997156e457c0b6874d0112480455e86971749055e8af816d151227640758ac702522b243a08089079619340ab90f11922086c1c48ab70d66068c87a82a505e6443c9668abd065e2e920d1c7bf0f7a20fc13b90ef0dca28d20abc9d901d62b1c2d68a9482530c6454440eb83ce472c0b680eb076a160455e40eba396079c38291dd0cce02240f682c31f36164c42e87ed02520bd40758ebd14720b846d2803700d23e340ab83f0825302247cd91dd025212ec0d18f8d07e2372c0218e0700b601a20d1c1a30f7507b60b689d901122a5406b8a9c83cf2b2c04490f923962b140b6924307863e5c2b386a70a0e2b220e9c089039f1094025402588560076216801d084a1a04044804b004a0a8c35a89f2804b1094012401d884a00720e3c9510ab50096044804b004a448a0e1c9f51f4d06de219804a83674bc47d341ad9f16368c7be8f810c3e1b0a0d3c055009e0bd20c1ca19173905f6027825702fa321c64b417d912205949a381d305a6451a0a9c0190609052e1a7927b1b1e00cc6f241499092059411d8828807728f46f2803b1c8d05160448da2825305b40b282d700d1043e08784b681fb4cf40a240ed826e2032074c0390b8e1e0a06ccbdd17b2286c5d98a19153103561d687b6811b001c0468f98819711e401240c988de0c1409f8732818b02247cc40a58112012a043c5db0cda17ea032c2930359012e5b380c50096134c03284b51ee6032c03bc05504d5019602580550a02056a025cb67010e12ec06480a51cda012c0328fbf1f4236ac49180771e35032604384df018b0294736408796ce3eec0258dab014a39b402a80871f4213040328fbf018a3dcc7518923031a49b478d40c591c6032a043c0a50b2e39b2025c04b036a006c14980c48097012c0438e6c809706bc21b8fbf085a031400d82931f060cf40258f72818b10b444a8c8480ef017c7df88e31f0600e41f587e50fde41a43b9808107023efc108841f1f5901967d08dab0be210e4064806500ee39b44e788730fde1dcc3f2881b20d20dfc01c83d70642322406a8f1b1f760934062805f265604c425189050faa1d6404080e10466070a06ad0b519120d7c9748f1a80ef019402a81b100ee4cc406a40779f4236ac01c80c900ca01541358fbb0d1621cc3f2881b0fd620cc0d880d909ba3ef403b8a8303b215442a7851301d23dcc1028f1b018a286493640e9a2be49e41e4891281b3015475180d59ee60d047c940c98be210e47d080c91cda01542608fbb04d632547b980cb867a3e0a064c4cd1f4101967c1834d1f25012e0438e6d027e012c25d936e80973e840438e6d027e012c1298f83035e43ec0ad89251f763ef43458077209221c43f683a31c1e016c032894e818b0e4443940a586b23e4a043c3531f0501de3858f9280e3023c892405783620ae2029c1771715013601985bd038d01060228cd68063010c02093a4805f0ba47614025804a10ac340402589b613442098503003a006451783f507e648f4012839d076e2ff423783050f1a0cb43994025804a00341794025882600742818a2f001a040c40786da803b0034216812a801b10b400e86b5001a009400e88e722160b82012c42b084a1a04212800d00320074215802f0f3e00c415180248063104c32d80a70b2e1754891852f12c20e843658152804b0034017854105861e7c8af8413084a196c00e842b13e603f460b853b09a2137c29687310c5a0092017c00d00320074029804d00ae01c401784d115ca168c018831322fa27ba018c053010e12da017c413084a003400e83d100a614a401883dd005d00c62098425001a0f4400e84df07c214ec8af803080e3015c2ea839e80af0134212800d00320074215805308260a8c15085d50a5e14a402b8a2f12221e3431580a10655015e00e842b054620b4150842507c21c5c18e8796809b1c9c00e83ce8063006402989ef009a1c5c29d402f8e2e305c1f0402580621e7a006c01d00a6109445a800d0b2e239c1628025018a1572012c053048a0362006d1db003a10ac27091dd01fe104c006808902aa180c7c583231d963f347d98db3006e022a006c42b09c2109401291dd001a015c56b400d819a0b0c00e842b09c210940128413001a0fcc60b856701f9003600e842b00a613841158025082640cc57284df09b6003429d83e0804b1ad400ed0f9003a008c3dd802509b600bc2b381ff00bb02241d4402fa3b60072012c01d23b61094017802500a6007401187bb1092104c45a822b001a134455c91dd164a18a444d400d8a5a14ac39880a7001a2582017c025003a008c06680c3039a022421288b5025238e41d38d711f7a134460b4025a1f2109400e91db082600741dc802323ba2b5c01280cd011205547e04025882600741dc802323ba14ec56b87bb0aca03249ae401d80a610ac209801901da43e4038801d0baa1094143852f06c641941618717004a1e7c96680d313de013418280950f2e090480e90231ec23ef4814820b1e6d0096029801d00e21754076906522460a1c2cb80190826031c0658ca900ee00bc11e91d4803b007426f8053004a034c21580ed00e208f465486cb053e006410189550392323c08e401d80a6009406a80d3003a10ac076807121f240cc2cf85a100ba)))) (q (q (q (ReplayFast.packedGroup 6 0xf9a0f7c151168107ae2e9861683cf01540e941d581364a1c0ec861f0fca1fa483a885b08924e0c289932c83a715dc751406386c2018c13941cd87ae444412a41c784b61e020d0c0891b4903be9e4883d20be03ba0bec7091f5105c67e687071f9104ae044812b1f123e2c0d08da2825702247be40ff9d923aac7658ebf0cda26b2057c089075e03146d2937b0fde1e9c17c8ebd00263dac05782c3206e095a057cda5018a4dec3f787a705f23af40098f6b050e1fa442d87e510361d6c299803f016603fc21d81c702fa012c34d8681059204ac49f81f705b605c430c8459015d05f60be845908ca4bc47c741c78a2614747ca84c10d2503fe6d280c526f61fbc3f4885b0efa1f9483a803f0b7a3e442f592f325fa4274025845901fe199c95741c580a2121a0cec4dd0059004e14380128333442c4eb41899c0a3df401f8f7f1f1210547be41878a1e10e400d91890872023c28580a5145e10e400d83690872006c23a821f24bd05c652281c514d105be0b781710ec5061604480271b4a064c7bd417d889e11442d08cf482c739d46be88a31ccd05862b081610acd057e013815102d905260b189d719ba144209fc49304c504b636486cf0da20a9a094c39507120e4c551412581c20c5447840d58652174c010830720ca47141e783cd0182005400b87290e4e086c10e837b01aa2c4c14882bc81ab0ec419780d4823f07ac17740bb883e040a005c00b0175046e32586f322f500c60188e468233278c01640c3892a030a066c5dd091102b61e1819c805b2dd4016839518ba02b48af86a718bd02b60168b75072a1c6c87c80758e9a2362016c02d16ea324488586b518be071c2b3816d18b2204c62d838b149643bc03a8837020a1f5c4cb91b1184a281c61c40758c9a02247c390ef2636120407088370be2074c47890cf0ff21fc4180402d96ea02b462d802d08f201d487c91b3136d02b603a802d08f2199c50680ad01ae046404491f10a1a45240f78dd4815b01d40168667141a142c2d54075805a11e45e28b75015a01d4016cbc50236316c08f816d024a31640948c5f23b6046c62d8bc5023e05b40928c590252317c0668b750112035c08c802d1c090496285811b16ea092438d411f8b5608f492f8b748237472c8ee80cd01ae04645ba808921f249c462c80271c0a0e541c48c5d14323092066cb7501120dfc0668c5b23ba184c01284fd0096046c06b8e151c12106410585db1c15033606683a516e903361bf8bc5019a292c08f8c5d024a083c612412596ea265c082850b0b5a316208fc387004d0336013866716ea02248ed8c090d6a033462584af18b1046e8ee8517023103ae2a280ea821f2abc6d840858b12162c39b851f010902b605681d481fb142414740f7827e15dc5704013840a004c69140efa41e48fa06ac2230dfd033686f8bc4810b03f4087406f847a07344008049040501b642787b905fd015e6ea84cd1c1101260ff8577009201b402b806f047e08bc288406f845e0c9202bc057009215dc0368d9080af013c0368c87003207fc0f981f90dbe1b642988057019a0354044806f11820c3c08d81410ae60912037c05700da013c0a44057872a142c0f981f90dc2016c042800d0bae031c29886d90dbe013c0368c87009207fc2bb837f023e01bc0ad882901ee179c6b8840f01de015c8a8870281ef0064204846d0e6603ec0cc825301ed047e04280490aee01b437081f303f2254c0068439092a031c29886d90dbe013c64381ff06fe056c41492a9047203ec07b817d03cd03de00c85e917da1f6a042c577024101b6036815d09be472c0fc81ff23aa00640f980c711620adc692805b009e140c2838085053e0f4c218872b168a030e51780a4810b472c0fc81ff23aa00640f980c711620adc6588d250aee013c1cc818105f617bc09286f9145e013c0fc81f304520ddc2988019018e22c402d80f7009624ec3538a0e80db00640ff81f30aee03340af80c3010a209c0c280230a0e0e62024c4f7003201b40618085009101b6027806d03f204b41e987290aee00640c3815b140a03ba036c06d03f2013c1e9872b14cd01b6066805b009e13dc64382ef09ee033402d801911e6031c0ff81f303f2013c0be83d3044a1ca4393917d00da0504277811f096e22c42d780f680db13fc066805b03f207cc00c88f30452031c2bb804f13922814279806d083e062414f839884fb0d1c7b64279a2160e4c1cb82b084ef0d64730426b868223ba12bc341068e01a2129c97b18650916295853519d5090695391132575011601c80451b1108ee38b823a815f02bc1a4423b82ce2f320dfc3c3037d0896112910c846300e44d6422b8b7e0fe2113c24d094d088e1a68b8e8077088c01d4213808a0c6a010c5d30515007e00f8020841f0e04013420b8b824c3a0fbc5c1055502fe16a80be83db0c2c6ae41e780320ad20dccb1b091d068e4f58e0482af02dc528863b14a905360a68bca81d722948b4821311ee20e2029c927034e101a013c027159603ac5638053152a18ec04483c11f3504a61e282310a8a18ec0dc871d18f9014e0138acb00a61ffc3114053825243e456289d901d60b0c56388cf11a646c40294129a1f203ac47c8ac5004e2b2c55e851b02da08f4544802724be1cea029c0531551009e8ed80eb0252009c47c4129804e27640948a8901d6) (ReplayFast.packedGroup 6 0xa12045c0f322be012c3568290810b1d5c032c02d01120bb4028805b00ca1c5c28c81f1092e0894069830d02c203cc4f180e71c660212027c0f3050a013c0254065a246016c0448b7915f9013e07986ab04450066079808b009e016c044804b0ba60154243841f05e60ca4010806522161ad406093151572098c513801880cb03cc02a85090a1a079c1318a5f00c901f6937807c811703cc06a804e80cb054c0a08018809f02240274063908235441f4404f81e6013c26e804b0a061c5c0b38290809f10ac031806501b207fc0278ec71d7e131c01640658586018c025841f0856019401e89c080cb002c6c48ebf1d8205bc01c90eb00c2221c3f287e90b2a187c3ad885b08063b0c2c9847f047e1c5c76384c7041d018e005804b083e10ac01b814b1b123afc6f090eb0fde1df44108eb105ea012c6f08ebf00163b041ea8a3f1d85013e090803d04b6013c468855c807b018c12d842d0006062c0e58421001600f417489031bd2382c0bc8dec807b018c21680030396108400589f51c123e9c7ce803d260206da031c003006f0d5c7038345001600dc03280f700c63dda032c00b06ae24ac7c6403788620d5c0d0804b038e096c086803680c703440e7403785ea07ca00dc0f30b0e10640fc8f9d08b210c40d9400b8382006c0058db3006e06bc0384037801636cc216801b00b6385c7d4803f00ca3e2c79084371f9a0c8c066400b812e002c00d80371f16004c07b80631e42006c005805b1c2e3f347d4870d037a4e5a01bc03701163e2c1a68f9a8117002c04580631f9a3ea49bd87e70ebe25b47908013012f3de41a08f9a8117018c7e685bf0036002c02d8e170066018c7e6842504b2104c0458fb2806f018c191400b812e1e0404b8e171d9600dc0318fcd25c204fc3d2877b084a096400585cc812f003404ac01b009e3b2c09f82c3009205747c581d306750126024804f00b60b0c92689c480c710ac2f8841f020e3eca00dc06300363f3473a81df01bd006e04b80950e1a006c7d483d700c639d46d9803514761f9483480db06b63b2c18b8f7900263c84126805f019a4ba499581bd24da0d7c17b80e11c2e06440978931049e1d6404e8f4c812f39d404b80df83ea3b2a04bc0631cea025c0098f79067e3e6a04bc0950e1a006c7d48db3272e3c8204ac211012a14bc7e34095803636cc031821103be3f342098fb307b24d1479085dd00be09342df8e75006a3464098868b098a116c273809507761d6400886bd0c9e1dac42687fb104625b495d92c509461b3437582ac812b018c108868b003636cc73a81b50322063c0ef8fcd08263ecc9a28f2100be16fc02c80351a320254117876b109a01fc4b692bb0d9a037c04b809d1c2e0bb47a640df81be177402f824d0536086443187bf0cf621bc46d82a921e908be34585bf0eb6206c11387e30946186421e84590a26115c7dc41b5803636cc031821103be3f342098fb307b24d14790805f049a16fc73a803525561dac3ad906910361f8c93f92e908b20d7c09783e5012a06d47e3868b098a128c1138375093e3ee20dac01b1b66104c7d980630422077c7e693451e4239d401a92ab0ed641a4974835f216a1232097c131025e3f1c85a8f7880c739d47c5834b1f35006e0da801b085a018c108cecb03ea39d20dac091036a10dc2878f8b06462dfa031cfa91cea10dc7e6870d05260a247c58f2108423ecc03187af0fda08ba031c5dd0086018c1088f7906be42d47e384c307de1f9c3af8383220d08be7d4908f1ce907d61aa8f9a83c31dcc95541079f9a01847d480790b96085c79481f51f16041c1a88ecb00b607820fac1df03833b2c1ab8f9a837b17740808109021a00cc02f824d1a321c347d483d7091221044d682170e821f9483492e904e205cc913886510d61f3c10c8b47026a4bea09cc501262503ce09c822f0e3603cc0ddc425037503ce07988128377032c052416f9d961c2475e414985262da208bc0a701a502663ca80c480fb08841e78729029101ee151855880db009c32680e1079608dc71681170b5a27843d581f5106e210c03d807d219e43d44278621013205bc0e0806d078d05be14e829b25d205bc3d7406d81c206f40dd806c856317cc0e642ab8f4638b439086d284bf097c82280d2854f0d646be429fa2be1d1c283850b11b104862bb81208007012400142478b7a17620f1c03903c505e6123817885230ef40614213800e0b1a105c5af097107d62408caf11fd07a65e985db0685045e2408116816f05b45e580b70415010674f80411ce502ae28e8e7f12e216bc278935726e602ac0fa800903d102ee21880ba808325a402540318082084c018428fa2be035a09fc2cb1f51008e011931c81b3008c09f408580460212064c02301b1006600c80c882af008c0ab40038046000a145c01919610486011812082bb008c0ae405b8046016a142c0230ed10a0601186da808f006402340f5803203d2139c0230fc1098e0118a2e84a7008c4f9424980460d8a122c023276908fe011872c839300640e4423980462fba114c02313dd089601192cc8447008c91b418180320602069c02301a5035e01180d6843f008c500421d8046284210dc0231451083e0118a608417008c5294205804629420fcc023092907ce0118a168187008c52a408f8046030a037c55700dd008e92a808f0046)) (q (ReplayFast.packedGroup 6 0x1b46d3404d81e60344018800b0b7a012c33680e7050e0134057802b00b63c5c1368e67270e1ea42d0884d05ee4cfc7a1809d04f90136005804b0cda039c143806d1e2e013470440f381a200c40368fa681a300c4005804b0b8e03dc079810101f20a1c06880e68203016c7398359018903ce025800b0cda039c14380f300b604046ca82bf1af9040601c8231089a1c2478a40f3809619b4083937b007203ca07bc00b0b8e012c161802b01ee039c14380f90202041e6ca89af1add040601c836d0b2a17ea07ccdb11c2a098478f40f78016171c025866d021e38541d580ef86de2482068c01300963f7481b8347008100c6018804b0016034475f8ec90cda01140b7844c8063034401889f5007a26ca018c00b009603bc068803d00620b9c7c6800b0cda43ac079c44d0fce1d7c2f240ef807a298a068c00d01a2362401b80ee81a3003402580d1007a3784764810d01e5034600680d11bc20d6c6ea40d1809604340688ec901e7028c06040d18096002c0688a7881df35f41ad8d8881ab03cc06a40e781e62df2047c0f3011d037e0798bc8819303cc06440dd81e6055a06dc0f305210086079802081b303cc14c40d781e6098a069c0f304a5032e0798222818f03cc55840c381e63072060c0f3040902f60798b14817703cc60040b781e6307a059cc8d1d8102be0158058814310b4050825b054602bc059800d1c2902ce21283ab043d02be07980a104b60a8c5be81cf014719b400540a180da109402580a1001619b4216807a81433b24036d1230196073a00ac00b00da22fc03283590026375400a8e511ce6028421682a7009a073a050c35900da22fc00a8e7300ca004c72885dd049a002c6ea82eb19b21c242e283ff1cce028c1eb83ed110e26b435086cd0d8e091c88b87e50fde187413483b320d21df43e082a701424cac87a80bc8143002c036806504ae0a9c1ac80131baa39440ee81db0eba005473985dd009a012c05084250147122473340a19ce61aac0504015852a1eec00a40a183c601340e78e6680db0bd40508089075227040d8806d02c9028605180890141028e17a878122be2f32050c3a9138200f40b7406d8a0603cc011806d0112002c05180a1029a1a9c079800b050204a40aa40a781e6022400580a1029a0a0404f87b70d4e04a2051c0f3004601b4044800b0142053405186a70521028e03680890096028c05387b701ae092402d823907120fec03240a783762c7c27b80f300da02240dd80230016028402580a3060e19540fc845921ce03e40a6837f0976142405383ff0d4e0fbc3f2875b01e6009c63c80c318d208d4077817505561ac497884ec814f0dfc0a793930712009c613817e814703cc0fc845900da02240dd800b09761bdc04f8903059e27ec05d843308320fbc6f483110fca1d6c9788143007a3b02050c0f3072a055204fc003075101b6044806c80e7442c06b406d938204ec45f9393022a464a033c0f317922f1c5d081f3127a01b2011c08901e632441bf871700461464039829f22be019c05b91b516861d34388809f16022f245e3874101420ed45de40a18a66252c013409f80161e0440782eb00b20c1c4468f8d015e3182033ce0706b20d041ab8dd51c06378498a9193071e4e4a00bc8bf0ba60c1c14a811f002a0d6418382c3090e005c032801303be0a541528f8d1e2a288c84787e50eb6027c05088ed1f22107c0338ad081431a8c0ef85c50c6a089c20f8ad0813f03cc84787e910b61fac43087e520d21d6c14b83590342342c2e286530b2616542cc861d0c361abc3628741126607ac19985e306be2b4413a932521621944358837c802b077c2e28487002a019400981c5052e399c6be8dd51ca2095402f87e50fd61fa43ad886110b601a457b827b0e12166430c861f02c639ac6ea85f1021a0404088841b0af22b4435793250e82046a04ec5dd20d2048c97482831f45021601582ee809f1bd42aa839a805743e40798051005602248af811701a60284027804b04c61464239404f81e601448af811701a6028428c82848057022404282ed00a2027c015822501a61b5c051825f1dae2e12015c0f300b6013c042809f21f2027400682ed00a2031c1d283190aba416418e823d004e0dfc24383890e721cac27b802b0d96029c142402b80b643e40858051016600ac03240b381e6309c23c819f21f207e420c8533097602cc23b80dd0afa19540618d8d02f9027e04e800b001a021402784bb05da016c0348f411f1a010c1f887e50eb641d428180f300d207e422c809f1f2211947c793251e2a0a1c14485090309029e101820b0b1d0276028804b00160034176805b058602740348f411f1a188402181f7018a121c45f409d81e6012c005804f0a061c24148408581120212045c0f303f1021602782ed00b60b0c0058085117e1eec1cf8b3d002616ec04e808b0e122e02045c00b09763d047c680c51e2a2f8431083ef011617743f28123099e3e5204ec50909a9025e2e380968057029c29081171902155c0fe88672182049c01585af03020cda04bd09307e1022e0058167110d021602d806591de09ac13b404f80ca1434016808500ca0224028805b2246034c08b8afd0142159c2878519009d021613c8065805a019404480852246457c028805b15fa278c2af8ae7011603cc0fc87cb20b2144439584ad01ea) (ReplayFast.packedGroup 6 0x378403082550fca1d6c3f18459011500c600180b90062012c03d8013001b3b2401b800d0119010e11b864b243e056407886b8808325941478073000e43e4053403b8a661c5a01cc3150c9a1efc435884f0cfa09bc2f8800305410096001814480430214179401f800601b200cc1a70cc603ec908894912ee2312009c6770145000e210842d086e000c00981b900320a341498007011202cc09f8149258621543d3801f007627ec01e8ebe803f2b34003904101fd006604486b5037202440098003084210cc21684370032009c1c38187019500660358188802710cc052400388660294210842d086e004c35a8b1b075e0224001401381121084216843700260ebc06980038526001c0018095016606a407f93010291004e06b84210866004c11482d9003d004e023910b0449001e0108007003201248854007800e004c1d4402180261e0200cc01305861e0413989c48027004c02d8019004206c4415402180320b0c009805900b6001c00580551056203c01c84dd1c024714751896b0b42065a00cc01300320164003800b00b600840d7803900ae0672010c37f0026001c00580190b8a016402d8055163e01e40108439004a0184021803909ba161c0204043831a085a020d10b00f900861bf802108320104003804b00260164005805b0072059c28680da8083004c00384dd03ce04ea010cb9f01a1006600982c30d6d004e02c8043163e010c161801300420c1c04c40138032001c02c804307fe170402085f101060fbc3f3875f0586002c31d802127b6013420c80870026014495d8f18810f18e40038d7b010e09442e0868d039a176c1a38e68810f18ec0038f6f0bb61a9c2fa402180860084415401980b2010c02085f10032020e003805700150066041800700b2010c1ff802100160064226882b0c6e1704021804101a2001c1438013125e2dfc6bd86a10561020e003804300a237b400582eb1e290146003805900860ffc4d680cd0bba09342e083ef0fca0f5c00586370d421e72021c00700b2010c73383591f19010e0578043050e0b0c9ed826d0ba6001c00580511afa39cc72883f700be03a49af82f71261014684787e70ebe1f941eb80af00860a1c161826d0ba6001c005824906b2031478a8f410bba25b4350929680870b0c028802110d2442c926404185860104048909480830164161850101e614241838007009a10640208b990106150c0c680070086423c1a387ef1b4207847b74083800e002c16185c51afa399c7308e6907ae094434685db005a278c0b48ae71cd624a44204041800e142407e811880430b0c06a8087000e002c04182d5008200840068249000e0fdc7a18d991e8a171c0308193042d021e003800b01060b54020802100a20b0c21684330096091400383f71e863d2c7a28043010d020e0208021000e002c0348f8f018a020c21684331f1a1a6c0218414810703142de8007034201840c9800d042e3e32020c0210842001c20c841f00810086003800b0042037407b8025084201e40c980830696381a041c0070016108417580c50b7a001c00580790832104c1648083163d03de003800b01ba008407b80f905d61e546b7842d08660ffc58f8087009503e607b80071c0e03140d085db085a10cc58f869b048503de003800b00c2064c07c80c50b7a090446e821701ed03e60c98061000e002c3ca85bd048219b410b804b01ef109458f40dd800e01a41758dd480430064003800b0586437420f842b07fe2c7c2e38079004a0fb43f78773254e0082012c0071c160bac7c74021804210c420f811114e601fa00cc397004a0e5c003800b0586141c01680570862185421b801902d603e205cc43708620062038c28704cd00e600382c30f022c7c02a83d70b8e059c05c8e13098e099435b815b1c2a3844345807100f200e49bd844d15061fb431b85f303461e6c143824d1bd901c670a807109aa10840d181e88173001c0b38b1f05d600fc7cb84c705e21fac3f6886105861e040038b1f0b8e0f5c02a82650d6e056c0628f950d16412441582871e2a113412685dd0c6e1e6a02bc78100ae001c161880f00f2135421084330206012c35a80d680f3001c07b4057963e00e426080570976034403c878103ce015400385c50172384403b81988173203c161860507ae001c17580dd1f223dac06282550c3e026c128868d0fde1fb43cd877d0bb602e47c784190591015e003805681f326f4266890281ef35bc17581a080b30b0c02c4025884a0092017c10d01810096003802f0586009402c842b006100be161802500b2001c005842f082e12949248429009603dc0178a1505ee04041748ec101f23aaa080ce0b1bda03e623592c2805f001c0178e0c81ef001c02580f705d2382c6f68937258503de0258de11d8224d4755405780ae0bac51140d181a2457c0af40f3800e22fa068d15f000e0b0c068800b01e6084c00385f707ed03ce003801500d103468af802302c902be01587b6813b037c10e8481174d023604e800b00960104073866d1d923e9c04689f4813b013402082a280db013435a404180da002c015804d0082037c04e8f8d05aa3d0c88585f6813b01340058041013a012c057812b0e123dea057c05b015e4dec3f3875f0da217f2057c3531af9027602d8f8906a639ca020c05b009a012c03583530081013601880d1009a))) (q (q (ReplayFast.packedGroup 6 0x6c00c87cb02d9006e00c801b0732442c57c401d80362e0200cc01b170243e407380d316f6087c48c891d22d203ac5a8851b06d600645b6401b804e0a7c5bf915f21f2034c00d804f003a05445798adb21f2054457a93c9106e1f5c1e4835916862baa00ec01b053e457c00080690e2e2d0c26d84f7004e1c8c5bf90f901b2034c001801d076a2bd448a8af0803b2dbc6818b70803743e48af8074803305dc0074011804e0e5c00880070a12356a008c027074a0042009c48111f600e2008c02704f205b487c801116f6003c044821f0026039c32682c301c212045c0854522d2146c0899061024a20dc31a80b500be0204867876b09160bfa009c0e70c9a087c427916f171500468da8026801f43e45b0831917fe004c60c800f00260044610400f801e0f7c5b0400f8026003c0618745156600645b08c350cc22fda00cc21b090202ea009c0110032006c0098ab48037086c0088019016e120411b8b61279220ec00d8389042a2fe200dc0110032442c58c800d82a20e1c0064019803615ec5b08019070e457c00e8151001a0e24003809d030500760038b0080331d345b0919d0032006e3a1821b16c200841ef915f054a006c0638a7b0d561204082804f155a13ac41b87d7003a2d0c553401d876a461200dcb6122be0f7c61a86310436006c05e85b5161d006e5b08c3502a22fcc0b9803b0051004610d8b61046e004400d80c3090209e4559910b06fe0e245fb817305fa04140378c1524c620ec41b87cf0fae22845fd8c970642483427b8c128037004413c8011017612040138a1916c2442c1c48bf28033001c547401182da15145b0801121de468c5f2883920ee1a9c5d48bfb074a2acc0df80ad182a014c0e84013874a2d82008c6a70185003e8af8b16801b00041b240098856005c4a240059282019a000c0890022059c0068597001a016c0018001000e0014025800b0e1a004c060859303da21743f68048800b003c00680550832001400c800922162ae2004c00d00aa050407a84d30022001c0d281ab0272002429381d7045a008411d4019a1f2022a002c419001e003402d80030002004405c800700161c3400c8005041200946d38dad1ade12f401f82550036221a002c011001610640078001000e00147d88f7f1f3a3ebc25e937b0d86006e3f5859910c24122002c00b00020034001805b001e1064008870d003219a433584790172001c00d8d091f0e38147be8f85035a0dc425e937b0d8610ec27387e50fde1874310875b10361df412e8f3f25e2202c05884590f5a001200dc0610002176c386801b06f221ea00dc00100c2176c386800d00b6002c0038d0d1c123e8c019801b109a214c428875b0ee2216c978927d010201fc322908101c605d40ca859b01d9006e11580008033001c2c9885d10b21fb43af804925763e72007c01102ce43e400680770022000c05c804d084a0b8c1bf81b1029e00b4013850709ee1c5c63a8c7b24d631a2006c003001a000405c80070546039c009804b001e10941a883e2801f02e400682a31b123aec00080e70026012c21284191d7e3b042ed86d110f5003600080110172001c0a7837f007a002c3018ec719de4554001804d1b12109420c8ebf1d82011403184c70d86176c03087e50fde1f9c4b385990c3a187c30d875b0ee61d7c3358a8324fa1b1c3ea8461042e092c274823325c9000600180b9000e00340008ec9084a070a000c00d08f202e46d880111f923454003814f04b6016c2128e151f4e00cc00c837f00ee002c32a81711f8a0b8c1f8809712ce1a2c3f287eb0c3a186c40d8861266e1d04000867d0d62219493c849d0f92003c0f2835c803302e47c4800d084a3e9c02d84790016171c02487eb0fd2218442d801b03ce00647bb401b802202e47e48d15000e12ec2698fc510f21a2c99b889d0c3a186c09640198172006a006c0b9009a0034050801880370ce4062401980b638541d5800b009600647d3400d81720032008c0b90022161c00f40118172001c00580310006016c008804d0096006c00985bd003a01243f387e90ebe216c2e8401d805e0074704402f800600bc00e8da6805f004c017401b8062016c008804b000602e4026800b1c2a0eac00c801d1f4d006602d8e15000636c400385c701dd004626e80312246016c001800b0172001c0088fa71c2a171c02480371f6e02ac01684c11f89004626e803122461c340f3805b0006002c20c80110116148c055846708d200240238da71c12006c7c680330fea02fc7a1817b144e00640fd8164808f00b4891870d0006002c02487e50eb6011c2608dac808f022c22c802d25e213047d740118e1a00c402d8003001613741ed801100a201243f280470eb636a49788faa80a33e7c6d38e091f3a187c04d836680230f6c38684dd0062079c02d80030016001c0288d0d1f3e369c7048f9d1eda187c019809b0bb6018422e845f04a2015c3ba885725fa4a1c84e86450212076433587050ac6144c35c88050eca00443cd813502661a4434782ba80af094403085db0eb61e74106927f0d123e8c27288cc80a31374018805b0006002c024804709ba079c7b883411f21012612a88411add011e005861f03ce016c00387e5006e380c70582510bb61a343ce40378fde1df401f81d48063002c05c80030062109409e8419006e3b047648d891d7e) (ReplayFast.packedGroup 4 0x960048bd0804300245db401f80122fa200ec009153d005e00481f280172f1c004c001002e002c0448008802f002c00780158112005a007c00100b9002e000800b011222fa005c00b002a0084044823d225e0ea4032802b12ca31fc01285af0669002e00580150f96457c82c872b0e4e08f43ab8279005e003c015820125f2081a007c0210052457c17a811d019e0a2c00781c9024e080c00f90bf25ed0056044801d071200fc00e800b07260e541d4802b002a00e4034401d80160ea43dd801d0a160a7c4e6802c803b00745c4800b807a00ac0058965047a08040108093007600dc2d7814701120192005c089001646d400c8389007f1d345a185190d2e019200ed1b50031002e044803d0006013420c801d00560ffc00585030976142401d8019002203941c482870caa0054062806515a23c540d08e071f1a095c85a804900c209340f18f95026e1f9201dc503007a00ec1438033011d00760018089003900f617a8089013d00ee2848018807322ec35388b90d5607ba008c2f70021001617b8004806f0bdc054400f855e003a019d211001d00c64cb800e805f09fc00740298566003a00dc01b1c81009617b82c0803f03ec007401d884a013200dc00104b6017200bc42b11c6005a00cc01d0032006c184838d19f6141c3568aee8037)) (q (ReplayFast.packedGroup 3 0x2114029803d00821a9c0068007046e161441e905f106e1f5c029873d005a00a4012802b02e64f148f288a102fe00d40214005800e002c1ca80890e0a004400280448017001c000800b0062008411080390092014e00386a7070a00b2010c007003a00841c0836502a20126885803c8017003439e8013000e002a006c0070091002600f802f001a33dc01e4005809212040c6800900090106004804080a3002403840238012008a027c0090251012600480de808f002406440458012362a01fc0091ab500f60048b0080770024551403980122a4201bc00916bd00be0048bea805b0024550402b80122f02014c0091771) (q (ReplayFast.packedGroup 2 0x1204027915f007a2e2c41d87890112012c11b838906fe00040a8801b033610640288e690bfe3942004c007000a0e2418c8003005e007c3558023008d001600680070632000c00287450902004c0188c910075001600380090039000e003800100160dfc0448395071200140078003002a0144026803308f2) (ReplayFast.packedGroup 1 0x10f9000e005c0038003000200148da8036800b001c00083970e0a142401f4003874a000600c8027001a001c00280030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28283 : (runProg 6 (evenMask 217) (s28283,get4 s28283 0) p28283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h20 h26 h38 h58 h88 h94 h96 h100 h102 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28283 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R Z7719 u94 94),(R u1 Z3 1)⟩,⟨(R Z718 u94 94),(R (R (R Z4775 u20 20) u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1787 u36 36),(R (R Z5478 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2678,(R Z6944 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3869,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z966,Z4918,Z966,Z966⟩,⟨Z2050,Z5833,Z2050,Z2050⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7107 u94 94),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z354,Z4172,Z354,Z354⟩,⟨Z1154,(R (R Z5079 u38 38) u102 102),Z1154,Z1154⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6311,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3166 127),Z7275,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4506,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1397 26),(R (R (R Z5284 u20 20) u38 38) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2477 u44 44),(R Z6737 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3395,(R Z7504 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3703,(R Z7780 u118 118),(R u65 Z26 65)⟩,⟨(R u79 Z746 79),Z4795,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5508,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2707 49),(R Z6983 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3982 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1021 u88 88),Z4950,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2109,Z5955,Z2109,Z2109⟩,⟨(R u58 (R u26 Z2969 26) 58),(R Z7156 u118 118),(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨Z394,(R Z4224 u20 20),Z394,Z394⟩,⟨Z1235,Z5124,Z1235,Z1235⟩,⟨Z2329,Z6455,Z2329,Z2329⟩,⟨(R u63 Z3241 63),(R (R Z7318 u88 88) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4636,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1468,(R (R Z5318 u38 38) u102 102),Z1468,Z1468⟩,⟨(R u113 Z2526 113),(R Z6793 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7524 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z4837,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1891,(R (R Z5679 u38 38) u102 102),Z1891,Z1891⟩,⟨(R Z2776 u38 38),(R Z7039 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z4046,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1075,(R (R Z5022 u38 38) u102 102),Z1075,Z1075⟩,⟨(R u58 Z2144 58),(R Z6047 u88 88),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u127 Z3063 127),(R Z7206 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4279 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u58 (R u26 Z1295 26) 58),Z5177,(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2360,Z6575,Z2360,Z2360⟩,⟨(R u63 Z3269 63),(R (R Z7400 u88 88) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4718,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1518 26),Z5361,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2544 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3543,(R (R Z7550 u88 88) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z903,Z4888,Z903,Z903⟩,⟨Z2001,(R (R Z5802 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R Z7082 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4112,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1091,Z5053,Z1091,Z1091⟩,⟨Z2180,Z6135,Z2180,Z2180⟩,⟨(R u108 Z3117 108),(R Z7238 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z506 u90 90),Z4322,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1343,(R (R (R Z5213 u20 20) u38 38) u102 102),Z1343,Z1343⟩,⟨(R Z2396 u102 102),Z6663,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3324,Z7470,Z3324,Z3324⟩⟩,⟨⟨Z689,Z4747,Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5406,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6903 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,(R (R Z7641 u94 94) u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3684,Z7733,(R u1 Z7 1)⟩,⟨(R Z723 u94 94),(R Z4780 u20 20),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1797 100),Z5487,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2685 100),(R Z6949 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3880,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z999,(R (R (R Z4928 u20 20) u38 38) u102 102),Z999,Z999⟩,⟨(R Z2055 u36 36),Z5838,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2912,(R Z7121 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z364,Z4184,Z364,Z364⟩,⟨(R (R Z1176 u88 88) u95 95),Z5085,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6353 u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u58 Z3195 58),Z7287,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4592 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1425 96),(R Z5296 u20 20),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u108 Z2492 108),(R Z6750 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3434,(R Z7509 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R Z7828 u118 118),(R u65 Z30 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4804 u38 38) u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u100 Z1857 100),(R (R Z5621 u38 38) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2738 113),(R (R Z6990 u94 94) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3988,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1039,(R (R Z4957 u38 38) u102 102),Z1039,Z1039⟩,⟨Z2116,(R Z5987 u94 94),Z2116,Z2116⟩,⟨(R u58 (R u26 Z2980 26) 58),(R Z7170 u118 118),(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4242 u20 20),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1274,Z5134,Z1274,Z1274⟩,⟨Z2342,(R Z6507 u94 94),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z7346 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z603,Z4644,Z603,Z603⟩,⟨Z1490,Z5325,Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z6798 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3498,(R (R Z7529 u88 88) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4868 u38 38) u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1896 u38 38),Z5707,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z7044,Z2806,Z2806⟩⟩,⟨⟨Z284,Z4060,Z284,Z284⟩,⟨Z1079,(R (R Z5027 u38 38) u102 102),Z1079,Z1079⟩,⟨Z2154,Z6063,Z2154,Z2154⟩,⟨(R u58 Z3075 58),(R Z7212 u88 88),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨(R u65 Z450 65),Z4296,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1299 26),Z5191,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2369 u38 38),(R Z6595 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3292 127),(R Z7407 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4726,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5387 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6867 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R Z7561 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z913,Z4895,Z913,Z913⟩,⟨Z2007,(R (R Z5806 u38 38) u102 102),Z2007,Z2007⟩,⟨Z2860,(R Z7086 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z4118,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1095,(R Z5057 u20 20),Z1095,Z1095⟩,⟨Z2204,Z6155,Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R Z7242 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4424,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1366,(R Z5221 u20 20),Z1366,Z1366⟩,⟨Z2401,(R Z6703 u118 118),Z2401,Z2401⟩,⟨Z3328,(R Z7489 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z693,Z4752,Z693,Z693⟩,⟨(R (R Z1733 u36 36) u38 38),Z5413,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z6914,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3635,(R Z7685 u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7751,(R u1 Z18 1)⟩,⟨(R u15 Z731 15),Z4784,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1845 100),Z5493,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2691,(R Z6953 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u100 Z187 100),Z3884,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1006,Z4939,Z1006,Z1006⟩,⟨(R u100 Z2073 100),Z5852,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u49 Z2930 49),Z7131,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z372,(R Z4192 u20 20),Z372,Z372⟩,⟨Z1185,(R (R Z5093 u38 38) u102 102),Z1185,Z1185⟩,⟨(R u108 Z2291 108),(R Z6375 u88 88),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z7305 u118 118),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z576,(R (R Z4608 u38 38) u102 102),Z576,Z576⟩,⟨Z1429,(R Z5307 u20 20),Z1429,Z1429⟩,⟨(R u49 Z2509 49),Z6760,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3454,(R (R Z7514 u88 88) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3745,Z35,Z35⟩,⟨(R u15 Z762 15),Z4812,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5634,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2745 113),Z7006,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4016 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1052,Z4963,Z1052,Z1052⟩,⟨Z2130,Z6003,Z2130,Z2130⟩,⟨(R u63 Z3024 63),(R Z7188 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4252 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R (R Z5160 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,Z6535,Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7363,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4668,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5344,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),(R Z6803 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3506,(R Z7535 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4873 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z5794 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),(R Z7054 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z294,(R (R Z4086 u38 38) u102 102),Z294,Z294⟩,⟨Z1083,Z5038,Z1083,Z1083⟩,⟨(R u108 Z2164 108),Z6087,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u58 Z3086 58),Z7217,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u26 Z471 26),Z4300,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R (R (R Z5199 u20 20) u38 38) u102 102),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨(R Z2374 u38 38),Z6619,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7423 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4734 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5395,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2570 113),(R Z6881 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3577,(R Z7578 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z940 u20 20),Z4900,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2025,(R (R Z5811 u38 38) u102 102),Z2025,Z2025⟩,⟨Z2874,(R Z7091 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z335 79),Z4126,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5067 u20 20),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2219 108),(R Z6179 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3151 127),Z7251,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4458,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1376,(R Z5254 u20 20),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6720 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R Z7493 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z697,Z4761,Z697,Z697⟩,⟨(R Z1737 u38 38),Z5417,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,Z6923,Z2647,Z2647⟩,⟨Z3642,(R (R Z7695 u94 94) u118 118),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7764 u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z741 15),Z4791,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5504,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2700,(R Z6969 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3976,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1016,Z4945,Z1016,Z1016⟩,⟨Z2096,Z5869,Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R Z7143 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,(R (R (R Z4217 u20 20) u38 38) u102 102),Z380,Z380⟩,⟨(R (R Z1203 u20 20) u32 32),Z5101,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2315,(R (R Z6393 u88 88) u118 118),Z2315,Z2315⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),(R Z7311 u88 88),(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4612 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1444 u90 90),(R Z5311 u20 20),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2518 49),(R Z6779 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R (R Z7519 u88 88) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4832,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1867 100),(R (R Z5673 u38 38) u102 102),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2762,Z7019,Z2762,Z2762⟩⟩,⟨⟨(R Z269 u38 38),Z4038,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1070,Z4988,Z1070,Z1070⟩,⟨Z2135,(R Z6023 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z7202 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4266,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1289 26),(R (R Z5164 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2352,Z6555,Z2352,Z2352⟩,⟨Z3264,Z7380,Z3264,Z3264⟩⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨Z1508,Z5350,Z1508,Z1508⟩,⟨(R u113 Z2540 113),(R Z6830 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3524,(R (R Z7544 u88 88) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R Z5798 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z7068 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4098,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1087,Z5042,Z1087,Z1087⟩,⟨Z2171,(R Z6113 u88 88),Z2171,Z2171⟩,⟨(R u108 Z3107 108),(R Z7225 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u26 Z478 26),Z4308,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z5204 u20 20),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2386,Z6643,Z2386,Z2386⟩,⟨Z3317,(R Z7440 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z671,(R (R Z4742 u38 38) u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5399,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),Z6891,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3591,Z7593,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z949,Z4905,Z949,Z949⟩,⟨Z2030,(R (R Z5815 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2880,(R Z7096 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1130,(R Z5071 u20 20),Z1130,Z1130⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6207,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3162 127),Z7261,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4468,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1390 u95 95),(R (R (R Z5280 u20 20) u38 38) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6729 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,(R (R Z7499 u88 88) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z708,Z4766,Z708,Z708⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨(R (R Z2670 u20 20) u36 36),Z6934,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3649,(R (R Z7710 u94 94) u118 118),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R Z7727 u94 94),(R u1 Z4 1)⟩,⟨(R Z720 u94 94),(R Z4776 u20 20),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1788 u36 36),(R (R Z5479 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2679 100),(R Z6946 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3873,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z967,Z4919,Z967,Z967⟩,⟨(R (R Z2051 u36 36) u38 38),Z5834,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7118 u94 94),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z356,Z4176,Z356,Z356⟩,⟨Z1167,Z5080,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6319,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3175,(R Z7276 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z4508,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1398 26),(R Z5288 u20 20),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2478,Z6738,Z2478,Z2478⟩,⟨Z3399,(R Z7505 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3706,Z7799,(R u65 Z27 65)⟩,⟨(R u79 Z747 79),Z4797,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1854 100),(R (R Z5589 u38 38) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2717 49),(R Z6984 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3983 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1022 u88 88),Z4951,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2110,Z5959,Z2110,Z2110⟩,⟨(R u58 (R u26 Z2972 26) 58),Z7159,(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4232 u20 20),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1236 26),Z5126,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2330,(R Z6495 u94 94),Z2330,Z2330⟩,⟨(R u63 Z3242 63),(R Z7321 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z594,Z4637,Z594,Z594⟩,⟨Z1469,Z5320,Z1469,Z1469⟩,⟨(R u113 Z2527 113),(R Z6794 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,(R Z7525 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4845,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1892 u38 38),Z5698,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2777 u38 38),Z7040,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z275,Z4048,Z275,Z275⟩,⟨Z1076,(R (R Z5024 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2145,Z6051,Z2145,Z2145⟩,⟨Z3068,(R Z7207 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4280 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1296 26),Z5178,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2361,Z6579,Z2361,Z2361⟩,⟨(R u63 Z3270 63),(R Z7401 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4720,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u26 Z1519 26),(R (R Z5382 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2545 49),Z6842,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3547,(R Z7553 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z906,Z4891,Z906,Z906⟩,⟨Z2002,(R (R Z5803 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R Z7083 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4114,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1092,Z5054,Z1092,Z1092⟩,⟨(R Z2187 u122 122),Z6139,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3119 u122 122),(R Z7239 u94 94),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z507,Z4356,Z507,Z507⟩,⟨Z1362,(R Z5215 u20 20),Z1362,Z1362⟩,⟨Z2397,(R Z6667 u118 118),Z2397,Z2397⟩,⟨Z3325,Z7471,Z3325,Z3325⟩⟩,⟨⟨Z690,Z4749,Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5407,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6906 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3620,Z7669,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,Z7737,(R u1 Z8 1)⟩,⟨(R u15 Z726 15),(R Z4781 u20 20),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1798 100),Z5490,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2686,(R Z6950 u88 88),Z2686,Z2686⟩⟩,⟨⟨Z179,Z3881,Z179,Z179⟩,⟨Z1000,(R Z4934 u20 20),Z1000,Z1000⟩,⟨(R u100 Z2061 100),Z5843,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z7124 u94 94),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z365,Z4186,Z365,Z365⟩,⟨(R (R Z1177 u88 88) u95 95),Z5086,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6357 u88 88) u94 94),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u58 Z3196 58),(R Z7288 u118 118),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z562,(R (R Z4596 u38 38) u102 102),Z562,Z562⟩,⟨(R u96 Z1426 96),(R Z5297 u20 20),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 Z2493 108),Z6751,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3437,(R (R Z7510 u88 88) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7830 u118 118),(R u65 Z31 65)⟩,⟨Z758,Z4806,Z758,Z758⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5622 u38 38) u102 102),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2739 113),Z6997,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3998,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1046,Z4959,Z1046,Z1046⟩,⟨Z2121,Z5991,Z2121,Z2121⟩,⟨(R u58 (R u26 Z2981 26) 58),(R Z7174 u88 88),(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4244 u20 20),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1277,Z5136,Z1277,Z1277⟩,⟨Z2343,(R Z6511 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z7349 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4648,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5326,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2531 113),(R Z6799 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3500,(R Z7531 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4869 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R (R Z5789 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z7046,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z285,Z4072,Z285,Z285⟩,⟨Z1080,(R (R Z5028 u38 38) u102 102),Z1080,Z1080⟩,⟨(R u58 Z2155 58),Z6067,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3080,(R (R Z7213 u88 88) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z452 65),Z4297,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1300 26),Z5192,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2371,Z6603,Z2371,Z2371⟩,⟨(R u127 Z3293 127),(R Z7408 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4728,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5388 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6870,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3572,(R (R Z7562 u88 88) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z914 u90 90),Z4897,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2015,(R (R Z5807 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2870,(R Z7087 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z328 79),Z4119,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1096,(R Z5061 u20 20),Z1096,Z1096⟩,⟨(R Z2212 u44 44),Z6159,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3138 63),(R Z7244 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z511 u90 90),(R (R Z4436 u38 38) u102 102),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1369,(R (R (R Z5238 u20 20) u38 38) u102 102),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6713,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,(R (R Z7490 u88 88) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z694,Z4755,Z694,Z694⟩,⟨(R (R Z1734 u36 36) u38 38),Z5414,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),(R Z6915 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3637,(R Z7690 u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7752 u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z4786,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5497,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2692 100),(R Z6955 u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z188,Z3885,Z188,Z188⟩,⟨Z1010,Z4940,Z1010,Z1010⟩,⟨(R u100 Z2074 100),Z5853,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u49 Z2932 49),Z7133,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z375,(R Z4194 u20 20),Z375,Z375⟩,⟨Z1186,Z5098,Z1186,Z1186⟩,⟨Z2295,(R Z6387 u88 88),Z2295,Z2295⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7307 u88 88),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z579,(R (R Z4609 u38 38) u102 102),Z579,Z579⟩,⟨(R u96 Z1437 96),(R Z5308 u20 20),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u49 Z2510 49),(R Z6762 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R (R Z7515 u88 88) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R (R Z4829 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5649,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2750 u118 118),(R Z7007 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z247,Z4018,Z247,Z247⟩,⟨Z1053,Z4964,Z1053,Z1053⟩,⟨Z2131,Z6007,Z2131,Z2131⟩,⟨(R u63 Z3025 63),(R Z7191 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4254,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1285 u90 90),(R (R Z5161 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,Z6539,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7366,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4672,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u26 Z1505 26),Z5345,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2537 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,(R (R Z7537 u88 88) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4874 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z5795 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R Z7057 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4087 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1084,Z5039,Z1084,Z1084⟩,⟨(R u108 Z2166 108),Z6091,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3096 u44 44),Z7218,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z472,Z4302,Z472,Z472⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z5200 u20 20),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2377,(R Z6623 u118 118),Z2377,Z2377⟩,⟨(R u127 Z3298 127),(R Z7434 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4735,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5396,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2571 113),Z6884,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3578,(R Z7581 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z941 u20 20),Z4901,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2027,(R (R Z5812 u38 38) u102 102),Z2027,Z2027⟩,⟨Z2875,(R Z7092 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z340 79),Z4130,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5068 u20 20),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2241,Z6195,Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z7253,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4460,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6721,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,(R Z7494 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z702,Z4763,Z702,Z702⟩,⟨(R u100 Z1752 100),(R (R Z5434 u38 38) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2652,Z6929,Z2652,Z2652⟩,⟨Z3644,(R Z7701 u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R Z7766 u118 118),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),Z4792,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1850 100),Z5505,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2701 49),(R Z6971 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3978,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1017 u88 88),Z4946,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2104,Z5870,Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z7150 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z383,(R (R (R Z4218 u20 20) u38 38) u102 102),Z383,Z383⟩,⟨(R Z1205 u20 20),Z5115,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2319,(R (R Z6395 u88 88) u118 118),Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z7313 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4616 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,(R Z5312 u20 20),Z1447,Z1447⟩,⟨(R u49 Z2520 49),(R Z6782 u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3465,(R (R (R Z7520 u88 88) u94 94) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4834,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R (R Z5676 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2768,(R Z7020 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R Z270 u38 38),Z4040,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1071,Z4990,Z1071,Z1071⟩,⟨Z2136,Z6031,Z2136,Z2136⟩,⟨(R u127 Z3051 127),(R Z7203 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4268,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1290 26),Z5174,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2354,Z6559,Z2354,Z2354⟩,⟨(R u63 Z3265 63),(R Z7381 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4696,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1509,Z5351,Z1509,Z1509⟩,⟨Z2541,(R Z6832 u94 94),Z2541,Z2541⟩,⟨Z3536,(R Z7546 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨Z864,Z4880,Z864,Z864⟩,⟨Z1978,(R (R Z5799 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z7071 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4100,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1088,Z5044,Z1088,Z1088⟩,⟨(R u108 Z2173 108),(R Z6115 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3114 108),(R Z7227 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z492,Z4310,Z492,Z492⟩,⟨(R u58 (R u26 Z1308 26) 58),(R Z5205 u20 20),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2390,(R Z6645 u118 118),Z2390,Z2390⟩,⟨Z3318,(R Z7441 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z679,Z4743,Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5400,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6894,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,Z7601,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z146,Z3863,Z146,Z146⟩,⟨Z950,Z4906,Z950,Z950⟩,⟨Z2038,(R (R Z5816 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2883,Z7098,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4154 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1132,(R Z5072 u20 20),Z1132,Z1132⟩,⟨(R u108 Z2274 108),Z6211,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3163 127),(R Z7263 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4480 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1392 u95 95),(R (R (R Z5281 u20 20) u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2454,Z6731,Z2454,Z2454⟩,⟨Z3378,(R (R Z7501 u88 88) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z710,Z4767,Z710,Z710⟩,⟨Z1782,Z5452,Z1782,Z1782⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6935 u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3651,(R Z7714 u94 94),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R (R Z7728 u94 94) u118 118),(R u1 Z5 1)⟩,⟨(R Z721 u94 94),(R Z4777 u20 20),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1789 u36 36),(R (R Z5480 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2683 100),(R Z6947 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z173,Z3874,Z173,Z173⟩,⟨Z969,Z4920,Z969,Z969⟩,⟨(R (R Z2052 u36 36) u38 38),Z5835,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2910 u88 88),(R Z7119 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z359,Z4178,Z359,Z359⟩,⟨Z1168,Z5081,Z1168,Z1168⟩,⟨(R u108 Z2280 108),Z6339,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3177,Z7279,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4510,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,(R Z5289 u20 20),Z1404,Z1404⟩,⟨(R Z2479 u44 44),Z6744,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3432,(R Z7506 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z7800,(R u65 Z28 65)⟩,⟨(R u79 Z748 79),Z4798,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5618 u38 38) u102 102),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u49 Z2718 49),(R Z6985 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3984 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,Z4953,Z1023,Z1023⟩,⟨Z2113,Z5963,Z2113,Z2113⟩,⟨(R u58 Z2977 58),Z7167,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z401,(R Z4236 u20 20),Z401,Z401⟩,⟨(R u26 Z1239 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2338,(R Z6499 u94 94),Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R Z7343 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4638,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,Z5321,Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R Z7527 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4846,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1893 u38 38),Z5700,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2778 u38 38),(R Z7042 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z276,Z4052,Z276,Z276⟩,⟨Z1077,(R (R Z5025 u38 38) u102 102),Z1077,Z1077⟩,⟨(R u58 Z2146 58),Z6055,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3071,(R Z7208 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4284,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u58 (R u26 Z1297 26) 58),Z5189,(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2364,Z6587,Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z7402 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4722,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,(R (R Z5383 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6844,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3550,(R Z7554 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z911 u90 90),Z4893,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2004,(R (R Z5804 u38 38) u102 102),Z2004,Z2004⟩,⟨Z2855,(R (R Z7084 u88 88) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z315 15),Z4116,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1093,Z5055,Z1093,Z1093⟩,⟨Z2189,Z6143,Z2189,Z2189⟩,⟨Z3124,(R Z7240 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R Z508 u90 90),Z4366,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1363,(R Z5219 u20 20),Z1363,Z1363⟩,⟨(R Z2398 u102 102),Z6691,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3326,(R Z7472 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z691,Z4750,Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5410,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6907,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3632,Z7670,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,Z7738,(R u1 Z9 1)⟩,⟨(R u15 Z727 15),(R Z4782 u20 20),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,Z5491,Z1808,Z1808⟩,⟨(R u100 Z2689 100),(R Z6951 u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3882,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1004,(R Z4936 u20 20),Z1004,Z1004⟩,⟨(R u100 Z2062 100),Z5848,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z7125 u94 94),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z366,Z4188,Z366,Z366⟩,⟨(R (R Z1179 u88 88) u95 95),Z5087,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6361 u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3201,(R Z7290 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z565,(R (R Z4600 u38 38) u102 102),Z565,Z565⟩,⟨(R u96 Z1427 96),(R Z5300 u20 20),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2494,(R Z6753 u94 94),Z2494,Z2494⟩,⟨Z3451,(R (R Z7512 u88 88) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z759 15),Z4809,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5623 u38 38) u102 102),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2743 113),Z6998,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4000,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1048,Z4961,Z1048,Z1048⟩,⟨Z2122,Z5995,Z2122,Z2122⟩,⟨(R u58 (R u26 Z2984 26) 58),(R Z7177 u94 94),(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨Z406,(R Z4248 u20 20),Z406,Z406⟩,⟨Z1280,(R (R Z5157 u38 38) u102 102),Z1280,Z1280⟩,⟨Z2344,(R Z6519 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z605,Z4658,Z605,Z605⟩,⟨(R (R Z1495 u94 94) u95 95),Z5340,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),(R Z6800 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3501,(R Z7532 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4871 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R (R Z5792 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z7050,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z287,Z4076,Z287,Z287⟩,⟨Z1081,Z5033,Z1081,Z1081⟩,⟨(R u58 Z2156 58),Z6071,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u58 Z3082 58),Z7215,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨Z455,Z4298,Z455,Z455⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z5193 u20 20),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R Z2372 u38 38),Z6607,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7409 u88 88) u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4730,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R (R Z5389 u38 38) u102 102),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6878,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3574,(R (R Z7564 u88 88) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z915 u90 90),Z4898,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2016,(R (R Z5808 u38 38) u102 102),Z2016,Z2016⟩,⟨Z2871,(R Z7088 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z331 79),Z4120,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1108,(R (R (R Z5064 u20 20) u38 38) u102 102),Z1108,Z1108⟩,⟨(R Z2214 u44 44),(R Z6163 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7245 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4440,Z512,Z512⟩,⟨Z1370,(R (R (R Z5249 u20 20) u38 38) u102 102),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6714,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z7491 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z695,(R (R Z4759 u38 38) u102 102),Z695,Z695⟩,⟨(R (R Z1735 u36 36) u38 38),Z5415,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),(R Z6918 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3639,(R Z7693 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7755,(R u65 Z20 65)⟩,⟨(R u15 Z735 15),Z4787,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1847 100),Z5501,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2693 100),(R Z6956 u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1011,(R (R Z4943 u38 38) u102 102),Z1011,Z1011⟩,⟨(R Z2080 u102 102),Z5855,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2952 113),Z7134,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z377,(R Z4204 u20 20),Z377,Z377⟩,⟨Z1192,Z5099,Z1192,Z1192⟩,⟨Z2300,(R Z6389 u88 88),Z2300,Z2300⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7309 u88 88) u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z582,(R (R Z4610 u38 38) u102 102),Z582,Z582⟩,⟨(R u96 Z1438 96),(R Z5309 u20 20),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2514 49),(R Z6765 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R (R Z7516 u88 88) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),Z4830,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1863 100),Z5650,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2755,Z7013,Z2755,Z2755⟩⟩,⟨⟨Z258,Z4020,Z258,Z258⟩,⟨Z1057,Z4965,Z1057,Z1057⟩,⟨Z2133,Z6015,Z2133,Z2133⟩,⟨(R u63 Z3031 63),Z7195,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4262,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1286 u90 90),(R (R Z5162 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2349,Z6543,Z2349,Z2349⟩,⟨(R u127 Z3260 127),(R Z7368 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4680,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u26 Z1506 26),Z5346,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2538 113),Z6814,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3519,(R Z7542 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4875 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R (R Z5796 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),Z7058,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4088 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1085,Z5040,Z1085,Z1085⟩,⟨Z2167,(R Z6095 u118 118),Z2167,Z2167⟩,⟨(R u108 Z3105 108),Z7220,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u26 Z473 26),Z4304,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1305 26),(R Z5201 u20 20),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2380,Z6631,Z2380,Z2380⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7435 u94 94),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4736,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5397,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2577 113),(R Z6887 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3579,(R Z7584 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z943,Z4902,Z943,Z943⟩,⟨Z2028,(R (R Z5813 u38 38) u102 102),Z2028,Z2028⟩,⟨Z2877,(R (R Z7093 u88 88) u118 118),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z341 79),Z4138,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5069 u20 20),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2269 108),Z6199,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3153 127),Z7254,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4464,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1388 u95 95),(R (R (R Z5278 u20 20) u38 38) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6727,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,(R Z7497 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z704,Z4764,Z704,Z704⟩,⟨(R u100 Z1753 100),Z5436,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2668 u36 36),(R Z6930 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3645,(R (R Z7703 u94 94) u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,Z7778,(R u65 Z24 65)⟩,⟨(R u79 Z743 79),Z4793,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1851 100),Z5506,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2705 49),(R Z6980 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3980,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1018 u88 88),Z4947,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2107,Z5871,Z2107,Z2107⟩,⟨(R u113 Z2958 113),Z7154,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,(R (R (R Z4219 u20 20) u38 38) u102 102),Z390,Z390⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5118 u38 38) u102 102),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2326,Z6411,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z7316 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4620 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1452,Z5314,Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6790,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R Z7522 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4835,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1885,(R (R Z5677 u38 38) u102 102),Z1885,Z1885⟩,⟨(R Z2774 u38 38),(R Z7032 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z271 u38 38),Z4042,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1072,(R (R Z4993 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2141,Z6035,Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R (R Z7204 u88 88) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4277 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u58 (R u26 Z1292 26) 58),Z5175,(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2355,(R Z6563 u118 118),Z2355,Z2355⟩,⟨(R u63 Z3266 63),(R Z7395 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4708,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R Z5354 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R Z6835 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R Z7548 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z887 u20 20),Z4881,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1989,(R (R Z5800 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z7072,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z4108,Z300,Z300⟩,⟨Z1089,Z5051,Z1089,Z1089⟩,⟨(R u108 Z2175 108),(R Z6127 u94 94),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3115,Z7231,Z3115,Z3115⟩⟩,⟨⟨Z498,Z4312,Z498,Z498⟩,⟨(R u26 Z1309 26),(R Z5206 u20 20),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2393,(R Z6647 u118 118),Z2393,Z2393⟩,⟨Z3319,(R (R Z7442 u94 94) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z685,Z4744,Z685,Z685⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5401,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6899 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3595,(R Z7630 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,⟨Z951,Z4909,Z951,Z951⟩,⟨Z2039,Z5819,Z2039,Z2039⟩,⟨Z2884,Z7103,Z2884,Z2884⟩⟩,⟨⟨Z349,(R (R Z4156 u38 38) u102 102),Z349,Z349⟩,⟨Z1135,Z5075,Z1135,Z1135⟩,⟨(R u108 Z2275 108),Z6219,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3164 127),(R Z7270 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4492,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1393 u95 95),(R (R (R Z5282 u20 20) u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2475 u44 44),(R Z6734 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3380,(R Z7502 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z712,(R Z4768 u20 20),Z712,Z712⟩,⟨Z1783,(R (R Z5473 u38 38) u102 102),Z1783,Z1783⟩,⟨(R (R Z2672 u20 20) u36 36),Z6939,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3661,(R Z7715 u94 94),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R (R Z7730 u94 94) u118 118),(R u1 Z6 1)⟩,⟨(R Z722 u94 94),(R Z4778 u20 20),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1796 100),Z5481,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2684,(R (R Z6948 u88 88) u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u100 Z174 100),Z3875,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z998,(R Z4921 u20 20),Z998,Z998⟩,⟨(R (R Z2053 u36 36) u38 38),Z5836,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7120 u94 94),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z363,Z4182,Z363,Z363⟩,⟨Z1171,Z5084,Z1171,Z1171⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6343 u118 118),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u58 Z3194 58),(R Z7281 u118 118),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z556 79),Z4512,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1410 26),(R Z5295 u20 20),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u108 Z2491 108),(R Z6746 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3433,(R Z7508 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,Z7827,(R u65 Z29 65)⟩,⟨(R u79 Z751 79),Z4800,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1856 100),(R (R Z5619 u38 38) u102 102),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2719 49),(R Z6989 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3986,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z4954,Z1025,Z1025⟩,⟨Z2115,(R Z5975 u88 88),Z2115,Z2115⟩,⟨(R u58 (R u26 Z2978 26) 58),(R Z7168 u118 118),(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4240 u20 20),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1273,Z5131,Z1273,Z1273⟩,⟨Z2339,(R Z6503 u94 94),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z7344 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4640,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1471,Z5323,Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R Z6796 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R Z7528 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z793 79),Z4848,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5704,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2779 u38 38),Z7043,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z281,Z4058,Z281,Z281⟩,⟨Z1078,(R (R Z5026 u38 38) u102 102),Z1078,Z1078⟩,⟨(R u58 Z2153 58),(R Z6059 u94 94),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z3073 58),(R Z7211 u88 88),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u65 Z449 65),Z4292,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z5190,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2367,Z6591,Z2367,Z2367⟩,⟨(R u127 Z3291 127),(R Z7404 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4724,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5386 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6865,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3551,(R (R Z7555 u88 88) u118 118),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z912 u90 90),Z4894,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2006,(R (R Z5805 u38 38) u102 102),Z2006,Z2006⟩,⟨Z2859,(R Z7085 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z4117,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1094,Z5056,Z1094,Z1094⟩,⟨Z2203,Z6147,Z2203,Z2203⟩,⟨(R u63 Z3127 63),(R Z7241 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z509 u90 90),Z4422,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1364,(R Z5220 u20 20),Z1364,Z1364⟩,⟨(R Z2400 u102 102),(R Z6695 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3327,(R Z7486 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z692,(R Z4751 u20 20),Z692,Z692⟩,⟨Z1712,Z5412,Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6910,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3633,(R Z7671 u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7750,(R u1 Z12 1)⟩,⟨(R u15 Z730 15),(R Z4783 u20 20),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z5492,Z1817,Z1817⟩,⟨(R u100 Z2690 100),(R Z6952 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u100 Z186 100),Z3883,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1005,Z4937,Z1005,Z1005⟩,⟨(R u100 Z2063 100),Z5851,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2927 49),(R (R Z7126 u94 94) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z369,(R Z4190 u20 20),Z369,Z369⟩,⟨(R (R Z1180 u88 88) u95 95),Z5089,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6363 u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7296 u94 94),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z567,(R (R Z4606 u38 38) u102 102),Z567,Z567⟩,⟨Z1428,(R Z5302 u20 20),Z1428,Z1428⟩,⟨Z2504,Z6754,Z2504,Z2504⟩,⟨Z3452,(R (R Z7513 u88 88) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),Z4811,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1860 100),(R (R Z5624 u38 38) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2744 113),(R Z6999 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4002,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1051,Z4962,Z1051,Z1051⟩,⟨Z2125,Z5999,Z2125,Z2125⟩,⟨(R u58 Z2986 58),(R Z7186 u118 118),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4249 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R (R Z5158 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,(R (R Z6527 u94 94) u118 118),Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z7359,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4660,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5343 u38 38) u102 102),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),(R Z6802 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3505,(R Z7533 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4872 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z5793 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2821 63),(R Z7051 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z290,(R (R Z4085 u38 38) u102 102),Z290,Z290⟩,⟨Z1082,Z5035,Z1082,Z1082⟩,⟨(R u108 Z2163 108),Z6079,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u58 Z3084 58),(R Z7216 u94 94),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨Z459,Z4299,Z459,Z459⟩,⟨(R u26 Z1302 26),(R Z5195 u20 20),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2373 u38 38),Z6615,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3295 127),(R Z7412 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4732,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5393,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2551 49),(R Z6879 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,(R Z7567 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z917,Z4899,Z917,Z917⟩,⟨Z2024,(R (R Z5810 u38 38) u102 102),Z2024,Z2024⟩,⟨Z2872,(R Z7089 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z334 79),(R Z4124 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5066 u20 20),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u108 Z2217 108),(R Z6177 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3149,(R (R Z7246 u94 94) u118 118),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z513 15),Z4448,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1375,(R Z5252 u20 20),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6717 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3353,(R Z7492 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z696,Z4760,Z696,Z696⟩,⟨(R Z1736 u36 36),Z5416,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,(R Z6921 u94 94),Z2645,Z2645⟩,⟨Z3641,(R Z7694 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7763,(R u65 Z21 65)⟩,⟨(R u15 Z737 15),(R (R Z4790 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1848 100),Z5503,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2695,(R (R Z6957 u88 88) u118 118),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z199 1),Z3974,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1012,Z4944,Z1012,Z1012⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z7135 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z378,(R Z4208 u20 20),Z378,Z378⟩,⟨Z1198,Z5100,Z1198,Z1198⟩,⟨Z2305,(R Z6391 u88 88),Z2305,Z2305⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),(R Z7310 u88 88),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z586,(R (R Z4611 u38 38) u102 102),Z586,Z586⟩,⟨(R u96 Z1439 96),(R Z5310 u20 20),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2515 49),(R Z6768 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R (R Z7518 u88 88) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4831,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5651,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2757,Z7018,Z2757,Z2757⟩⟩,⟨⟨Z261,Z4036,Z261,Z261⟩,⟨Z1058,(R (R Z4982 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2134,Z6019,Z2134,Z2134⟩,⟨(R u63 Z3037 63),(R Z7200 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4264,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1287,(R (R Z5163 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2351,Z6547,Z2351,Z2351⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7379,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z612,Z4688,Z612,Z612⟩,⟨(R u26 Z1507 26),Z5348,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2539 113),(R Z6829 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3521,(R Z7543 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4876,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R (R Z5797 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R Z7066 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4092,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1086,Z5041,Z1086,Z1086⟩,⟨Z2169,Z6103,Z2169,Z2169⟩,⟨Z3106,Z7224,Z3106,Z3106⟩⟩,⟨⟨(R u26 Z475 26),Z4306,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z5202 u20 20),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2381,Z6639,Z2381,Z2381⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7436 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4738,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5398,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2593 u118 118) u122 122),(R Z6890 u94 94),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,⟨Z3589,(R (R Z7586 u94 94) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨Z948,Z4903,Z948,Z948⟩,⟨Z2029,(R (R Z5814 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2878,Z7095,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1129,(R Z5070 u20 20),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6203,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7255 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4466,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1389 u95 95),(R (R (R Z5279 u20 20) u38 38) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6728,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3373,(R Z7498 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z706,Z4765,Z706,Z706⟩,⟨(R Z1763 u102 102),Z5441,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2669 u20 20),(R Z6932 u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3647,(R Z7708 u94 94),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,Z7779,(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z4794,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5507,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2706 49),(R Z6982 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3981 u20 20),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1019 u88 88),Z4948,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2108,Z5872,Z2108,Z2108⟩,⟨(R Z2961 u122 122),Z7155,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z392,(R (R (R Z4220 u20 20) u38 38) u102 102),Z392,Z392⟩,⟨(R (R Z1208 u20 20) u32 32),Z5120,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2327,Z6423,Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R Z7317 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4628,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1466,Z5315,Z1466,Z1466⟩,⟨(R u113 Z2525 113),(R Z6791 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R Z7523 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z4836,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1886,(R (R Z5678 u38 38) u102 102),Z1886,Z1886⟩,⟨Z2775,(R Z7034 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R Z272 u38 38),Z4044,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1074,(R (R Z5021 u38 38) u102 102),Z1074,Z1074⟩,⟨(R u58 Z2142 58),Z6043,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u127 Z3057 127),(R Z7205 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4278 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1294 26),Z5176,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2358,Z6571,Z2358,Z2358⟩,⟨(R u63 Z3267 63),(R Z7399 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4716,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1517 26),Z5359,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6836 u94 94),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3542,(R Z7549 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z902,Z4886,Z902,Z902⟩,⟨Z1990,(R (R Z5801 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u127 Z2849 127),(R Z7080 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4110,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1090,Z5052,Z1090,Z1090⟩,⟨(R u108 Z2177 108),Z6131,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3116 108),(R Z7236 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z503,Z4318,Z503,Z503⟩,⟨Z1341,(R Z5207 u20 20),Z1341,Z1341⟩,⟨(R Z2395 u102 102),Z6659,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3320,(R Z7451 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z688,Z4745,Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5402,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6902,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,(R Z7636 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3868,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z960,(R (R Z4912 u38 38) u102 102),Z960,Z960⟩,⟨Z2040,Z5828,Z2040,Z2040⟩,⟨(R (R Z2907 u88 88) u118 118),Z7104,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,⟨Z1153,Z5076,Z1153,Z1153⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6227 u118 118),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3165 127),Z7274,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4496,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1394,(R (R (R Z5283 u20 20) u38 38) u102 102),Z1394,Z1394⟩,⟨(R Z2476 u44 44),Z6735,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3394,(R Z7503 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z715,(R Z4769 u20 20),Z715,Z715⟩,⟨(R Z1786 u36 36),(R (R Z5477 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6943,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3663,(R (R Z7716 u94 94) u118 118),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28283 ok28283)
