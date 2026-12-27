import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s24239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (node (lf 56628540137479) (lf 6862972507520915324956) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071970524325265550) (lf 15839256684) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679251) (lf 801734196187250730) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731907717) (lf 89619862028304) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 9150566937645734903848) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885015) (lf 7231862342004387381256) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315284712) (lf 129756868477016) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731932296) (lf 864791194952532022) (lf 9731932296) (lf 9731932296)) (node (lf 66524816023593) (lf 8855301946572114755638) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 7748542346939895201862) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 1135039060579942512) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 990866691188293640) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 11006312484) (lf 16040943819) (lf 16040943819)) (lf 3359023))) (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 9150449837458353291292) (lf 57727112241189) (lf 57727112241189)) (node (lf 1089988771729391762) (lf 127550328922172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415253) (lf 655416) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7453250302387237781643) (lf 878304192388087836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 9150449846254446313516) (lf 96218744414351) (lf 96218744414351)) (node (lf 1126020317460381850) (lf 115457848393736) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846315707) (lf 129749620490296) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 963877535123947578) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 7896134310629814681664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 76971183144972) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 1099005860212703312) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 774698306382430224) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973254153) (lf 860277698713649172) (lf 5973254153) (lf 5973254153)) (node (lf 132507057873069) (lf 1062939679261130788) (lf 132507057873069) (lf 132507057873069)) (lf 3309881))) (node (node (node (lf 9463472261) (lf 3342709) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 774711500521963560) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972254741) (lf 990900776048754758) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 108864805060676) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246853) (lf 837761900606865448) (lf 10537246853) (lf 10537246853)) (node (lf 16308986035) (lf 8855256906177794457646) (lf 16308986035) (lf 16308986035)) (node (lf 778331) (lf 7969876220142187741192) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 972886377069330492) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691175943) (lf 1080971125838446656) (lf 3691175943) (lf 3691175943)) (node (lf 1581247) (lf 1117005965339295822) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927)) (lf 3522833)) (node (node (lf 86441664369572614215221262) (lf 8043645186436697161744) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772377291) (lf 909832139095752740) (lf 15772377291) (lf 15772377291)) (node (lf 7584211023) (lf 9002983975657512042532) (lf 7584211023) (lf 7584211023)) (lf 3227973))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695816810658) (lf 8855274917277769089064) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 135804250415315) (lf 1062968266563772504) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 134153707094086) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892968591) (lf 1135001675037114412) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 8855364992568851546158) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 8560280116893024223240) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 9002902928456405270596) (lf 1007727) (lf 1007727))) (node (node (lf 10067542152) (lf 131948912214051) (lf 10067542152) (lf 10067542152)) (node (lf 1614019) (lf 9298140915524447191126) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 1098959680724140052) (lf 132506789388457) (lf 132506789388457)) (lf 3522847)) (node (node (lf 1368227) (lf 6862945485923151052828) (lf 1368227) (lf 1368227)) (node (lf 129755929673868) (lf 12819251250) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129722695761) (lf 909818389160493094) (lf 62129722695761) (lf 62129722695761)) (lf 3457359)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 96218610196615) (lf 9150368772665060474908) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965201) (lf 105015306289202) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 11945836594) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885787659) (lf 981874338628845584) (lf 2885787659) (lf 2885787659)) (node (lf 95119165653132) (lf 783720898799976492) (lf 95119165653132) (lf 95119165653132)) (node (lf 104576584825608357357961290) (lf 8117306057544056471560) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410180968664) (lf 134155183489116) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 3422724115) (lf 963877534855512118) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 8043744286519220420662) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 118756651761676) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 990900775847329862) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 6862891436130552741904) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047012421) (lf 860277698176778252) (lf 7047012421) (lf 7047012421)) (node (lf 15772246187) (lf 11006509092) (lf 15772246187) (lf 15772246187)) (lf 3162419))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1080949679992766492) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327403610195) (lf 945863680263340100) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936103172250681444) (lf 15570108472) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 24740957921293) (lf 89620667334684) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 1080958476085788716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605853) (lf 129751499767816) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 1062964968028782648) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1243008891726479364) (lf 1116994973108994106) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 33539064438813) (lf 1116998268757901376) (lf 33539064438813) (lf 33539064438813)) (node (lf 15369543845) (lf 90169885884436) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 8560280160873489334360) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 7084333429808762830864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047094281) (lf 882786897200971796) (lf 7047094281) (lf 7047094281)) (node (lf 16175177957) (lf 7305793448880598712356) (lf 16175177957) (lf 16175177957)) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 9150359772062875484200) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045589) (lf 972888576562495562) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 118760409858116) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 1134999476013858856) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 837765193840148526) (lf 133603213598867) (lf 133603213598867)) (node (lf 17181671640) (lf 891787498379329544) (lf 17181671640) (lf 17181671640)) (node (lf 139104664527069) (lf 1062960569982206012) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237127) (lf 113260637093966) (lf 1237127) (lf 1237127)) (node (lf 1581121) (lf 9298122896727891165262) (lf 1581121) (lf 1581121)) (node (lf 8121032807) (lf 7305793440084505690132) (lf 8121032807) (lf 8121032807)) (lf 3293461)) (node (node (lf 1237135) (lf 927820693713305616) (lf 1237135) (lf 1237135)) (node (lf 14832722117) (lf 972867685841567780) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 765703200144965670) (lf 7449731119) (lf 7449731119)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 7896071247040891846696) (lf 1417261) (lf 1417261)) (node (lf 1108004270019068102) (lf 5460866824533992112136) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 113643749955258445950943320) (lf 14093533264) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143082815497) (lf 878307492130979886) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424633258007) (lf 1080959575597416494) (lf 65424633258007) (lf 65424633258007)) (node (lf 1876131) (lf 81373255860236) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 972885277557784644) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14496727176) (lf 138551552344148) (lf 14496727176) (lf 14496727176)) (node (lf 1613893) (lf 118760074371160) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 8560262109091584475156) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260709)) (node (node (lf 10773096719422698307588) (lf 9297915703657241051164) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 13154902084) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 8560199068592405823526) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3162451)))) (node (node (node (node (lf 1138821) (lf 3293533) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 9150404801462079504412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834460741651) (lf 115461539381304) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880243) (lf 118759201898546) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403029131) (lf 1135014318145765392) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 819749695819005996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510733439179) (lf 8117315064743311228936) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 118753161871416) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 1135014320695902262) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 9150449853951027707962) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 134149814779916) (lf 7852564549) (lf 7852564549)) (node (lf 2105597) (lf 9002956972751445442630) (lf 2105597) (lf 2105597))) (node (node (lf 51131384569877) (lf 6420223621556246741008) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436399625) (lf 891789698409218060) (lf 5436399625) (lf 5436399625)) (node (lf 68727060930605) (lf 127554355527716) (lf 68727060930605) (lf 68727060930605)) (lf 3309875))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 9150666010240467468316) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995624981) (lf 990899676537126980) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 13288128572) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 95117487743115) (lf 981874339434151964) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 8855419034664868462636) (lf 1466419) (lf 1466419)) (node (lf 12839492372788973043740) (lf 909801896486076424) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366109) (lf 1062977062656868408) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182981046450943836164) (lf 927848738507571264) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311917) (lf 9150548936441364922432) (lf 68723839311917) (lf 68723839311917)) (node (lf 6912794663) (lf 9932603412) (lf 6912794663) (lf 6912794663)) (lf 3178765)) (node (node (lf 270363) (lf 9150368766067990708240) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 972858889748545556) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 8707745998485074772004) (lf 16980484325) (lf 16980484325)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 9150368779262130241576) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726248130400632852) (lf 972892981051457618) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130775) (lf 134153572876356) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 864785697394393132) (lf 9731956875) (lf 9731956875)) (node (lf 16443138197) (lf 7600923345159537033262) (lf 16443138197) (lf 16443138197)) (node (lf 2097368) (lf 9002902895471056437256) (lf 2097368) (lf 2097368)) (node (lf 1153060609606910172) (lf 1044953867785797692) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429642899) (lf 981897979403911246) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 981902372551442516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 8560172037099036901396) (lf 66528037642281) (lf 66528037642281)) (lf 3440925)) (node (node (lf 2214830097) (lf 1080943082922999824) (lf 2214830097) (lf 2214830097)) (node (lf 14832722061) (lf 1062954526426628132) (lf 14832722061) (lf 14832722061)) (node (lf 16175194287) (lf 11140562982) (lf 16175194287) (lf 16175194287)) (lf 3490121))) (node (node (node (lf 7305658333200028598407) (lf 13086916643) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 9298023796645367906344) (lf 33538124898317) (lf 33538124898317)) (node (lf 1108003719927611542) (lf 7305541231908302716936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955257345633878072) (lf 15838576720) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10035389073414974177288) (lf 107214061338670) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 855784546461073558) (lf 9150566940944269787182) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892515) (lf 738667308729532428) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 8560235113882099269700) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 1117010368419266646) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 12818907144) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449384) (lf 9003056024455457079316) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3211559)) (node (node (lf 10773348923200854310916) (lf 7600833263271384809500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 61028197556239) (lf 655423) (lf 61028197556239) (lf 61028197556239)) (node (lf 141303419347177) (lf 11408998442) (lf 141303419347177) (lf 141303419347177)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 9150422815860589019164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222074355730) (lf 12818448444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 491576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 774704902311346204) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 8855274919476792344620) (lf 61026049810471) (lf 61026049810471)) (node (lf 1126020867820241098) (lf 107761266884616) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16980599019) (lf 1062958370958917688) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 927848738104918074) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 8043744288718243676218) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 1044912086343680012) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 1098989367538090058) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280084) (lf 8855193839290336739344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5973352517) (lf 972854491702034444) (lf 5973352517) (lf 5973352517)) (node (lf 13429788191944845590572) (lf 891802890870915108) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 92919873962120) (lf 6715389554328785485864) (lf 92919873962120) (lf 92919873962120)) (node (lf 51133264076869) (lf 1098986074036666436) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028069) (lf 14764703804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95117487743109) (lf 1134996726765027356) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550856883) (lf 9298276000423524368428) (lf 12550856883) (lf 12550856883)) (node (lf 16980353243) (lf 1098953083654209544) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 972885277557686332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286293) (lf 963877535526600768) (lf 1286293) (lf 1286293)) (node (lf 532543) (lf 9298276011418640646208) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 115458653700116) (lf 15638257831) (lf 15638257831)) (lf 3326221)) (node (node (lf 221207) (lf 9297996761853464100880) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 105014366765092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9298240007368016167084) (lf 8560181053094384680996) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506497))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 8855256902879259574312) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151174) (lf 1062964968028889170) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 118760544075846) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 981879287706239020) (lf 11745222795) (lf 11745222795)) (node (lf 16376021140) (lf 8855301942174068244526) (lf 16376021140) (lf 16376021140)) (node (lf 876647) (lf 1098953083654373384) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 7748524331441874059332) (lf 1056887) (lf 1056887))) (node (node (lf 10134659209) (lf 1135020368882270286) (lf 10134659209) (lf 10134659209)) (node (lf 565315) (lf 1117024657037197396) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 9002902902068126203924) (lf 136905372803303) (lf 136905372803303)) (lf 3359007)) (node (node (lf 319523) (lf 9298140877041540218896) (lf 319523) (lf 319523)) (node (lf 15906414733) (lf 105014769418282) (lf 15906414733) (lf 15906414733)) (node (lf 16040911023) (lf 127554489745446) (lf 16040911023) (lf 16040911023)) (lf 3293515))) (node (node (node (lf 2751602697) (lf 819744752043212816) (lf 2751602697) (lf 2751602697)) (node (lf 59927477723173) (lf 1116985074618368040) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120901719) (lf 7231790284410349322248) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283625) (lf 129756465823826) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 79724190736521) (lf 1135002774548742190) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 7084387493895012302902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 765688906493804556) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 9003002007648207601732) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 1117012567442522202) (lf 14698127515) (lf 14698127515)) (node (lf 127007486173319) (lf 891787499385962504) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 8707610890496253411364) (lf 7181262891) (lf 7181262891)) (lf 3244331)) (node (node (lf 15369347237) (lf 8855211860285916020764) (lf 15369347237) (lf 15369347237)) (node (lf 130855776895174) (lf 14497079384) (lf 130855776895174) (lf 130855776895174)) (node (lf 140753663541484) (lf 118758665027626) (lf 140753663541484) (lf 140753663541484)) (lf 3408215))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553314) (lf 7084333436405832597532) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7583965263) (lf 15838576735) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 93462515351594) (lf 7852679219) (lf 7852679219))) (node (node (lf 11342520453) (lf 107212048072720) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125925) (lf 9150666016837537234984) (lf 130303739125925) (lf 130303739125925)) (node (lf 2040025) (lf 7305649318299359805448) (lf 2040025) (lf 2040025)) (node (lf 1153058410315284696) (lf 134154915053656) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1204243) (lf 878307492667850806) (lf 1204243) (lf 1204243)) (node (lf 1405189058262908968) (lf 9298023804341949300790) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 7315726437) (lf 111060070252556) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 9002920943954426413126) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 1135043458626453624) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 1044909887320481800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 11006345252) (lf 16040943787) (lf 16040943787)) (lf 3408175))) (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 9298023790048298139676) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970752647314) (lf 891820484734795844) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867109) (lf 14093533240) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 8855364991469339918380) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 118756383326216) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 134148203872312) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 981886984287633466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026797) (lf 8855365002464456196160) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676901) (lf 7305793435686459179020) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 8560262143176444936274) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 8855211853688846254096) (lf 121506572230805) (lf 121506572230805)) (node (lf 7046995977) (lf 738671709124853780) (lf 7046995977) (lf 7046995977)) (node (lf 139104127639725) (lf 1098968476816965668) (lf 139104127639725) (lf 139104127639725)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 127554691563656) (lf 7895981175048344272936) (lf 127554691563656) (lf 127554691563656)) (node (lf 64327403610133) (lf 1044943972181205062) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 111063828348996) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 864783498371137576) (lf 11610988677) (lf 11610988677)) (node (lf 16308920467) (lf 9297978763947629002798) (lf 16308920467) (lf 16308920467)) (node (lf 778327) (lf 8117450172732132589576) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 1044943972181000252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838659591) (lf 1116999922857476160) (lf 5838659591) (lf 5838659591)) (node (lf 1564859) (lf 1135020364117213262) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959)) (lf 3178773)) (node (node (lf 1269911) (lf 8855301925681393827856) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 909817291058266148) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 9003056033251550101540) (lf 7584210991) (lf 7584210991)) (lf 3260741))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 9150422822457658785832) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311441748119) (lf 1098997069152944216) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 13556645962) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842263877932630150) (lf 1135014320024813612) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 9150512897748741242926) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 9003001974662858768392) (lf 1925349) (lf 1925349)) (node (lf 1007711) (lf 7748542345840383574084) (lf 1007711) (lf 1007711))) (node (node (lf 118757323341960) (lf 131948912214083) (lf 118757323341960) (lf 118757323341960)) (node (lf 1630403) (lf 9150666044325327929434) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 8117513229723985657876) (lf 136904835899561) (lf 136904835899561)) (lf 3178789)) (node (node (lf 1400995) (lf 7084306414808068325404) (lf 1400995) (lf 1400995)) (node (lf 129757137682572) (lf 1564728) (lf 129757137682572) (lf 129757137682572)) (node (lf 111225898279995991999184976) (lf 990883183661121574) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3490127)))) (node (node (node (node (lf 286739) (lf 3539291) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 9297942725255005323292) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513271052884099088) (lf 972875382422962226) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662547) (lf 11945869362) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033271307) (lf 981891930814890000) (lf 5033271307) (lf 5033271307)) (node (lf 129753983303844) (lf 9297942734051098345516) (lf 129753983303844) (lf 129753983303844)) (node (lf 104575551798932480008470554) (lf 8560027915313891016712) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 129757942218856) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 981884785264377910) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487963) (lf 9298276005921082507318) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852630117) (lf 120955675049996) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 1044943972181082182) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537319477269) (lf 7084252365015470014480) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294601) (lf 12818939916) (lf 4765294601) (lf 4765294601)) (node (lf 9224444023324234301610) (lf 115459727441956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195187))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 1116978477548601372) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933972369429) (lf 972885284470063172) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724936103172250681428) (lf 15838576696) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9887580933094851559428) (lf 107212853379100) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 1116987273641623596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718556701) (lf 134149546344456) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 1098993765584617528) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046450943836164) (lf 1135009371618508858) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570860077) (lf 1135012667535818816) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 738671708118220820) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 9003056061838852423768) (lf 3318163) (lf 3318163))) (node (node (lf 120956816408724) (lf 783705505637187600) (lf 120956816408724) (lf 120956816408724)) (node (lf 7047159817) (lf 891794096455729172) (lf 7047159817) (lf 7047159817)) (node (lf 16980517101) (lf 882795692287361060) (lf 16980517101) (lf 16980517101)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 9297933724652820332584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135043605) (lf 990902975072010314) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 120959433146436) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 783720904101576748) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 8043618181331607306286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1802456) (lf 7748524298456525225992) (lf 1802456) (lf 1802456)) (node (lf 9445872513900345131228) (lf 127550328799292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1499287) (lf 113262784577614) (lf 1499287) (lf 1499287)) (node (lf 11806208975238779568160) (lf 9150566958536455831630) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274537) (lf 882786896194338836) (lf 7047274537) (lf 7047274537)) (lf 3326229)) (node (node (lf 1564823) (lf 9150512881256066826256) (lf 1564823) (lf 1564823)) (node (lf 15906463941) (lf 990882084351082532) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 8707628905994274553894) (lf 16175194347) (lf 16175194347)) (lf 3375433))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898341) (lf 8043645199630836695080) (lf 33538124898341) (lf 33538124898341)) (node (lf 972895731106496662) (lf 6051162634893771505672) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 113643749955258445950812216) (lf 14496235600) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44531361882121) (lf 95663149137955) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 1116988373153251374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 666609716033650700) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 1044942872669454404) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 630578720997998600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 8560280123490093989908) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309861)) (node (node (lf 10773348923201055662114) (lf 6420241642551826022428) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535523139655) (lf 13154115652) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 8707773021182350671910) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3227987)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 7084387479601361141788) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020456222141603906) (lf 127556167467064) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 127555295051826) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476770955) (lf 756694358065217564) (lf 11476770955) (lf 11476770955)) (node (lf 129753983254668) (lf 8855256905078282829868) (lf 129753983254668) (lf 129753983254668)) (node (lf 138003542139091) (lf 93467615510536) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 127550328635448) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 864793393975787578) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 9298023806540972556346) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 801717703512834060) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 9002983994349209714758) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569869) (lf 6715371526736136437776) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047159879) (lf 909804096918732812) (lf 7047159879) (lf 7047159879)) (node (lf 13429788193594314408036) (lf 129753378816036) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326259))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 9298239962830412316700) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135158341) (lf 1044942878508122180) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 655420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940491) (lf 981891931620196380) (lf 9731940491) (lf 9731940491)) (node (lf 11289668611578869858322) (lf 9150566939844758159404) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810651) (lf 74772159889416) (lf 1810651) (lf 1810651)) (node (lf 68727329366077) (lf 1099005860212703288) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243039678521843716) (lf 105564055699520) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 68723839311901) (lf 8855419045659984740416) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 107762072190996) (lf 16040927463) (lf 16040927463)) (lf 3244301)) (node (node (lf 270359) (lf 9297942718657935556624) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 1044916484390510612) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127590573) (lf 9002893903664964468772) (lf 139104127590573) (lf 139104127590573)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431499) (lf 6863008542915004121128) (lf 102815948431499) (lf 102815948431499)) (node (lf 1761367) (lf 972892974609006674) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 111063962566726) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 878307491996762156) (lf 9731956871) (lf 9731956871)) (node (lf 16443023509) (lf 864786791604420654) (lf 16443023509) (lf 16443023509)) (node (lf 876645) (lf 9002920909869565952008) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 1098997064119550012) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282159239) (lf 981897981551394894) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 1080981565829988436) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161833) (lf 9002893894868871446548) (lf 7584161833) (lf 7584161833)) (lf 3473693)) (node (node (lf 4362346525) (lf 1116971880478834704) (lf 4362346525) (lf 4362346525)) (node (lf 15906463885) (lf 1062939679261450276) (lf 15906463885) (lf 15906463885)) (node (lf 16040943823) (lf 11140726822) (lf 16040943823) (lf 16040943823)) (lf 3162443))) (node (node (node (lf 1122313) (lf 734172510832263184) (lf 1122313) (lf 1122313)) (node (lf 59927477723179) (lf 927833887852838952) (lf 59927477723179) (lf 59927477723179)) (node (lf 1777753) (lf 8559919828922833928200) (lf 1777753) (lf 1777753)) (node (lf 136905775554793) (lf 16375513168) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035389081661512728588) (lf 981880387217866798) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1107989974220161190) (lf 9150666020136072118318) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990891) (lf 738667310071709708) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 9002956971651933814852) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 1135024764781297750) (lf 10537361555) (lf 10537361555)) (node (lf 5839118407) (lf 801715506838388744) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 91270471270436) (lf 1925227) (lf 1925227)) (lf 3260711)) (node (node (lf 11611218085) (lf 774704903452196892) (lf 11611218085) (lf 11611218085)) (node (lf 100949364644900102929432590) (lf 1564752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 107763548586026) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9297996768450533867548) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 118760074313788) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 13153894456) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 783715955829489692) (lf 11476885643) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 9150422824656682041388) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 990912328639266970) (lf 108860778528776) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980599003) (lf 1098987168514752568) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 102265520816186) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 9298239979323086733370) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241477) (lf 1098955282677432332) (lf 15638241477) (lf 15638241477)) (node (lf 2105585) (lf 1098993765584617552) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280076) (lf 9150341744470226436112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047094341) (lf 990868890211549196) (lf 7047094341) (lf 7047094341)) (node (lf 13429788193594314358828) (lf 945846087204667428) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178809))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (node (lf 127554691580068) (lf 6862963506918730334248) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327672078421) (lf 909835982755938374) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980582645) (lf 15570108476) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731940485) (lf 1135014318951071772) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 6863008546213539004462) (lf 12282388627) (lf 12282388627)) (node (lf 2072797) (lf 7305793433487435923464) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672658288700) (lf 1044942872669356092) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220741) (lf 981890282822516800) (lf 1220741) (lf 1220741)) (node (lf 516155) (lf 963883575726997582) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 118757188632596) (lf 16040911047) (lf 16040911047)) (lf 3375377)) (node (node (lf 221199) (lf 7600923328666862616592) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 882810541331480612) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 972867685371740196) (lf 1957999) (lf 1957999)) (lf 3522881))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 129205167055019) (lf 9150404808059149271080) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215151126) (lf 1098993770618060882) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 120959567364166) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 1080958479508570156) (lf 13892706443) (lf 13892706443)) (node (lf 134152365310100) (lf 9150449847353957941294) (lf 134152365310100) (lf 134152365310100)) (node (lf 942183) (lf 8117513223126915891208) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 7969885260326791331908) (lf 1056879) (lf 1056879))) (node (node (lf 14563860629) (lf 117653516222499) (lf 14563860629) (lf 14563860629)) (node (lf 581699) (lf 1135039055815114836) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 7748542319452104507412) (lf 132506789404841) (lf 132506789404841)) (lf 3440927)) (node (node (lf 352291) (lf 9150666003643397701648) (lf 352291) (lf 352291)) (node (lf 15906611341) (lf 882810541734133802) (lf 15906611341) (lf 15906611341)) (node (lf 16040714415) (lf 129753513033766) (lf 16040714415) (lf 16040714415)) (lf 3342667))) (node (node (node (lf 9740061023700435124228) (lf 837759150552727568) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 8855401018067335692328) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120901717) (lf 7748299118475156291592) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283609) (lf 134154512400466) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 79724123619464) (lf 1135002771931029550) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558569) (lf 8855274924974350483510) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 9395699724) (lf 1990819) (lf 1990819)) (node (lf 2023615) (lf 9003056050843736145988) (lf 2023615) (lf 2023615))) (node (node (lf 12550627475) (lf 1135026963804553306) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865442498) (lf 909801897895477256) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 93469494558756) (lf 16040960235) (lf 16040960235)) (lf 3309867)) (node (node (lf 8412490009117514285188) (lf 9150359765465805717532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 113813011087502) (lf 14496292952) (lf 113813011087502) (lf 113813011087502)) (node (lf 140753663541480) (lf 127554758180906) (lf 140753663541480) (lf 140753663541480)) (lf 3424599))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 783712102706954268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 16376127604) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 990885382684377130) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342585993) (lf 963859940119330832) (lf 11342585993) (lf 11342585993)) (node (lf 130303739125901) (lf 9298239969427482083368) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933528) (lf 127558113624156) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1543675923) (lf 927841589735833654) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058732695592) (lf 1080963973643927606) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 7852597349) (lf 9395896332) (lf 7852597349) (lf 7852597349)) (node (lf 8658067521) (lf 945864778902536262) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 6346382602065745772560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5436399685) (lf 1044909887320743944) (lf 5436399685) (lf 5436399685)) (node (lf 16846250187) (lf 107763145932836) (lf 16846250187) (lf 16846250187)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 927827290783072284) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 909834883244310596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 14496235576) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944059559947) (lf 878307490923020316) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 9150512896649229615148) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605909) (lf 120955406614536) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 990907372917112888) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 981891933633462330) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 963875879145603136) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 8560172032700990390284) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 9003002015344788996178) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 9150359758868735950864) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047159889) (lf 12819005460) (lf 7047159889) (lf 7047159889)) (node (lf 15906726061) (lf 90165322678308) (lf 15906726061) (lf 15906726061)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8043555127638289121320) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 1062958370959122502) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 13153992772) (lf 8121147495) (lf 8121147495))) (node (node (lf 11611119757) (lf 107213658685480) (lf 11611119757) (lf 11611119757)) (node (lf 102816619585683) (lf 7084387489496965791790) (lf 102816619585683) (lf 102816619585683)) (node (lf 778319) (lf 8560172030501967134728) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 1062958370958917692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 8043744299713359953998) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 990873288056438804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227925)) (node (node (lf 1269903) (lf 9150449830861283524624) (lf 1269903) (lf 1269903)) (node (lf 120410416439435) (lf 945860936114782244) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960527) (lf 9003074047650059616292) (lf 7449960527) (lf 7449960527)) (lf 3293509))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 8633913990596238000266) (lf 9297996775047603634216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804250415303) (lf 1044956066809110620) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305946681) (lf 120959835799626) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187857) (lf 837765199141748782) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 963865983540953134) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990885) (lf 9003074032256896827400) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 9002920942854914785348) (lf 974959) (lf 974959))) (node (node (lf 14496743572) (lf 131954482479188) (lf 14496743572) (lf 14496743572)) (node (lf 1663171) (lf 9298239996915272777818) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 8560235087493820203028) (lf 136905372803241) (lf 136905372803241)) (lf 3195173)) (node (node (lf 1466531) (lf 8855193845887406506012) (lf 1466531) (lf 1466531)) (node (lf 1062970471896088716) (lf 1564732) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242088) (lf 1062940778772791334) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539279)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 7084369465202851627036) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 12818284600) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 107764085456946) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 1116999919636250640) (lf 5033517067) (lf 5033517067)) (node (lf 1062944631225090188) (lf 6863008545114027376684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 104576584825608357357961242) (lf 9002749773083725561864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 134155988795496) (lf 8389615731) (lf 8389615731))) (node (node (lf 3422773267) (lf 981891933365026870) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 864793388674187322) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 127552744914956) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 1098987168514834502) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 702640712344371216) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973352519) (lf 105012756152332) (lf 5973352519) (lf 5973352519)) (node (lf 1941613) (lf 118758262374436) (lf 1941613) (lf 1941613)) (lf 3227955))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 1134992876326518812) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995625029) (lf 972885278027612228) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 16375513144) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9887652990688889487364) (lf 963859940924637212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 1135001672419541036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1567320846287716436) (lf 882780298319200264) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 68727732084845) (lf 1044956066809086008) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1243039678521843730) (lf 1135014320964337722) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 68723570860061) (lf 8043744292016778559552) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 93468420816916) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 9003056064037875679324) (lf 3211529) (lf 3211529))) (node (node (lf 120956816408716) (lf 7895990169053459496976) (lf 120956816408716) (lf 120956816408716)) (node (lf 12101532535098593296392) (lf 909808494965243924) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 139104396091565) (lf 7969876235535350530084) (lf 139104396091565) (lf 139104396091565)) (lf 3326269))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 7084333443002902364200) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102762974726248130400632900) (lf 1044946171204460618) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 127556503011396) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239495) (lf 819749701120606252) (lf 3154239495) (lf 3154239495)) (node (lf 12013838485) (lf 8855274920576303972398) (lf 12013838485) (lf 12013838485)) (node (lf 17181671640) (lf 7969885227341442498568) (lf 17181671640) (lf 17181671640)) (node (lf 1153060609606975724) (lf 129749620490300) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1761431) (lf 963883580894396494) (lf 1761431) (lf 1761431)) (node (lf 11806492703664705601592) (lf 9298140911126400680014) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121032805) (lf 7748515297854340235284) (lf 8121032805) (lf 8121032805)) (lf 3375389)) (node (node (lf 1564815) (lf 963849490866536464) (lf 1564815) (lf 1564815)) (node (lf 13624713357) (lf 1044940127917113380) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 97867675353126) (lf 16175194343) (lf 16175194343)) (lf 3424585))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 24741897609229) (lf 8855301938875533361192) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108004270019068054) (lf 76974940848136) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643491687329514818043960) (lf 14764703824) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10035172900632860393480) (lf 95668451049518) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 1135002771931168814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 6272631652368769122316) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 1098986069003206724) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 1080981569252753494) (lf 3959660571) (lf 3959660571)) (node (lf 15369543813) (lf 666607518017028104) (lf 15369543813) (lf 15369543813)) (node (lf 1117020816129425576) (lf 8707854076080038838292) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326245)) (node (node (lf 88255274378863047984037892) (lf 6715389547731715719196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028331806795) (lf 13289119814) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132188991568) (lf 8707854085975643488294) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3277139)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 837755298235498524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438002440724053245970) (lf 134153237332024) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 129754318340146) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 774704900767768604) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 9127264264) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 134148203708472) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 878307492936286266) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 1080966172667183162) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 891789696731381772) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 8560280150977884684358) (lf 17249018097) (lf 17249018097))) (node (node (lf 85835946946058649289785356) (lf 7084306408210998558736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5973270537) (lf 945860934504169484) (lf 5973270537) (lf 5973270537)) (node (lf 13429734148749317144620) (lf 134151425392676) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424567))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 9298275991627431346204) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734814781461) (lf 1044942872669577284) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 14093533244) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246859) (lf 1080953531236483100) (lf 10537246859) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 9150666019036560490540) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353243) (lf 990866690986704904) (lf 16980353243) (lf 16980353243)) (node (lf 68727329235005) (lf 891820483057057852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312403) (lf 107215269298240) (lf 10537312403) (lf 10537312403)) (node (lf 68723570745373) (lf 9150666030031676768320) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 108861583835156) (lf 16577798375) (lf 16577798375)) (lf 3260685)) (node (node (lf 270351) (lf 6863008529720864587792) (lf 270351) (lf 270351)) (node (lf 12175328519692063694914) (lf 860280998322323492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906676909) (lf 891802891542118436) (lf 15906676909) (lf 15906676909)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 7084369471799921393704) (lf 129205167038635) (lf 129205167038635)) (node (lf 48934106587207) (lf 990907373118521426) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 13288210502) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 94568939421740) (lf 11745239183) (lf 11745239183)) (node (lf 11946721428) (lf 7896071250339426730030) (lf 11946721428) (lf 11946721428)) (node (lf 942181) (lf 972852292208951304) (lf 942181) (lf 942181)) (node (lf 1153060609204256988) (lf 1099005860212703292) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14429642887) (lf 1117005970372755534) (lf 14429642887) (lf 14429642887)) (node (lf 17181450430) (lf 1080983764853276756) (lf 17181450430) (lf 17181450430)) (node (lf 8121032745) (lf 891794095449096212) (lf 8121032745) (lf 8121032745)) (lf 3490077)) (node (node (lf 4362346513) (lf 1134986279256752144) (lf 4362346513) (lf 4362346513)) (node (lf 15906611397) (lf 12819152934) (lf 15906611397) (lf 15906611397)) (node (lf 16040943791) (lf 118758396592166) (lf 16040943791) (lf 16040943791)) (lf 3244363))) (node (node (node (lf 1140924423) (lf 756694357259911184) (lf 1140924423) (lf 1140924423)) (node (lf 59926403964941) (lf 9150512894450206359592) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973401685) (lf 6051198663690790535176) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 118761349382226) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035389081661512728584) (lf 1080959579020197934) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1107989974220161174) (lf 9298239972726016966702) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925315) (lf 747674507984289804) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 8560280149878373056580) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 1135024766928781398) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768159698950) (lf 105012487716872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 747687702123823140) (lf 7315742795) (lf 7315742795)) (lf 3309863)) (node (node (lf 11342749829) (lf 7895981168451274506268) (lf 11342749829) (lf 11342749829)) (node (lf 131405532717255) (lf 778320) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 108863060230186) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 864776895999770652) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089990970954113218) (lf 118753631862844) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867123) (lf 13288128568) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624369291) (lf 819744752848519196) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 864785692092792876) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1126020867820241050) (lf 111059801817096) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980598971) (lf 945866977925742648) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 107214866645050) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 9298276008120105762874) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241445) (lf 891789696731414540) (lf 15638241445) (lf 15638241445)) (node (lf 17248952513) (lf 1044953867785797712) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663780156267462668) (lf 7084324422609508073488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5436383241) (lf 1044912086343999500) (lf 5436383241) (lf 5436383241)) (node (lf 139104396091627) (lf 972867685371543588) (lf 139104396091627) (lf 139104396091627)) (lf 3211577))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 7084324435803647606824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51133264076821) (lf 945864779774967878) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114405) (lf 15838576700) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537279629) (lf 774711505823563816) (lf 10537279629) (lf 10537279629)) (node (lf 16308953267) (lf 7084369475098456277038) (lf 16308953267) (lf 16308953267)) (node (lf 1810589) (lf 882780299124572168) (lf 1810589) (lf 1810589)) (node (lf 114852675792889672121417788) (lf 1098986069003108412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 981891934036115520) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 981897974504915022) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 120956211920916) (lf 16040911015) (lf 16040911015)) (lf 3457297)) (node (node (lf 188431) (lf 864770298930003984) (lf 188431) (lf 188431)) (node (lf 14698537163) (lf 891817740586237988) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 1044925280483409956) (lf 7584211051) (lf 7584211051)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 129204361715851) (lf 9297978760649094119464) (lf 129204361715851) (lf 129204361715851)) (node (lf 103367511432038939215052822) (lf 990910671653404760) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 127556637229126) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 1116987276527599660) (lf 11745222791) (lf 11745222791)) (node (lf 134152365310100) (lf 9298023799943902789678) (lf 134152365310100) (lf 134152365310100)) (node (lf 942187) (lf 9002956938666584981512) (lf 942187) (lf 942187)) (node (lf 1056863) (lf 8117459212916736180292) (lf 1056863) (lf 1056863))) (node (node (lf 14563860617) (lf 117660831105108) (lf 14563860617) (lf 14563860617)) (node (lf 614467) (lf 8855419057754612645974) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 945837291111841812) (lf 136904835915945) (lf 136904835915945)) (lf 3473695)) (node (node (lf 417827) (lf 6346436651858344083484) (lf 417827) (lf 417827)) (node (lf 129757137682628) (lf 972882534281707562) (lf 129757137682628) (lf 129757137682628)) (node (lf 1974385) (lf 891803990382542886) (lf 1974385) (lf 1974385)) (lf 3359055))) (node (node (node (lf 9731907719) (lf 864780748316999696) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723149) (lf 9150548923247225389096) (lf 59927477723149) (lf 59927477723149)) (node (lf 16711885015) (lf 9002677715489687502856) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 120960775323736) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9731948684) (lf 1135014320159031342) (lf 9731948684) (lf 9731948684)) (node (lf 66524816023607) (lf 9297996782744185028662) (lf 66524816023607) (lf 66524816023607)) (node (lf 1597603) (lf 9395732492) (lf 1597603) (lf 1597603)) (node (lf 1958079) (lf 9003074065242245660740) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 1135026965952036954) (lf 14698111123) (lf 14698111123)) (node (lf 963883583311200390) (lf 945830694914506760) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846266603) (lf 765702100633337892) (lf 16846266603) (lf 16846266603)) (lf 3326251)) (node (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 130855776895118) (lf 14765514844) (lf 130855776895118) (lf 130855776895118)) (node (lf 140753663525096) (lf 129753781469226) (lf 140753663525096) (lf 140753663525096)) (lf 3473751))))) (node (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 8855220867485170778140) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434513) (lf 16375513183) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 1062942977796046890) (lf 16577896691) (lf 16577896691))) (node (node (lf 756683911430455428) (lf 963877532305375248) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739076749) (lf 9298275998224501112872) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133398278219) (lf 738665111048454152) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186392) (lf 129757136912476) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1812111379) (lf 107214598209590) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1116992771199762486) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 115458116829196) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 972886377069412422) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 5973270597) (lf 1062924286098661384) (lf 5973270597) (lf 5973270597)) (node (lf 16846250155) (lf 108862657576996) (lf 16846250155) (lf 16846250155)) (lf 3522863))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 7896134290838605381660) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972369477) (lf 945863686705791044) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306045013) (lf 14764703800) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15944059559941) (lf 927831143905607708) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780147877691534) (lf 963864884029325356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398294557) (lf 127552476479496) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 1044950569250865208) (lf 16846119099) (lf 16846119099))) (node (node (lf 46731190509587) (lf 1080966176089964602) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723839311931) (lf 1080969471202066496) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547813) (lf 8560181039900245147660) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 9003056058540317540434) (lf 3285391) (lf 3285391))) (node (node (lf 86321998758028) (lf 6862972500923845558288) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973352457) (lf 882810540257738772) (lf 5973352457) (lf 5973352457)) (node (lf 139104396091621) (lf 990882084149493796) (lf 139104396091621) (lf 139104396091621)) (lf 3473723))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 8855211866882985787432) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995510293) (lf 945866978798223434) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 115461874925636) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 981877088682983464) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133603213631667) (lf 7600896323561772761134) (lf 133603213631667) (lf 133603213631667)) (node (lf 17248788697) (lf 9002893888271801679880) (lf 17248788697) (lf 17248788697)) (node (lf 141304224719069) (lf 1098987168514752572) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237139) (lf 1135014321366990912) (lf 1237139) (lf 1237139)) (node (lf 1564847) (lf 9150548944137946316878) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 1098959680723976212) (lf 1908841) (lf 1908841)) (lf 3277077)) (node (node (lf 1564827) (lf 9298023783451228373008) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 945846088077295652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 93469628776486) (lf 7449927759) (lf 7449927759)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 864783493069537320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441649815) (lf 1099005860212703295) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 127556905664586) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9346855575561) (lf 864786796906020910) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 981880382318870574) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 6051198665889813790732) (lf 1876163) (lf 1876163)) (node (lf 974943) (lf 945863679390908484) (lf 974943) (lf 974943))) (node (node (lf 14496743560) (lf 136352529055828) (lf 14496743560) (lf 14496743560)) (node (lf 1728707) (lf 105015306608690) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 9002956945263654748180) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227941)) (node (node (lf 1351717) (lf 9150341751067296202780) (lf 1351717) (lf 1351717)) (node (lf 129757137633420) (lf 778300) (lf 129757137633420) (lf 129757137633420)) (node (lf 13577312605488510992464) (lf 8707745999584586399782) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 819740899725983772) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618231379) (lf 107764957872184) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 11946033202) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 1134996725959720976) (lf 9597722763) (lf 9597722763)) (node (lf 129753983303820) (lf 7084369473998944649260) (lf 129753983303820) (lf 129753983303820)) (node (lf 104576584825608357357895706) (lf 91268592222216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 134156257230956) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570453523) (lf 1135007172595253302) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 8855301948771138011194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 129751768203276) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 7969939304621831503942) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 9297861653864642740240) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047094343) (lf 882810539720867852) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930667) (lf 120957285662756) (lf 68727060930667) (lf 68727060930667)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 8043744272225569259548) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045651) (lf 990899682979577924) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 13153894460) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9887652997285959254020) (lf 963877533110681628) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 8855401020266358947884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1567303803656110108) (lf 891787497708158984) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 68727732019293) (lf 1098999263142838328) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1243039678052057092) (lf 927847087293972544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738221912093) (lf 8855401031261475225664) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274535) (lf 9932570644) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 9003074078436385194076) (lf 3293449) (lf 3293449))) (node (node (lf 120956816359564) (lf 8855220860888101011472) (lf 120956816359564) (lf 120956816359564)) (node (lf 12101532535098593280008) (lf 105013293219860) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175177901) (lf 8560172045895129923620) (lf 16175177901) (lf 16175177901)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 783718699776720936) (lf 102816082665643) (lf 102816082665643)) (node (lf 102762089264516544363790356) (lf 134148203872319) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130791) (lf 129755526299716) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 837764099630121004) (lf 5301985295) (lf 5301985295)) (node (lf 16443138213) (lf 9297996778346138517550) (lf 16443138213) (lf 16443138213)) (node (lf 2097372) (lf 8560181037701221892104) (lf 2097372) (lf 2097372)) (node (lf 1153060609606975708) (lf 1098993765584617532) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159251) (lf 963883583041880142) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 9150666037728258162766) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121098345) (lf 8117450179329202356244) (lf 8121098345) (lf 8121098345)) (lf 3391773)) (node (node (lf 104463940632718) (lf 981863889644453904) (lf 104463940632718) (lf 104463940632718)) (node (lf 15906611403) (lf 1044925280483532836) (lf 15906611403) (lf 15906611403)) (node (lf 16175194319) (lf 11140530214) (lf 16175194319) (lf 16175194319)) (lf 3457353))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 9150449844055423057960) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108004270018969750) (lf 7231754255613330292744) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113643749955258445145505848) (lf 15570108496) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907356971112272592904) (lf 95663149309998) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730988573316399126) (lf 8855419035764380090414) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892547) (lf 90169349013516) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 8117513256112264724548) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 1080981571400237142) (lf 6107144219) (lf 6107144219)) (node (lf 125357547602052) (lf 738665112055087112) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621465768) (lf 9003001981259928535060) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162407)) (node (node (lf 10773348921001831055364) (lf 7084324429206577840156) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 13557555274) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 11408965674) (lf 132507192107241) (lf 132507192107241)) (lf 3342675)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 8855274910680699322396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020455122562727954) (lf 107764957872188) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 134152364916786) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 774708756574732316) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 837764094328520748) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733373595) (lf 9127297032) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 990900775847247928) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 927843788759089210) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109979) (lf 1135009369000935482) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906709733) (lf 945832893065134092) (lf 15906709733) (lf 15906709733)) (node (lf 2105593) (lf 9003056051943247773766) (lf 2105593) (lf 2105593))) (node (node (lf 85837127537679366701088780) (lf 756683907872915472) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047012361) (lf 945832893937762316) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314407980) (lf 90163980468260) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3506487))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 6420241649148895789096) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158293) (lf 1062957277017636932) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 14496235580) (lf 16980549875) (lf 16980549875))) (node (node (lf 11610988683) (lf 1116999920441557020) (lf 11610988683) (lf 11610988683)) (node (lf 11289920815357025861650) (lf 9298239971626505338924) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832853149) (lf 1044909887320457224) (lf 14832853149) (lf 14832853149)) (node (lf 68726792364093) (lf 107757508788284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220755) (lf 963875884313002048) (lf 1220755) (lf 1220755)) (node (lf 11658900736126696767532) (lf 9298239982621621616704) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638257863) (lf 9932767252) (lf 15638257863) (lf 15638257863)) (lf 3293453)) (node (node (lf 778273) (lf 7084387473004291375120) (lf 778273) (lf 778273)) (node (lf 12175256455500754599946) (lf 12819136548) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484269) (lf 7969885242734605287460) (lf 16980484269) (lf 16980484269)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 129204227498123) (lf 819747496795750440) (lf 129204227498123) (lf 129204227498123)) (node (lf 65426781003799) (lf 1044950569250971730) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880247) (lf 115462009143366) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 963864889196724268) (lf 13892722831) (lf 13892722831)) (node (lf 16376021156) (lf 8043645202929371578414) (lf 16376021156) (lf 16376021156)) (node (lf 827459) (lf 1044909887320621064) (lf 827459) (lf 827459)) (node (lf 1056891) (lf 891820483728162884) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 1135020366734786638) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 1135026961187029076) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 7748524305053594992660) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522845)) (node (node (lf 303139) (lf 9150566924451595370512) (lf 303139) (lf 303139)) (node (lf 14832672909) (lf 12819185706) (lf 14832672909) (lf 14832672909)) (node (lf 16040911055) (lf 120957419880486) (lf 16040911055) (lf 16040911055)) (lf 3260747))) (node (node (node (lf 1140924421) (lf 774708755769425936) (lf 1140924421) (lf 1140924421)) (node (lf 33538124849165) (lf 1080956277062533160) (lf 33538124849165) (lf 33538124849165)) (node (lf 66526426882133) (lf 81372987424776) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 120960372670546) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10035389081661512712200) (lf 1135002771930857507) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1107989974220062870) (lf 9298276001523035996206) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925283) (lf 93467883945996) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 8707854102468317904964) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 1080983770423492698) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 882780300131205128) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 8117315080136474017828) (lf 7315742763) (lf 7315742763)) (lf 3162411)) (node (node (lf 15369314469) (lf 8043555121041219354652) (lf 15369314469) (lf 15369314469)) (node (lf 113813078204559) (lf 14094426194) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124990184) (lf 11409162282) (lf 132507124990184) (lf 132507124990184)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 8855301932278463594524) (lf 22542605918217) (lf 22542605918217)) (node (lf 981902380672499858) (lf 120952655151164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306159701) (lf 13556596792) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624500363) (lf 837759151358033948) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 8855301941074556616748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1126020867820175514) (lf 9127460872) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16846315739) (lf 1098989367538040888) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 963872585778118714) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 927847081992372288) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443613413) (lf 909804095509331980) (lf 16443613413) (lf 16443613413)) (node (lf 2105537) (lf 1062977062656868432) (lf 2105537) (lf 2105537))) (node (node (lf 85837127663781805736230924) (lf 7600833256674315042832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7047159877) (lf 1098983321835044876) (lf 7047159877) (lf 7047159877)) (node (lf 16175177963) (lf 1044925280483213348) (lf 16175177963) (lf 16175177963)) (lf 3277113))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 7600833269868454576168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327403610181) (lf 972886377539240006) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549861) (lf 16375513148) (lf 16980549861) (lf 16980549861))) (node (node (lf 11611021453) (lf 819747502097350696) (lf 11611021453) (lf 11611021453)) (node (lf 12550824083) (lf 819750795330633774) (lf 12550824083) (lf 12550824083)) (node (lf 16980353181) (lf 7748515291257270468616) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 108857020432444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3691175955) (lf 1080969474624847936) (lf 3691175955) (lf 3691175955)) (node (lf 516143) (lf 1080977167783460942) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 127553281785876) (lf 16577781959) (lf 16577781959)) (lf 3490065)) (node (node (lf 778263) (lf 7896071233846752313360) (lf 778263) (lf 778263)) (node (lf 13893197963) (lf 891802892548751396) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 8560262117887677497380) (lf 7584211047) (lf 7584211047)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 6862972516324592599178) (lf 7084387486198430908456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441748167) (lf 1044953867785855064) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 129755660517446) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 1116999921515298860) (lf 13892706439) (lf 13892706439)) (node (lf 16375906452) (lf 927837186387722286) (lf 16375906452) (lf 16375906452)) (node (lf 106994141370981130044981282) (lf 8560262102494514708488) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 8560181070686570725444) (lf 1007735) (lf 1007735))) (node (node (lf 14563844233) (lf 119859854393428) (lf 14563844233) (lf 14563844233)) (node (lf 680003) (lf 9150566962934502342742) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 1044916484390387732) (lf 136905372803301) (lf 136905372803301)) (lf 3490079)) (node (node (lf 1351843) (lf 6715371533333206204444) (lf 1351843) (lf 1351843)) (node (lf 120959836651660) (lf 990885382885965866) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129856946257) (lf 882796790993616934) (lf 62129856946257) (lf 62129856946257)) (lf 3440975))) (node (node (node (lf 11342520455) (lf 878307490117713936) (lf 11342520455) (lf 11342520455)) (node (lf 11068532865973856059404) (lf 8855419032465845207080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1777879) (lf 90169080578056) (lf 1777879) (lf 1777879)) (node (lf 141303956185305) (lf 127557845188696) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9731948680) (lf 837769597188259894) (lf 9731948680) (lf 9731948680)) (node (lf 66524279136297) (lf 864791189650931766) (lf 66524279136297) (lf 66524279136297)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153058960071049406) (lf 909835981749305414) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12550627467) (lf 1117024662070427760) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177349128326) (lf 972852292678778888) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726059) (lf 97867541135396) (lf 15906726059) (lf 15906726059)) (lf 3391789)) (node (node (lf 30239724216359) (lf 6715398554930970476572) (lf 30239724216359) (lf 30239724216359)) (node (lf 130855776862350) (lf 15570821224) (lf 130855776862350) (lf 130855776862350)) (node (lf 1990771) (lf 134151828045866) (lf 1990771) (lf 1990771)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p24239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba643586e890cf21bc374486390ce1ba240fc86d0dd1207643486e89037218c37444df9036137a40cc81909bd205e40b84de8ec3207c26f475f903a137a0e0c75f03811d763ae81c08eb71d840e047598eb60702394c75903810036394800c8e431c840064f9583ae142c7ca430f86760c3a188c33b06211236260848c88b3130c22c445b8986116a22ec4c308b90fce26283f2876f0d741db43bb86ba0eea1dac35d0769105e1af84169fdf0d0c802436f86c20dba7f6c1e11fd93f8e1a18fe29f8b0d9c7f745798af23f127d6c6171f593dce1ac8f729ef7143c7bd4fa386763e8a2fec3470bf93fde28d8f4c82270d0c08942a9868e0aa2157c347055d097e0f1825e84c7078c131426183c609821e3c365078d0bce1a282f285ef0d1417b42f9868a0be220ec36708390c861a1832086370d0c18d431986860c6210bc1e1042d084e0f082128433078410c426583c60992212c3670849107e1b3841e84230784108438186c60e02178c34505e10bd61a282f485970794165426783c6099a1c1c36307050dfe1b1837e86f70d8c1bd437d86c60df2211c36708453cfe2e78f3e9fab148c7fb44fd83c63f5200fc4fd003d3de61a28f78a05303fc813c06704291d264098749025d1ffe40a87fe8f2b212c3ca5023a04618b2812c177034d408e3e2883ea0433eec41f501f80ce406c10a501d8b3a169c27f501b81ba03640145019868a194c0a582f4a02f34f471c818d1a1510861b38420a02b0d1c06a85fca027074c192901182da0662807c4371ddd3bc622584371de140360c080d1039d402e0b684c3200e103c401880510ca216c3a687f9033206cc22d50098a2e15b23abc7bd0ead401e0b88695081e1232802c69d06350dbe023836ea00714e42b650018b9a172c27f4fff868a052c1784849909621227fecb27165e103c5994fb98a523ee2792cd6f1df210d479244218c2e10827fdcfe91442286419189fa9d9f1c3c2d686cc9a8f351c76784351d793fe67288d43086a39ea210c1210841122e0b7840f09153fa67f48aa1064a2a6a7fbc04b050e07ea00fc4ef003e085a18ec34306393fd60e181608efb15dc04484df0496207c3d7877c9fe705847f8c1c303553fbe08b84229fdb018c10b4feb8a8214f437f42b583ba0ad27f4c329065e2c427f3c27d19dd3f961b3811708413f8e34e831c9f3f1c3c7cf4fe186ce1082397c8130e5d3f7e0a582f69fbb0d8c29b837e9fb73b8477283eb1dd93d660f0853904251e067ac87809fb3032414f431f86860c7a7ebc3430d3a0c7a7eac589013e0992156c34705593f4e67b8cfd04e6343a7e8c2a91f9f17642ea84fe9f9b076c044824c9f971c0c35d4fc9829a11b23bdc35d0af21dec7e24fc780723f0a7e2c1db011a09327e1c50d06d51f1640987c49f83070c0b34fbf821600ec21b8f6d1f7b3d9c0974fbb90261d223a5c7af0e953ee602981fa99b7336c224843119b9336e66d843719c51aa627584ed0d513d062a18f409f6f035c1fe4fb589861f743f08865106e1cec3fe80f3036611727d9c71f06a93ec62e1833f01920a72418c85910b620c2389c71306a93ebe382834e9f2f142c0188f969eab142c7aa4efd9eae1d8a6d9c71f09a11e2642987889b6336c4289850f1df936c66d8850b1b653eb6090842485d70cf41754fab8a3a07ea7d4c04b03f53e9e43287808e9f216c3a74fa5829a059a34bc6990d2e13fa0fdc1df03f508560f082149e8307847a04f5d81c23d727d1c69502e20c3a7d0c3430d4a3e7e2e586fe9f3b0d0c35386fe9f1b137c7c685989f3714240f7472d8eca21543964f998ba217e27cbc1d71f2b09e40f846898d3a1bfa342c6890dda1a127c9c8270ecd3e462c984dd0c5d00b601680eb01593e3e26f8f8d904a214c40b4f8b8d6211243174f7b83ae00dc7bd4f8984f63e1e2f08f858aea16527c1c1d704d607c27c0c57704ea16520d0c0c70342073a3e0c7c1104f210c4134f7f8d6618ba7bec8250b291c9e393883d0c5d3dee13d81f09ef319740ab82f49eef02447bb47d38fa6214c3b14f77811e3dd60ac81ce9ee7144401e844b06d53dc62f885ef0dfd3dbe21b810b02613db628981f09ed719740ab846c9ed304c47b3c7690e8f20b43a34f658fa6214c3984f638ce619e437f4f618b9e17e22fec5d10559166e04980c68b2f19dc33f86fe89a7166c26985968bef17dc37785fc9ebf15d42cc41138d4a0c6a088c1130222073a7aec5db07f90aae1a382aa8dab176c20046d38da61bac36a4f51829605823bbcf510eed3d6e37485eb10c63d66432882e8f93214c3e947238e461f227abc8530eed3d563598598904305340e747ed8e4e1fb2392c72510411e3e393878e8ef70ee4395877a9ea71f4c7a8c85310493d3e1668d368fb31c0c2f5477190aa1dc2153c347054d1cae39587d88edf214c3b74f4d86c20dba3bcc8430ef11cf641b873c9e9705440aa80289e93054c0a780289e8f05240a3802886ab0d041aa4f45819203d27a1c5f90a2e17ea7a0c06f042d3cfe1de83fc9e7b1e8c432885686a30ce41a84f3b99ee09ec6fe4f3999de364c79bc2751af507b60eb81ec9e6b1bc437581770639339e71e85e11c7531d6033806b039d31a679a8c69005a00c46734c699e6a31d401b8c689e6b00bc01a803b18d53cce13e827319ed3cc613982791af5) (q (ReplayFast.packedGroup 6 0x24c12f4f67807604bc7b381eea28b057c11c514388be3f928a0c45f227f14dc1c0513d8c0a043c20a513b8c5a44e64168768a26f01447a651358a4a0dba899c6030c5944c628d836ea25f182c7e2512d868a0d1c0318210a2570cec349881aa1a7071486951298e1640f60ea903ca24f13b41bf841aa24b078c0f082a88837106c23851238e2a15942fa46118c2a1842890c6930d79447e16181230c160b6a88ec03b03d1094615582ad04a2082c27f511b829a1334376846ea233191c23c8668a22f170c20485eaa22b1c6c26851138e8604ba0b1c14d02c5444637686f90be9443e04c808f07c11cb639681ee893b060c353849ca21b1c5c341510b81a2034c0145109810201f4014510782da1a4c1875089866a091c84451058c360b72881c2291b2144066c9822b1d1543fe64a8e29045a360287ecf4900520aec17a50fb857e0c723a9c8350ea543e67a381608bc71b842f14ec199f609ec6c04eb99d823ae41c48ed0a1ef055c23850f58c8e19aa879c11f0236073a878cca90716397a877c34302ee073a5a7c177063d272e4e5840508122d3a4e5c9db0806272a157c207055d43b605e8100a1d7176c07083fea1d309b45db40a181b60282873cd8319fa09b46f850c7828a431a82bc323048e415a872c31121c20d42871c31121c31e943d950df812643762bf8262905f07cc1494571903620ba2b7c56f09c215c286dc041018d436602b8204a193176c86450d7854e072417c50d58d221af2869c0c5034d43463d18fa2a19f055c23750cd829a11ba865d01b0559126e1b383650935432607082aca18f192c17550c59eba13f4805449f877a127a83bd0770fbd430e0be81cea183058403980f4a17f1c7c267449f8dd61bbc24f81c507f942f682c819aa17701242cd50b98092031a85bc33b0f461ca4187813d05620bd285ac16f091942ce0e2849ea163150c0378380a017038480550978686425a857c1c501fd42b60a58164a157034407e50a184a64282854c40f0911429e1a8819b214b1d543dc50a39ce209e46c444bf8e2212fa7a2c71b1e89428616280288e3b1c741aa508782da421a84fc17302ea00a284ec17b039d421e1969086905f20bc2f44fd782ee3f5a368c6ed0de61b4284dc739105542661238df0a12f1a8418e86118c221bfa84ac5c90539424e3928764a12300e4057508f8e421d8c0f8508d82da0c940cd508b86661c141a8508982da421e3498310a10b1c6c26750838afe0982840c5251e9941fe38d8fc2a0fb1c1483dc3510d7a41e641e87b2a0ef1fec22e507588fe3e92827c711209d41ce042906520e307240b0506f9e920bda836c0cf07e502e635384a0816302e40588028a0d70dcc834c64b028a1172833c5af0bed419604280faa0c7052c17a506181960fcc1cb85eaa0bf032481ec351207a03ca164c6a102f60b24190505d81aa093c155505b878e0f8282cc75710c1415e0b88695062141560318214a0a714e410a5051a07a0d4225fc4bf099d413e25d84cea00b173c06b85fb1e8640141ff504d80f203d2825c4371dcd41260b784a9208f1a4424750458a1e09ec7bd86db9f261662050c3bf014117b605e80fc8bcf17b436d85e6a087074c820c70b06a140fe06b80fca07b1cfc3dc503b81aa407a79fc0d71e7d40e628c856ca06f20d42f550358b820dcc1f9483b8f7620ea819c373075940c60308086a05f05bc348840f091940b627284b3083940ae3a080f4a03f1744155500b8bb60aaa803c5c9053d401629b856c9fcf03d43a085ea8e7b1cf43a94fdf8fda1f0a7ecc69109193f460e481669f8712f42674fbf8f8a1d7a030c05f00c2073a006c00d0ebd15a628b85689f5f070440f47418e8220ea7cfc5cf07fd3e6e2e785f29f17032c07a4f839b0a14446ca4f6d886634ca7a2c5af1f3121be2e882a890db1aec28586bc8efb129c80541a1809206820edc1db0ef921ae1a28fde90d30d1c7e8486583c2407a245c4c10915216e2858f8a90b3130480346998d323e7a3bdc08d0ef5215613c8fe690a70cfc7ec484b86723eba421c1d71f7d20de1ac8fc2902b00ec7b648138a263e0a404c1d71f350ace0ee82b283d3075c0f4435386720d4a14ec33f053909360ed824c8497076c12547bd83aa3d12176c33d05d908160ec820484070764101429f867e0a7a14dc33f05350ee61ae83b885df0cf417741ef83ae07ba0f5c1d703d507c60eb81f0856f077415b434f86720d3a1a6c33906990d2e19c834a86d70d641b5441586be10521bac35b06e9104e1af841288330d7c20c448f8982123a244c4c109111d6e3de875a8f771ef43dd47ab8f7a1eaa3ccc7bd0f311e1e3de87868e831ef43a041c1902a07023fac8150fe91d5640a87548fc720543f147d1902a202239fc8150e7d1ebe40a87d08f5b1ebc3d6476d8f5e1db239cc7af0e711e4e3d78792801b204c00648119026204239bc8130e6d20d641b88348fc320dc3f047cf906e1f3a3c2c8370f091fce42587f28ff7212c3fd47cd90961f3241ec85b10b1201642d88048fe3216c3f847a590b61e923bfc85b0efd206e432881a8e532194394480390ca200a3fbc8650fed1f7643287dc8f4721943d1482d905a20f2407c82d101d1e7e416879e901b210c40647d590861f52399c8430e651e7642a879c902f214c40b472190a61c823f4c8530fd1) (ReplayFast.packedGroup 6 0x17041f951b58c1a1902861c09304c9403680690c322111c6638c8354a11b074c846513d8c060ad222ac455227946ce0858f66a31308c40434c85890e32148c451b1801e3d328d7c76b1f7604a2215c10b085604ba8d6c4370c5946ae0858437025d46a689c81eea2f308b48bc51a78126098a8d2c10f0c0a1d828d1c271032602ba8d0c52906dd466e1f588250f920ee28ccc57f04c9463602891838a423d328b8c57f0b7120261158808a23b19a4424881ca047408c1b547598ff61d6287bc7270f851cd605787350e8e04ca5c4c03d1711429e00c80c6973f00fc5cf507b85ea0bdc15e9065841e13fa81bc0cf21293eb605f90649eff40dc3db4f6fa0f21aea7b4c117083d33961b38fac99c701941be4cdb8d4e060c18f4cd98e0a1a4483d4cd383c2077c11d46898e1e1a22646c717099d205613d8814990b137420b4c39808e014c015840d214e30e46468c8519b60f541e48cd919ca334c13d850f196b3dec658c08b0aea45c2642c053008e30e464690a7021600ac64284d5197209dc7bf4c85808e30e46428cd300a63234853810b005632c413d8ce507aa338c0c7848721ee04c2658c04718723214669808b214e042c0158cb519c6063c2438cb1015d32d60238cd30116014c646802b07aa3364672850f0aea45c47bd4cb1882e1fa43984c8580a6011c61c8c8d214e042c01583cb07923394671818f1ed23dea61cd0a7008e014c0158601086e30e41e583d5190a075c65a818f223a3dbc3a38769102a09dc6584cb5908609dc65a511d886e1804085818f090e3dbc87bc4170fd21d0a642c10b190a32240c78487082e1fac40684ae9873011c6548053214e011c63f8437021600ac61c50a780a2011c63b4fe98d623f36269882b0eda3dea7dec18d1edd3dfe0c68f6903e1318e04580ac8773022c2ba83b8971b2e340c6883f1f763dba62dc57704ea3f32628c27b108530e67de8f7a986f1bcc376863f8c7e1b32619c65d21ed094e129817f063130be2488fc498571dac3e28c27807e14541b54c1b8e12305e1a787930cd53046289860303de0ad43c48762981f422c394c7290f611b6e36d81ee981b074c8534c098a2a00fc0f84bdb8a2a00fc5ed4bdd88a60b5215bc009056d2f6e8cd81f097b315dc2cc47938f7621423b0c2b70f261d825e8c7090cd621443dd8352978b1c241a94bc18b1a0a2a5dec1310e8e1f0c1b544d78a2200f426b87c706d5135e08484d69777138c5dac4f30c812e9e29b916e9027136c15a44539026114c5db44d78e9604ba229cba709ae0b34229916117d22e945fb8be5171a2f6441f4ba7859e301226bc2cf180a2fa426b8c0097430a048a344d788a62e2c8b082cd09ad2e3e01e844b02162e2609787470f863dca26bcbe317ca0a1c7ea861b06861bc437d8341174a2fdc01e844b0c02042c8ac82370d022ffc3318fe90c5a4084098445388a614445f44453902645841a18345171e301430682cb059e0b440818bc5174210d401e85070a1a135426b8bd503b20d0c1a2860d0596006c1678bcd17122f448cc8bb5025e1d0c3f4841508a60f4c5e0808d0e42017489f8bbc971f2eec1678c38902745845ea81e71026140461985150a26143c5c78c27187230dc168860d2332303c60b8ba717b6087401d8bdd04d644743b58fbb025e10c42158c2f18561b2433e86409027204c5d28be317d24584604843517ed30265ea803f18212f76081918c97b31f147b94b9fa33607b25cac43702163ef25c6c4370c023dfa409cbe917aa00fc40988410eda07bc10e8be2902700fc168916117aa204c5ca8b9f171a10cc6084813a30613cc1689161234231446048c5b180a204c5ec866502be2f72409c813181a19940af8c1a902700fc8cd881298b70d0c1a39180981345841688c51007e2f546048c11843a3042628cc5118b6109c0af8c6298a310fc219815f18a146861689161234230142198bf6a34300fc5ba8c11a33607ba604d1830bfe0ac46048c110c592dd65ea821d043e2dd28cfcbd503fa08e2608d161056230242198c10a33b198c316519ba2d61daa8ccc343068e15fc8c0519784f607b28c4c08b090e0eea8bbcf930b292f565ea918922ee2fb41c78bf2a31346245ff51958c163f828c9c5191e994646085812ea3130d145ea83471eb208d45b8919117aa45dc8c48be8a3230d145ea83470a7208640078ff6982b1adc8b94c09982a0b44604518f8cfa159a8c6c10b06860d148b082cb0c1a316a8c5c65f0acd46261c58beca30f0a0c8a94c33986614242838bba986730cc28a8bcca30b0b7c8c182d68e4b1c942ab518386860d1408ac11505952c1e17d8b069fcb182c7f25093a126155a8c0c09304cd45fe04480aca2fb13ac10c517b8b12027c1335179806220228bbc345068e45d62a1806f043145ce28781f11f263d7a8b8c7630ed61d9c3e48737104e0ee405684070b2942968528198a2d3022c8b4516f88be45b60328380a2d71f141b551698ed6459e39b80ae8c531da44168628a2cb182c3205163807604ba8b0c343068a457e0908617059545760288ff6a2b7452c0565159839605828a3c343068e451a8abc05322ab14a47a6515386860d1c84147498c0604243a482fd229d4546301810922a21d2615a87490f21454617f914f825e4084316514d811202ba8a5c7330ecd45260289080a28f))) (q (q (ReplayFast.packedGroup 6 0xc8c50b4d638a9e17aa0aac6f90a76055493f4d4f9ac610cc6a752a59cfe39641c48e48a5470e6c72452a18e160d4a2f4c70b0bd13db67b68d38a53f0e3c1cd8e40a53b389473f86631d05349e1c58d26a53718ec34052998e16179494bc83b208141ee197832515314196924907a82af49240ab9203245a419285ec26d21794a563238458a52702fc1f052918d2205bc254848c963b02fc07e4a19963a0c9c1998a18963b28d41928b1ca51f1bbc946c47f09a133564c489c68f271bf42c1826719aa025c0e7466d8f2619b2945c1e303be0a2202ec05d040926264c4898b065a26da79ecf3d210d2626193833313114a263c990f4a50f11fc0b245b38b6613fa767c243047601fc10c473d8dea3b3c2d6863f200103be39e80eea50b0484211528382720582356c81b0d5a19a293ac5ef24e948260e98ee884a70ae412951f18232482266ac09b19a943f6384834e9e0f035c1fd4ee98e1247c266bccd721f933562c182669983330466a8ee907163c1a940c519247949fe29d837aa4fb007400c800f041a3d24038527b966e287c1968b0e9d9f18dc767527983c6077c1464b3183e6090a592cb2508f22cc293bc0bf020149d628b923ca4d31bf437a86ef24d149ce048808f039d49c602680c6a4df01a41bf520d8c8e0dcc906845ca4db160c131526b8136073a598c47516512c96598847b164949a67f58218a4b33d1c92c802882eb251c4988939126a229448a87010c4a1314323924482e704e47f981ab010601fc0b981750052077c0f282d49e7b3cf4890526780320dfa932c13d05f1498e1b3849d12f949862c18260a4bf12cc24e525d8096166a8eec2c123b9435e0f181e103ca435a92dc48322294846299856a9dbf3b7c9085259826e0582425c1e103be08e2335c1d30666212c3c9866aa4af3bac23852559f5207ec0228100a4a70bd417981530429475618d91d5063949460e480fea49f072407e51a583ba4692926c57b0b71492e15c831ca49307840f282f2a48f160c8d35245a2561a4c196924390ae1aea920c4c3205e1a4491fc80510c548f62998566a477153c33651bb8bae46ea91cc2c1063948de4fc8333156d19ae38086250cd548d631a910ca46743348ec90749f1b081c91946278c4e3e32919c2bd05e50556236846902aa0dfa918c36706c611a2917c1e506ce185c27f48dd91ba237c27f522d857a0bd2915c7e32069478617e91e0a45312cc24c5227857a418a6d7cdb9071636ba8edc40501960fca523c54f148d19c60f181e123b519b633886d90cd9415682a8adca44b0c9c34992238c4a1aea910c09704c5487e78e8ee907123c1a1f9c14507e5415656d862515a50fce1b9864b07e53b7e76f8efb071e3b82814d055205148762d485f6a437008400d80e2a4330ae47bc521782ae0be290ac14508b541de1c28dae87e741dc1f94dbd9e1636f2909c2070475484676f8eec9e173c2c6d5520f83860be2906c1bd07e5482e1d183971b511cb6396807aa41304740e7520789d2139c87c5205830605ec211520382ae0bda900c03f03dd47fe09c90b8933f1024201899ea3fb074c199884aa2ff20143d9514b857228ea310c621102d42f601b917f229607b23e9c16f217a43520cfc7d3077506760ce81b1033d47ee2258bdaa3f30dfc06e82a6a3ef2d6459382fd16092c0617f8b0094b329b417e8a5880d701ac10b51f583060c828f9c06f042947c61a791ef8f2619ba8f6c06d08ce0e028f5cd51199235c2853c00f214d36d61c38db4a19b11fc866503381ae03fa3e5c373206611743fb87caa3d328fc1b98a42a3cf0dcc22e4a478aaa291a8f2c4b90309478e103886aa3c319243374fbf9f7e3dca8efc0651fb947760bb831ca3b7035415351d7a3ae291a8ecc06506fd475e2a78a48a3ab026c131463f8dea1bbc31f5061881241828d2c35f234909467e7825083b709d40ed519d8a0a46727c4c50f1f11468e04491a2971b142c5c6505f83aa417a78bc5331e2d465e01b9196a3a700ec0f7468986861a2240ac1d710293ef601a8fbca39700e41b54f5f8a1a3d7a7c3c5031f0d40d62019034a05f129c817448b894e122a125c2750495446e11a91ca99af054c66b441b8caa106a883c47f2235422e19691069f8f074c845435986b23f1a8dec0452379437e14290de9f3f035c7cf51d1838a03f28e7d1cf23a224ac19288b8a3a30c9c199889ea39f244c4a2832d114547361c7839b1b51092e04485770495433e32e90cea397146433e9002a39314cc29a86fea38f075c390876303d1471632482eaa38708e428e8240a383093c66d51bf8126023c15551bd846e3eaa893c4ef09ce159a666c06d06f93306660839d07223b6a660cccd070a3302881c01b02a2449a790c581078d3c5e2bd851709fd3bae29d837e9ad701a40e74cd7841a0bda667c22f22053326222844b1ad533167758cc519ae0e5c6674cc59dd6332465e838f19893bae78b8cd71dd6333a78bccc919753bae66b83a91dad333e6678eea99af0e7466b4f0b87120e6c6da4edf9dbe0e241c28f209dbf3c5c1cd8f0c99af0e8c1c58f0a999f0ea41c88ede9993333c66b83891991333e1cd8385199d304e5ea8221043a304a406c0d7039d1fae40687eaa0c3170406587b90f6e1cfc3f1883520c203d28ddc5d309fd46e6259849f893e133a8dbc0cb080e) (ReplayFast.packedGroup 6 0x2f4e28e85170a02138426084c3188a2f4c5c38c6122da00fc22f8c59086618041b5935b9fbe104a1dac4c5098215d41da47e78456474a1dbc08b076d102e26287690fce07b4205821b01ca021a9acc11700514d5e23f8b44a6ab1c6c26446058c0a0ad29a9c28321b94d462ba83baa66712049995189808a018c8c45261a4c245ec1fe534f868a194c37f534d80de4d32905c55f0ab213fa6d7cc7504313206640920b1b5d4d362a1837e99173bf40f84c81991632041c48c828cb31964237534b89d6138c2b64c9b870e326a246c40d09194d26309860f0dfd182629c82168c0f182430386fea5130754384928906a54d1e0e883350152066a9a2c691094a1ae29a1c1d506620d42826c1d5080a41329a0c7151f314cfe18e81230d4e1a8420e5007819e401a3dec5170acd1d06327864d09fd16ce204870b0f7a1d0488b45a38b4616ca80ec715203a19343198680a67b052c329901902ca0b448864fe783aa032c38585c1080e3f9a7b2cc631eca0ee299dc5cf26731c6c2fd53378cd24cd637285eaa667194423752fd809a3fda73fd2b3194639fc1d18e48a5674acc1d5839f19314be697c92fd045608946b95331886210bc6a1532f8a7e1bfa98dd31b0add4cb629c8238a6570f8c8c183dea65311e46af5327a1620ab42ed927e82e704e40b95325a24a00a480d8063055905ce0b984bd035d43e60ea8350a0c30754385906106a11e062e1829f0f02358e3838d629abf1704383854f0bd620cc41c87fb21f135566aa8d5ea35f00ec8d781eea23f13e488f53238ffe43e63f1920c82e7031483f90f9097e12f49908172a23f13ec88f8028976b147c5da85b8a6430d941b084f509ce16e41ee531f8c16107298ece451cda111c69b531b847214e42b352d789da159a87fd2ad0a6e159a6b8cd711df533e667c92d721fd479e323847923cd414682880f6a1f312f487c84caa63313b493752eba5d6392c744844b1a794c5e2238e46a62b138427585b8a627021c02f806507fd44a62039128a5f338a497c8d80a1f341fc241856f018a02f405a80c121f14c3e1c0806907f943e69878f4d0a4a4c4c1b084e9027243e2989d30f1f724c460af82dea61f3cc4960930d80ca021a8f7ca790a9e29da872d1ef06a51e0e7258e77086a34f2188c1d1066a02a43e941bb8dea1bac2fc41b18646091c38585c303620a740da81bb21c906c63c18fa70f4a1ec418881b120814c2e1919098a613156c2b08696a60f120c982c71709a146ce38a85fa8267145421a91b2825b04cc001812ca60714dc2b553018a66463a4f0c32713c1064e0c781931a6135566a583891aa94bfe6c88d89071e361a87dc09f22f643ec01452b593c629c41968a5e94670c9c519522d8aa6179a5c6c0351719489e2c692b4a407195c9164f8d8cae3e32836c5c920d9440e32a9102a32f143c8cb51f38cae489a8eec6a123b91d8632e92028837150c8f9415182a2106a0eec1dd0ec14bf66ec821d1b214bee290836ea5f308846e752f7a53a19943338e8ca5eb011497652df9cd63cee1c28e589e733ce496f8f3b04da343a67cd0ff087e11046a14cf1952207fc544496f92de25dc207896499db33c413e827304f233b2678cf3719e209bc67c4f3784f63cda979c09b062604740c252f180ca3baa977c38507363b0a1fac53b07ea476296ac06304293c9e5648ad3064a28126b8cf27086a35c2055c18f026200240554f6da5aa3db47fc52e7a5ce38ea976c52303f54bae9758d43088a34ca975c449088e3942974cd891cde08846e952e79b0608846e84a5785fa295a972c47b08f22d4a29ec53d04254b8e529832513bd4b1e9638a6c844f325471482271b9d4b8651e8a4905fa28e296fcf3904de3cea96ec45f024517a62f49040a5b711141b54c7398e20e24639483b8aaa154c5ac45e9907617a27c1d07b153d2a5e54e89f3064a2a5a66ec30105fe2a3a663c229191d32fe2898e8e842b14f410a4c7d9d1e112c6a04c7b9f06144c28a8e5098f332fc63c8c7b086631f265fccbf089610d466e4cbf998e10dc65f52d98bc232a296bce83089634ea87fce511c92110c6994ccfa1fe333c653822b18fd4b567fc84370896391a969c6010c5d4b466548c7f04de324a956d2ad1c8a4b4464c52ada55a4b441c28c9aa55b4ab464f52d187220e7472052cf83a6191c1808ee8a59b4b341d3839919314b3664f83a11c894b2e738826f1bed19b62a8866ca593145c2b552c794c20c944f252c59bf638ec1358d90a5834b04961cc9f1cde0e8c72252c1a5820e6c1d48c98a583329c1ce8e4ca15f494485780ff101a49ba31fc6f50dde1b3431f863720014aae19292aaa57f29645414cb3a57e32dc656839b19654afe95f83a907463ada95fcebb073a3b2a951d2a31cfd4af69288166a57739ac651839d1c914ae67a38166a50b185c94252b78a1e07ba95ac50d1b614ab61c58e54a1e343c472752a59b1209ec6824e5da54a4ab472e83871c994ab61c9839f1c8137f66fe92aca567329c1d08e4ca56336446fd826f1d154a7e6f9826f1b0937d66c3826f1be93cc6798929f1c9a0e1472e4f319c8a39541c48e6e9bfb3cc46fe826b1b254abe6f882751c793cce1388f331bf94ab66f88e3d04de360a7bfc70b1efe410a955c16d181919b6384866d06a54aa637e92a7a1e6107a83dd07b13f2)) (q (ReplayFast.packedGroup 6 0x19048da928d0c361b9c37184c10dba130c7e18b47095613442398b4b0c0e173c5ae89d906aa2cb25a5c6e70982130c1a0834517aa2d9c5968b0905c619aa209d28d06db000c28c852509c20db48b6841293b30ccc7e5885d109227625a3c4c1098646e451749d98a9e19a242dc1830172108442d49d78306216e353831c90532184408c7bb06a1014e8dc8052881714dc8b64053a51a1304261805286db102c1b68c348fdf44d40b0440b8736102a3f5c4e909f6190220cc5190c81104e20c839b08251d7e3058fc886eb0dd461683a518690dd61cd839918bd000e1ba8003094312cc265417d82fa00a2234c469185a0e1461f4469871a0e6461143f78dde173c341923c876b0ed4616839d16fd0ed61d3839916ed002e0e283f70941000e26084c30006002c029d30716bd002e26184c10ebe000c5b08c070c4a2d42001c7eb06ea0ed423684d10e361bbc98284cb039211a43af8003180e014c1bb83fd0ace0f2400547eb86ea1f5e37684d08ebf0dd4264c71109761322005c37500161d7a1dac7eb06ea002c0018c07076a134488a904f0dde1bc438b84cb21e6014c2118fb709da0f242b3875f98be0e6461a43b586ea301c26083b509921c5c38d87110fad0ed61ba84d109761fac1ba800b0006301c26086ef0de21c5c38d80530ebe43cc1ff83fd0812107c1bb8b550ace0ed23f5c375180e130498284d10e361c4402980d70faf1d7c2048b5516c618945b24053898a13040298b3c8ebf273c4eb862513b10ed61da8c5f079210fc61a472b87f20fec37c81c908e11c8e0e284a0893f0fe41fd86f5216502e60c180b886eb4c1c23f8c0706ea12cc26084c316be12ec5a8862516c10dd623f8375093e11fc60384c509862cec26284c3168e18948278b4880a7131426080528a971a7c35184fe895f173c1fe44ad8a2610bc35a92d28833310c1c28c34876f035c1ff43b598ca11142248c35226e2eca1bac4c30982301c6468b5f16a213042618625209e2d821b6c39d1709014e5a586251699002e00584188057040c7b3400b86da002c603850500060dbc1eb8f4d079200ac0288053076a0ea45bd8b6d16de09ec658881486db0dd41b6800306de0eda1b6c3a90006301c256844906de0db2256cc070a0a002c2f086b10fde203c4088829107e3e421bac54b095e301c005839b0bc2141461884ad0d6230a45be8c2507522ddc8b784ed16d20dd22a5c39b00060e3c1d48c2306de2de2257c3a517f510661cd8bea88270e3c611400b8736002c5f5440b87522dda1bac4c10986117c67183bd16a1002e00583d907aa0f2c001837506de301c1db844907520db21dbc3a917010dd6001836f06ea0ed61d48b6a86eb0dbc1ba83b707522dea1bac36f0fae203c1d48b8106de1304257818f06db44dc5b640ad809a3d32005c00306de0ea45c34003980e1fac00185211805000e294851b09c213040018bcf015a317c1d3838d170a310c8ec800b07920ef463286b108762d5c38884c8815b14a428d8003179e139428084c50986002c1e683c9173a319413d8037095a1ac462b8f7b0ec61dac3b387230e6e204441387ef0b32134c22484d908122ecc0569143000a0dd4621400b989a15d41da87c9104a2ea461040038a5214041c783a9074a0db420584ad00062dec6258bc318920f5c5c98c5102be2eb2001c60106be13042618575076a1f6c3eb872b0eda1fb42098419086e002c001875f0a964adc5b78ba31791102e2f0852909c61404270885b08162e5c1da8b7d0f921ac44128b731f120f5c5c88b6b22de2e625cbcb7b189245bc61d4b7d8aea0ed47a9859296e72e046208bcb22d9102e2f08c47187a15d41da8bb10f923d744128f891f0e164c5cb826904de1ac41eb91a717bd0db61d283a9071e0f345cd84e10a52216c272850106da0f24205485b96de2efc5e4916f178d102e2f0885b17620ef4205860316e645b45e58c1d18a64a146054b7396fa4a145b94bb186f647645bf845f16f9216e5c88c4104f63fa2205c40b16fe2df422f841c88171784032916d179630745cc8c5304f600dc7e2840b176220b442d4c1d8d62178422f8b9704f63f325e5cc5508be31725cdc3cd0bc20ea41c7852909d2139c28084e10982130c300836d095a0f245cd8bcb1702310413d803700ca476420583bf0fda00a4081841897a70fdc9374ba984f23d525b4c42f089230a48a18ba88fd71fac60343b7898a13041db47ef89824d72209c4c10986180420947eb89c22da43f5839d07360e641c28b8518be310c8b6845f18ae130c30084c10866104c3f7874b02be2ecc01e91908fd72da42708c35071e0ea41d28c2316ee311461644ad8982130c300842f095a1fac20944ad89821ac421784ac975702540144b6997d6147427484e709ca14041ce8399070a2f4c5d58b7f187e2da45e491df00ca00fc6178c53183a0dac7b9844517623f1462e8043022e125401480db1ee930763e3876d1f2a30725d5c51d09ca13845d58b6f16f200fc6178b7d08be0e0400d8fe0985f13042618c2e9757147426084c318b22efc01f8bab187a30be219860126b620da5d5c03f09ca14046308b9104f630245ed8cb1088a112c61d8c41185e2eaa630c4c118c220dc3df87c30f92203c1da8c3b07a231049aec6b109593186225815f175531662708c4588fe45b25d1c15f1745) (ReplayFast.packedGroup 6 0x33c1b283670eb6229449c8145120605d449e84b309321bcc8314175802e23a419f93071286009438085ed09ea2074433877b02da033c3ad8915114a0c1c0c386ab095205d248ac8a512721dec1969307128646e449e84a9183a24d240ec4c1098a24f48dc89308ef71dec49c84b7829a12da3bdc94103661dec98389430e0213d400b88e9067e17b4012836706ca245405c893d098220743fd91e6928317b41b38365122a02e449e816f260e250c3808025002e23a419f84f50982219c067875b114a24e49208934914b04f425b477b86ce0d9448a80b9127a12a40b785ed260e250c3808025002e23a419f84f50982207c3e890470dd21e1440d874d06c624c400f89411e0e21fc9a3877b1f6117b61b283670d2630b227ac01711d20d8c1b285bb0b920fe449840cf802e23a41b183650192033c43f8f071261007e1b183651849005e00b8b1d209e3ecc4a3801f18622504614893109ce13d41b1836511a616e42c88ec51d920fac766401f802e17b48278fb3128e229406a832d066a2454469905d049e0a9c37a831b0572007c0f98c3b817e0a22618c7dd002d2dbe2c680a307c11f762e88b6e8e770ae416a45ed8bda005a266c36306ce130c262894f08fe03d225bc36306ce11fc23543dd8b22448200bcfb3002d0c469168079205503d60a6846a804b0d8c1b386490c8e240c6198938802f03d443f871b002e3e6425d8947096624f483f88a5094616342d788d306221c049838942802f41fc0128361002e0d941ee83df0b5e031a0bcc4b702f103d643f80f500e630a449889410b82101c065836106c60d9c26689470e0633142a391270bd62eac41c922b127113361b18711097613348838c8d08e624e46af894281eb21fc4a08c291262170420380cb186203d439d873f0fba20e481a8d631272250c328847d246130d6196912098630744617c173114930a62ed8c28985b245434880b9127930a61b1836501c21002612c5cf07f105e60bc849a98470d8c1b285bb0b8210044a546d586c60d9406480cb0da9308683f80c52641307e09c81aa920f241c619895c8dab252c36a88f093b31384276855913b13076348902f0e0218944019242982f184c20e4c0ba1923bac1564c078c7a1a12601c5f90bf614dc8044bfb8a7e19748b64beb88fe36ca5efcd61086a3c6a5e7c09d078d2f2e29f865122d915ee2bd857d0dfd2c6e2da85a509fd28ce150909d2331285e93d8a33142e0ccc58d4a33864a28ca5e4c60b084518e637c86ef0d0d18ce319863909fd2f1e6df86631b8103661a380d9013a073a5e1c65108d92ec62bf8bb0977f46d416a4bb39b3e19846d14993932a0bf44c942b786120adc1264bb1a332098404b82ac975b035c2574bab829a1944240846c906315fc14290c28bcb1ae441885e480d7052c0354ba39e663f4a42ac8551b2609dc6874b9d8cba485a5cdc2cf1ef107ee29381fa9733157c3a04b9789da13942b34b93842e3d6403382aa801b02240064b918c1612442114b87840e0ab25c2d1f320320b5416c85270c812e06329886a96ff075419780a920a11dde19290428b3309cc2cc87770af11f4e25487d296fb097c06d926096f710d45ed42018f1207643018109102e1c84100913c96f313b4272856c8bdb03542f64b778c220b2a5b9c71b0b5e17e25b7c0d501fa1c6c84283db0bf117a620385e8963b035458e4b6d8c02042c8a741b59bde38241848e1881ef010c9ac40f181e206d407b4b6b8e0e1ed43db8849106a4cd43374b69887a10ec6a14b6783860c725b2c70502de12a46064b63819644a25b0c325208605b48714b5f8d4248e22b4d3150ad12d7612f8b57812e49aa5a8c21d043e32525a6ccc71b9d2cb632986868927124c20e46058a1e2cb2087c10f0c092d2e75d8eb7071e3ad25a4c55d0ac613fa5a2c7eb05ad2c0e3128b02965b00dc13d8cb48943128476d4b2189d6138c2b34b19a19e106c3b04b098ca60bd2517c2bb05e1289e84f81a693b340042fa4805806a063405747f98a1e45dc8cb475f8e2a17e238fc67d20711b9e17d81ff1b9d064e0c98ce9032233f2371c04f1f551b7628991a925a5128678984331e1d105e300841688d3129442c43b5894e42d21bac8050ff1002e80085fa8007130c26084c50016000c9ab800308fe12cc00590bf098613145908b3b209e05cc5a48a27066612ac60f41b78a6e0dea001c4a1000606dc292800b098a13042618b45099612ec26893050dda1d7c320417d830205f21b6c041175506de00583b506ea477c234400ba372002a029c761046a15ba005c0530e2206dc32f800b0dda000c32086dd06d906de0058053036e1bb436ec47f029a05947e28fc8836f1304261871716bd002e02980030c36183400587170e221c7c371847308fe1bb437384c1036e1b742618b61165a2d7c5178c17098613045848b2c8dc7014c38f87110e2e002c001860d0dda186c37184c1036e1b7426189d916c22cb45af84cb094628bc5a38b0985fa418c5844a2f8982130c1998327145e3cd458c4b478d7641e487e49d980a61c6c38b80030c16139427686ef0dda11b42b381c909960ff41e483748017000c30580530dde1bac1de83f900160ff2029d28d00a6130426191b916a1014e26784bb0986014c94684c123722d82029d1b900a5104e17e866a80a7000c029865f0826)))) (q (q (ReplayFast.packedGroup 6 0xccc8fe893103360c0409280a320e62312124c4f909ce1904124846907be0e1421a891106c20d8c1b3833b09410f7e124836308d213e4273864107bd11a612484f909ce1904488836106c60d9c219844b070a0e742508d5702be332a1efc367070a3c4219dc39d1ab2057c6684249849212f4124836106ca30841ef4249867613e42738641089e0d841b1836506ce092423484710932189445d9263094e3bbc76e840f07d625d4395895889330d841b38ef91de6121c45984ab24c511c627c84e70c8205d42278361125a249431284a51df111a627c84e70c8205d4227836106c60d941b380b9093e24b448c86251fb5092619d84f909ce1904227836106c60d9c1248ef31db218941f58959185e007c4488409130109261b084f909ce1904124836506c63f6c25984b708e2103c4a98c2f003e11a4445447186c20d941b18fdb129e30bc00f887e88d310244b7424982ea113c1b2836704910cee27c84e70c8205d4227836106ca0d9c19d8ee31dca0926312892d017225f4207824886770d8c1b28367067610cc1c28f00867713e4273864106c60d941c28f0284030d9478c41bf860219b20bac17302ea13e4273904f0c8222ac0df844f0c4a0d841b38ff9037e08040128327089e05d4455862509f2139c827864112220d841b18ed31d8e3af40af838b197108060ba81bf089e22ac31284f909ce413c320836106c613bc76f41c391be0dd423441bfa09e05d40b988ba82eb113c82781bf038605d43838709120e26020e1c36506ce1a2c34a922912f905d6227833b209e06fc4b481c302ea0d8c1b2836704022564614801f237223f44c0872b12d625f42e1890d12e90806227833b209e06fc4b481c302ea05b41008981210a12cc4be847111fa005c2e887dd064a22444748b7311c511c6262833b0b92207c3e8847084031314227833b209e06fc4b481c302ea170440f87d10402224461684b312fa11c642c8249896e25d2100c4c5089e413c0df81750676170440f87e3019612dc81a8974838705d4488836306ca0d9c25184a712fa126c24c91b9185a42140e186f30d162564448898108e213142e084070e0e25d4991881e837f413c19d844f06c60d941b386930e0206fc25184a9095630b4842895f116e220c4b2849b093246e40e181c50de6252c36a8c2308e2131440f922b12b906fe0df81d3128106fe0df84cd12aa252c45b844f0e0208044788017049217042e285c70e9225544b2801710e20cb422787010d2605b41ab88610d7621b461a861d10321f74413888311d216523a4c32d1021092619687010d2605b419d8867248a1d5c3dd87ab0c46066c5b391fd0e92422a100c32d0d2605b419d836106ca172443388630eae20f40cd8b6f186906fe4aa88b7065a113c380869302da0cec1ab8c29185e007c478888312ca074406485c312ce06fc43392450eae1e1c3d5862303362d9c7d8829f2116022401a810504920804889496786c60d941b391b90e560fe44b585bb1f5d255627c84e7209e1904227895506c20cb431283671a8d2556349844f0e020cb431286bb10be1d5409290131281201e21b88069287153c7ad490da47e216245bc44f06c60d9c45b49078e3a009246fc40f242922de3238649120d22361b183670c8e1924486480786c20d9c773844b1e35113e4469085097612cc4bc84b7089e25c23f9c433070a3582227c88d20fe22dc4b38983095613e42738641003e25541b0836306ce103c81788070fe6113c46f83731e22112c76c48df86c60d941b38d5b1aba0fac6ab444f911a007c4aa871b12ce24441b18367024a113c268815f06e63c141ce8cca911b250461f84bb130612cc4bc86911286128c4bf833303a6223446f859120f9223661f894303a612ec4c18333111a12cc4bc869109460d841b292930b1a41f2446cc3f128612cc4bc84bb13061a44251891106c20d9444681d118620f842c6877b098e0d54012833320f930c661f8943096625e40b784bb130630c425180a312820ccc6064c3f92ce0d841b290bf004a0f7c8278983184222dc19984ab1c7105d61b183670c8e05d2277c4e709de1c742b34c3d8c922422618c7030e0225fa4b5c4c3098225aa616d085185930be1b183651e0d30b61b0836507be02fc9904b9f8e3617e25b3c32d202105d63248174921b25ac619890c8bd317042f44947834e24f60e181649223251c49e8910928f11d4488c4731222251a58ec37320d924f623c893c928f257423d930712e1250e25e88b692833ecc012493da60e259a49cd0a521f124d649080b912d524c60e9816f0331245634887050d7524461b1836701e9240e870908a91d302a460648d38a2a4802452c65305e51dc61718771021d1e2e00b88f08ee31e2c3b8805c8e9300d43a4488782ee0c623bdc77b06c64b7a077c19d03a203ba43fc96f0812221a40ec1d7006e022c84747a58a2a2e7a3bdc3611c911d6e018850f22ee07b235ec2b905e60bc43798b668bdb14540f645318de61bac341405d8a62017227ac1f3047105d64888c3312e90096012904f128d033e0428100804b30bc2f6801711d20cfc1b08365260e250c012870109ea1dec196881d1036218c42b87a52112234c06781d110fe02fc94983df0b1a128c35e40cf8ef64c1c4a187010bda13d400b88e9067e009440e88630f4a422c158886702da) (q (ReplayFast.packedGroup 6 0x1f4c0ff83b303be0ccc468893b0952201c14481e10af20f6c6eb4811817e21f22bcc30703be07840f18d791b9637b41e88deb0af23d5c3b183d71812379a403c719066623440f181df17811f4e480833311391b5e461833311250fc638c83630fa60fc40ff86d711791f4e0f281e3063205dc18d868b0fe60ecc0ef8901119a242c44e81d309521f4a36bc1e503c60c640bb83b31186231c449870503a61b5a3e9cb650fa641f21f8c1e103be35d40f18dc9060e0fc46f288071bc60f3c1ea8de11bbe15e477e8c08900f07940f1831b0dd6128c26743f183c2077c38c8307076607940f1831b0d160c640bb8dc91aea2f0446888bd11b2225c17d84a903a62d941f88cd9006e144c6458c5a8fe707940f081e306360c64379920e8fa7163405182908f7f227c054887a8f5713a4278856a8e331c640f281df0e262d123cec1e503c23ffa3c5c14d26651dee70783091bed1d5e38293428e930c9c467472b91a2251419589128ce3129c42c464b880e24ba2f4c32721f10d8e0b9836289f3077c27481e109e208e42b5436386c6449437784cf06c619c489281e12192078c43782a70df2435c0f281c50dea0c840e486ef0b7613ec013801d03be008c00a84d108e6413c259842309f2192c39585e9018e0f6c145472b911e21e443d88891102070c442464b92ae24144a4894d122e070c4a845e98bd2192c44e889f116222a40e188b88c971cac49188ff1236249c495833d0c961c0c920472b83be13a427b81e30e560a242dc472b83be078c79c927911b2238446688d50387192c0e145e983be078c4b9891f115a0cb40e885e91e7249e446b45e992da16342f48fb3126d13e637c925686c71cac1b188cb03be078c31184f91bf9188e0ef81e321cd13e61b184e909ee188c2dc86ab09f11cae1b188cb1f66239c191833111ca13bc47c462387b642121b1c1df03c60d8c31146d783be078c14582890b1a028c3e946d58d361b3a311c62303ca077c16b4695818a4a2a311cfb311ce1a5447c862306660c9c44d86af11c9188e36a862311351b5634a88f90c363ecc47386d511e61b5c36046d59f66239c47a869511f2186c38583b311ca1a4c36a86bb0daf21843dd8fc68dab12ac47646c189522452357c1e503c6221a34ac1df03c616dc145466d83c23742311c1e503be04e416a461d83be078c61d43dd8e060f721d9c183076513e682788f889df07940f18fee89cf024407e40b1802e139c03e9109016242aa273c017020203fc06980b0899b1b0436b86be896f14e411a8fec8943117c858449f863a0c642c391a6893719d433d86fe893342c4238cbfb10d511a669d8b691a79116e023808687e31c147b7834c87df33041f883ef1935113e00b86a10d4a482a1f8c3ef19760e3465e43ef872a0e9c1d08ed68327064c80b43df8b9e46ca1d9c1e503c61a9c1904367802e072406d80df02ce03dc0b2436586ca32b41cb8eba86cb0e2c1c48cb686c716bc1454361846a15aa1abc48326790cee32588de802f005c48884830ef5080625d8c8c83371c3494d41798152091c67b417596a22d3205cc79d0ec9009619c816f181d007e32982f6802f413c012836706ca05d449680b912fa005c25b8975081e007c0cd836306e63c12012c025002e113c312819b09f2139c3208361096e0eca012c44f003e1314380869109f2139c320819b002e18942528c4f02f24d1442b836104020fbc40d86490c8e0cec01284b7121105e61ab84a3002e129435784ab089e1894380801f098a13e4273864102ea2444842912702f222344bb85c10a9e319c88e417986ca0d9c05c817911410d5e1ab833b89f2139c320819b002e113c3128c4f0402007c1b083ef0e02131425b83b30d221aec19d88571036191c61e43b3803e05d41b9836506ce24d219dc4f909ce19040cd8017089e18946278201003e0d841f78701098a1aec42b881b096e0cea1b0c3631e190d5e4a084b70666005c2278625003e066c27c84e70c820d841b1836706ad009600b844f0c4a007c0cd84f909ce19041b0836306ce30cc7d9802506660d5e7768f0d1e3610d43f98373027222ba19dc175089e190c323892104930ae483141b3881e03be22d81b91fb1007e00b819b09f2139c320891106c20d8c077801f224e331476f921f02be201c6aa40ef802e066c27c84e70c8205d4227836506ce256448c862501723c6c4a9840f096e253a00bc19b02ea113c1b28367116e24744b480b90e02257c26086910366005c4a58c29003e23c44b285c31285005e0cd836506c6005c1ef8efe802f11a40cd844f12d21c041b3836502ea247405c895f0d2206cc26088b710e213e4273864106ae0d8c1d984710c4618741ef8f05090e3c2425e88ab067617042e385c907e2259440b824911e21f743df801711060dac8e58333006603ba19dc1b306ce0d940ba891d0172257c34884c1089e1c0445b8911103e1ffc3f1920d067511c648883631e1a0fbc1c4911c88d3066c1b083631dae0f7e1b9833b896e2572124c6230c3a3efa0d9c339067e1e2a0cdc4b7049225a41b1836502e622ac0cd894b003e3c1c4b284091105066e001895d06ce0d940ba891d0172257c348844f0e0222dc4888373080610144b288830fba23c419f85c9103e206c3aa87ff0f6211740d9890706ce0d940ba891d0172257c0b784a9089e) (ReplayFast.packedGroup 6 0x220e28b85b8910301b46b5487f83061a9c925487d83061a9c24e8421063921ee054903c90f31fcc0d44589813e1624131487781be00a212ac5a304aa30dc27f48758642073c150902690e7182c9028fe2800f106c7ae934c80030004003812e89e313c4274856c90e3157c227854b030921be37c86ef0d0121a627f86990acd1fc629c81e10a3219e47b186070b0e13fa1b0c53906c114ee29d932e89131fc44234375a52a0dd42444017802e43ea319c0170c65219e00b8b1a8b47005c2d14865802e2762431c0172195216600b8b9881ef005c07b4857802e2d221b6c01706d9152e00b854a82fb005c0be481f802e289a005c0170015204600b93248fe7005c84f47e7802e4c223e9c01720391d0600b87408f7f005c83747a9802e482a3d3c017257118fe00b863e8eff005c8324157802e055a39ec0170e791d2600b90a08e57005c93e4729802e335a38cc01724b11b5e00b91ba8d83005c80646bf802e3c5a357c01722111a5e00b910a84a3005c1284695802e3f3a345c01710c919b600b90008c97005c4344623802e1a5a30ec0171e9117b600b8f468bd3005c7a54029802e00a227fc01709fd17962a791188b271ac4269457997aa2f341128bb889271bd42fd448f8e0a17a21f8c3330d810f761998b648767032c826434d8a324c021a5c03f0bd90c36309849285d32dd45db42e78ba22e1a14cc5090fcd09fe0ea92a0829f053c517426d80062fd2123c017052a0d8c80d40ab806a02aa10fc705244907fe8e68f0a8363193491a419d8e1247820bac1751ae636041118c7e82e34b2c6c440e58a1a164a011ccf704d633ba00ad04f0046005425182e903fe039410f871906c642146468171048e244c44f89271252074c2e185910a9e4a620b8c4e909ee087c13485b900460ba40ff80e50e32078c7038591124e22d449f908721c23f1a011c21f04d213a427b830d20fe16e200ac01503fe12f471c401585d207fc10f836303c6005484c889e802b05c417481ff01ca087c38c8363002a244c123816d21121ea43d387a30eaa1e1442b934707ba21f449f8f3f206e24ba00ac17103fe039410f836303be3f1c3d887b31f4e1e8c3bf9089002a008c13784b31b4d008e10f836301ca3f1c3d88fa70f661dfc3d19089002a20f43dc8755036207fc072821f03be369c136819c802b05c417481ff043e09a41b184e909ee078c7029037122e0054703827f0b723cfc3df401585d2039410f826903be008c0f180150b2233b449380c707a22eb20b8c2e903fe039410f871906c6077c0f18171069a1c6410f80e503fe0ba40b8836303c60d2c48982471c0a06c617383db061905c61b188a31162227c348824720ae05c40d887a90f4e1e8c45a87d10f0a1ec4247903705320ec45d688a6869b24ec4918705048e3cf4955827b1af90d2e0b781ff01ca087c0ef81e30e0a074c6068f3719b10ba617382e9061b087c0ef81e31bf90ba60f281e306361bac1ed84ce85cf07fc311821e83ff039410f82690e3207940f18331066a1cac44388a281cb087c38c81e503c625140728323065e24ac44388b881cb087c1b181e301ca232433681ff121e1fcc84c892a81cb07940f18363043e0b9c123892b0632039444781df03c20b5c17480851f8219f411f42e783ca07840f18dc91c02380c1718fff121d039610f83630e3225140f180e5261624aa072c719128a07541b180c901ca087c134833f03ca008c0f081e3002a0ecc18c87f302ee25ec0b5890f018e22e4260832f015233d468982e305ce1ca41a542998e0a43e47e38872843f087c669854703c2077c11c8073061a0a641b181e5010a21dc2d988db05aa1c6c0af84d0861b087c9838cd303be078c14584e909e216bc2b3419d83ca077c0ce857909990a6610f871911a20a6438c894525160c3448983b312760d3435788a303ca078c18d868b03be0a2c2c680a303ca077c16a82d7024a186c0ce90590d7d0d3625480c511450c3638c89450d26077c0f1828b0b1a0d8c0f282e905aa0b5c669861b0a8e159409c8933127e228c2e1870309561792174c1df03ca2d1214cc71911a24a2c38c88110e32251434a81df03c60a2c94581e507660c6c18c86af07a624ec37a81c5114616bc1ed84a907fa24fc3258e6c843f1c640f281df03c60fc414c88c311a2244c10f82e9069a0c241868d7a869b07940ef81e31afe0c3610e81b485d307940f081e31b8e0c246e6421fa5161c6446180bf043d0a66186861d06c60ba41f8871909f607940ef84e909ee078427881e311c2233c3a487051ba22f9c6c18df103fe0a6410e88cd069a2e743d888d72256191c5c088dc861b0ba41f88719061a238446788770e921c140ea90f917ce1f4a186c7192516087c06291ce843f077c00e81e1002a37446c1821f010e325a174c3f106c60cfc0f281e103c6232445e88c10dae1c1430e88751ba22f9c6f88e0b019207542f48299061a1ee43d881c1225604f4174864305f222fa3a4c74911a11f4e3dc87b106c60cfc0f281e103c637446f88e0b03fe0a6414b830d119a44ac0e0864324c91b5e464832711811a5634a91ce8af3049488243f187e223243f9890f06c61c644a281e10dcd0fc60f281e3063205dc3f9871906c607841f886d70fa615e437388a2900f00e48a6457986c61c640f281e3063205dc1f886d70fe6))) (q (q (ReplayFast.packedGroup 6 0x288a587c3851435288e5a68269019e254c6fe48f9819e4d2c1348b4d0126469c86185d101aa405429c80ff008223e2088c5ed005204440b24a1383c61564583837b0ca2113a4a4c949071a0e646d4432b9b6a36aa185cb0f0616284c1958a2296a3161c37f4b4d84d204048de885496974d2c91080fc96932e2c600827b176d297652e8a7105fa2a1a5a2c3a319512c6e5d192af1fa5286e94f8e4e902325340b0432381360994131817b0ba22042185c3230662286a067c0cf06160f64042891925824ab42ad90ae8617033c18583d721090c2e042830b0bed2c4e67f82711be52c3e197833506522c4a583c26104be13ac9334b0197ae09cc600430b8ab624641854a5998fe0e746c24a33a69a4ab2517cca9144f39c41c88e5e93b31a8c91042c593b238ca08cc119058927661cd8e2e84d72f5c1358bb693070e147184023a1ce008c13b82711af525fe4bf8277130336441d28d8c92ff34341d28d0892ef09a48a9897692fb386467d82771b01215642a8d8319fa09ec71e497b9e7639224bcc3851c39002e38785a7001525de5eb90e9171525d68b68f3092e700f46944971874a39324b7c2f512d61bb437c8f4292db143c65f47a98c221ea24b5c91f05e925a648f906292cf46f48ac49659dda412c6a5495f98f20e7463c83911dc2352421b8ed892471844491495d8966416a4a7cff51ea2253a4acc1c902c9255e28b85b892ab01240b44819a34e138c40c49538a3a3ea24a8c5110a2a489c6e2494f8a7236ba4a6c13b0e31252e35086a510ad196629b8658924f0d0c37f8fa1124d250e3798942929336b41c28db6928b17b484e45b98af616e24a1c58b123d0db6020809506da17a4879846c8d4f1a9c8fa41ff83fe36f483b8db89283193c10c44f789ee13a42dc493f9ef242c249dd3491fc124de1df83fc89271bac249493591020e02108cc750421104e3248412926714248d7492f8e463d4243ac2b910e9241600c8904925b24b463983a31a4d194e329819a925b348c692839718dd246e48d8f2e9257111c46149299186112c79249278d4213fa482c00f120924962f6911e86430b2419086a70839248e9a481229243351475784371d49247e32d865709fd24762c286fe9237112c2248ef685532ec415445d58baa1a548ee82649233073407f4097812e038a48bca1f06522c3a486c90d122e3b543328ed0922f198c3338ed28beb1bc437e85f49227244c75d83931d69244e1c3839f1d8524465a592ef1d960e2475f490f8e464b740b248ff82b6073a1b2c36511fe3ad2486ce951d26198474848ab863e1a94455490b8122031a437c86f224524262919170920f1c34366425b84b622ae00a81f71155241600d8810835707140d549018de61bac340461d8c3a0cc41978a2c8c3b2cac19a8a1c823317448df804110220d1c00a8831146605ec30e8119096e0c7437585fa85bb181c30882dc91ff3b0c1d18cae91fb17c428b857f0a7213fc30884b7046a40642b648f981aa3fb4408817b1199127e2f7849e858b010403182c487d7347c68e83eb1a410b168d3809309d60b1412f41dd83ba477a47ac88910dd23ce0ae81ce893f00542ad85170be2425c27f42c5802a00a410c817b058a127a478c7f3039d23b692a851d2439239e1a182bf24e600a2472d2a51ce1238e6c48d0504ee38ca470c1cd01f9237e2ad888a91bb1bb437c85f891b748bc16d401f803e0bdc29a856691b337d472f48d78a26474a46acec11c5522c62878f851f2607b2453d1971f26164a243c27b090d067e2ba819e90e3027404c8f749033098c9a590dd04c649b4275875f0ad51fb61898290803b006c00e80190ab221c23eacb810ada14d443545998aee166239ac08b031e00d439a47438aea0d7428586011f1e3e12004cbd503b230045f78bfd180a00245fb444f8686113c37f44df8216063c01a88a70e8604c2243c08b11610026285857506ba121c300881909be1f543f6800891a30fac7b248cf81fa474409186969003493c0b247998aee46922e3c17f0b8b05ec01443f38b9e484219ecf3125e24b02185d0af25590bae2e18d6283bb0f4c5d6410d8c8e1c241f9833d20d60bf40a285c70b8a20043fb87990f76211417590fd21ea19bc301810d061615340ee48cd868a052c0e7475999b64a12391c1370276091a351c0d5039d0ede1db9312898b0f0c351872308010cf6262833d08f205143ac906a917312ac45c48cb94b20c0458044cd8c4a12ac26648c9829a4a1a463cfff118b1d8421041fb808a07ea461c8c3118a359c2228d4c918b10b42178d529187353c6b748c18a2600ec899915110821db48e948bfa5ae190245dc50f03d522e63809222916f22041bf41899fc61902083c107031204c2307c60f05e922d62258b889167018c11a905291633dec01b915a915f13b4272856a915b197c81148ab96be13fa454c02104c9229e3e487e919091b7601882290db9228e1378bd8882f14e42b54009a6a2002420b48a1832204b244fc54f0aa6279a1b5c507007a0daa44ecc2b11a5226e1808b069127061c09648918032021a447c0cb2129223644486828af3304c2bc485fa426081c7c681f503ee053c34a886290bb217c3e8885d0ff606ca445c59f0b5213fa444c63d0c6a13fa39ec70f0b5a1cf42fc48878a22111435890f7106d221632384791dd1) (ReplayFast.packedGroup 6 0x27a697b929d1c52198471649e18d2a0ab24efccff006a34ca4eccd0d1b2209dc71d49838aa6153c537497b9df6112477a496f923e0c8a4b5cd8d1a1209dc71b444f8e2a113a43dc32f10f5206621b881890bb129442e402583a6009240fc015103d0bae20482ea91bf005446f4107806a041a307c6170c1d228e28788a28bcb1c1c2f24863a24a218a350c4032651055e32e815684a30054128464b802a192a04fc09f17c517a635085e890df21bc5f1490985024972262c5d30989222e14189088c2b0054445411d8c2a04724a2c01509fd0c7e0fe831e9273074449c481d86ba2072012c4c100490c46204831091d310dc5b643f78df20fda44dc17b267d224619788e8894f129c60e47f984f61fe23a4d2cd257518fe0f28748878f005431f433d92322a82195cd851c9e09ec67f41db8c06076a17cc89b15fe0bfc59440cf878e0f82058c011112101b61958dba802f01b405f801680d725ac0f082f0802f01b4833833d019e005c92780b111ba0be41a2853923a201aa495c313051502c600b81e500da0aec0584929886224ac77946c18d8203fa3d4c71503ca17bc3d447bf8e022d1a191d2490f7d095e53c8a5714cd046612b828c802f005c05f806c813f2f541118b70802f0464191806d096e405400a833d05260a3c898804507c206ec8e8809f002e006c35748ed98c6426c7c2488d8ab21c5442c888c90df2f5410e8bb690cb288417f8a0c8fbb37441128e3a8d3304dc0b245f58d3217d2351ca5f14a60bf45314699a56a0ccc1928a648beb27a44f089e28bd30b0418d44f199560e84728436d9e4a24a480788c2867b16bc03640718bd2117c0384119a4ee01b6278806d02320cf48278a4a867b046438e806d147a0ce445e8705210a44543ee871b24b611fc1b68473146e40145248a411486052c51f833d0c4a130c32385c90a8e4d2c88e896f0d26452a1b6c06d02321c7451e836d14720bf492d8a4886db0db4278c0850913212c07f80d101a62534838436d80da046492d911508fe1c6c191900523d206dc70e43238e360c8c19e9084864717dc5d683d3207d066e2b28cd30336334c38785f52222219443786990c6501ae0358b6480db0c8c036810101fe034c05d90331fba3fdc956432380da333c10d88ec80db020403e821b00da0db424488b32696182481d80d506462332244c21b00da284c99c436d843601b4509912d010201f438a91b30ab222cc304806b20761a8c9a78587064501b688a848924b601b438e91bd02320db43f9894512350db60ae821b09121f5417b851711b901b638e821b09e244c480a808100fa04647cf903f06da102c232853702be117c036871f1eda1fcc6788dce92a744c41c6436d89e2035c5d68f9f207e102c80286ed0de20db21c6c953071a25ea373ca91153a1b9c544497f802a1a5a4bccd8317b638ba4a2d13123be25e470d433d8bee17ec1ea833c8913086c2fb92f90a464952226c489089920860bf8820923327ec1998ab891fb04ec09b80288fe7337455082fb1529137e1a184de8fa70c04904419b8fa6193c0cd46a78b96173447a449d893a108435343f583fa084c18fcbd51fd50b1629d893483bb17cc7cd8f20823309a406788ed07ea16ac3f983f502320f6495682c50232246429b90ae82330b143f9871d002a03e408c81dd04d602f4059830b00fa01044a2802883bb1fcc1fa83d91c5e38cc4c183f503ba1fca162c7f307ea0f6496087f30e3a00541fa8041092604641ec82c5017a02cc1858f31063e01942e242c58fe60fd408c83d9058a4b1208cc7f307ea09a486f811920291fce08083f5004615fc4bb8015019e09a43f9851711f91fce4ec83f5004615fc4bb826911c6493c8e887f312fd27661fa80230afe25dc00a80cf04d216a44ec88fd8be217bc47e90151762277c5a549d99c7609a401183f50afe47449278e3312ee0e9471b87f393b223ca26fc5c711e506b600a81ad035e010c3f943178862137a08ec317023a0b2a467d24f119d248622489209437181c3204a138ba24b524efc741089d254e72a8e45070e39aa48dcd891ba6087471048f98bde17c460192ac871b0e641c68e4087eb0fd42fb46cd802a18cc36648d9890249fa396c0310e590e0e223891a812b279c4ef82fd13c501b63b082f70f7e01b404a8bad07051d7e27084ed0c810f1e1e3849707cd0fd60678269169a254c47c855f26820fd446c875f0b9e491c77592f11b2605c400792d11e9a0e7494f495592aa1e9a46cc3f511f24d0413480cf169a254c3af92471b0e05c41c8838518fe44c450d4819805e2db21facb4d10322c3c46c8a13079a1d7c1fa8ca9073a393a3afc75f11f1284e13488f926822c3c5d68a131fba003c8ef88d91032157c0678b4d12a632a41ce8f4d1435284e7ee80190e2a49b45094b0f903223645878e5f072232a2587d1311cbe0e1472748d99ce2206647c9341169a033c46c8b0f0e2a3d8440c4b0f91f24d045b78b4d012a2c3a5b7c8d911f24d045a680cf175a2dbc40ccfdd0032003c8ef826f0abe09a440c8c931e9a0e746f94b6f91f23f7400c9341169a2c3e067826912a620640b848d984de2c3c47c871504d2033c5a689530bf24d0492388d919260e440b84b0f91f21c5413480cf169a254c89885f92682491c46c8b0f02e12d96351902894471be443548f991f2)) (q (ReplayFast.packedGroup 6 0x47c1904a1985820c72508c5bd0b7e205a507c62513f928360c88e3282eb05d437f46d58e2212d436a42a5854a488232bc4ed0cae494a3bdc77b1c652766810862a9373283c51582fd1439263e0a5877f923e1dfa4c4ccd5131226e4192898e93270c9451446fd839a1bf41fe438187fa0fec2eb83809287185c090894288b7018c22d4469941a11a474184491cf925565168e6c81bf3d7420d80de862f0c5c73449438c461b5c1fe493793a2100c4e449279cc20e44655491d9ce61ad473649138752399a47cc8f9006a00ec67948f99a5600dc67548d9994a03ac68548a99ce639b42178e6890ef244c75c43ff8c460ffa432c0290c4624da3c9c91d1cd6295c72246a7943233fa325c03100f50b26164917486fb111444e42c9a0161a9a06ed32701ba03841be42a78c960b2415346a78d4e4d3427091f885d30d0c17485f48eb345ec3c9475188963912153c247054d08563c18431262d037e1fd83f901be08523a7c45f08411a9e805934d0c964c64153422d9b1239bc1168c9e8d3f363c742822d1949188e06d8876861b44e431542c5861a1d3c1628495254d068e0d181ce8b5726f44ea83331319156631186ce8a9728a4204898c8633336c942831885f31d648af41c385720924379831a832f35c47788d650866354207dc19701f6005435391b282eb161c18a88a916ed03ee0ba85af01f505d60cb82f9222903ee0cb856501f6120434f817525da003c89f92ac82eb065c2b2869f0bde03ec33b8015089e2ec424084730ab22e040ba85ab0ea223e400a85ef089e157c2ac85650e2a1bfc2a5802303851d461e986e325591a7e0cb856501f60be638a85f91ec2236495640958d3e025212bc2f904ad1d3e0e281cd05891cf600c91988d3f219418082fb142114ee29d801900362a520cbc19725810dfe44081cf116e036c01441978e7a156c0cb851d0e9e04dc09c8015255a1d243a885ef0be223e44a1837f0dc60f3c267437f838a17c42f7801508ca15ec7b8892709fe1a7c0c2837f013a0ff24a1c8ff116e220406d894c8ea34ab483a871b1ec206da3a7c73d0ab605a495691ed02c10f1e38783c70bf11cf60cb851d0bfb15b429b92ac8b13247c43541978b1216bc14985fd027208e42c485af222a049423988dd10d6005c00a873d02ea1c7405180b7129a27644c9809514ba095c0e884ab11f24ab41b8888102d6065c3a8874f0ff61ecc7e38a5520ea41a453445fd8b1216bc1498589002a02dc0618b4a8b1308e400b80fb0bfa056c09c81370276255447c8a430b1123e65f48bf3073a2dc22fec23920e217f44a1858991f208e40ba858913b1250e11c8017002a250c85388f904721c7407d817511ba21ac4ec92ad0a6e0e0438f845f1eda095a2c4c71d11ba0f84435858925c1250e525928285ff17d44a186a906020bfc5814b4b8bda0582525c0c1016a17b2522c15b148749cc85c4a3b870228ec49a437fa20622dc1bf8a3b8032061251cc98d139e12a44ea40e5888a1ac407241c39472292c51d8a41148a070c52146518c9e194250ccd0d074631b2072c0e5106d276670d8c95073a3882422c8450cd103963e080e492fb181c20c411585ae045416f432380de0c8a4aac5d110c51d6e2ba875a8dc74c3c0db46a994321aa22b4d3070ad103ee07d9115146213244414569a22a03ec2b7856881f74c1c07d86e312aa3ee46678fb3147a292483a8fc11fa223345218a3908f20bf4712496b80362c424aac6e31cfd1fce3f992e0911b154c55a46e38dc64c142b746e38e361d2428d85f9002a172c2e6888d0ad90c166368c39194103ee98380fa81730c1405c81ee8ad3132c1ea8e7e81f73ecc7e081691fa223344aa80fb0ad21b8c4be813b02724bb4667896b13b202543338a6f13360cbc58bc0a919f925562b48b4b0dc715a400a8b1712a915a60b480150dc6255488a856896970f6473f42f7a69a0bda4becb1712f925566fe8855012625520d0c1e30092024c8a385ed0341264e4c9899a968f14dc49a4b2d87fe037c8294b2b9b12327c1148e208a7f472427f42f78ec20dec666853f05ed19463288380965314e45c94b179f7239fa588c019030a31d2587ce4f1c5e09f467f4b0d8a36105a57fcca918fe09ec6364ab99572322410e8c90957308a41118d76955b160c2c38f62952b0614440463186260612315c63109aa18aa532cc7520a528fe28d93028b8b1b5c1fc431d86360c7412c85c4942717d450b8a3f0aa21aa63548b11065a2ce24a1c94314262cac1968b0c8a7714ec1c04a3f8bea285c2a88a189287284c1998325162d07ae11081ea8c3b18745568a9d066627ca354ca19144114ee354853a83bb07741f0492987ae133a48bc6f91285230e83d89171f050db61b688c3089224a251bc7171659260e37d86f10d0125ee4c18a3e885b34cc2168d3892e347ac51b897a923b25c495145818b0224722c4c2690b111246248841e93bf277c01e803919d1298e259841e92e3298c4b88e4494c70e6452bc39f1cdd1e4e1fd83f921d607243c94569899215a24c1c55513062cd251fc98314d928de8f58cc9088e3cb226bc44b09ad126e2c3849a946313ac271856a945b34dc2248e72942b38dc13e8d088b13162479c495d92ba0f9a18cc5e9240a0c62509ca15145a0c9c50e4a0d96d211a42218e88913f227c518855513c9) (ReplayFast.packedGroup 6 0x27ec4fe847b0a9e189403a81bf1fce16cc17e89dd13e227ac4f691b901c2081c157809b1ffd01de0fe90c8801b01cc006907513e9003600689f900e627cc827807d130a01e44ee930713f627f4312807d130a1794426883505d627ac42787f50ffe11ec03b819b13da478c37684ce83370cec83589f7237227c203bc4b300ee27dc092833b1ea227b203bc4a309661a642284075943a09fa006c9f3089a01cc03e898500f201d403b89dd001a27f40ce819b13f506764f9807d130a01e44ee8073089a01d403b800d13fa0b9c0ce89ed00e627cc03e898500f22774226807500ee00344fe85e90296225c2ce8b9e833b27d4323807d130a1c744f7870908ea075417e814506a61ed43fd884908ba0e5c0ce42e788fe1322006d075001a043698389fa801b27cc4fa847509861c744f787050d5601f44c281d50672226444a86250c8e0ffc4f880cb021a0dcc4f682e713d641b42e487df0fca1f847da87fb10921e1c37484590cd2223c347868d082215242a6800c87ff27cc4fa84750e3601f44c285e9112e445426783ff13da0bf494443ff868a3d4409b813b0c460ffc47f84af2162125c7ff82b90a75113698389fb0d2e27e438d9115099e11cc23f84a3073a16c41d489f513e21c7482791b913de27f44fb87090c4a103c226911885cf081c173814f125e020c123459d8b3a169c3bf4699881e27da2f4d30713f617a423c928f13e917a62f489f90ba227ac2e789f1002e261434c85bb0df24a3c4fa8b1d23b61f944f6878710a607f443545e98d324c1c4fd85bb0df2358c41c87e300fa26142f486a1236e27d41b890cc8d3316c44f885cf13f21a5e204807d130916c620284030b6117a64f885db13d603242ed89eb0b9e27e42dd86f9251e27d423c8d630a9e1e0441981fd109221ac4f6819d1f6627ba1dec9f507620ef44fb8691215116c64fc8017130909362bb824c88ab11547ef8c268b0f240c7e345038896227227dc2e3182113de28c88be810f01f404344e99ed611b44a7917489cf11cc88a44df846608dc07d4489806e07b2209c1e30bda0994131824721dd0be646282f8866b004c00d808681c7017c07143318e2212ec2d88558861731f472741fb968a393a0e6c58704c506b62a788c283470f641eb86d2832f0cc459c8335144104d664f811f872e395205ec021057e4662059d237153d021628585031d190206297820480fb021405e88e1010a02f408f808100fa02140cb8159026a02cc0d64197823e01f40428081103d047e8768084816725fc0d140858166021405dc6f109a1021608f80bb002e065c04287ab010202cc0a381fa8177065c08f8017010a1eac0598165017602cc4004147828e1a620cbc11f0102073409b819706de13a40fdc6970d5e139c7ba41cd823e02cc0b2819706de13a405d924e832f02cc3c9418988f6104a08fc0b3257904063738a4081a30b4c0fc8741221902ce05980bf11c2034207fc2bf113503f67108e6f044a374a068c0b3017e493c8e8880d090603f40688017123202cc05f810108fe338a07ec0b3017e0404040915701f3460c14940d3a2ae0b6a068c0f901a603440e48085109503e67d680b3890602ca06bcf6d01ab108416d40b381fe05740428081002e15bc7d980d7111a03e4059869701aa38a449687f2816703fc04280170ade035c07c888d1f6611fc0af808100fa11cc26f80b3117a07ec7dc9255032e40b44b840f983c22042059c0fd01fe05740af80a301662f7493985e90d5d035e23f80ff010a057c0ae808100fa0c2c06880d701f2047c97a8fb924aa138c4ae411f81aa073400b904f0312047c0f184f71e7106265ae8022823f1a5c06a80d1038a13ec15f88cf05b6047c2448188861703fc23f8017010a15bc1858fb924aa13844ba430b81fe3ecc00b80850ade020403e86c1209e0c2c0f184f725610c2e26f830b1c751b0607e80a301fe057c0428017107602cc5ee904f0d8207943f582da8d8303fc040815d209e3ecc23f815f00fa137c360830b254e34c471a84351c5d02ce07e80ff02be44d405680b309ca13a4357918523e20b6a45ecaab152e290454e89f3259e2a9a41dc83b23dd20460ef92f911791226271922081ff120c24480170ade4b0492880ff20e2034c068913709d22042425c84b1021295e8ab914905ad25464a88db0948f1b4c7f791e4946b19f42b745e9a3e20b52089c1130bd128b61f7913f1cfd02ee05980bb0bd928ae8588cc4925b0aec17882f50a8240a248cc56f1e61245e2b78e5c911b475c523888c86cb44047154277990224b413b83648c63245c831409b868a23348f8809a86632464198832f1469026e04d8630943b153c5b545e98bd213fa410d1611042457a091c1c90246188a4f0ce4513c239aa135c26b17c9147e28f8a1a93c3110469b43179a0a398c69b83171cd908ae7378d89045638824a7c6f90555236638086b88543236473640978542025a4a4c1c90e460592492cbbf05bd22ce5a089d3080e2d623eec8b30fb917560f185d483d714240f548e7802a278208fc421023d217e00a885e915725dc5a442a58b060a92086c47902191ab638086ac90eb0d1443a44fb89f62492038c00f00e11f768ac894e8bab175493644ef83ca239a12dc25b11550956277825480db252403646cd8fba3862190c70d0d99002e00585f6823f))))) (q (q (q (ReplayFast.packedGroup 6 0x212068c39f1c7502161668247010a15bc123808501a2120c28e91570ad614dc1f7408581a20b4c1238281050e0214480831b120e455c7d98cb3027217d450b89890aa601e4653408585a6028c1438281048e3ecc068835504d200540fc81a3060e3fbc08981c3063214ac0da8257054a385c6ff8e8f1cf615dc04291a4854b0bec35982a514ba324c1178dfa85f739e4219842f1c9e0f5c74342a5810a1acc5ec8a5d10561eb419b830105f62c2a0dace091c5a37bc7158e230a161e620d1c0bb054a04e4068801502b649cc4a681f9026e028c1438281048e0b4c7d9835505fe068c71681b51bde38ac714850b0d6616645098e1f07a21b4a17fc6311ffe25a41e08b1083470b4c140828701760bfc35481a3148e220466242ff85a6091c140828711960bfc2a886630d46385c1848dfe85ff095c05d8e8d1c263a2c6fd8ca70c4a142c17f83090da6291c351859907a231d41118de886ab325c70c8e3b1c7e08bc3318a8314de266c673870b20be2d8c528900b14e90a96068827fa2ae39fa068d189059a3ffc05d80b7018a057c7d982d3048e0a04143801500920cd4818930d148e09fc2b78a3101a109fe34289e904fe1aa418d86f30dea39742a28529022509fe3668e0b1c3237441718a5a848f0a1c2fb80490a3a091c7a684de848f14741668281009204dc12385390d16407c10990192005091e169851d050e455c46e80fb02be00541238b790cda2dca123c7150d0502ee0518247054a2edc13f83d11742114c5f480bb07b62f946028be117ae30045f7851106121acc2cc42a583ce028c123845301760b5a13fc24717d202ec13f82a5176e30141be8bfc854b2ff4051824708a602ec37b86f10d9e2f8c5d08bd506860d146028be117ae2f9417183090d6a2bf213fc21b0146091c22980bb17aa1bdc37883450df621bc7ea86cb013e057c5fc8683180a2f845fe8c0117c60b8c35886651615091e378892883532f540fe815f22ba03ea05dc2d317c606a405d857902720b44107cbd506860d141a08be117ca0b8c9718a54817702ec0d486f70de20d1c0af915d0cfa09fc2b741cd97aa07f48a241a9a33e057c05d4191a2fa099a0bbc20f0b11048e0c88447007a2ef2071c517262a038c2b34101a5021464305866c81ff059400a8a4b128d02d605a813902ca409400a8a4a81b7037487540b5802a04e42d9813920e2040407f80b501b6038409c90d3090205dc1a18015039a06a409186eb048e0fe449a84eb04c62d3a123c139048d06a60bb834321ba3f5c98a893507f20f4c1e781a8824704e405a80150202073409186811796091c1fc4123827202d400a8101039a12041a186750c0e44d47ce841d0246091e0bb8c1f07a24092091c17707c2030431182bf024507362e985d711e9040607f80b501b6038409c90d3090205dc1a180150cfe2d1c3ee907106aa2e0408086f5054a2d3a080d1bd226219dc33f867d0686165c7ce83f90b0a1a740e6894b182e220c1db8f6d01823ce408040ff816a00542e785b107bd038e33f867712ad02d609c81c9090205dc0d380c1016a03fc12340b5827205dc0d380b500fa038c83845b3a1de292c81245b18cee113a0bec17d084500de01b827b22b6465a2d3c38f1b31167661b891e857b0af432b416380fa108c20e8fc5066a058a2a6c6012359152630f86268a7f1c2418090e48a770f5426f451fa2ae137a008c011265513661c88ca2898717c428b80151ee2472442c856c893f16bc7dc44898c121cf459440ad8a4a02b223ac233082d1176114813288b314648c7444d831a0032208c43d11410ffe2898031045207ba179cbfb05e50fd603e930c877b018c020808686eb018c043435380fa291219dd1970ff21d9426c87248663027447942a78a3219f41538418863b022c7af909b21210abe2f0875a855b0a2c5ee8aac8553071c0d342a78d8e1b0c303853e80d701ac10b80fa81db0754076427f868a0fd407d425b806e45a42444259806e00c463642098a2618a40f741bf8046064c006419d9766199c3328dc28337090c2b4417b8d92147a05ec5190dfe1f9c50d409b80fa011411b930c80e301c415485230136005434a86370bb20cc2038c071008a013c29190711fea2d7c47340718a46005497682a704b202f437c86f50d2a026c1528637058218647f1831d13ae0b647b4807f00e23f0205ec523054e4bb443180bd0a460a9c2bf886302f63f8c44582ad0392006c00a831d04b6127c3798545121e0372086c2090416286427f409b8ba24932006c10d13e6026c4fc871b001a17a423d819b13e216c48279115099e27f423f84a3096618944fa89f70c8e0dcc348840f10ba236422c858d0ffa17cc3e785470759066e4f9809b13f2445423f89f50c8e1c6c26784a308f617a48dc904f13ee27f4348840f10ba1c0431288d90b1a17cc2a3866901df213c3ff87d101dd026e04d930713f61c1c2a7819a8137026c4f789f30dc217042e189f113d646e48758f5d260e36cc85f8beb13ee0dc41d889fb08e6128c4fa840f06e9066e4f9809b13de1a5c006807d130a17ac41988390f9a1f443f1930713f611ec1d68371033a27c4065903513ea11fc0cd84c9141d06764f985e9209e42fc5f583f913fa128c1de419b8f9a21241d6866906e2190c866409b80fa26140ea869713e600342f49307209e) (q (ReplayFast.packedGroup 6 0x1ec4983807d000605bc34884a9208e4a449a383b11eba22cc380840912c22c9c59f833906660fc41f690d5103619143a1424b80fa097c4e7904f13aa05cc4c681bf126e3d741d8904910161eec7d9807d13aa092c4c6425f80fa46e449b424b80fa3f1c4de41bf80fa06fc4e884030495083e19c833f15a506fe983904f02e601f420484050a962cfc5ad8b5923721c045aa8fb309521a440b781d1080a06fc107833307ba336444887b90f66029c3e8883d208e072643681c88497413c0b9807d131a27244ea91b91472273c0b786910496273423f8beb029a134410786ed0f7211b43e8848c849701f44e889ab0b860cfc82789d5260e274c3808173131a000c323881b0f6201f44ea8fb3041f3f1c0df41a98352071e38d85d1063e3ecc88a847f08e64c1c0b9807d038e289459d8a7316822c7c4e481d10c8e072e2aa853e838f421488a847f0e3643ac7ae90b107920f3c7cd840b01f506a68429307002a2b7c0cec5cf0e363d8499d831f1e860edc1e78b790b89036e57480db167d048e6828d371cda144c0f3819d0f8e472c72281231ce20f2c73188e30e69048e3588122834f455c6c48d370c360f648c183d51a0a0f2c0098e6d12aa398c18b808b033a1f6c0d384dd0bfe0eec2428422834f2104289861b0c5e2474719419d831e1512091c5130c363dec822876909ba15d4416862f1cc60f244aa40f9833a2f1c6ce40bb80fe020c2e340af9cde14b472a409f85321da4416866308921ac4315408d8ed220b42a64039a26e13948a14021814a1c82004cbe300122ffc01c8020811344c411c40218042072c89881608073457401040098042072c2a3803917c202243f7854700722f840448ba522c22fdc5ea852f0042301428286630a9a10dc41f8fbb17ca3ef45c583d7079a0f64004408980422f540fe8345068202ec02882cd05a208ec455898301f21fca01cc021007245245ea82e3044a151c01081fd068a30144c1866314b6455c11d4039856200848ac80d3226a00865f4802107362fca010c08917d22f541a18345068e2ffc5f28bd722f62fbc01c9083228e098412f8c01171613cc01082cb17c202341718be2811b09f41a1834506822a345478325064e0c7201cc347068645ec5f78be517d22f54134808d01762e2c01c808b013e061c05787310e721cdc3c487c910561dac09182cd230e2f845f18c0105c615d49a88f55021e1214602912f17ed048e5f4886f06b1027e5f2808d01762f8c091809f034e0b348c3882f041d069e5ea81fd04720a4c2db82e8824702340af8bf917d20e645f9408da2b209a40e58123011a0592091c0c50551023603e8be5011a048c5c5890917b902365f18ba5068e0d0c8bd8bef17d202345ee8bb710de145412d408d80fa0d1c1a1917b17de0d141a09187121208dc6008b8b012a09cc33e8c0481130d0c0e38341011a02240d48bff17ca30044b38287034e01f42db85af142e0a5c4c441a9811209140e38bdd04d6028c0d3828908a502261228be906860d0405d824b10de09ac1448bff17ca2edc5c581a90a2a0d2c85e80890ed61cdc848818711860a5e2048bf28497023416680bb17aa0d0c1a2834706822ffc5f28b8b17c201f4138830903522f8c1718a8d157626d457c8afb03e60a5c0ea831114a50236122858d011a02ec58d824b05a60b345f28c05056e2f82125c08d01760494437858d048a2c6c5f48bb704962e2a046c58d048a071c046828b17ba37f405181a708a70034091c529174902365d28be517c602345f0916108a60b3c5fb8b8d18090236122858d17ca2c045f4850d17aa0d0c1a2830905c6042454682b302460a3c3c68bfd0ef20f440468bee8af301fc041802886b30d2c5db424b8a2a00e40f6876b0f8a0d643b388270e6e1d8c7ab90bd0496201a0d4c1a92229092e0e88f810496316c4038bd909561c0c5b38753222d15de8e486868ad7117c8ca43fb8c460fea2accd0f01d639c205fc0bf010909ce13e857501163d5484d8804849b39cc0758d10811b09cc184808d049915163a5812c8a77074c5e2452ba61a21da294c18d17c913f603e859a856f1acc285857717b220947ab87890c060ada23ac04706e911961b784e122dd10be03e918887df006c009808687bf08a47b3435381760d4a1e9c79d131d068603e81a0878302ec7bb40978e363d82033c067012d0ba61a082e8876f0c7c60141e583ca250a1c2c0bb14850df629b86e286ab1c5c3438a3712810cde0f9873a863f17ec18dc0550bf10c665ab8262802320c427e801123310bfe2bf84c9110645c42908e7e85f7119406e42dd913a3912152c53909e9073665380eb1cdd07262ba83b91eca1f242048f7c837f2c9c20489bc836b169c6cf41af8a3a11d20bdc23b063e3b3a0a9c1af037d015602a83db036901560da853b222a01540e685ef0be2054c2b285ef0be206d40bd853b05ad01560da853b07aa015446f81b5079e17bc2f88015054a0ff437e81c50392248c31142a58b5e06d429d83d50ab641fc1528be917ba25dc00682dd070a0e745b891d917d90b765d7818d18310a962f885ef036a14ec16e88de848f391444e8d8880ab020c02a41b58be2133a0a9c61111bd021605d808502720d4c0a941a38aca19fc2ae855901c5054e8ab8085027242e40478049121602ec7ba87488227054c178408583e6) (ReplayFast.packedGroup 6 0x486c20f424b8cc6424c40441db802a020c03f824a83970ac416b4025a60e0092089d1f30386095412440f185d203da012c0f115d600945768fb315a6044c03e89ab15be032c3848173140a101443d8a890b5a0f1a0d4c1d503950096575870100fa26ac0788adf019610140b98a051f662b4c43d833320c22ba438d80c1099e40f457384a30049044e5698adf00fa26ac574854f0d423f9c572807320e903c657580f108e611e4572811315a6132c26884c90dda2bb47e4840d097a46e45028ae71f8e45fc948411381e211cc6d940f181e22ba41f481a881e303c47d98ad281e301f44d5840915d60d8c1a4807506020bf45278abf02960c7407892831ea2281409d81370c4623340ed820d02261cac1bc82b105720b441548ac90b0e1b5457641db82760d8c09b862311fa02741c040f195d60d2403e89ab081201d41808a4f05fa2afc18e8ae5093205cc03e89ab081201d41808a4f00fe020c03982fd157e0d242a7870711de28145bf8a8903e6094c0af873b15923c9c3bb8f7f0f6a1ee43d887b70dc216fc3e688490e7e1e8c41a8b61075e4464078830f0bce14440ed4253940a052c1a4836302ca051c47e862304a60ba479384010b763dfa18ec8c920ea11fc90c87611ef204e411a8f2705a2243218cc50f0db50c3e0b6830e862f00340e981d113390c4e38884ce8623327c7398d371b1239a42898818801300242bb40e38012038a0d1c00903450ba60048870858b002419842bf80122d5a153c009054d0aee00484c2817b002405e42b780120b12156c00912f90aa60048a3a854700241bf429780122992143c00912750a16004896a85030024556427580121602135c0090f51099600488fe84c7002447942118012084212fc00918e9094600488b6844700244344217801215ea109c0090b2d078e0049272839f002430341c5801240c20c8c009239105ee00490f282eb00247b140e18012073a060c71b0966133a05ac0090e1e1a6c8e4406796aa2d6c59383dd1451018600482a30fe1017e05a82810182017c02481e301264c1c47e806100ce093c0708fb32292030c667817481c33ecc03e815f00c6452406192f90bea14aa033c06100be078c049930711fa019c0af806522920e32061cb790831019e02488fd0ebe17b48a4806700de084c90184191989019e07d84f72581018602f81e3012623f405a807f166213d403792fd2559017e061805f090605a202fc0b505020b5400481e3012601042f680c3016a0a0403e81650cf619d433e80610322071402f8067206200a4070825f04750186004807d049e0c4c18a8061206218fc0bd41918c1a0104061809303c6064401482cb00c62e020c8d135018602d403e83350036183414082850126028c31e82bb04a246040c882ad047505d612785f51965030e05a8281124a14645dd80c30012139416a807d0126078c2f69207018a09840ba802923e203840334175803624140318a230595031600482228183031405a406780120714033823b206102d603e809323fe02d403e80c11212249404980c1016a2eec13190c30ebe146403e809321b624241219071214e49c416a82b9042e302c66240c1816a2eec86180930182104c8ee82bf0c82149c16a40b58012024c0f1863d02ea292c05a81390baa059424d826482eb0d5c03e80932176242486d81690cf619d400481750b062d420bac0090c7a18d404981e304c61a540ba82d484cf0ac430d812505b109860048b5704cd097e16a8729057e0642125c00911e1089e1418070822300240b480830221089619b825311f9088e189806109dd083e02383f4837f06fc97c41c9808a460a0dfc1bf2342086c0df804500fa071e9868f30837f06fc113822f044637620dfcc8f194e0894113419d8012145c33c86730aba15ec31985b882c3173c8758b2c8287002418c40db80fe0582012cfc70f6620f43dc87d10eaa1ec438281d30672130466c86911262412494883f110da00d41ae808b1f0a180408588ed104a1f243f483b9082a032c01284570286206c39085c911d5000e03e904f260e005406d908500062754202819d1685000e12581bf01b6445423f84730e364c1c827817300fa000c2e881c7080a0c7c130400381b64214259807d002a4c1c00189cf080a067459e4003849606fc06d90850946445423f871b260e413c0b9807d04d61874001820f0e0a0722107c07d260e036c38d911508fe421425181bf049609ac0b9904f0c3a000c00a819d050d07260e8869102de3f1c1ee907d11221ee43d980a70fa220f420281c92091000e348820f0006274c4d589cd134226f4380864703a63f1c1ee907d0f721ec413a858d0fa23e9c40d9049206e16ec1d889c904be17ca135c1bf041e092c06d90850946445423f85dd260e01f400182690b5e025c5b985bb052e274c4de81d304d50a5e00181d1050e09ac2028b40850f101458f426b8e021a441998fc720fa1ee43d887b30fa2206c41e90492522191c32283f112b61d0a130c9d3139a265c4de85ab0c8e15543e9425f86fa3092125c0db210a01f400a930702e62634202819d144906fe38e80db837e0a54125825f17d6102420280da84bf05cc03e854b0496413c12f840916b5097e12f82611f8e2c9a130c4090495097e12581bf04be10241258b552372101459f425f8f6620f43dc87d10eaa))) (q (q (ReplayFast.packedGroup 6 0x42410d91351c8a141c01e83891caa0bcc0f98a9100b6080c14a80cd0f220acc183877b16fa2c1a066c03d22d5016e08487750ee63eec3c7813106520aca005c5270462374c71082371cde086c0ef91351c8a10d4734860b1c66016c32f9165097e1c4c439800b03e606b202dce331c8a00f473785071c1e2fc417181090a5e0c0c3cd87a10f3e1dbc3c48fbb1046020410182b30252155c02d80cd0b8605b4184818b064e1e1414e42078d9206745da41f78a2e02f20c8c32f1c3105e688a841681cf039c3de414f8ade0a9405e41278a720c7a029c9d116b22c9c00a830123ee29dc0a5817702e628a408287bd017a146c0fb8053032221ac7ff814f0df20ae458a91c3010601fc4318029004a09840f18179024d06460a58015040e083411a87dd216223f487881e3057e33b4093c28d1551014e0299074820f2d540b78890820b13ac27180bc81d3084c0c880bc81cf4cb42b740b983ae0164039835b0436474c1c8872d0ec60e2c1ca80b901d2008407391ae804300d4093802081d30f7c073c1091c1d02e632f821b23a61da43cf83030ed63eec01a80b906721cb407380e9047207f4158824d07be041c0968105038206343cb87b905de1b641a8424d8542096c12642a19c923db430b81210695096e224821b05420f541e4855911ca398c12d8127103901868ba806105910c5622184110d6a2762144c03b04f230520cbc1970679054e24f80fa817b15b40248566811302f404481530a3601242b68533173d022628d856f0ace14e48ab8088817b4bf428d83150ade159c0f9853905be02f41444315a5fa16bc8ab829282a749d497e851b009217c48048fb920060f548ae819102a60b6418a8bb086ff108416c437da1d61d621bcc99f080a2a8a131c51304c50db6858823886bb1dbc3c4881321b10d66020804505250d2e2408fe084b7143c13d825a868711d40df43238a6e0c7a0bbc01509c213ac0bb431f88b2012438f431b86ae122218cc0490bed07ae8cd8f8683b315d41ae85050a5e076440b876303d507b62ba835d03da0c643108762845f39bc1178c9e8583018c0df42519c42327c69b8e4508ba39a20ddc019064504660818578817b005427a807f02b20afc47e40498092445204bc01510c9015605b81188093094402a831b11ba012404b81bb0436085444e82c0809301242b28015020202f2160c31b09be0b041a34049812e0c6c26f8055063e01246c78e8701cb09e471c40498376025c18d84df0436039444e804925d5039602a81bb0636137c16085dd18fe364c6ca803301ca1374443431f8bba0154160831b09be06ec18f834b18fe364c6ca80330b261f041a1434b8636137c18f80971b1d0c7e0dd821b0f4a094418f80550636137c4a881bb012e15842ad836d04360d2c3b388270bba0dfc2ca431f80aa0c6c26f8097063e0d640248d6c86b3086c0dd834b0ed61f1401f8343063e0c6c26f80970092350a18fc21b0376025c18d805507061e920ddc31b00aa06ec72742518636137c04b8049809245120ddc0970636137c160821b0bba392c6c28c990a1e00c40dd81ed0ece209c26986b71c5d06ee18d84df1b0a09e471741558ed2137439340978636137c160856100aa156c00b80150e36025c18f88dd0376172c33684b320fe12ec0aa835906f23f741bd845f04a2429c30c92f305150de6160831b25590d661f08bcf04a24ab218dc35906f20c6c1608ca506360de42b0837d23623f721bece6d0722396a1bcc37922ba0b042b08055043617741eb83c922ae3d340078fdd06fa0ebc1db88e501d60e4468043b7876e03ac731875b1b110ede681875b19dd0ebe64e857518da1fe463f437d858231a402a821b0bba0df457f83b70aea0ebc64187f918e10ede1608c9c875f22c463588d1190d0df61608c69043617741be437f8ae6236a1bec37d1b0e3404729827b0a1e23b21bec37d0722398a1bec575072234143fc8d8886f30b042b080551e9a003c7ee8a2e817b15842b28015017a1c3c8b2431b8e36128c18d83638dde133a1acc055012d0b2e83884ae8583088c11b9310855b048416d42539b1204cc69b40498092457402a83e680930ab40ad81e30092158411a8055002e005423f8173012e0d4c5b98f450182413c37c86f50cda0554129861905820a1438c42ada2ba08d43a44223a236005c33e85190446057c38f8b7901620cd406185cd0a6a02d43ea868905960b540b98045030a0712111c67d0e36088c0aa82ac8447015446e855b002a19f428c863704450d36002872c868f29646c4415582aa0d3428f823922620d1a0aac34d0b9e159428c9165236a086c0aa84e71cb239d46ea8e110ee238921a6c5cf046a4d341a684e71cb21364735434d8aca14642e88bbb07a60d1c934800f23250d1e2e7867d0a32147c492815f146603ea1a2c67d069a2c845cb82a68687144496d43418126436a0edc0150cd906ae7f98ff10356076a136c26d0ae10cfe13686ac866f09b488e433184da42da193c26d0eb9070613681c0863b0c744b98d84863b00fc01d8d32842b08542168782861f174432b853d01f50b161188d88839f14640e784fe84c7042c2188f6682eb005447e40918d7e14643de817509fd023e047809104c505d62be81748577087444e408580fa0212154c0550575026604c82c484ab057c2fe4253a552) (ReplayFast.packedGroup 6 0x6c030804900420164739805d8cfa146498d40598042457402bce451cda1114093402788be4ab2010c0610036012427c8c9f22ba391401980071cda14740d782d31ce64ab429b9143017a17fc4438e7109ea068a00dc061193e001c02b805d023e395402c835b0036009c739809f22ba4bf48ab8d3712aa069c68288f90792362473888e5102a398c0eb84870ec61dac045802122cd027e003805d023e01ae03092ac804f19f418f80c3179202d42b7401b800e01ac231805700ba047c0098103004e006c08b812102a234dc04f81051fee391498e844b1ce60404153406b80c2001c02e842101a6004c081801b0236045c035841d013e03042b7409f80c2327c69b802f1c1e017433e8b091ce6027c71086091b122cac27d8dd280d713b427984e5115e3d3403540d3800e108402e8061232a3f843098b79115e084c187915d01a5047e29b845f22820dec00d8fe109ca184c5bc83f30425017602b80071cde017469b808108be1084707800b1b12047c73989550896180c72284a107aa0f5c1e48dd31ce223940ec8e62823f0184003856b00264204961409f9a6e015c73991570ea10176737800700c2327c005805d1c8a00e408f400b80c2002a040ce6f00c204d202bc057021e455c0408d3700ae043c0288e6f1b12388404f90811ce5027e284800700c2327c1ff86630ed220b48998397013e383a087c0612585015e0408d3722ba015c093409f8e9e3952040c00700c2327c01780810e8e04bc0848e0f08fe1082040c081013d03f61eb8d04813f1da40038061193e362407e8e730c16027c29291791cde19f48c9856f0c82004c18f80b5179103f66c4876900c22cac46b4081a2ae015e0038061035a39bc956851d094203ec98140079cd2018464f80fd1ce6043c6c48031000e34dc5ca810f1b1203f47398061193e0ffc71040079cd203f4087818b00ae374c7378e731b1218040308c9f1c42017412183ff1c8a1da4416919d072e22a472a83c9000d015e030822d1cde39cc6c48513193e00c40eb860106be2fc429780571c420ffc331824b0ec6082450887030ede205c040868f0b1e0b94136418b9cd203f4739915d1c8a10cc087812780c22cac123410f81fa39cc03091571cd2391421981ad1cde327c30092ad0a3a14440198537115a02f207ece6901fa043c169818b1a6d043e7108e6900c2362459581ed1a6e08148ae8e4505a2383c46987630f12043c17181271ba5081602e91491c8907b60308d89165603f47348125021610c41288e6d015e0f5c7378d051266063471940fd81fa34dc8a4809e81fb39a40858061193e00bc09787470ed202bc73783a322f239148ab8d88815f19f418f904f0ebd027e03092c306464ab2030c0612262018489a8e7301fa3624289815f1a6e00ec0eb8e211cde08ac14c86630ed220b42a68e6906de119429080af1ce2027c73683d70792239473181ed096623049428e0e81fb455c030ce4502be34dc0308e6f00ba011401e802904360dd407e41ef807e00a202ec36900ba057c1b492c080bb08ac02e8d368263147410292ad03de04c2102c0611e9d04c628e8537063e080c0988f4e8407117c672922f22be0dec1e1885a83df1d24956801f03bf14dc8f641ad9c8a327c2a380331c4208bc014ce450a0e151c0f78d3725820e8c3c98f3100ca080c7398e2100ba198c0ef81e7008a021c1628dd3035a00044748e690c2e048422f915f084a00a467183c510b5080e2a381ef1a6e4b0479880651c4201740f38045059e021c16280011ba507be2a392c103d3057c3c941ad993e39141c484711ca906761e483d71cc609cc682418b886a455c7224131826239a2099c51d019b14dc05e4061824a018473480cd026339cc5c78e44819b391433e82230ade086c11b825280c3388400a812500c2146418f867d044613ac8b283450ade12fc3898e6d263a0f4c50689b880c3388403e8e451ce6112c03082370a3a46247d993070faa095a030ce451ce6112c2888e2100fa00f46c480610436454448d83351c1e0ef429c8617069607dc47291fa80c3362472285031ce501767228e6f073e39ac961805d1b123914737839f1cd60b7421a8e6922de3cc202ecd891c8a234c3b587c500ba3dcc739405d9b12391479880650a8608ec0438013026615ac734405b8002374c7078109024a086c02d82431b12012429c805d1c8a14547b389e108961164739405d8002374c02d82430a7201246c48c9f024a146c02e931b063e197c739831125fa144c2508d050172395202ec05b0486146c0008dd30a7201246c48c9f03c2383c084821b1cd6017417080cd1ece110c73983951caa018498d40cd9c1e00046e981e1193e016c12185391cd6146c0248d89005e042410d850f0a2639c473980cd0ed607a4134819d0acd03366c48fbb22c610f41ea8e6c80bb01246c4802f0212086c6088e7300ba07bc0f492b709aa09a473882b5040e1e447368fbb087a458a02ec51b0092086c3b4879f23160c0a02dc0011ba608cc005d157258100067078109043607f417180010482327c8e1823900920d743cd83030cbe455c87f40019c1e07f410d800b0476362489882e30212049472288d30ec61dac3b787891f76017408782b51caa39a426d8ba7040a2784000400b846e39bc09282d90a8e07f4120823b001638cc2978e0f05c6)) (q (ReplayFast.packedGroup 6 0x186208fc3bd25d10476024841b0219016689a805881ab465406a40e181c205ec0be411b8d0a02d2059c53703ed01a60348aaf00fa268c554811b02e64c1c0068ab5209e2adc1bc91b91562129c7d980b28237046c0b9800c8237046c8278ab682372aa40348aaf02363ecc54f8fc70f6a1ee43fd87d1205e2ac425991b9191a2a8c8f38ab482372aa403e89a300d22abc0de813d037205145498357156a046c7d98a9e82371c0425581d106663f1c49c87b9024a1cfc860406995523ecc0349307156901a654f82e702e6003455b8fc70f721d543d887a30f6620f408d806905fa0472034ca9f00d20b9c0b9800d156e3f1c3d9883d00fa268c0e884ab0166189435d86df08f62f4208ed2191525046e0068ab709562a7c38280b303a62a643498b672116099c35d4113837e27a405a410f842206fa014c517005100fe13e844c806700cc01f8c7e819b033412440558b4a0152086c04902c1036e0a480da8013193c0044103801e06ea080c1e71e7103f60f0810c81e313a423540ed802a167203ac40900e902e60658b3e80430ae4178400b80424bd400540218042002e0af800b05bd00860e4807d008a071498680150162057c00582d9085e0a0c2918fd5004202e42d0896f023a0aa479840b982be01f400582f91eda120c0b9856f1076152c69f8d0d031a38ea005d135001602e4241847f01a71d7c4ba40b98d921b1426740b5816a02e483f89e68173061c05c40cd8cb6044a05cca7913ce0304827911515022a1c23f8a7d205e202c3dd8fc70e3a29ba05ac07d1506266c050c4090001027e03980ec813b024c9384091927e2292046c0490485022e00a83fa81030ba447e406ba21e027407040698e121c1c54f40618e0a20a448a4039a2ae00e402dd13505bd00e60238f4d0a0213848c1913522ae44c409c803900fa057c4868685026e0b5c1588fb3008e016c10781c508b64b9c4f38a6f13362c5c52482910fda0df42fb8a7520c22a0a02dcfb302b2049400a821b00fe23f417482bf07c60a4479c84a3062e00344d28aa100b605ac0bf818103322a6c55990d10e99016e15f82911e72005415180a1154a101483083eb1d96369419d8ecc80730f5c0af84ca8037023446b400b844628d2003c519017900060038e6f000239ac01c800b1ce644d400d40398756327a003c01b000e00048988168806b08d40bc4029819a0e3200dc0291b12002c739801b0a3200e40038d371c8a00f400089e11cd600d43a3812f085604b408181091cd2383c7198411031a39b46828b91008207948ef838c806b1da4469821b02f2246a014c01b0072000402d400b800e002c30d82de8017000400587491c66001c69b80011cd6388433283151cda0f540ce8e708017002c2178dd28017001c69b80011cd63884332800b007a00d47228d051c660c541eb8e6c8017002c64f804503fa0004014821b037e0fd44a94029800239ac0038d371c42199471983151cda002c64f844300c204b40c68d0507ae00a402d8e6e80c3000473580071a6e388433283151cda002c64f84431f7620fc31586b31ce20f543c9805b81360e32005c0071a6e00047358e210cca110c0398e33062a39b4005883f0c561acc73883d50e91002e0038d3700e600047dd812d031a03f43a44007800e0b3452b8039000e0b3452b800b003700043c9400b800e0004735809b226239541c38e44800f006c8c680011cd6001c737805b1ce61984738822b0016362471990a30d660c3445d405ba292006e003822b1cde36240f78e448017000400580070f25002e0008e6b003639b421d800a8037006c7348007045636241ea83c9226e13947e2848507ae398c7388d05232e022c0cf401b800239ac214800a800f000473580071cd2016c213801a80b7001c7348d89000239ac71080611ce61804289866500b618b464f8841008601f4898876d1c8a234c1c6821b261901866c480071cd20004735851905a2383c0308e4508aa395429b83a1193e102c5d580bc80c3146489b405b8a26199489d83fe8017452473940079b12000473580071cda002c7388e2100b639cc21d86650d6218ac41f87c50036017601f883680b7001c73680011cd6146402e843900b5017628c8d89001638cc8518bdb00b744dc722403980021d22005d15d0002391428b80150072000473580071cda10e488a8d890c16024429c891b1139001e00080070016145c1ea8039802a1d241c6806523be0fdc1b380f107f9002e005801ba2ba3912005c0071ce6362408b80011cd610fc44e8bdb04362cac48d826911ca05c402185390d160682003c4b3225d000600080610036002c8ae92ac8003001c00d800100c200e402b92c08043006c003800122ae0084087805788be3da424a914100d20992010d15700d5006e0109157000e34dc00d80611c42016c0138420804301840038d370036388402d842108be4ab4030801b048608e429c80491b12001c0008d371c42016c210845f1caa327c97e851b07aa0c7c682931b12da02e2000c00122ae015a000c057004234dc00d8061035a39bc02482331ba63884098800080af006c03080571ce60166121804900b9015e02b8d89013e020473680211a6e112402c409f80ae39b40108d370892362400d800700c2128411e8059a5fa048a010c0210017002c00d800700c208f425080808043) (ReplayFast.packedGroup 6 0x31c6988ce91a5a09c407ec1f30019031e068809b01ee064c03e804500fe00fc00a8879088e152c0004071857e089c9a9403f808a034403f915701ee005404d8879018e392c04d8d33007e04241678e0c807f026c0688d3319fe063c05289df02ba10bc71781290e8a1ccc8d18df3057e07cc01f8e4f00e24d4a07bc0d1014a026c02281ab03e6023a01ec03d02561d1c3e1836b106e3a2a063c09b22ae4bac091408f80fa023c06340d1a2ae01f407e8f31017708dc98380170add029604d893d00fa01140528237038902968ab87928137026c0f9815f0149026e16991bd085e06fc0af809b13d2046a04dc23702be1a144f4807f02723ecc04d815902ea07cc16682bf032e3fbc7fd40a5802e10bc169812d0149026e01c8e2f02be38dc0228087046e034201ac40b216208ea003c06508e6005404d91df0a6e102c05d8519000e052c01a86510cf21d8407b860b09fe1b5c1408275042e162c352915f05a903de20585371756001a05dc40b0a6e026c239807d002a05440218159261a012411a876101ee2f0c5cb8137022a02ec15140f780fa010c986840b046a1d8403291df0136005407b836710420b5a0a8c09b05bd052e8ef8065008605640a583670c1603820a5c53708162f0c003414585a605a20a0c0cd020504fe0448f60820f3a2c74686b11d0903260ea80c881630e6c0004017827e1c6c0448017011a02c40608141020e07720a0c017011a445423f83350182107c0af904f0002000c983813f01863db209fc0471e9a146c90e411397be10cc2258d5c820f01040e340fd808a4c32079c0890bf103a634988b8819b02242fb40918d7a083400a8224811b0c64044d1150b5e02240468f3107aa0d8c99c80898b3e16a402485ef0be202bc074800b01223ee4066826b0111024637980490bde16a400a80fb0bfa113c18d408d811a4d3404880fb07aa4212048c08d23be4bc499c408da22a02340058049267502360488049048216bc048808d0a4642c403785430092173c00a849303ea167c30a886502ae0b0c8ba80f32189023604680918b9e03f488a85170be203a4059857d04d602447a080fb02a644dc16a40fd81fa106c07d8521226e0f2c16540fda22a0bec06e90c908ce0ddc7a082f520ce4314163861481e703f48ea40eda09e14848c6915705aa0dbc0b48483236a0b7a066d18d05a9006e289801a81971bb4230828681934a5c2f340b98a9e154c05a40a98a3602f2053c24301690026021815f014e02a4053815f0d0a14c4386800914624b2419040a9810e018c2b780a4814f010c03e930d02be452431d8916814b1a14089409f9fca108416b406784ca04dc0c240539f2607c2010cfb300a62d6c0b98a29164e0ccc0108103260e2d641808e1880a74c1c0108713164e014c5ac86490042040c03e89d1035211cc2644053814a2c12010d307013e008402986ab02e628a403e89d100d202a40e883490eae019c3dc873f000646e405c80f280a72d64010806916b61c4c5938709062605cc514807d13a2128c25a81068043027c010930700a501de2b18c0680434c1c5ac807725ca4c1c5ac8709014e1ed4424807716a643d430d86470cde151c3ca8173145201f40f980210396431a03bd30708fe01dc2648b5a80ef11fc4648b59029a05cc514807d002a07cc09b816700ee15e432c81f703c60afc14640a782e614ec514405380fa014a052c713014e033458a8269164e040c25f80a514520c041928b590ca62e040d78b0d12f1029e593810306ae01a45ac84bf0602064451440a5897e264c70c409f9f662c9a03bc70913a247f43da87950042027c32481bd0192032c176802500ee2cfa04fd1fd0f6a1e543848021013e06e40b6816f238a2c545aa82b113ad027e384802123fa1ee43aa833313a2075419c81f3043609a40e0809f027e05145a980a5032a049446440a592c6029c05291c71b2d027e0a0802180422c12029c17314520d245ac805323ee1c24010c85f02962744012809f16b603b47ff802105620542076cb5b1f8e1ec47d380c902ee07cc0fe820d053609145ad91f3002a070c58a858705622e1443388fd016e0a4204fc1f3019247cc0bb81d5002a03342d18b15064a05b487c87b90f621d5439f8fa70f46027c59f80ed03fa0a6c14f82450dc20a4419880a30da2128c84640ed82ee21ac3b08fff118e08fc07682b122da13147d18b54813f03244479007048a07f4148823f0146027a0a8c5871629050e2bf81428293073c33c8006826b400c7ac8715057a076c9a7413188160db2096d3070add040e081817313c9040e0968a61020629ec98380b50c8e29dc23b81871f664b1c09a92bf026229fc3be81251ea215bc24c8039122104c69838fb3016a29b40968a6100fa266453b8131150a12ac10f88610f76123a09ad307016a3ecc5368709030e04b49638a61020629ec3238a7708ee01f44cc81d1069e19ac3dc8a850fa204c43388a7e82631c4425a84ce825b413c542810314f64c1c05a864714ee11dc7d98a6d0cd60ccc95f84a7029609240108a7f0de615040c1887482074c1c7d9847f029a005405a8131257e232409691f30cba2c647b5810302761c8c070413180fa26640e88fb314da0b9c5428a770956189419987bf0dbe11ec60d412fa5b2329a096c47f219d049e02188c88247000c00041218c9a)))) (q (q (ReplayFast.packedGroup 6 0x9c8ae81e70036000401f8033194a1a7c74282af1cc900fe13481348067006c3588001004e45740f38033025e0502019c03122e6244a013c01b004e00cc7258c9903ce38bc7cb8769105a12b4723847f013d00ce00d8027193200cc67f8f7b0ed61cdc39781e706560004075802d000a00fc32540338062006c28581a507a20d4c72182690aea07c43b38827175238ba013c033004e0694000835304d22f6c21992ad25820e7402b8ca0804f00cc00d805d08660194044801f1942009c64e40898c0a0002032cd0718da0e2c35380571a01009e08b80270921017600d81e7113a2f6c57f82291d8100ce0f3803300ba21545ed403380660176222801f194900ce00b81e70066006c010806500ba03945ed405d80ba221c3588bdb0f8617fc134880f1f8a0d4c2428187096101960f38033003601944438bdb0c0209e471a4065803639dc6528bdb0b221b74713401b811232a400d815f0182006c0448ca900863a040468e4f2262030c72f8065041e05640678035269a04dc0ba836f02fe0afc272809d01e1030e0448ca91d020234727913107263a2a046c0891952006c0618e8f019a109c21c8e791d0e02348978fe50a32001c25c878b22c9033600b8e2b01863a3c0608d93011232a40468519019a08741b08dda819b030444e8d92818738ac0618ddb087e030415d8d928187006c0448ca90086018c1cf8087046a3a2a060c089007a32a2044c01b003e393c8ae80c0803f0e74000401b811232a400d8e81074e000200dc01f22ae0224654801b01833a2c054c3a90001006e00b8089195238ac6c98229003e3504057851b1d1e4c6c32f801b1cf23d340079141144d007e71580891952393c0fd8e8b015e0c2c00f8d930452227200fc0171a8202240fd8e8b015e3a3c87881df0a6e393c28e81af116a135c00f810b1c2a080c73c4089802e022410d803d1b2638ac1b2821d0ade376c1ab84b6811b0e7c7454089807a364c02d8e4f1a82022474084411139022602d8e4f007a364c28a8d4123a602243b5405b807a016a044c7c51c9e35047b98e8f015e02c4745401d8732000200bc71b027e0004827871b011a022498380cd16f2000c060911508fe030c00b801d036e10744af80a90b9a03ca065c537020a038205ec1731405012607682690f2600ee28b8127260e02f201ccc95007a325401d80390002012464a406b843644c41a140499c4a0e948988e28807300e40008049226201ac6cf83cd07923464756808b02be34ba045c6b1021901ae024913100d6083c23a83cd0bc20e3c0da83c91bba0884045406b8bc244c410d838f079a0f24035808b836a345474b827b114d01ae89a815f08ca063c0014049a26a44c47598ea3071e0f2474d8eaf02be11947559331000500e602491351b46057c6978e9f1d4601ac68d83d71d5e0a2401c406b8aea44c475985e104f61fe40f5821b041e3a6a024c04902be44d4156836f09ca138423280470116032c9198fe08093057c69792fb00920f5c000806b1b3610dc001406b80d63a743028d1680d723544214049a26a057c0c7913125f60f8c024800300d5012689a9131000201242f080170041063e4908d2e8077325497d91311d623a8401d83a51c4900ee64a92fb1d4244c475891351d1e057c01d820f071e3a6201dd2fb1b4234bc01d821b11ae1dac7dd818f1d3211948d58ea8831f44c497d838f1d610436224810c8283090c6678140829f4c1c0a7411383f207cc089418b991a4d542b78f28823b157432786868223011c08e408f92b20442020c041011d03a619680e882ab02242b7414981120bfa07fc13901fd038e04480e281971be4065413582720d4a093c0892629047e044904f1115047602683048227457412a40c580820312088c0db022104362878f7b02aa411207dc12707e9037e0448bb481b3176c93440cf847600f412040bf86b20dd205bc11312c901be8fe812a80d700f410d811e80933ab47598d2f1d4e098c6cf401d8092057c8ae815b01f6007406f810d023a01bc06c8174803b02dc00e804902be457407d853902b604dc09d868b020a09941f0806b019d019e132815b02720f841f3806b092e019a05bc13906a602dc05f815f22ba03ec057817504be0b5c49580c105090076024815f22ba03ec09c867f0abe3e6414b9053003a04d200ac0150af1038600a8148813b00540704081802a020203ec07d0139061603e8340822300540884181802a252a0bfc0150c4505f603e838482f701f485d4179802a22220bbc01506cd05c600a885682df00543d3416d80fa436a0b5c07d1395059e03e89a682c301f44c8415d80fa26520a9c07d1339054603e89a4829701f44db412b80fa261a094c07d1365046e03e89a8823301f44dd410980fa26f207ec07d138503de03e89ac81a301f44d840c780fa262a05dc07d13b5029603e89ae813701f44df409980fa2712038c07d138d014e03e89c0808b09bc02988a2807f386c6c28229193100f682780a5007a455c05d809b007e232426380010006034c7b682b71e6100fe24180a4807b02ec066803d01763a14058803e807b00fc05280d122ae03dc05d809b002a01c4022844703260f9401e809902310116068809b01ee01c46a08ce9008a01fc00a8879032634c413e80fc80e30114052815d01a201fc07b8015013621e4217819300e2) (q (ReplayFast.packedGroup 6 0x329a01cc039260a012403580c3009e393201cc03902be120c02780c300b6393201cc4730042413c02485530072011425984bd0002100c204807102320424029848308fe1c0c348804f0132026c0348b830c4a191c2dd8336808b330c67080e3192a455c55c40398042413c01c80a100e100e60b980010812000c25580c6804301f404691b9014e12cc051804900f2413c01c8173191a027c02780c3012611fc022802106e612ac78a8ce319c1024e03e808d09663234061809702e6027c8278039004212ac23d818a80fb0084983904f0072129424280a3009201e404b80c30e02189423d807d008a02ac88c864701dd01f6027847f19be3cac1f78bc90fae3f22034c7030136014c04c80c70c8e11dc03485510c4a2112034c40f08ee1fdc401929509160dc41d883f8809301248278a7080930574079840900d2197c06180490b1a01f4534817313c6299c383862509564464423884d107a20d42f186b880fb11fc7d280fb01150126034804908f6299a024c09314d203cc03e8591147a01a432f80c30e0e05740b989e314ce18942559119109e211c42687ff0fa220f441a804b01d20bac5358a5f149a12cc024409381e6057420480690cbe030c027847f1e39022e23f814d08de441c07a86550966058a03ec15d01e61024034865f0186013c78f406d881203ca034d3070169009e32f80268097191c23b81b28093093c24e40418bc2177c19f403f801e05d201bc04b051d009e2aa80e680470044034401f9e6202bc036401ba262004a00bc0ad004d004600b801b02d200bc008801b10aa37f4049826901fe05b200dc011005e006c6fe885500be00bc00b82de803700bc0088dfd10aa005c13484bf00fa061401f82de802309a40178017006e006c241801f1192000400184bb0021007e06f82de802300bc01180ed04d2004443e801e806f05cc1ed84cb0082004a00bc02f04d204e401b801700460d4c1ed84ca802f04e401b80ed005e09a40bd801b02be056c23f84830286005c06e8276806f00bc134885502f637f2017c03d0025006e00d88550992012200dc269005e46f40a2915704d200bc00d91bd006e022c278402f807a006c0b482d3005d006e6848269142a38dc00d82711bf200f40a4408b887e048a01bcb0f1c5e047c589402f80564aca013d2fd005500660af8012801f003c00c807f02dd007e10a931f25d5004e0098001258203b400f812f22ae050200fc0132582040c00080ed00360ea468680eb22ae009c2878ccf069a00da009c0130e92146c00f930501e1007e00991570e91004e00992ad0202120c0994013815e007c00080ed0a36006c8ab80f108fa4bf47fb800f002644fc493802f0222298c045402f8a36455c078847d1fee003c89f801f00020e440178d34811731dc6528c7f011631b2017c001072202bc00f851b22ae03c4017847d124e04c4072402f81da006c285802f0a3603c432f847d11d23fdc0078013227e035472b4103815a00aa028d14900a23fdc0154101803e02bc16f40e7817203ca00bc01701cd03f600b812c8043005c01040f3802e040a034c01700d103c600b931a81cb005c51f40e3802e2c32070c01709ed036600b8b96819b005c44f40c3802e25ea060c017111902ee00b88ae8167005c94040ab802e3ff2054c01715b1029e00b8b22814b005c57040a3802e03f204fc017143d025e00b8b34811b005c5994089802e2bca042c017017501ee00b80a480bb005c566404d802e281a023c0171581011600b8b2e8073005c59b4033802e2bd2018c01715dd00ae018800507ae132a002c03113d200140358073007201ec0f3803325f625b48e987690f3e0c0c1708685016a01fc11d812512b2005c035812525f625b4023800102d6036404b83fd00560f242344033802e00c44f48685000a4bec03d81e700d602d403f803302b205d415f8101051a01a40508150806700c469d80571a7d00c6002807b02be079c16f400580f6079c04480851c520014076801a800b3a3465383ff0ed63eec01885130b1a0014686804d079a0f5c73381071d0a011401991731bf634fc13484fd0892224a002ce8d0002163465383ff0ed61cdc7dd80a3039a1814002805d1cce0f247424085802e01ec0f38ccf0486040c042800081131a144f48066810b03b42f0801a80f7455c032c01700020194076801b0bc236540a0807b02be34a497f84651b1610dc010407b93020002033cccf014d01968ab8d9080bb3a3469f84490155015e1d28000809f005c2b74009802e0022025c28b005b00b402580af007a02b4960404b810a00f40b4402d80960214091802d07ae33e47b6847f06fd00b68aa92ea804f36441d48c7e803f02bc8ae8027005a007c1a3402d804e02148ae83e122ba009c042804f005a0b347d5805d0cee19fc13a8171015e15749568bd307ce015c090818100cd017609992ac805b4c1c0894027804e4574071820101664ab2013c0170a2e053a00fc00102be009c655839d1ca10016016800500ba32ac032801f1ca10196655915d01523a3202ed149007f02bc960402d83ce2152002c03f0002006c285825903e21d9c4138027079200142f0859307523292002c1e7004e000400d850b04b207c43b587370e5e45746538d0d039a00b40028ccf00f500fe000802722ba079c00d81410bc234340448e668067) (ReplayFast.packedGroup 5 0x3ecc0128021001a413c56e80a900464c1c56d905500022b542f2884f108e1f443fa883d017a12ac81780e908a22b5c029840d24bd00060068001030e02f2000c00d260e2b6c827905500462b7450184ab029a11fc00680a90a9e046c2048021209e2b7438180010092003c83a8073010600c442786690c8619248668fc9157a0bdc3078177013900c63d787f5075a11441b8840d08d5008e006847b00450086006802100474c1c56d4021801a413c56e80250c4a02a405e8021095611fc56a85e5109e211c3ff87d1107a012c0748ad700a612cc43e4021801a02a408d8409004a11ec2a78125000201248568abd02d223244ac8165001e023c324807315aa04f43e58ad1077e0e02006c00d209e4c1c57b817314120ccc018400d804a00843128023001a11ec03a923b10a205cc3dd806e801b009423d82fd004a0084011800d02e6153c4ff870b1f8e0ccc019400d804a00840b9800c806718943da87b3109220f433486df11710036006812b00663f1a006c0110002012401c848f1f8e014c048800c80731894011870b0f6a1edc42488350a9e102499b40338f6e20d43d9883d0f6a21243d8802306720ccc45c84cd0dbe1b840208d628043413c011870b002204a447d88f702e60754505854f081211ec03a82fd158600848208f7f01921ed437285bd0b7e21242a486688063413c983802301a2282457b81d500622b8c8dc806115e100c638590f90f6e20d43dc87e30e7e075420391b71f160e5c02240238046413c0194023804605cc026808900620092011c02306ae011a011c023011200e4012402385c2008c00080490e2e120c08e800f0432051c0d88077128a07cc27a8055002900e60c48173009900c67e387b3107a01ec0ea803901d20624018805d10fe011a029c05302ce01748278acf1f662b1419981d100c22b2c8dc9061158d018601c802480a705cc500402180020124197832515160244567400184363ecc01080490002014c2a9904f025205cc983812b009e03440e98333037e0c04442841b011603da029c0a100030084024807b03aa413c0198173009a3f1c3dc873f076602948dc8031000200e40014049800201b40b040458b821f6201ccfc70f721f443aa833309561a440308931086e0ed2010c0490022413c010803900e605cc03c80710212031c0a984ab260e013c04c862520ea026c2f2884f108e1ffc3e8883d009603a4029814b0306470443f810e80734c1c022806900720da4027804908fe3cc485881be80d3011401c806911920fbc01e80c3009e00445928dbf1ad247ec795919516f63c8a034c045009e0124021805b8582021a022c04f0186))) (q (q (ReplayFast.packedGroup 4 0x16c033400383e6000c00c8031001a006c01983a1070e00a40038020801b00e4001801900620e7c0288032800707cc983800d00360b7c05980cb0005003601c800d003a015c018401d807201640588032801b090c01280390056008c0228c7b0cc600cc18e804311d20e7c01a800d08be00c200bc031003a00ca002c01700b2001200fc483007d000e001801e808b000c0324043800607fa020c00301f100fe14a835480032524000403b84ba000201cc0031b2100de10580008067000c6c2403180063632015c0031a5100a60018c7e804b000c6c0402380063652010c0031b0d004e1558000801b000c6c540099b06000e009800300a2000c0af804300120fd41c640098012003401180210005008e827803a8043056409c817d00fe02041f0400d83d2000a004c00302b2010c0f38021004600340048087009e02ec0318b81052600dc02f82d7018a0452011c0210006057c0ac81e7007e0f0415f828d260e00a2010c0210006057c02183f51cb90086001815f02b2079c01f80cf0782015415f828d0b6a008c7984003804a000c01040258006079c16f9307209e23240694023a162055c1644021a26a00aa001d30703ce0364827800308320082001c8c9209e006c00180e101ad008646481e705b6006c21080b70245003698381548003) (ReplayFast.packedGroup 3 0x400e80088003003c0678685003e18e40008037002600ec0bc4021873e00ca002c005003602bc00c847f01b644fc16f803d2559000e001819a803b000c0cb400d80060302005c0030fe5001e0018568800b033c23f90b1000a00f48ab8cc4800b00140214003800e4c1c001804f001600e471d803d005a0b4c1678d0d1a7e38a40c681731f6602548ab8b9b14563ffa005c00700064c1c07380b9004e021403c800b007a00b464b8c6d02e60b4c63b818d0199002e983800301ce009c05c808500f2013c0df8029017e002c9838003009e00e401880e7073e01ac0194007805e4c1c001804f05be04ec00c8041016a)) (q (ReplayFast.packedGroup 2 0x3f2001c0030002001c0008011007a00e4006803d0072000c0188685226a0082001c003000200640088f510906002c0068e2880070004008803d0072120c0064001800a000400d800f000641d451640038002006c002803d002d0006002800104fe000a000c173000a051c827803d002a009401c80310cce) (ReplayFast.packedGroup 0 0x7d980030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24239 : (runProg 6 (evenMask 217) (s24239,get4 s24239 0) p24239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h94 h100 h102 h104 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z937,Z5090,Z937,Z937⟩,⟨(R Z2029 u111 111),(R (R Z6394 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2920 49),(R Z7412 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4022 u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R u76 Z2278 76),Z6754,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3119 u92 92),(R (R Z7559 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4426,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1412,Z5605,Z1412,Z1412⟩,⟨Z2541,(R (R Z6950 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z7770,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4728,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),Z6015,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,Z5146,Z974,Z974⟩,⟨(R Z2133 u106 106),(R Z6523 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2971,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z244,Z4144,Z244,Z244⟩,⟨Z1167,Z5371,Z1167,Z1167⟩,⟨(R Z2347 u111 111),(R (R Z6800 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3163 127),(R (R Z7671 u92 92) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4492,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,Z5726,Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R (R Z6985 u94 94) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,(R Z7831 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z702,(R Z4792 u106 106),Z702,Z702⟩,⟨(R u36 Z1833 36),Z6102,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2783,(R Z7236 u92 92),Z2783,Z2783⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3849,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5201 u106 106),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2151,Z6587,Z2151,Z2151⟩,⟨(R Z3012 u106 106),(R (R Z7522 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u102 Z291 102),Z4206,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1268 90),Z5440,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6843,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,(R Z7700 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z529 15),Z4544,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5821 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3399⟩,⟨⟨(R u15 Z741 15),Z4854,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1905 102),Z6202,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2814 63),Z7286,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1071,Z5255,Z1071,Z1071⟩,⟨Z2218,Z6683,Z2218,Z2218⟩,⟨Z3085,(R (R Z7538 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z346 79),Z4310,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,Z5485,Z1341,Z1341⟩,⟨(R u113 Z2525 113),Z6878,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),Z7740,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z4661 u106 106),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5856,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2686,(R Z7157 u104 104),Z2686,Z2686⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5061,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6350 u24 24) u88 88),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2871,(R Z7345 u94 94),Z2871,Z2871⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z949,Z5100,Z949,Z949⟩,⟨(R u36 Z2049 36),(R Z6402 u92 92),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2943 113),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4030,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5320 u106 106),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2316,Z6760,Z2316,Z2316⟩,⟨(R Z3123 u92 92),(R (R Z7563 u24 24) u88 88),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u1 Z414 1),Z4448,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,Z5638,Z1452,Z1452⟩,⟨(R u49 Z2545 49),(R (R Z6954 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R Z7778 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,Z4756,Z676,Z676⟩,⟨(R u36 Z1821 36),Z6034,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2745 113),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(R Z5175 u106 106),Z984,Z984⟩,⟨Z2139,Z6547,Z2139,Z2139⟩,⟨(R Z2987 u26 26),(R (R (R Z7509 u24 24) u88 88) u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z261,(R Z4162 u106 106),Z261,Z261⟩,⟨(R Z1177 u88 88),(R Z5400 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2358,(R (R Z6804 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3175,(R Z7676 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4506,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1508,(R Z5736 u106 106),Z1508,Z1508⟩,⟨(R u113 Z2577 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,Z7843,Z3325,Z3325⟩⟩,⟨⟨(R Z719 u80 80),Z4802,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u36 Z1837 36),Z6131,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2791 102),Z7248,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5206,Z1038,Z1038⟩,⟨Z2155,Z6611,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4250,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,(R Z5447 u106 106),Z1280,Z1280⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6849 u104 104),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3220,(R Z7710 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4622 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1606,Z5827,Z1606,Z1606⟩,⟨(R u36 Z2655 36),Z7128,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3418⟩,⟨⟨(R u79 Z751 79),(R Z4876 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1955 102),Z6215,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),(R Z7296 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨(R Z2236 u111 111),Z6713,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3092,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z364,Z4328,Z364,Z364⟩,⟨Z1357,(R Z5491 u106 106),Z1357,Z1357⟩,⟨(R u113 Z2529 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),(R Z7749 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R Z4672 u106 106),(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1712,Z5935,Z1712,Z1712⟩,⟨Z2695,Z7164,Z2695,Z2695⟩,Z3493⟩,⟨⟨(R Z885 u26 26),Z5072,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1977,(R (R Z6362 u24 24) u88 88),Z1977,Z1977⟩,⟨(R Z2883 u24 24),Z7374,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3747,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,Z5125,Z964,Z964⟩,⟨Z2087,(R Z6470 u92 92),Z2087,Z2087⟩,⟨(R u113 Z2953 113),(R (R Z7496 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4048,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1127 u94 94),(R Z5345 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2326,Z6775,Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R (R Z7638 u92 92) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4468,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,Z5661,Z1471,Z1471⟩,⟨(R u49 Z2549 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7786,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z690,Z4769,Z690,Z690⟩,⟨(R u36 Z1825 36),Z6067,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2768,(R (R Z7212 u24 24) u88 88),Z2768,Z2768⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,Z5190,Z999,Z999⟩,⟨Z2143,Z6555,Z2143,Z2143⟩,⟨(R Z2991 u26 26),(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z276,Z4170,Z276,Z276⟩,⟨Z1235,Z5409,Z1235,Z1235⟩,⟨(R Z2373 u38 38),(R Z6831 u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3194,(R Z7685 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R Z484 u26 26),Z4524,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1515,Z5741,Z1515,Z1515⟩,⟨(R u49 Z2610 49),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3372⟩,⟨⟨(R u15 Z726 15),Z4811,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z6151,Z1871,Z1871⟩,⟨(R u102 Z2796 102),Z7255,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,Z5220,Z1053,Z1053⟩,⟨Z2159,Z6654,Z2159,Z2159⟩,⟨(R u127 Z3050 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4270,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1324 90),Z5456,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),Z6855,(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨(R Z3227 u94 94),(R Z7724 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4630,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),(R Z5838 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,Z7134,Z2665,Z2665⟩,Z3454⟩,⟨⟨(R u15 Z760 15),(R Z4886 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1959 102),Z6226,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3658⟩⟩,⟨⟨⟨Z139,(R Z3946 u106 106),Z139,Z139⟩,⟨Z1084,Z5267,Z1084,Z1084⟩,⟨(R Z2241 u111 111),Z6722,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3097,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R Z376 u24 24),(R Z4344 u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1388 u92 92),Z5501,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2533 113),(R Z6906 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),Z7756,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4688,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R (R Z5974 u24 24) u88 88),Z1765,Z1765⟩,⟨(R Z2699 u100 100),Z7171,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3500⟩,⟨⟨(R Z889 u26 26),Z5080,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1993,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1993,Z1993⟩,⟨Z2896,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2896,Z2896⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z5136,Z969,Z969⟩,⟨Z2109,(R (R Z6506 u94 94) u104 104),Z2109,Z2109⟩,⟨Z2961,(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,Z5360,Z1142,Z1142⟩,⟨(R Z2342 u111 111),(R (R Z6796 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3152 127),(R Z7658 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4484,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1494 u94 94),Z5693,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),(R Z6979 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R Z7802 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z694,Z4781,Z694,Z694⟩,⟨(R u36 Z1829 36),Z6083,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2778 u38 38),(R Z7229 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5195,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2147,Z6566,Z2147,Z2147⟩,⟨Z3002,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3002,Z3002⟩⟩,⟨⟨Z285,Z4186,Z285,Z285⟩,⟨(R u90 Z1262 90),Z5417,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2382 102),(R Z6838 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3198,(R Z7692 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4532,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5752,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3380⟩,⟨⟨(R u15 Z731 15),Z4848,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R Z6186 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2801,Z7262,Z2801,Z2801⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,Z5244,Z1063,Z1063⟩,⟨Z2210,Z6667,Z2210,Z2210⟩,⟨(R u127 Z3061 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4294,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z5461,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u49 Z2514 49),(R Z6868 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),Z7735,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4648,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5850 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,Z7144,Z2678,Z2678⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4897,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1969 102),(R Z6302 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2850 127),(R (R Z7317 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3998,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1094,(R Z5296 u106 106),Z1094,Z1094⟩,⟨(R u36 Z2250 36),Z6738,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3108,(R (R Z7555 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z380,Z4366,Z380,Z380⟩,⟨Z1393,Z5587,Z1393,Z1393⟩,⟨(R u113 Z2537 113),(R Z6935 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),Z7765,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4704,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1810,Z5995,Z1810,Z1810⟩,⟨(R u49 Z2719 49),Z7186,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3521⟩,⟨⟨(R u90 Z908 90),Z5085,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6382 u24 24) u88 88),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7406 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z939,Z5091,Z939,Z939⟩,⟨(R u36 Z2036 36),(R (R Z6395 u24 24) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2921 49),(R (R Z7423 u92 92) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4024 u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1109,Z5310,Z1109,Z1109⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6755,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨(R Z3120 u92 92),(R (R Z7560 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z406,Z4428,Z406,Z406⟩,⟨(R (R Z1418 u12 12) u26 26),Z5607,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2542 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z7775,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4732,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,Z6017,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,Z5147,Z978,Z978⟩,⟨(R Z2134 u106 106),Z6535,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2976,(R (R (R Z7506 u24 24) u88 88) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z247,Z4146,Z247,Z247⟩,⟨Z1168,Z5394,Z1168,Z1168⟩,⟨Z2348,(R (R Z6801 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R (R Z7672 u92 92) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,Z4494,Z455,Z455⟩,⟨Z1502,Z5729,Z1502,Z1502⟩,⟨(R u113 Z2574 113),Z6992,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3318,Z7834,Z3318,Z3318⟩⟩,⟨⟨Z704,Z4796,Z704,Z704⟩,⟨(R u36 Z1834 36),Z6103,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2788,(R Z7237 u92 92),Z2788,Z2788⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5202,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2152,Z6591,Z2152,Z2152⟩,⟨Z3018,(R (R Z7523 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z292 102),Z4210,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u90 Z1271 90),Z5442,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6844,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R Z7702 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z530 15),Z4548,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3412⟩,⟨⟨(R u79 Z747 79),Z4856,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z6203,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z7291,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1072,Z5256,Z1072,Z1072⟩,⟨Z2219,Z6686,Z2219,Z2219⟩,⟨Z3086,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z349,Z4312,Z349,Z349⟩,⟨Z1343,Z5486,Z1343,Z1343⟩,⟨(R u113 Z2526 113),Z6880,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3239 63),Z7742,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4663 u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5866,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2688,Z7159,Z2688,Z2688⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5062,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R (R Z6354 u24 24) u88 88) u92 92),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2880,(R Z7349 u94 94),Z2880,Z2880⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z5101,Z950,Z950⟩,⟨(R (R Z2054 u38 38) u48 48),Z6431,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u113 Z2946 113),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4032,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5326,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2317,Z6761,Z2317,Z2317⟩,⟨Z3124,(R (R Z7564 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),Z4450,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1453,Z5652,Z1453,Z1453⟩,⟨(R u49 Z2546 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z7779 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z683,Z4757,Z683,Z683⟩,⟨(R u36 Z1822 36),(R (R Z6046 u24 24) u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2750,(R (R Z7209 u24 24) u88 88),Z2750,Z2750⟩,Z3555⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨Z985,(R Z5176 u106 106),Z985,Z985⟩,⟨Z2140,Z6550,Z2140,Z2140⟩,⟨(R Z2988 u26 26),(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4164 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1179 u88 88),(R Z5401 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2367,(R (R Z6805 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3177,(R Z7677 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R Z481 u12 12),Z4510,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1509,(R Z5737 u106 106),Z1509,Z1509⟩,⟨Z2594,(R Z7046 u104 104),Z2594,Z2594⟩,⟨Z3326,Z7847,Z3326,Z3326⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z4806 u106 106),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u36 Z1838 36),Z6135,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2793 102),(R Z7250 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z5207,Z1046,Z1046⟩,⟨Z2156,Z6615,Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4254,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,Z5449,Z1287,Z1287⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z6850,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨Z3224,(R (R Z7715 u94 94) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4624 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1627 u24 24),Z5830,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u36 Z2657 36),(R Z7130 u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3420⟩,⟨⟨(R u79 Z752 79),Z4881,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1956 102),Z6219,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),Z7305,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1081,Z5263,Z1081,Z1081⟩,⟨(R Z2237 u111 111),Z6714,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3094,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z366,(R Z4341 u106 106),Z366,Z366⟩,⟨Z1364,(R Z5492 u106 106),Z1364,Z1364⟩,⟨(R u113 Z2530 113),(R Z6894 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),(R Z7751 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨(R Z1737 u38 38),Z5955,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2696 u100 100),Z7167,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3495⟩,⟨⟨(R Z886 u26 26),Z5073,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1978,(R (R Z6363 u24 24) u88 88),Z1978,Z1978⟩,⟨(R Z2884 u24 24),Z7375,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,Z5127,Z965,Z965⟩,⟨Z2104,(R Z6482 u92 92),Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5349,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2327,(R (R Z6779 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R (R Z7640 u92 92) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,Z5662,Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R Z6960 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),Z7790,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z691,Z4771,Z691,Z691⟩,⟨(R u36 Z1826 36),Z6071,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2774 u38 38),(R (R Z7213 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1000,Z5191,Z1000,Z1000⟩,⟨Z2144,Z6558,Z2144,Z2144⟩,⟨Z2992,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u102 Z277 102),Z4172,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1256 u26 26),Z5410,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R (R Z6832 u94 94) u104 104),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3195,(R Z7686 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4526 u106 106),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1516,Z5744,Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3375⟩,⟨⟨(R u15 Z727 15),Z4812,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,Z6159,Z1885,Z1885⟩,⟨Z2797,Z7256,Z2797,Z2797⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1057,Z5235,Z1057,Z1057⟩,⟨Z2189,Z6655,Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4272,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1334 90),(R Z5457 u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2510 49),Z6862,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3228 u94 94),(R Z7726 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4632,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),(R Z5840 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2666 36),Z7136,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3455⟩,⟨⟨(R u15 Z761 15),(R Z4887 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1960 102),Z6227,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2846 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,⟨Z1085,(R Z5285 u106 106),Z1085,Z1085⟩,⟨Z2242,Z6728,Z2242,Z2242⟩,⟨Z3099,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R Z377 u24 24),Z4350,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1389 u92 92),Z5506,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2534 113),(R Z6910 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),Z7758,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4690,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1770 36),Z5979,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2700,(R (R Z7174 u24 24) u88 88),Z2700,Z2700⟩,Z3503⟩,⟨⟨(R u90 Z901 90),(R Z5081 u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2002,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2002,Z2002⟩,⟨(R Z2906 u104 104),(R (R Z7401 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z5137,Z970,Z970⟩,⟨Z2125,(R Z6514 u94 94),Z2125,Z2125⟩,⟨Z2965,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),Z4130,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),Z5361,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2343 u111 111),(R (R Z6797 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3153 127),(R Z7659 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4486 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1495 u94 94),Z5706,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2570 113),(R Z6981 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7822 u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z695,Z4782,Z695,Z695⟩,⟨(R u36 Z1830 36),Z6087,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2779 u38 38),(R Z7232 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5196,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2148,Z6571,Z2148,Z2148⟩,⟨(R u90 Z3004 90),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u102 Z286 102),Z4188,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1264 90),Z5431,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6839,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3200,(R Z7694 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4534,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3392⟩,⟨⟨(R u15 Z732 15),Z4851,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),Z6194,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,(R Z7273 u104 104),Z2806,Z2806⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1064,Z5245,Z1064,Z1064⟩,⟨Z2212,Z6670,Z2212,Z2212⟩,⟨(R u127 Z3062 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4302,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5462,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u49 Z2515 49),Z6870,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),Z7736,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4649 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5851 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2680,Z7146,Z2680,Z2680⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4901,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1970 102),Z6310,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2852 127),(R (R Z7318 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3670⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4002,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1095,Z5300,Z1095,Z1095⟩,⟨(R u36 Z2256 36),Z6742,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3109,(R (R Z7556 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4367,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1399,Z5595,Z1399,Z1399⟩,⟨(R u113 Z2538 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3259 127),Z7767,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4706,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),Z5999,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3524⟩,⟨⟨Z913,Z5086,Z913,Z913⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6383 u24 24) u88 88),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7408 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,(R Z5095 u106 106),Z941,Z941⟩,⟨(R u36 Z2037 36),(R (R Z6398 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2932 49),(R Z7440 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z184 76),Z4026,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1112,Z5311,Z1112,Z1112⟩,⟨Z2295,Z6756,Z2295,Z2295⟩,⟨(R Z3121 u92 92),(R (R Z7561 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z408 1),Z4438,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5635 u106 106),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u49 Z2543 49),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3268 63),(R Z7776 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z4752,Z669,Z669⟩,⟨(R u36 Z1819 36),Z6019,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2743 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R Z5165 u106 106),Z979,Z979⟩,⟨Z2135,Z6539,Z2135,Z2135⟩,⟨Z2977,(R (R (R Z7507 u24 24) u88 88) u92 92),Z2977,Z2977⟩⟩,⟨⟨Z249,Z4148,Z249,Z249⟩,⟨Z1171,Z5395,Z1171,Z1171⟩,⟨Z2354,(R (R Z6802 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u127 Z3165 127),(R Z7674 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,Z4496,Z459,Z459⟩,⟨Z1503,(R Z5732 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2575 113),Z6998,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,Z7839,Z3320,Z3320⟩⟩,⟨⟨Z715,Z4797,Z715,Z715⟩,⟨(R u36 Z1835 36),(R (R Z6114 u24 24) u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u102 Z2789 102),(R (R Z7241 u94 94) u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5203,Z1023,Z1023⟩,⟨Z2153,Z6595,Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4228 u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1273,Z5443,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6845,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,(R Z7703 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z531 15),Z4550,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5823,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z7114 u92 92),Z2645,Z2645⟩,Z3415⟩,⟨⟨(R u79 Z748 79),Z4857,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1912,Z6210,Z1912,Z1912⟩,⟨(R u63 Z2820 63),Z7292,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1074,Z5257,Z1074,Z1074⟩,⟨Z2223,Z6691,Z2223,Z2223⟩,⟨Z3087,(R (R Z7542 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z353,Z4322,Z353,Z353⟩,⟨Z1350,(R Z5488 u106 106),Z1350,Z1350⟩,⟨(R u113 Z2527 113),Z6883,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),Z7747,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z4664 u106 106),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5867,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2691,Z7160,Z2691,Z2691⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5070,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1975 102),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2881 u24 24),(R Z7351 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z951,Z5116,Z951,Z951⟩,⟨Z2083,(R (R Z6450 u92 92) u94 94),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1125 u88 88),Z5340,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2318,Z6763,Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4452,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1464,(R Z5656 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2547 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R Z7781 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R Z4761 u106 106),Z688,Z688⟩,⟨(R u36 Z1823 36),(R Z6054 u92 92),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2753,(R (R Z7210 u24 24) u88 88),Z2753,Z2753⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z5177 u106 106),Z986,Z986⟩,⟨Z2141,Z6551,Z2141,Z2141⟩,⟨(R Z2989 u26 26),(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z270 u38 38),Z4166,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1180 u88 88),(R Z5402 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6829 u94 94),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3182,(R Z7682 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4512,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1510,Z5738,Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,Z7850,Z3352,Z3352⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4807,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u36 Z1843 36),Z6139,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2794,Z7252,Z2794,Z2794⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1048,Z5211,Z1048,Z1048⟩,⟨Z2157,Z6619,Z2157,Z2157⟩,⟨(R u127 Z3045 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4262,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1322 90),Z5451,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),Z6851,(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨(R Z3225 u94 94),(R (R Z7716 u94 94) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4626,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1628 u24 24),Z5831,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u36 Z2661 36),Z7131,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3451⟩,⟨⟨(R u79 Z754 79),(R Z4883 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1957 102),Z6222,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),(R (R Z7307 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1082,Z5265,Z1082,Z1082⟩,⟨(R Z2238 u111 111),(R (R Z6717 u24 24) u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3095,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R Z374 u24 24),(R Z4342 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1366,(R Z5493 u106 106),Z1366,Z1366⟩,⟨(R u113 Z2531 113),Z6902,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),(R Z7753 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4682,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1757 102),Z5959,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2697 u100 100),Z7168,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3496⟩,⟨⟨Z887,Z5075,Z887,Z887⟩,⟨Z1980,(R (R Z6366 u24 24) u88 88),Z1980,Z1980⟩,⟨(R Z2885 u24 24),Z7393,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z5131 u106 106),Z966,Z966⟩,⟨Z2107,(R Z6490 u92 92),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4125,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,Z5350,Z1129,Z1129⟩,⟨Z2328,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2328,Z2328⟩,⟨(R u63 Z3140 63),(R (R Z7642 u92 92) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,(R Z5690 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R Z6973 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),Z7791,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z692,Z4773,Z692,Z692⟩,⟨(R u36 Z1827 36),Z6078,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2776 u38 38),(R (R Z7214 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,Z5192,Z1006,Z1006⟩,⟨Z2145,Z6559,Z2145,Z2145⟩,⟨(R u90 Z2995 90),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 Z282 102),Z4178,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1259 u26 26),Z5415,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 Z2377 112),(R Z6835 u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3196,(R Z7688 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z486 76),(R Z4528 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1520,Z5750,Z1520,Z1520⟩,⟨(R u113 Z2622 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3376⟩,⟨⟨(R u15 Z728 15),Z4826,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),Z6174,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2798 102),(R Z7258 u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z1058,Z5236,Z1058,Z1058⟩,⟨Z2191,Z6659,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4286 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z5458,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u49 Z2511 49),(R Z6864 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3229 u94 94),(R Z7731 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4644,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R Z5844 u106 106),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u36 Z2667 36),(R Z7138 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3456⟩,⟨⟨(R u15 Z766 15),(R Z4888 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1967 102),(R (R Z6238 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2847 127),(R (R Z7315 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3982,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1086,Z5290,Z1086,Z1086⟩,⟨(R u36 Z2244 36),Z6731,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3100,(R (R Z7552 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R Z378 u24 24),Z4358,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1390 u92 92),Z5507,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2535 113),(R Z6921 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),Z7763,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4692,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1791,(R Z5982 u92 92),Z1791,Z1791⟩,⟨(R u49 Z2706 49),(R Z7177 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3505⟩,⟨⟨(R u90 Z904 90),Z5082,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2015,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2015,Z2015⟩,⟨(R Z2907 u88 88),(R (R Z7402 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,(R Z5141 u106 106),Z972,Z972⟩,⟨(R Z2130 u106 106),(R Z6515 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2966,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z238 65),Z4138,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R Z5366 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2344 u111 111),(R (R Z6798 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3154 127),(R Z7661 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4488 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1496 u94 94),Z5707,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2571 113),(R Z6983 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3299 127),(R Z7824 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z696,Z4788,Z696,Z696⟩,⟨(R u36 Z1831 36),Z6091,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2781,(R Z7233 u92 92),Z2781,Z2781⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1019 u88 88),Z5197,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2149,Z6579,Z2149,Z2149⟩,⟨(R u90 Z3006 90),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z288 102),Z4190,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1265 90),Z5432,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6841 u104 104),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3201,(R Z7696 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z512,Z4536,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3395⟩,⟨⟨(R u15 Z735 15),(R Z4852 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1899 102),Z6198,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2808 63),(R Z7275 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1065,Z5246,Z1065,Z1065⟩,⟨Z2214,Z6675,Z2214,Z2214⟩,⟨(R u127 Z3063 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4306,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5463,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u49 Z2518 49),Z6873,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3235 63),Z7737,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4652 u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5854,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2682,(R Z7152 u104 104),Z2682,Z2682⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5057,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6330,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2859,(R Z7334 u92 92),Z2859,Z2859⟩,Z3680⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4006,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1096,Z5301,Z1096,Z1096⟩,⟨(R u112 Z2274 112),Z6747,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3111,(R (R Z7557 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4368,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1401,Z5597,Z1401,Z1401⟩,⟨(R u113 Z2539 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3261 127),Z7768,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4708,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),Z6007,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2731 113),(R Z7191 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3525⟩,⟨⟨Z917,Z5087,Z917,Z917⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6386 u24 24) u88 88),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7409 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,Z5099,Z948,Z948⟩,⟨Z2040,(R (R Z6399 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R Z7442 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4028,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1121,Z5312,Z1121,Z1121⟩,⟨Z2300,(R Z6757 u104 104),Z2300,Z2300⟩,⟨(R Z3122 u92 92),(R (R Z7562 u24 24) u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4444 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,(R Z5636 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2544 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),(R Z7777 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4753,Z671,Z671⟩,⟨(R u36 Z1820 36),Z6023,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2744 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z5166,Z980,Z980⟩,⟨Z2138,Z6546,Z2138,Z2138⟩,⟨Z2979,(R (R (R Z7508 u24 24) u88 88) u92 92),Z2979,Z2979⟩⟩,⟨⟨Z258,Z4158,Z258,Z258⟩,⟨(R Z1176 u88 88),(R Z5397 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2355,(R (R Z6803 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R Z7675 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z466,Z4502,Z466,Z466⟩,⟨Z1504,(R Z5735 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2576 113),Z7006,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,Z7841,Z3324,Z3324⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4801,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u36 Z1836 36),Z6130,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2790,(R Z7244 u94 94),Z2790,Z2790⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5205,Z1025,Z1025⟩,⟨Z2154,Z6607,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z294,Z4234,Z294,Z294⟩,⟨Z1274,Z5446,Z1274,Z1274⟩,⟨(R u112 Z2492 112),Z6847,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3215,(R Z7704 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4552,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5826,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R Z7127 u94 94),Z2647,Z2647⟩,Z3417⟩,⟨⟨(R u79 Z749 79),Z4858,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z6211,Z1923,Z1923⟩,⟨(R u63 Z2823 63),(R (R Z7293 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R Z5261 u106 106),Z1075,Z1075⟩,⟨Z2224,Z6705,Z2224,Z2224⟩,⟨Z3091,(R (R Z7543 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z354,Z4326,Z354,Z354⟩,⟨Z1355,(R Z5489 u106 106),Z1355,Z1355⟩,⟨(R u113 Z2528 113),Z6884,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3242 63),(R Z7748 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z4668 u106 106),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5903,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u100 100),Z7162,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3491⟩,⟨⟨Z864,Z5071,Z864,Z864⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z6359 u24 24) u88 88) u94 94),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2882 u24 24),Z7360,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z952,(R Z5120 u106 106),Z952,Z952⟩,⟨Z2084,(R Z6454 u92 92),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4046,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5341,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2319,(R (R Z6765 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u63 Z3126 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4466,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z5660,Z1470,Z1470⟩,⟨(R u49 Z2548 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),Z7782,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4767,Z689,Z689⟩,⟨(R u36 Z1824 36),Z6062,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2755,(R (R Z7211 u24 24) u88 88),Z2755,Z2755⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,Z5178,Z990,Z990⟩,⟨Z2142,Z6554,Z2142,Z2142⟩,⟨(R Z2990 u26 26),(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z272 u38 38),Z4168,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1181,Z5405,Z1181,Z1181⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6830 u94 94),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3185,(R Z7684 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4522,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1514,Z5740,Z1514,Z1514⟩,⟨(R u49 Z2598 49),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z7851,Z3357,Z3357⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4810,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u36 Z1844 36),(R Z6142 u104 104),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u102 Z2795 102),Z7254,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R Z5215 u106 106),Z1051,Z1051⟩,⟨Z2158,(R Z6649 u104 104),Z2158,Z2158⟩,⟨(R u127 Z3049 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4266,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1323 90),Z5453,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),Z6853,(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨(R Z3226 u94 94),(R Z7722 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4628,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,Z5835,Z1629,Z1629⟩,⟨(R u36 Z2664 36),Z7133,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3452⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4884 u106 106),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u102 Z1958 102),Z6223,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2840 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1083,Z5266,Z1083,Z1083⟩,⟨(R Z2240 u111 111),Z6721,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3096,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z375,(R Z4343 u106 106),Z375,Z375⟩,⟨Z1367,Z5500,Z1367,Z1367⟩,⟨(R u113 Z2532 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),Z7755,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4684,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5963,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2698 u100 100),Z7169,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3498⟩,⟨⟨(R Z888 u26 26),Z5077,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1989,(R (R Z6370 u24 24) u88 88),Z1989,Z1989⟩,⟨Z2886,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2886,Z2886⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z5135,Z967,Z967⟩,⟨Z2108,(R Z6494 u94 94),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4126,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,(R Z5356 u106 106),Z1141,Z1141⟩,⟨Z2330,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z7656 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4482,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1492,(R Z5692 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2568 113),(R Z6976 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7795,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z693,(R Z4777 u106 106),Z693,Z693⟩,⟨(R u36 Z1828 36),Z6079,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2777 u38 38),(R (R Z7227 u92 92) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1012,Z5193,Z1012,Z1012⟩,⟨Z2146,Z6562,Z2146,Z2146⟩,⟨(R u90 Z2998 90),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u102 Z283 102),Z4184,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1260 u26 26),Z5416,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u112 Z2378 112),(R Z6836 u94 94),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3197,(R (R Z7690 u94 94) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4530,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1522 u26 26),Z5751,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2623 113),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3378⟩,⟨⟨(R u15 Z730 15),Z4838,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),(R (R Z6178 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2799 102),Z7260,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1059,(R Z5240 u106 106),Z1059,Z1059⟩,⟨Z2205,Z6663,Z2205,Z2205⟩,⟨(R u127 Z3057 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4290,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z5459,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u49 Z2512 49),(R Z6866 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3232 63),(R Z7734 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4646,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,(R Z5846 u106 106),Z1659,Z1659⟩,⟨Z2669,Z7139,Z2669,Z2669⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4896,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1968 102),(R (R Z6294 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2849 127),(R (R Z7316 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3986,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1093,(R Z5295 u106 106),Z1093,Z1093⟩,⟨Z2245,(R (R Z6734 u24 24) u88 88),Z2245,Z2245⟩,⟨Z3105,(R (R Z7553 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z379 u24 24),Z4365,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1392 u92 92),Z5508,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2536 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),Z7764,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4700,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,Z5991,Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z7184,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3517⟩,⟨⟨(R u90 Z905 90),Z5083,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2016,(R (R Z6378 u24 24) u88 88),Z2016,Z2016⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7404 u24 24) u88 88) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,Z5145,Z973,Z973⟩,⟨(R Z2131 u106 106),(R Z6519 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2968,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),Z5370,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2345 u111 111),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3162 127),(R Z7666 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4490,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1497 u94 94),(R Z5725 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2572 113),(R Z6984 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7830 u104 104),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z697,Z4791,Z697,Z697⟩,⟨(R u36 Z1832 36),Z6098,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u102 Z2782 102),(R Z7235 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1020 u92 92),Z5200,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2150,Z6583,Z2150,Z2150⟩,⟨(R u90 Z3009 90),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u102 Z289 102),Z4202,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1267 90),(R Z5436 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u112 Z2390 112),Z6842,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3202,(R (R Z7698 u94 94) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z524 15),Z4542,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3397⟩,⟨⟨(R u15 Z737 15),Z4853,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1901 102),Z6199,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2811 63),Z7284,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1070,Z5247,Z1070,Z1070⟩,⟨Z2217,Z6679,Z2217,Z2217⟩,⟨Z3071,(R (R Z7537 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),Z4308,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),(R Z5481 u106 106),(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R u49 Z2524 49),Z6875,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),Z7738,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4656 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5855,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R Z7155 u104 104),Z2684,Z2684⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5060,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6335,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2862,(R Z7343 u94 94),Z2862,Z2862⟩,Z3683⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4008,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1100 u24 24),Z5304,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R (R Z6750 u24 24) u88 88),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3114,(R (R Z7558 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4422,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1403,(R Z5601 u106 106),Z1403,Z1403⟩,⟨(R u113 Z2540 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7769 u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4724,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),Z6011,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3528⟩,⟨⟨Z922,Z5089,Z922,Z922⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6390 u24 24) u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2912,(R (R Z7410 u24 24) u88 88),Z2912,Z2912⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24239 ok24239)
