import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s18933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297996782744185028662) (lf 57349) (lf 57349)) (node (lf 64325524332597) (lf 129749620293640) (lf 64325524332597) (lf 64325524332597)) (lf 62129454243913) (lf 3506479)) (node (node (lf 95118293049477) (lf 134153237331976) (lf 95118293049477) (lf 95118293049477)) (node (lf 1581247) (lf 990885382684229668) (lf 1581247) (lf 1581247)) (lf 16040911023) (lf 3342709)) (node (node (lf 10537361549) (lf 1004423674323501094) (lf 10537361549) (lf 10537361549)) (node (lf 16174882961) (lf 120952453562424) (lf 16174882961) (lf 16174882961)) (lf 66528440295481) (lf 117658213859356)) (node (node (lf 59926403915789) (lf 1062957277017636932) (lf 59926403915789) (lf 59926403915789)) (lf 1135030266232520860) (lf 1958111) (lf 131956428636256))) (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974220161190) (lf 1098987168514752520) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1117024664621449416) (lf 3522881)) (node (node (lf 13892706439) (lf 909832137485139980) (lf 13892706439) (lf 13892706439)) (node (lf 47834058006599) (lf 111055640952868) (lf 47834058006599) (lf 47834058006599)) (lf 2105585) (lf 85771570872336)) (node (node (lf 6509830173) (lf 1099000916034355242) (lf 6509830173) (lf 6509830173)) (node (lf 6241804357) (lf 1062970465587003448) (lf 6241804357) (lf 6241804357)) (lf 8255332411) (lf 102266258800686)) (node (node (lf 16040452263) (lf 1099000918181838922) (lf 16040452263) (lf 16040452263)) (lf 1843421) (lf 17249050817) (lf 100067101294636))) (node (node (node (lf 1188959098322862084) (lf 136354072559706) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 855786745484361882) (lf 747674507715854348) (lf 855786745484361882) (lf 855786745484361882)) (lf 1941613) (lf 3359063)) (node (node (lf 14161240211) (lf 14965735460) (lf 14161240211) (lf 14161240211)) (node (lf 57729259970569) (lf 1044956066809085988) (lf 57729259970569) (lf 57729259970569)) (lf 68727597867061) (lf 123154966773776)) (node (node (lf 127005338427527) (lf 12818284600) (lf 127005338427527) (lf 127005338427527)) (node (lf 2040033) (lf 1098993765584617532) (lf 2040033) (lf 2040033)) (lf 68727329235005) (lf 105565330604086)) (node (node (lf 131954281660560) (lf 765688905285599240) (lf 131954281660560) (lf 131954281660560)) (lf 7315726437) (lf 3227913) (lf 119858310889516))) (node (node (node (lf 13624270987) (lf 12818251784) (lf 13624270987) (lf 13624270987)) (node (lf 68723839311925) (lf 1062926485121630220) (lf 68723839311925) (lf 68723839311925)) (lf 9298240007368016167084) (lf 3342691)) (node (node (lf 6107389979) (lf 134153237332004) (lf 6107389979) (lf 6107389979)) (node (lf 128657491845258) (lf 8560181056392919564330) (lf 128657491845258) (lf 128657491845258)) (lf 1135043461982748852) (lf 6715389547731715719196)) (node (node (lf 102816082649227) (lf 122609640030268) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 8707908146763358076998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153060609204256988) (lf 1638472)) (node (node (lf 133602945179827) (lf 91263223513096) (lf 133602945179827) (lf 133602945179827)) (lf 1099008067021611204) (lf 3490079) (lf 105565196386356)))) (node (node (node (node (lf 155655) (lf 7379562422871689527354) (lf 155655) (lf 155655)) (node (lf 16376045746) (lf 111055640952840) (lf 16376045746) (lf 16376045746)) (lf 13282196226605860044900) (lf 3277107)) (node (node (lf 774704907479523466) (lf 860278797688422412) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 70922862567481) (lf 97860561813540) (lf 70922862567481) (lf 70922862567481)) (lf 70926084186217) (lf 3539321)) (node (node (lf 270363) (lf 1098983323579875366) (lf 270363) (lf 270363)) (node (lf 131955221397648) (lf 891820483057057848) (lf 131955221397648) (lf 131955221397648)) (lf 13872528070710125199416) (lf 100067101294636)) (node (node (lf 15906218125) (lf 1004418178912763974) (lf 15906218125) (lf 15906218125)) (lf 778331) (lf 8658067569) (lf 6641611587432091074604))) (node (node (node (lf 1155205) (lf 123158724870216) (lf 1155205) (lf 1155205)) (node (lf 66524816023605) (lf 1098999263142838280) (lf 66524816023605) (lf 66524816023605)) (lf 8255266859) (lf 3227973)) (node (node (lf 1224996691971784712) (lf 1044940126306500620) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 118211393151111) (lf 134148203708452) (lf 118211393151111) (lf 118211393151111)) (lf 7718199347) (lf 100065222246416)) (node (node (lf 1315079681447600132) (lf 122607492366386) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1761367) (lf 1099008059235991608) (lf 1761367) (lf 1761367)) (lf 16980599003) (lf 138550143057966)) (node (node (lf 11745468561) (lf 1062964973599031378) (lf 11745468561) (lf 11745468561)) (lf 942181) (lf 17248952513) (lf 8264979109117012951084))) (node (node (node (lf 1188989885118226438) (lf 138553498501216) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 35738222026805) (lf 7231889365801174908940) (lf 35738222026805) (lf 35738222026805)) (lf 13429734148749317144620) (lf 3391835)) (node (node (lf 12147990675) (lf 122608700391460) (lf 12147990675) (lf 12147990675)) (node (lf 15638012103) (lf 1099008059235991588) (lf 15638012103) (lf 15638012103)) (lf 139104933028083) (lf 102265050841116)) (node (node (lf 126456052375686) (lf 122608834625592) (lf 126456052375686) (lf 126456052375686)) (node (lf 51133398278219) (lf 1062977062656868412) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672121417788) (lf 136351656640566)) (node (node (lf 63225610018867) (lf 891789696731021320) (lf 63225610018867) (lf 63225610018867)) (lf 7852630117) (lf 3244301) (lf 138550008840236))) (node (node (node (lf 7453250302387237781643) (lf 107764957872136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661785629) (lf 8707745985290935238668) (lf 33538661785629) (lf 33538661785629)) (lf 1135039063399366828) (lf 3178861)) (node (node (lf 14698127515) (lf 1004400584578973734) (lf 14698127515) (lf 14698127515)) (node (lf 13893198023) (lf 882803388063350834) (lf 13893198023) (lf 13893198023)) (lf 7986667575) (lf 9297933718055750565916)) (node (node (lf 1053937981860438154) (lf 129757338239036) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 68725987057755) (lf 9003056058540317540434) (lf 68725987057755) (lf 68725987057755)) (lf 2105595) (lf 131954818023496)) (node (node (lf 1089973376620331187) (lf 891806189405683720) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 6912794663) (lf 3260709) (lf 9298023803242437673012)))) (node (node (node (node (lf 1138821) (lf 9298023806540972556346) (lf 1138821) (lf 1138821)) (node (lf 65424767508531) (lf 129749620326408) (lf 65424767508531) (lf 65424767508531)) (lf 136904835915977) (lf 3391803)) (node (node (lf 5301985295) (lf 105012756152332) (lf 5301985295) (lf 5301985295)) (node (lf 17181450430) (lf 4026990628) (lf 17181450430) (lf 17181450430)) (lf 132507192107241) (lf 3416479)) (node (node (lf 86441664369572614215221262) (lf 122606955495466) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6107619411) (lf 1062957271447273528) (lf 6107619411) (lf 6107619411)) (lf 141303956283625) (lf 1409068)) (node (node (lf 61026049810471) (lf 1062972120894373958) (lf 61026049810471) (lf 61026049810471)) (lf 1827035) (lf 8658034785) (lf 7084360466799689891884))) (node (node (node (lf 2617319431) (lf 119860592590926) (lf 2617319431) (lf 2617319431)) (node (lf 33539064487979) (lf 76969572335628) (lf 33539064487979) (lf 33539064487979)) (lf 15906726091) (lf 3211591)) (node (node (lf 1187981) (lf 1099000914021089292) (lf 1187981) (lf 1187981)) (node (lf 963883583378350214) (lf 1044942872669356068) (lf 963883583378350214) (lf 963883583378350214)) (lf 16443662515) (lf 117657408552976)) (node (node (lf 10773348927599370608644) (lf 945860937054306354) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16577650899) (lf 1062957271447273532) (lf 16577650899) (lf 16577650899)) (lf 16846250203) (lf 109963242962996)) (node (node (lf 12953428113) (lf 1062972122370768988) (lf 12953428113) (lf 12953428113)) (lf 1594336947366314084) (lf 3187075) (lf 8043645201829859950636))) (node (node (node (lf 2885787659) (lf 122604941836296) (lf 2885787659) (lf 2885787659)) (node (lf 33539064504365) (lf 8707628891700623392780) (lf 33539064504365) (lf 33539064504365)) (lf 139104396091627) (lf 3440993)) (node (node (lf 12147990661) (lf 122609103093796) (lf 12147990661) (lf 12147990661)) (node (lf 15638012101) (lf 882798990016839722) (lf 15638012101) (lf 15638012101)) (lf 139104933028021) (lf 113260167282716)) (node (node (lf 10994520702001000833034) (lf 129757338239032) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121510733439131) (lf 8707755023276515573828) (lf 121510733439131) (lf 121510733439131)) (lf 141304224719085) (lf 123157785346106)) (node (node (lf 63225610002451) (lf 97859890610184) (lf 63225610002451) (lf 63225610002451)) (lf 7852564517) (lf 3457297) (lf 100067638165556))) (node (node (node (lf 80999653353768227677749252) (lf 111063492804616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95507501207548606221221916) (lf 8707854071681992327180) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 7449731119) (lf 3285391)) (node (node (lf 14698111115) (lf 882810541465698342) (lf 14698111115) (lf 14698111115)) (node (lf 8781650092016033906830) (lf 882803388063383602) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130743) (lf 9297969746852769595420)) (node (node (lf 33538124898341) (lf 909834889686761540) (lf 33538124898341) (lf 33538124898341)) (lf 6510321693) (lf 2105535) (lf 1753174)) (node (node (lf 1482805) (lf 97860561813512) (lf 1482805) (lf 1482805)) (lf 16040911047) (lf 3227943) (lf 131953475846196)))) (node (node (node (node (lf 1204363) (lf 109964048269376) (lf 1204363) (lf 1204363)) (node (lf 135801968418983) (lf 1062957271447273480) (lf 135801968418983) (lf 135801968418983)) (lf 1117024664621465828) (lf 3375425)) (node (node (lf 13892722831) (lf 882810539720867852) (lf 13892722831) (lf 13892722831)) (node (lf 13423386756) (lf 127550328602660) (lf 13423386756) (lf 13423386756)) (lf 16175177961) (lf 3383707)) (node (node (lf 1564815) (lf 1004423674591936554) (lf 1564815) (lf 1564815)) (node (lf 119861130453138) (lf 990907372917112888) (lf 119861130453138) (lf 119861130453138)) (lf 1153058410315284712) (lf 131952938975276)) (node (node (lf 11745452199) (lf 1004423676739420234) (lf 11745452199) (lf 11745452199)) (lf 1585320401457348640) (lf 8657838145) (lf 8855247897879028072492))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (node (lf 102816351084699) (lf 990868890009763852) (lf 102816351084699) (lf 102816351084699)) (lf 16846250187) (lf 3293515)) (node (node (lf 1269907) (lf 122606955348004) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 1062958370958917668) (lf 1646665) (lf 1646665)) (lf 16846315699) (lf 138548129792016)) (node (node (lf 1324114368627269638) (lf 1044940128856637490) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1843415) (lf 1098987168514752572) (lf 1843415) (lf 1843415)) (lf 2072701) (lf 123157382692916)) (node (node (lf 105564794618000) (lf 1099005865245966440) (lf 105564794618000) (lf 105564794618000)) (lf 1925351) (lf 3293443) (lf 8265042159511796252716))) (node (node (node (lf 10403029131) (lf 122606686879752) (lf 10403029131) (lf 10403029131)) (node (lf 68723570860077) (lf 1062926485121597452) (lf 68723570860077) (lf 68723570860077)) (lf 132507057823917) (lf 3162467)) (node (node (lf 1269787) (lf 127556167467044) (lf 1269787) (lf 1269787)) (node (lf 1486246157188947978) (lf 1062942977796046890) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 9298276040563618513076) (lf 131951865233436)) (node (node (lf 96218878664843) (lf 108864469516348) (lf 96218878664843) (lf 96218878664843)) (node (lf 138003407855771) (lf 8707908145663846449220) (lf 138003407855771) (lf 138003407855771)) (lf 1153060609606975724) (lf 123158187999296)) (node (node (lf 11289920813158069854226) (lf 108856349065224) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 15638241477) (lf 3473693) (lf 102266661453876))) (node (node (node (lf 9887652997286160605188) (lf 122610311200776) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 532543) (lf 93462246801444) (lf 532543) (lf 532543)) (lf 16175194287) (lf 3482023)) (node (node (lf 33537319477261) (lf 909832139229970470) (lf 33537319477261) (lf 33537319477261)) (node (lf 15101190289) (lf 1098976173398392882) (lf 15101190289) (lf 15101190289)) (lf 16577781943) (lf 7379562406379015110684)) (node (node (lf 59927477723179) (lf 990899682979577924) (lf 59927477723179) (lf 59927477723179)) (lf 139103053766813) (lf 2056383) (lf 2031736)) (node (node (lf 33538661834789) (lf 111055640920072) (lf 33538661834789) (lf 33538661834789)) (lf 15503777959) (lf 3326251) (lf 8265105214304626065460))))) (node (node (node (node (node (lf 90117) (lf 8265006136212335362102) (lf 90117) (lf 90117)) (node (lf 64325255864357) (lf 134148203675656) (lf 64325255864357) (lf 64325255864357)) (lf 66528037642341) (lf 3522863)) (node (node (lf 6346382602072256233604) (lf 134155384815624) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1564859) (lf 1044928579017981988) (lf 1564859) (lf 1564859)) (lf 16040714415) (lf 3252619)) (node (node (lf 14832345243) (lf 1044940128051331110) (lf 14832345243) (lf 14832345243)) (node (lf 16175079569) (lf 127550328635448) (lf 16175079569) (lf 16175079569)) (lf 66528306077753) (lf 119857237147676)) (node (node (lf 59927477723149) (lf 1062972120760156228) (lf 59927477723149) (lf 59927477723149)) (lf 138553297944732) (lf 1958079) (lf 136354475212896))) (node (node (node (lf 2483134469) (lf 9150593972437638709312) (lf 2483134469) (lf 2483134469)) (node (lf 35737953558581) (lf 990907372917112840) (lf 35737953558581) (lf 35737953558581)) (lf 1925227) (lf 3547567)) (node (node (lf 13892968591) (lf 945860934504169484) (lf 13892968591) (lf 13892968591)) (node (lf 12027736546106405347334) (lf 120952453562404) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1990771) (lf 85771570872336)) (node (node (lf 4362346513) (lf 105015306289202) (lf 4362346513) (lf 4362346513)) (node (lf 7852499027) (lf 1098999263142838328) (lf 7852499027) (lf 7852499027)) (lf 8255135803) (lf 105564793733166)) (node (node (lf 131403384971431) (lf 1004423677276291154) (lf 131403384971431) (lf 131403384971431)) (lf 2105569) (lf 17249018097) (lf 7084387488397454164012))) (node (node (node (lf 9740205138888510980100) (lf 138553095848026) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1126004372998078634) (lf 747674507984289804) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 68727060930667) (lf 3408215)) (node (node (lf 14161436819) (lf 12818284580) (lf 14161436819) (lf 14161436819)) (node (lf 13490512069) (lf 1098999263142838308) (lf 13490512069) (lf 13490512069)) (lf 8121131061) (lf 95667980976156)) (node (node (lf 100067236438150) (lf 14965768248) (lf 100067236438150) (lf 100067236438150)) (node (lf 2040009) (lf 1044956066809086012) (lf 2040009) (lf 2040009)) (lf 68726792364093) (lf 109963377180726)) (node (node (lf 131954281644176) (lf 76969572139016) (lf 131954281644176) (lf 131954281644176)) (lf 7852597349) (lf 3293449) (lf 123156845821996))) (node (node (node (lf 11476885643) (lf 14965735432) (lf 11476885643) (lf 11476885643)) (node (lf 35738221912093) (lf 1098955282677465100) (lf 35738221912093) (lf 35738221912093)) (lf 1080994218402152620) (lf 3211625)) (node (node (lf 10537361555) (lf 134155384815652) (lf 10537361555) (lf 10537361555)) (node (lf 1053962173398212746) (lf 8707755008982864412714) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 8121147479) (lf 6862963500321660567580)) (node (node (lf 129205167055019) (lf 122610311200828) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956382669815962) (lf 9003056051943247773766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056891) (lf 113263120072776)) (node (node (lf 102816485367955) (lf 93462246801416) (lf 102816485367955) (lf 102816485367955)) (lf 1892455) (lf 3178789) (lf 7896071253637961613364)))) (node (node (node (node (lf 155659) (lf 105565599039546) (lf 155659) (lf 155659)) (node (lf 1499191) (lf 115454224334856) (lf 1499191) (lf 1499191)) (lf 13282160193960349040712) (lf 3424567)) (node (node (lf 774704907479523460) (lf 1004393985764278284) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96718788228421268288241696) (lf 882803388063301668) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13577380161132323242088) (lf 3187075)) (node (node (lf 270359) (lf 1099000915765919782) (lf 270359) (lf 270359)) (node (lf 131956429406352) (lf 945863679390810168) (lf 131956429406352) (lf 131956429406352)) (lf 136905775554793) (lf 102266124582956)) (node (node (lf 129753983303820) (lf 1004423676470984774) (lf 129753983303820) (lf 129753983303820)) (lf 778327) (lf 8658067553) (lf 6715398563727063498796))) (node (node (node (lf 13221601413) (lf 136352864600136) (lf 13221601413) (lf 13221601413)) (node (lf 11511308769138242404404) (lf 1062977062656868360) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 7181262891) (lf 3293509)) (node (node (lf 9731956877) (lf 1044957718492545036) (lf 9731956877) (lf 9731956877)) (node (lf 127007486173319) (lf 891820483057057828) (lf 127007486173319) (lf 127007486173319)) (lf 16577896691) (lf 102264245534736)) (node (node (lf 1315106070263595045) (lf 882810542271004722) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12618104422856248672278) (lf 891820483057057852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980598971) (lf 100067638165556)) (node (node (lf 16174669997) (lf 1062972121699680338) (lf 16174669997) (lf 16174669997)) (lf 876647) (lf 17248821441) (lf 9297996777246626889772))) (node (node (node (lf 1188989885118226436) (lf 138555109113976) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 35738222026797) (lf 7305676342096147333132) (lf 35738222026797) (lf 35738222026797)) (lf 13429788193594314407980) (lf 3318163)) (node (node (lf 1286277) (lf 108864469516324) (lf 1286277) (lf 1286277)) (node (lf 15638012103) (lf 91263492096038) (lf 15638012103) (lf 15638012103)) (lf 136905641320629) (lf 105563585773596)) (node (node (lf 1035927981531652230) (lf 122609103093816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 67626072694859) (lf 1099005860212703292) (lf 67626072694859) (lf 67626072694859)) (lf 139105067245805) (lf 138550679928886)) (node (node (lf 63225878454323) (lf 1044912086343319560) (lf 63225878454323) (lf 63225878454323)) (lf 7315693637) (lf 3293453) (lf 123156980039726))) (node (node (node (lf 1155085) (lf 122608700391432) (lf 1155085) (lf 1155085)) (node (lf 68723570810925) (lf 8560181039900245147660) (lf 68723570810925) (lf 68723570810925)) (lf 1957999) (lf 3244397)) (node (node (lf 12550627475) (lf 105014500982822) (lf 12550627475) (lf 12550627475)) (node (lf 13893197967) (lf 945853783786061874) (lf 13893197967) (lf 13893197967)) (lf 16712130803) (lf 6862999529118679597084)) (node (node (lf 1053944578930204810) (lf 134155384815676) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 6241869853) (lf 8707908158857985982556) (lf 6241869853) (lf 6241869853)) (lf 2105591) (lf 136352864600136)) (node (node (lf 1089971177462849682) (lf 1044928579017981960) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 16040927463) (lf 3309861) (lf 109963242962996)))) (node (node (node (node (lf 1204357) (lf 109963645616186) (lf 1204357) (lf 1204357)) (node (lf 31339772698647) (lf 134148203708424) (lf 31339772698647) (lf 31339772698647)) (lf 136905372803301) (lf 3522875)) (node (node (lf 9731956875) (lf 122604942196748) (lf 9731956875) (lf 9731956875)) (node (lf 1613893) (lf 107756703383588) (lf 1613893) (lf 1613893)) (lf 16175194349) (lf 3506557)) (node (node (lf 1269903) (lf 882810541734133802) (lf 1269903) (lf 1269903)) (node (lf 7718232147) (lf 1098986069003108408) (lf 7718232147) (lf 7718232147)) (lf 17249018101) (lf 117659287601196)) (node (node (lf 11142328850567594852390) (lf 1098987173548294214) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1827031) (lf 8658034753) (lf 98967589650476))) (node (node (node (lf 4764803079) (lf 123159127523406) (lf 4764803079) (lf 4764803079)) (node (lf 67624059232307) (lf 76969840771084) (lf 67624059232307) (lf 67624059232307)) (lf 15906726059) (lf 3293511)) (node (node (lf 1204243) (lf 105014500835364) (lf 1204243) (lf 1204243)) (node (lf 1035941177416278150) (lf 1062957271447273508) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16577880275) (lf 119856431841296)) (node (node (lf 1368103) (lf 1004418177570586674) (lf 1368103) (lf 1368103)) (node (lf 16577650887) (lf 1098986069003108412) (lf 16577650887) (lf 16577650887)) (lf 16846250171) (lf 1474612)) (node (node (lf 16174817453) (lf 1099000919389798492) (lf 16174817453) (lf 16174817453)) (lf 1892581) (lf 3195139) (lf 8265006130714777223212))) (node (node (node (lf 5033271307) (lf 12818087944) (lf 5033271307) (lf 5033271307)) (node (lf 33539064504349) (lf 76969840934924) (lf 33539064504349) (lf 33539064504349)) (lf 132507057873069) (lf 3473761)) (node (node (lf 98966516678788) (lf 115461539381284) (lf 98966516678788) (lf 98966516678788)) (node (lf 1908937) (lf 1062942977796014122) (lf 1908937) (lf 1908937)) (lf 136905641205941) (lf 117658213859356)) (node (node (lf 10994736874783114616842) (lf 134155384815672) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 138003542139083) (lf 9002902928456405270596) (lf 138003542139083) (lf 138003542139083)) (lf 141304224653533) (lf 131953878499386)) (node (node (lf 63225878437907) (lf 3758391304) (lf 63225878437907) (lf 63225878437907)) (lf 6778560549) (lf 3490065) (lf 8264961099116549947444))) (node (node (node (lf 9887652990688889487364) (lf 122609103093768) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95509714830349899919687724) (lf 8707908114877520871436) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 16175194347) (lf 3375473)) (node (node (lf 14698373275) (lf 1004410480183771174) (lf 14698373275) (lf 14698373275)) (node (lf 16174932169) (lf 891810587452342322) (lf 16174932169) (lf 16174932169)) (lf 16577880279) (lf 6863008536317934354460)) (node (node (lf 24741897609229) (lf 1004413780731969604) (lf 24741897609229) (lf 24741897609229)) (lf 68725987057693) (lf 2056439) (lf 1785946)) (node (node (lf 33538930286643) (lf 4026990600) (lf 33538930286643) (lf 33538930286643)) (lf 16040911015) (lf 3162411) (lf 136351522422836)))) (node (node (node (node (lf 80273610948740) (lf 119859653066816) (lf 80273610948740) (lf 80273610948740)) (node (lf 104465887019174) (lf 1098986069003108360) (lf 104465887019174) (lf 104465887019174)) (lf 1080992019110461640) (lf 3408193)) (node (node (lf 11745222795) (lf 1004410478438940684) (lf 11745222795) (lf 11745222795)) (node (lf 125357748953220) (lf 129749620293668) (lf 125357748953220) (lf 125357748953220)) (lf 17248952557) (lf 3473791)) (node (node (lf 122058542629006) (lf 1044940128319766570) (lf 122058542629006) (lf 122058542629006)) (node (lf 133055269986450) (lf 1044950569250865208) (lf 133055269986450) (lf 133055269986450)) (lf 2056315) (lf 136350985551916)) (node (node (lf 11745452175) (lf 1044946177043005514) (lf 11745452175) (lf 11745452175)) (lf 12987084341976450695200) (lf 17249050873) (lf 9297969755648862617644))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (node (lf 138001260109995) (lf 1044912086343516172) (lf 138001260109995) (lf 138001260109995)) (lf 16846250155) (lf 3342667)) (node (node (lf 1466515) (lf 105015306240036) (lf 1466515) (lf 1466515)) (node (lf 57729259987013) (lf 1098987168514752548) (lf 57729259987013) (lf 57729259987013)) (lf 16309182643) (lf 94567664025616)) (node (node (lf 1324114369164140550) (lf 1062954527366152242) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1761481) (lf 1044946171204288572) (lf 1761481) (lf 1761481)) (lf 70926889558077) (lf 131953475846196)) (node (node (lf 131954281660588) (lf 1099005867393450088) (lf 131954281660588) (lf 131954281660588)) (lf 1990887) (lf 3318163) (lf 9150485875051465343020))) (node (node (node (lf 11476770955) (lf 105014769303560) (lf 11476770955) (lf 11476770955)) (node (lf 68723570860061) (lf 882782497342455820) (lf 68723570860061) (lf 68723570860061)) (lf 139104396091565) (lf 3195235)) (node (node (lf 3959660571) (lf 127558314950692) (lf 3959660571) (lf 3959660571)) (node (lf 128657491869899) (lf 7305793452179133595690) (lf 128657491869899) (lf 128657491869899)) (lf 1135043461982863540) (lf 136349911810076)) (node (node (lf 129204361732267) (lf 122608834625596) (lf 129204361732267) (lf 129204361732267)) (node (lf 138003407790235) (lf 9003056050843736145988) (lf 138003407790235) (lf 138003407790235)) (lf 1153060609606975708) (lf 131954281152576)) (node (node (lf 11289920815357093109778) (lf 127550328438792) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 16443613413) (lf 3490077) (lf 8264979113515059462196))) (node (node (node (lf 95118293049483) (lf 127556167467016) (lf 95118293049483) (lf 95118293049483)) (node (lf 516155) (lf 93462515236900) (lf 516155) (lf 516155)) (lf 16040943823) (lf 3506545)) (node (node (lf 51131384569869) (lf 945860936248999974) (lf 51131384569869) (lf 51131384569869)) (node (lf 16174932113) (lf 107756703416376) (lf 16174932113) (lf 16174932113)) (lf 16577650871) (lf 105563585773596)) (node (node (lf 59926403964941) (lf 1004423676336767044) (lf 59926403964941) (lf 59926403964941)) (lf 139103322218653) (lf 2023663) (lf 2064508)) (node (node (lf 64325524299827) (lf 115454224302088) (lf 64325524299827) (lf 64325524299827)) (lf 9076870068535266164902) (lf 3359023) (lf 8265123228703135580212))))) (node (node (node (node (node (lf 155653) (lf 123157516910646) (lf 155653) (lf 155653)) (node (lf 64325524299813) (lf 107756703416328) (lf 64325524299813) (lf 64325524299813)) (lf 66528037642313) (lf 3162419)) (node (node (lf 702640716170477700) (lf 105012755988492) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1564855) (lf 1062942977795899428) (lf 1564855) (lf 1564855)) (lf 8855513644349823500462) (lf 3424633)) (node (node (lf 14832345229) (lf 1062954526560845862) (lf 14832345229) (lf 14832345229)) (node (lf 131956429406408) (lf 129749620326456) (lf 131956429406408) (lf 131956429406408)) (lf 70926621024313) (lf 123155772080156)) (node (node (lf 11611234445) (lf 1098986074036666436) (lf 11611234445) (lf 11611234445)) (lf 138553499295900) (lf 9445859000902036996286) (lf 138553498501216))) (node (node (node (lf 4630618117) (lf 117661166649416) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136309) (lf 1098993765584617480) (lf 66524279136309) (lf 66524279136309)) (lf 7315742795) (lf 3178821)) (node (node (lf 1187857) (lf 1004418175020449804) (lf 1187857) (lf 1187857)) (node (lf 12027736550504451858438) (lf 127550328635428) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7852679251) (lf 94567664025616)) (node (node (lf 6509830161) (lf 122607492333618) (lf 6509830161) (lf 6509830161)) (node (lf 7852417093) (lf 1062977062656868408) (lf 7852417093) (lf 7852417093)) (lf 16980599027) (lf 109962840309806)) (node (node (lf 8781505959233624260750) (lf 1044950575089516626) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 843877) (lf 17249018081) (lf 102266124582956))) (node (node (node (lf 9740205138888510980100) (lf 131956428636256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1126004372998078618) (lf 765688906225369100) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 68727060930605) (lf 3424599)) (node (node (lf 1286291) (lf 14965768228) (lf 1286291) (lf 1286291)) (node (lf 13490512069) (lf 1062977062656868388) (lf 13490512069) (lf 13490512069)) (lf 8389566517) (lf 98966515908636)) (node (node (lf 126456052433063) (lf 107764957872184) (lf 126456052433063) (lf 126456052433063)) (node (lf 136354475983048) (lf 1062970465587003452) (lf 136354475983048) (lf 136354475983048)) (lf 114852675792889672658419804) (lf 1490998)) (node (node (lf 1466419) (lf 76969840574472) (lf 1466419) (lf 1466419)) (lf 7047258181) (lf 3326217) (lf 131952938975276))) (node (node (node (lf 13624369291) (lf 12818284552) (lf 13624369291) (lf 13624369291)) (node (lf 68723839311917) (lf 7305793435686459179020) (lf 68723839311917) (lf 68723839311917)) (lf 1135039063399415980) (lf 3309929)) (node (node (lf 10537361547) (lf 860280998456541222) (lf 10537361547) (lf 10537361547)) (node (lf 1695823) (lf 8707908131370195288106) (lf 1695823) (lf 1695823)) (lf 8121147447) (lf 7084324429206577840156)) (node (node (lf 837765199746654346) (lf 127556167467068) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1810525) (lf 8560280153176907939914) (lf 1810525) (lf 1810525)) (lf 1007727) (lf 117661166649416)) (node (node (lf 133603213631667) (lf 93462515236872) (lf 133603213631667) (lf 133603213631667)) (lf 7047274567) (lf 3195173) (lf 8043645206227906461748)))) (node (node (node (node (lf 1161938600137375748) (lf 8043645209526441345082) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31339772796967) (lf 120952453562376) (lf 31339772796967) (lf 31339772796967)) (lf 13282196222757368004680) (lf 3277113)) (node (node (lf 3154255887) (lf 860280996711710732) (lf 3154255887) (lf 3154255887)) (node (lf 11806492703664705601568) (lf 1044932977064558628) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1657395039200723052) (lf 3219847)) (node (node (lf 221199) (lf 860285396771553322) (lf 221199) (lf 221199)) (node (lf 1080987069697294480) (lf 990899676335603768) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16712130805) (lf 105564659515436)) (node (node (lf 1433647) (lf 1044943978019749958) (lf 1433647) (lf 1433647)) (lf 778319) (lf 8658067521) (lf 7084333445201925619756))) (node (node (node (lf 1613957) (lf 138551887888456) (lf 1613957) (lf 1613957)) (node (lf 1405189058262908980) (lf 1099005860212703240) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 16040960235) (lf 3342661)) (node (node (lf 9731956877) (lf 1062954524816015372) (lf 9731956877) (lf 9731956877)) (node (lf 127008023044231) (lf 945863679390810148) (lf 127008023044231) (lf 127008023044231)) (lf 16846332147) (lf 105562780467216)) (node (node (lf 1315106069726666756) (lf 1004410480989077554) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12618104422856248573974) (lf 990899676335603772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846315739) (lf 102266661453876)) (node (node (lf 12953444497) (lf 1099000918718709842) (lf 12953444497) (lf 12953444497)) (lf 942183) (lf 9482761497348356702400) (lf 7379562415175108132908))) (node (node (node (lf 1138699) (lf 105014501302310) (lf 1138699) (lf 1138699)) (node (lf 35738222026781) (lf 8117333081340843999244) (lf 35738222026781) (lf 35738222026781)) (lf 13429788191944845590572) (lf 3375457)) (node (node (lf 1482909) (lf 122608834625572) (lf 1482909) (lf 1482909)) (node (lf 1646789) (lf 1098969576328593446) (lf 1646789) (lf 1646789)) (lf 139104664576181) (lf 109961632350236)) (node (node (lf 1400875) (lf 122609640030264) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 1099008059235991612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067245789) (lf 105565599039546)) (node (node (lf 32439284424723) (lf 1062926485121237000) (lf 32439284424723) (lf 32439284424723)) (lf 7315693605) (lf 3326221) (lf 6863008549512073887796))) (node (node (node (lf 15944059559941) (lf 108864469516296) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723570810909) (lf 8707754992490189996044) (lf 68723570810909) (lf 68723570810909)) (lf 7584211023) (lf 3309933)) (node (node (lf 14698111123) (lf 122606687027238) (lf 14698111123) (lf 14698111123)) (node (lf 16040714439) (lf 990889780730855474) (lf 16040714439) (lf 16040714439)) (lf 16712130791) (lf 7084360458003596869660)) (node (node (lf 1053944579064422538) (lf 891820491177246788) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 68725718605853) (lf 9003056064037875679324) (lf 68725718605853) (lf 68725718605853)) (lf 2105583) (lf 138551887888456)) (node (node (lf 1089973376486105234) (lf 1062942977795899400) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 15638257863) (lf 3326245) (lf 119858847760436)))) (node (node (node (node (lf 1138823) (lf 123157785346106) (lf 1138823) (lf 1138823)) (node (lf 65424767508519) (lf 945863679390810120) (lf 65424767508519) (lf 65424767508519)) (lf 136904835899593) (lf 3277117)) (node (node (lf 9731956871) (lf 105012756185100) (lf 9731956871) (lf 9731956871)) (node (lf 1459221259681832964) (lf 111055640920100) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16175194345) (lf 3539325)) (node (node (lf 1564827) (lf 1004410480452206634) (lf 1564827) (lf 1564827)) (node (lf 7718264915) (lf 990900775847247928) (lf 7718264915) (lf 7718264915)) (lf 16712114409) (lf 119858310889516)) (node (node (lf 11142328850567594852366) (lf 1099000917913403462) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1827023) (lf 8657969249) (lf 7600869300864496861228))) (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (node (lf 94905178124558541550665754) (lf 882782497342259212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943819) (lf 3342663)) (node (node (lf 5570256915) (lf 122606686879780) (lf 5570256915) (lf 5570256915)) (node (lf 1035945575462789254) (lf 1098986069003108388) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577880243) (lf 123154966773776)) (node (node (lf 30239724199943) (lf 990896933328093234) (lf 30239724199943) (lf 30239724199943)) (node (lf 1108007568553951430) (lf 990900775847247932) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846119099) (lf 117659824472116)) (node (node (lf 16174653585) (lf 1062977068226936936) (lf 16174653585) (lf 16174653585)) (lf 1925349) (lf 3219847) (lf 9298023798844391161900))) (node (node (node (lf 5033517067) (lf 14965571592) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860085) (lf 882782497342423052) (lf 68723570860085) (lf 68723570860085)) (lf 139104127639725) (lf 3490145)) (node (node (lf 3691175955) (lf 122609640030244) (lf 3691175955) (lf 3691175955)) (node (lf 1663051) (lf 990885382684377130) (lf 1663051) (lf 1663051)) (lf 139104664461493) (lf 119857237147676)) (node (node (lf 10994736881380184383498) (lf 107764957872188) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 121510733373595) (lf 8560235113882099269700) (lf 121510733373595) (lf 121510733373595)) (lf 139104664527069) (lf 109964048269376)) (node (node (lf 11289668611578937106450) (lf 4026826760) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 15906709733) (lf 3375389) (lf 7084387492795500675124))) (node (node (node (lf 9887652997286160605194) (lf 115461539381256) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 95509714816837451367415836) (lf 9003074034455920082956) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16175194343) (lf 3441009)) (node (node (lf 8043618171440365453450) (lf 891817740720455718) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893181585) (lf 990889780730888242) (lf 13893181585) (lf 13893181585)) (lf 16577880247) (lf 7379535384781250838556)) (node (node (lf 59926403964965) (lf 945863686705791044) (lf 59926403964965) (lf 59926403964965)) (lf 8389369885) (lf 2056431) (lf 1835104)) (node (node (lf 31339638579237) (lf 107756703383560) (lf 31339638579237) (lf 31339638579237)) (lf 16577781959) (lf 3244331) (lf 138550545711156)))) (node (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 135252682399922) (lf 990900775847247880) (lf 135252682399922) (lf 135252682399922)) (lf 1117020816129425608) (lf 3440961)) (node (node (lf 13892706443) (lf 891817738975625228) (lf 13892706443) (lf 13892706443)) (node (lf 125357748953220) (lf 134148203675684) (lf 125357748953220) (lf 125357748953220)) (lf 1974509) (lf 3506559)) (node (node (lf 2214830097) (lf 1044957720505810986) (lf 2214830097) (lf 2214830097)) (node (lf 133055538421906) (lf 1098993765584617528) (lf 133055538421906) (lf 133055538421906)) (lf 8389615707) (lf 138550008840236)) (node (node (lf 16040452267) (lf 1044957722653294666) (lf 16040452267) (lf 16040452267)) (lf 12987084341976450695200) (lf 17249050865) (lf 7084369473998944649260))) (node (node (node (lf 108862792384647) (lf 123159932829786) (lf 108862792384647) (lf 108862792384647)) (node (lf 138001260109979) (lf 1062926485121433612) (lf 138001260109979) (lf 138001260109979)) (lf 15772246187) (lf 3440975)) (node (node (lf 1728659) (lf 122607492284452) (lf 1728659) (lf 1728659)) (node (lf 40136939708425) (lf 990907372917112868) (lf 40136939708425) (lf 40136939708425)) (lf 2007157) (lf 98965710602256)) (node (node (lf 100617059360903) (lf 1062972119552196658) (lf 100617059360903) (lf 100617059360903)) (node (lf 2040023) (lf 990907372917112892) (lf 2040023) (lf 2040023)) (lf 68727329366109) (lf 138550545711156)) (node (node (lf 131953073684624) (lf 1099008066416705644) (lf 131953073684624) (lf 131953073684624)) (lf 1990891) (lf 3178761) (lf 113261241024556))) (node (node (node (lf 13624254603) (lf 105015306240008) (lf 13624254603) (lf 13624254603)) (node (lf 35738221977645) (lf 990868890009960460) (lf 35738221977645) (lf 35738221977645)) (lf 139104127590573) (lf 3228003)) (node (node (lf 6107144219) (lf 129755190755364) (lf 6107144219) (lf 6107144219)) (node (lf 119860593516682) (lf 8560172049193664806954) (lf 119860593516682) (lf 119860593516682)) (lf 1117027414004498612) (lf 138548935098396)) (node (node (lf 102815948431499) (lf 122609103093820) (lf 102815948431499) (lf 102815948431499)) (node (lf 9224371956933029675210) (lf 8560280150977884684358) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153060609606910172) (lf 136352327729216)) (node (node (lf 102816619602099) (lf 129749620129800) (lf 102816619602099) (lf 102816619602099)) (lf 15906676933) (lf 3522845) (lf 9297996781644673400884))) (node (node (node (lf 86321394720901) (lf 129755190755336) (lf 86321394720901) (lf 86321394720901)) (node (lf 516151) (lf 882798990016725028) (lf 516151) (lf 516151)) (lf 16040943791) (lf 3539313)) (node (node (lf 10478164982626875817996) (lf 1004418176765280294) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16175079625) (lf 108856349261880) (lf 16175079625) (lf 16175079625)) (lf 9150697582724241866934) (lf 9298023790048298139676)) (node (node (lf 33538124849165) (lf 1044942878508122180) (lf 33538124849165) (lf 33538124849165)) (lf 138553499295962) (lf 2023647) (lf 123159664394326)) (node (node (lf 64324987412517) (lf 120952453529608) (lf 64324987412517) (lf 64324987412517)) (lf 1908841) (lf 3408175) (lf 7084387493895012302902))))) (node (node (node (node (node (lf 90119) (lf 9150593966940080570422) (lf 90119) (lf 90119)) (node (lf 16443154611) (lf 108856349261832) (lf 16443154611) (lf 16443154611)) (lf 108807751488355205487820872) (lf 3227955)) (node (node (lf 774698310208405636) (lf 122604942032908) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564847) (lf 97860293378084) (lf 1564847) (lf 1564847)) (lf 1974385) (lf 3449251)) (node (node (lf 120956816408716) (lf 1062972118746890278) (lf 120956816408716) (lf 120956816408716)) (node (lf 123159128375440) (lf 134148203708472) (lf 123159128375440) (lf 123159128375440)) (lf 13872528070710259515448) (lf 98967589650476)) (node (node (lf 15906218155) (lf 1099000917779185732) (lf 15906218155) (lf 15906218155)) (lf 794719) (lf 8658067577) (lf 138554572243056))) (node (node (node (lf 4630814725) (lf 119860189937736) (lf 4630814725) (lf 4630814725)) (node (lf 66524816023607) (lf 1044956066809085960) (lf 66524816023607) (lf 66524816023607)) (lf 7315742763) (lf 3195205)) (node (node (lf 1224996691971784716) (lf 1004423672578670604) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 113812943986823) (lf 129749620326436) (lf 113812943986823) (lf 113812943986823)) (lf 7852679219) (lf 98965710602256)) (node (node (lf 6510092321) (lf 105015306321970) (lf 6510092321) (lf 6510092321)) (node (lf 7852499013) (lf 1099005860212703288) (lf 7852499013) (lf 7852499013)) (lf 16980599019) (lf 1425454)) (node (node (lf 12953444525) (lf 1044957723190165586) (lf 12953444525) (lf 12953444525)) (lf 876645) (lf 17249018049) (lf 8043618180232095678508))) (node (node (node (lf 1188989884648439812) (lf 136354475212896) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1126004372998013082) (lf 765688906493804556) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 110016824881924623630630956) (lf 3359067)) (node (node (lf 1482899) (lf 107764957872164) (lf 1482899) (lf 1482899)) (node (lf 1646791) (lf 1099005860212703268) (lf 1646791) (lf 1646791)) (lf 112434676557187077582389300) (lf 100066027552796)) (node (node (lf 126455515504774) (lf 122608700391480) (lf 126455515504774) (lf 126455515504774)) (node (lf 1794139) (lf 1098999263142838332) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700) (lf 123157516910646)) (node (node (lf 32439284441139) (lf 882782497342062600) (lf 32439284441139) (lf 32439284441139)) (lf 7047258149) (lf 3178765) (lf 136350985551916))) (node (node (node (lf 13624500363) (lf 14965768200) (lf 13624500363) (lf 13624500363)) (node (lf 68723839311901) (lf 8560172032700990390284) (lf 68723839311901) (lf 68723839311901)) (lf 1135037413930598572) (lf 3342697)) (node (node (lf 12550643867) (lf 860285396503117862) (lf 12550643867) (lf 12550643867)) (node (lf 12322920488879339913230) (lf 97860561862706) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7986896951) (lf 94568469331996)) (node (node (lf 1053944579064430763) (lf 127558314950716) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6510321755) (lf 8560280157574954451026) (lf 6510321755) (lf 6510321755)) (lf 115457138689183988937637950) (lf 123158724870216)) (node (node (lf 837769598330101906) (lf 882798990016725000) (lf 837769598330101906) (lf 837769598330101906)) (lf 7047274535) (lf 3227941) (lf 8265006135112823734324)))) (node (node (node (node (lf 1106053) (lf 8265006138411358617658) (lf 1106053) (lf 1106053)) (node (lf 31339772796951) (lf 127550328635400) (lf 31339772796951) (lf 31339772796951)) (lf 136905372803303) (lf 3359035)) (node (node (lf 5301739535) (lf 860285394758287372) (lf 5301739535) (lf 5301739535)) (node (lf 11806492703664705568800) (lf 1098976173398310948) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1657395039200723048) (lf 3391869)) (node (node (lf 188431) (lf 1004400584847409194) (lf 188431) (lf 188431)) (node (lf 131956429357200) (lf 1044942872669356088) (lf 131956429357200) (lf 131956429357200)) (lf 16712130793) (lf 109962706092076)) (node (node (lf 25841409253391) (lf 1062958376529264710) (lf 25841409253391) (lf 25841409253391)) (lf 1843423) (lf 8658034801) (lf 6862999537914772619308))) (node (node (node (lf 1105927) (lf 117661569302606) (lf 1105927) (lf 1105927)) (node (lf 1531963) (lf 765688905285795852) (lf 1531963) (lf 1531963)) (lf 16846266603) (lf 3162439)) (node (node (lf 1187983) (lf 1098983321835044876) (lf 1187983) (lf 1187983)) (node (lf 1035945575865450695) (lf 990899676335603748) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16443662547) (lf 1179664)) (node (node (lf 1315106070263537668) (lf 891817741525762098) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 14430134471) (lf 1044942872669356092) (lf 14430134471) (lf 14430134471)) (lf 16846315707) (lf 105565196386356)) (node (node (lf 16174669969) (lf 1044957723861254236) (lf 16174669969) (lf 16174669969)) (lf 942187) (lf 3162371) (lf 105564659515436))) (node (node (node (lf 1812045835) (lf 107764958093380) (lf 1812045835) (lf 1812045835)) (node (lf 68723839311931) (lf 8560054939110678544396) (lf 68723839311931) (lf 68723839311931)) (lf 13429788193594314358828) (lf 3408225)) (node (node (lf 1482885) (lf 111063492804644) (lf 1482885) (lf 1482885)) (node (lf 15638012101) (lf 93462515351594) (lf 15638012101) (lf 15638012101)) (lf 139104933028069) (lf 1277980)) (node (node (lf 58827831894059) (lf 122610311200824) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510733439179) (lf 8117459212916736180292) (lf 121510733439179) (lf 121510733439179)) (lf 139105067180253) (lf 1523770)) (node (node (lf 63225878470707) (lf 93461307228168) (lf 63225878470707) (lf 63225878470707)) (lf 7852564549) (lf 3375377) (lf 7084369478396991160372))) (node (node (node (lf 24740957921293) (lf 122608834625544) (lf 24740957921293) (lf 24740957921293)) (node (lf 68723570745373) (lf 8560280119092047478796) (lf 68723570745373) (lf 68723570745373)) (lf 7584210991) (lf 3342701)) (node (node (lf 12550627467) (lf 105014501015590) (lf 12550627467) (lf 12550627467)) (node (lf 13893165199) (lf 1098976173398360114) (lf 13893165199) (lf 13893165199)) (lf 16712130775) (lf 7379508363183486566428)) (node (node (lf 1417261) (lf 1004411581708681284) (lf 1417261) (lf 1417261)) (node (lf 8389402717) (lf 9003074085033454960744) (lf 8389402717) (lf 8389402717)) (lf 2105567) (lf 1687630)) (node (node (lf 1089973376620322962) (lf 97860293378056) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 15638257831) (lf 3162407) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407757334) (lf 990899676335603720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9150666052579048063176) (lf 3350935)) (node (node (lf 11745239183) (lf 122604942229516) (lf 11745239183) (lf 11745239183)) (node (lf 15302459589) (lf 120952453529636) (lf 15302459589) (lf 15302459589)) (lf 1974511) (lf 3359103)) (node (node (lf 1826971) (lf 891817740988891178) (lf 1826971) (lf 1826971)) (node (lf 133055538446547) (lf 1044943972181000248) (lf 133055538446547) (lf 133055538446547)) (lf 17249018089) (lf 123156845821996)) (node (node (lf 11142328850567594819598) (lf 1004418179181199434) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1843297) (lf 8657969217) (lf 8264952087519248678956))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (node (lf 94905178124558541550600218) (lf 891789696731217932) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040943787) (lf 3162443)) (node (node (lf 5570453523) (lf 105014769303588) (lf 5570453523) (lf 5570453523)) (node (lf 1035945575865442438) (lf 1044943972181000228) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16846315731) (lf 136349106503696)) (node (node (lf 56628540203047) (lf 1004423675128807474) (lf 56628540203047) (lf 56628540203047)) (node (lf 16711950551) (lf 1044943972181000252) (lf 16711950551) (lf 16711950551)) (lf 9298289549712696230074) (lf 119858847760436)) (node (node (lf 16174817425) (lf 1062977070374420584) (lf 16174817425) (lf 16174817425)) (lf 1990885) (lf 3285391) (lf 109962706092076))) (node (node (node (lf 9597722763) (lf 105014500835336) (lf 9597722763) (lf 9597722763)) (node (lf 33539064438813) (lf 1044912086343680012) (lf 33539064438813) (lf 33539064438813)) (lf 139104396091621) (lf 3514795)) (node (node (lf 5838921751) (lf 122610311200804) (lf 5838921751) (lf 5838921751)) (node (lf 1486246156383641610) (lf 1044928579018129450) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 1135043461982863588) (lf 123155772080156)) (node (node (lf 102816082665643) (lf 122608700391484) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410684874907) (lf 8560280149878373056580) (lf 120410684874907) (lf 120410684874907)) (lf 9445872513900345131228) (lf 1572928)) (node (node (lf 11289920815357227335731) (lf 107756703219720) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 16443580645) (lf 3391773) (lf 7379535397975390371892))) (node (node (node (lf 9887652997285959254020) (lf 122609640030216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564735) (lf 91263223513124) (lf 1564735) (lf 1564735)) (lf 16175194319) (lf 3457393)) (node (node (lf 1286173) (lf 1004411579695415334) (lf 1286173) (lf 1286173)) (node (lf 16175079631) (lf 1044932977064640562) (lf 16175079631) (lf 16175079631)) (lf 16577781975) (lf 102265050841116)) (node (node (lf 33538124898317) (lf 1004418178778546244) (lf 33538124898317) (lf 33538124898317)) (lf 139103322218715) (lf 2056415) (lf 1966192)) (node (node (lf 64325255864371) (lf 108856349229064) (lf 64325255864371) (lf 64325255864371)) (lf 16577781927) (lf 3309867) (lf 8043744285419708792884)))) (node (node (node (node (lf 2483101701) (lf 131954281152576) (lf 2483101701) (lf 2483101701)) (node (lf 135252682399910) (lf 1062958370958917640) (lf 135252682399910) (lf 135252682399910)) (lf 1117024664621465800) (lf 3506497)) (node (node (lf 11745222791) (lf 1004411577950584844) (lf 11745222791) (lf 11745222791)) (node (lf 15302434948) (lf 107756703416356) (lf 15302434948) (lf 15302434948)) (lf 1974505) (lf 3539327)) (node (node (lf 4362346525) (lf 1062972119015325738) (lf 4362346525) (lf 4362346525)) (node (lf 1089990970954113170) (lf 1044956066809086008) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8389615675) (lf 98967723868206)) (node (node (lf 11745419407) (lf 1062972121162809418) (lf 11745419407) (lf 11745419407)) (lf 1585337444088922144) (lf 17249050849) (lf 7379517379178834346028))) (node (node (node (lf 40133315338247) (lf 131956025983066) (lf 40133315338247) (lf 40133315338247)) (node (lf 138001260044443) (lf 1098955282677268492) (lf 138001260044443) (lf 138001260044443)) (lf 9224444023324234301610) (lf 3490127)) (node (node (lf 12013756563) (lf 12818251812) (lf 12013756563) (lf 12013756563)) (node (lf 57729259986953) (lf 1098993765584617508) (lf 57729259986953) (lf 57729259986953)) (lf 8389599349) (lf 109960827043856)) (node (node (lf 127005875364007) (lf 1098983324385181746) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843401) (lf 1044950569250865212) (lf 1843401) (lf 1843401)) (lf 68727329366077) (lf 102266795671606)) (node (node (lf 1080969475363537040) (lf 76968229961736) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 133056612319460) (lf 3211529) (lf 117659287601196))) (node (node (node (lf 11476787339) (lf 122607492284424) (lf 11476787339) (lf 11476787339)) (node (lf 35738221977629) (lf 1044912086343712780) (lf 35738221977629) (lf 35738221977629)) (lf 1135039063399416036) (lf 3309923)) (node (node (lf 3959644179) (lf 129757338239012) (lf 3959644179) (lf 3959644179)) (node (lf 128656686538890) (lf 8707746001783609655338) (lf 128656686538890) (lf 128656686538890)) (lf 1135041812513980596) (lf 6641602571436743295004)) (node (node (lf 129205167038635) (lf 115461539381308) (lf 129205167038635) (lf 129205167038635)) (node (lf 9224371956933029675162) (lf 9003002008747719229510) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1139548161054703836) (lf 138551351017536)) (node (node (lf 100617462112403) (lf 134148203511816) (lf 100617462112403) (lf 100617462112403)) (lf 16443547845) (lf 3359007) (lf 7379562419573154644020))) (node (node (node (lf 95118293082253) (lf 129757338238984) (lf 95118293082253) (lf 95118293082253)) (node (lf 516143) (lf 891806189405683748) (lf 516143) (lf 516143)) (lf 16040911055) (lf 3277173)) (node (node (lf 10478164998020239958042) (lf 990896932522786854) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15101141137) (lf 115454224334904) (lf 15101141137) (lf 15101141137)) (lf 2039929) (lf 109961632350236)) (node (node (lf 59927477723173) (lf 1044957722250641476) (lf 59927477723173) (lf 59927477723173)) (lf 123160135155868) (lf 2023615) (lf 123159932829786)) (node (node (lf 33538930286629) (lf 127550328602632) (lf 33538930286629) (lf 33538930286629)) (lf 66528037642343) (lf 3457327) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p18933 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdcc6014683818612ec0f64679801e005c06940d5850603522b0c0290ac116461ed8bd08217138c08540fd824203f21cdc59107350e261418c1081c30e2407045a18a4e1682145c27f17c109e613c828a8caf06045ed464b88562f5231fc3d1172d0a3e13c828e832b09fc0ca421784fa085a0cbc27f032d064e13f81928c4709e45b846218c461882309c6230c25180e31186028223195c08845db8cae176a30bc6570c7d174e32b85d28bdb185c2f645cd8c2e17322e2c6170b890036325800c8b97192c2e546778cf219da2ffc6790bfd191634386448cff1a4434746498d221922308c6910c21196e34c865a8c8f1a6432346418d321902307c6990c1d19c6338867e8c2b19c430a460d8ce218322e4c6830b91196634586588b5f1a2c2d745678d36159a330c69f0acd197e34e85668cb71a5c2b343b18cb60ec232cc6590761178633083b08b73197c1d841118bc20442006c5b9001916ce2d9800c8b5f16bc00643c987922ea21c6c02d053d08d613d8234846f09ec11b432b87160caa196c38b06590b9e1c682e698070e1c1cd4399870e0e625c6c39117192ff60938c02976f0a0c5fe429185020a425dac28317690e76092839c8be316645db451b885617c204fc09f0a350c7e25d831e97370f345cd4c1780560a7a60ac02d0cc5069614381a485e30e54178435d87220d7210fc285043d0886142822084870a0c12142418506090219ac39306690876142821c86c70e441b1435f87220d7a1b0c39106c12e4e1428b92901f00b44074c1387761362305c6870c1530460ab8240981f066c02f8168981b00dc603814698170fdc1f785189813114422b83be971b03c45c642b780760fe415b4c07813e026c00d4c05850a13c410e4c03870e16641cd4a8f81de2a3a600c52906f2156a5ffc26306e20d322eec0db01fd042e2c8838b01c20c4432386490d321a4432686430736042c19545238c4617721a6c12717d90386070852306220d325fec52b04850e7e1c3839e97f70e4c1c7834497f311d423983be84370a1410d46858d0e1a125fbc38702420dc41cd4bf587de10625f9c19902cd12560d0849503752fbe25d8bee97e3167422d855897df030c18d4bed870e16641cd8bb905192e2e01481851715091614182448bf3185c2fc4beb817a0c725f4c0ef048d0c5e1c88393062d2f9e1fb83f30b092f9605e831a976b14ac12245a18b3a2ed2148c5a10521199633285c38c96170a5f1c2cb07da0aca5bfc3ef028917ee5bf85fa97c302340cb42478506091a5efc2830a56091a511c0e7020d1ea621e806702d519761e2840c8c57120423e83be8bef01440aa45f58d7e1bfc03787b68be301540aa45df8c9618aa2e8ca2314520c9450b45ab87f21ea228dc5790aea05040d244e7850216ac14840d5824a16541c3846f04fe0234117864d0ca61a6433c85df0bf61a5c2e8867717ba065c05380a9091a123c0a683e70062014400e8427078205542fb85f50c961a0c2dc865d0be200341d8813b01aa139c088856701b2146c1234bdd88de09fc046819485171634145439d870e16541ce456180f6158401b801a97b70f3421380511736054c5be85e297b3022c2cd858497af0e541c982b697ab01540a946058d1618125e9c7c3088a21225e8c3bf0992117a18fc0c3063d010e010829500862f3e2df8626976f09e45db4bcd80420a525e5c05d05b92f2607480e505b92f1e34c85fa81fb0e1c1ce80fd0c9e175e34885d68117149c29283be81130224008808a978b017416f4bc385020a425e0c52906f215725dfc46f091d2ef602e82e097770de42af4bb98c3e195632b8654976f049c1474bb588e616125d9c391050614d42c2429b805a0a6a5d8c4ab077e13b426e4baf878e04ba5d6c063077205b4075801a97570114346c5e50b7f1a342df4ba9840a05fc0984ba78066011a5d2c49d06112e8e295858497430bf43ba4b9f8cd6179a5cec02f008d2e6e011818102612e662128448972f08140b88130972b109c0bd8448972314fc225466b8d0619aa2f9cb910be52e4e27d821c97231a2c31246378c6e1a2c2f14b8f876e0a7a288c50b0a2216125c6c52906bd2e2e02d8082889f143c28b85848897113c1d3844a971310942264b87887a019c16f4b85877e12142568584817302e408d4b83872a120c17845618202046a2afc55f0ad215825bac20716e918ce32586329703159c247869716ff1a64339462f8d1618da2d8c5b10c5d2df634585f296f707c40694b7987ba0a7a331c2cd053118261f282a28b6b16d433145b78b6e1822318c5b50c612dde2c4848e901f0f7c14f46398176034a2ddc5bb0c712036163829c8bdf1a2c2f746078c0e1ece34185f48f63194c234c6790ba1119623483b508c91ea601d8148851b09e4146474980be066c0b644e1817607aa26dc4e1076e136a3a0c7410452088c3a447418eba08943a047a78f62097412487a706ce1ea23d8c80d04a21ec41b387b2901b203c1b3880c96eb02ec58ec4b103d52be607280e905c12bbe2b8856f0206046a54ec113020d2a265918205152d2a1e1938321163907ee0fd8a8715122aa40fa8af8951f15c42b4815d048d07ee0fd820103e607fc5474a8983ee080c5444a8796ea07ee54e81fb040a2a1a54eca9d03f22bba5baca9115ce07f45834b738052034a5b8c1270515) (ReplayFast.packedGroup 6 0x50a42bc00d0bd52136142828707f200ec0a54211850a0a1c5bf420f841e3054478420f9166009c1e9821111fe083c0f88321064e23ec48484af11de1f4462788568bb7176c07f42118422240c34b88f1109a32f4459820f03e2009c1e98857826217ac2ef88f5052a0af442b484d909a084448182c9197a22cc10781f10d2e23c401383d3026217a433883a10fa20cbc25184af068a242427f80cd098e14e41c2484d8422240c2bc811511122f8c17488f906c62132444c21112060b241d08579022a0054444836305d2239624f83049113213447c82e905b9213665e88b3041e07c41d08c1506fe23c407b810507a6009c44481310c07014c2f585018b9601da108ccbd042222cc10781f10af204541e3850111f60e8460a88f1004e04c42f185e50c0a16d41928909040e23ac47788e7016e12a40ed81d90462089c4728c9311ea14141b180cd06fd14161748b868a0332f4459820f03e20f1c280838d11e2009c09885eb0bbe0a5416088568a0322cc1e38cbd041e07c41db8c1511e2009c09885eb0bbe1f4447a82bb05291226029807687070e841c2423387be305a108ccbd11660e0c48183c7041e07c41418287050223ac09585e70cd632fc10388ef11ce084428285010e1a1d34391823304620334365825b11ca32f4459838312060f1c4268277030e180c4828ca9088d0846143828119621c8c1078cbf040e239c47581f111660e0c4818cbd078e04ac2f4860d045608444778281046608c438688e5041e22cc0f88cbd0706240c1e3812b0bce19ac4268277030e241465484490912180a65fc383120623ac2b8857f0502242428c85030eb932f662788ee99770b4414b4cb9895e135a65bc283050a32d606184bb03dd32ce218845e995f12640dd43838706239c1418285017607bc25d88fb041e081c48483250d2e23c2654c4271952239264fcca500e50e0e4778c4f0705181e001800502aa181c0ed4c4f916605bc0bf8171195d0e0e4598857003e23bc10781f1193e313c0c2818911ca241411883cd084e04c42f185e916fa181430a851b02aa09c413988f9001603dc29c854303b623fc25488fb069e0e0a64fc8571112327c658c28305021d3264fc8b3003e23bc11888e5193e02946588905030e30a2658c8b3041e07c41e68b9b195217ac2f385cb0cd601e412d844c993f0a1c1408c9e8c0711bc0c986030cc1313e14182810f46313c64dc283050e326a657c90511ca30a61418287185132b625881e89957014403b4ca985060a1c211842502da019c47c4ca78462109c2fb4ca58b92179a651c10516e532862aa84da9937016c0b24c95857e0f9401982a499270aec1f2865c8fa30cbc5f2420f9166324c10782850fa1313e11888e48d2f0f641c64641814a313a107cc9b0ae215fc32085190686083c47883d90535083e1408c9511d6326c3208341067a24241418285064a0c9c61188e7041e084439787350d2e1ce264fc49f0381190647582850506308c4738211041e190264ec4af17d519061408c950e5e326c28a833d06820d0c48188570e6a1ce439881270b320afc320832c8d2f1a5c5fe4c9b992a0a043f988eb1933089c3974c978ae215fc28c4c939922324c4734c959922239c4598c9383f223ba648c283050a308a647c46f091909ee13d851f0cb5323660f812c896b12e425a45498a3e1522645c3a1060d322600f83d10406321e0238c858d1a04ba1afc0f30a6a0d7a2e9c093012a006a11ac5d3051d036e06d851f0469320e092839e842f13a406b821697a7006c0ef821c8bb319dc2ec484597a62112640c4050f0131fe3d4836300c631f6076801a98f7138c2834c798182046a63bc2f1060931d614180e7023531ce073824698e307c461181fa8c37184430d4c6f886605a25dac0e7176931b625884dc98d70dec5114c6981ba0dac07f46738226303c12344218cb619ca20fc41f07661082343c08f023a1a1c3d8c7b1014d319e1ed84d898cb00c409d4c6382421a1a630c51d0a91308e05d81e68c7b308c31e4c5f8052020a06fc0df046931762e6862c98b716d43134c598af2157262bc53302be091a61dc283187531563488c0298a70ed41de84dc8ca319143284c5187ae137230fc6490c9d176e2ed861e989f121c0e046418c8219341cf4c4d81c6039400d4c4b895e2f92339c673091931260738bde988f15ac2b9855c988b01dc2268c438b9a19ba620c16d031530fe2cf852b0ab930f62798584987714bc12284b5896a161261cc471032930de2068c358b6a1792619c02500ed30c62998246985f14a41bb855c8b1b099c2c64c2d823a175e343825b0bad30ae2bd81a497db099c5f64c298866059a14ec3df0539309e1c9811a984b032c062801a98471914196469d8d3a1232610c02b0531191e2cb8646983f17b43164c1d978e173a5f6c11f06e62fb25d4c53506c5116622c83be8baf036c1b981210c9e175c07f469580520212323cba90cfa12322eac6470ba9148e291869498370fbc0a34c1987ba0a5a2c6c58d05193046074836097c30fe415a4bdb879a2f560c08b9b17a32e7c2264ba9823e2e5e2cb828c8ba7174c30f4b71824e1664146869f8c3e19541cf46018caa180233ec6210cf91a761cf869b8caa19ea34cc471032d1a5e328864506551a4633f864e8d1f0e743d880a88d17044432f46878b16)) (q (ReplayFast.packedGroup 6 0x25c21d8c02111e1072e0108908839317cc14a4055911201540a5c14b078e0f14463414b92fa0f4c46c40559112083c0e481cb0c820154426898d12fa21ec15e8033004e0a1414382810286051465e801507720f8c49c814b093a06ea0a5c283050e05b448d816f026225942f1823116fa16c428d82a313360b9416f4055841e222432083b10392072c0a580548c4f0ee422f414b841e222431984ff109a0a14143814507c6189c143820f050a05141d98889109a25b44c2886909a20afc0a5463389fe21341428287028a32f41f1863312da21a449582bf186e23aa319c84d0c4f009c09786330bca21b42da85fb8582197202ac20f111219040e481cb00aa17ec013812f0bd6177c313887d85822f32313c1c90396190425e884d10da189c31945fb911221f4107884d111225b41f285e50b6a17ec5f1840a8bf717942da820f109a22244b683e50bf62f8c20645fb8bd6170c107884d12da1014434801f174d01561078889109a2f1402a414b841e2134444896d07ca1104142828710fa178c2f585e516fa170c2da840d0816121c2c7845f08ca0ee4218843302de052c4b88913005e192c434846f003e17ec022487d90fa04ba02ac20f111219040e481cb00aa199c2f6812f0256009c0b78c2910e3244c0b8895480ab083c4448641109a21c44b683e5081621a400f820f111219040e481cb130a0f6c24383b1115213342aa895500aa118c0b7812b0bd6170c4268ba712d901562bc8283022a0a1414383b9086210cc0a5897106c2244c017801700aa05c418e81ef10d204ac4ba892b003e178c05b85ae91530f6c26b83bd08bd21f600f886890e3083c44486410392072c26c486185060a1442ec0bb03dd17ee64785fb0515216e243840a8c83231c46c8641109a232c15d885b0c5a17145d3885290b70a54320c02110a50ec60e481cb109a0ec446388d911960aec42d864106861faa320c1cb07b6213446588c711b20aec65488bb05060a1414388bf09ba0eec1de814b11860054320816d116d216e46c88e1192e1fcc28188be8c67009c319812e8c4f22042818860876307240e583b10c4e216c15e8033004e321a42dc027039621344c682c105a919061418285050208c43ea87cd0fae089c1a187f28c4f213443d886d195a0ec226cc02705a90ec6426896d12fa21a400f82bf0066321a0e8c3bd09b1072e0f88ca90396231c47f892a8397072c0f88ca9117622fc0f988c2839707c40e581d103f207d44a041d19952213449f899312720ec401381d102590ec60b78c29121a05c449341d187b617942da8c9309fe137426d84af0aaa24c41908934839707c465481fd0406248a0e4c1c9039607c465481d1076223640fe8938876307c465483b1117607dc45f43b183e232a44268285050e07f442e892e83a3231c0fe892a839721341438281039625b44be88c707ca21a401982bf003e04bc2f585e50b8616d402286410815072e0e4884d1276129c45481d11196072c1608b7f11d5072e426898f03960ec4438842711f2245a0e8c8a903a22374313887c8c6717942da8c9283a322a415d83e5094e0a0c1428287195a214c01980210286051400a83b902da22dc21381d10b72233c319885b05bd22a6426898d11b226d443d82bd120622a45bf8b9a927724ec65e8938927724ec65ec283050a0a1c65e8142995b009c15d82d5825e17ac2ef829483930a0c142828703920b5449d8cad197b005c0f783bb028932c6482812e995b0a141438142927721341428287125624bc45d885d9276050c65683b9004e0a0c143801502da2174486890502ea04b2656c285050e0512654c283050a0a1c0f481e70776005c0a54c4f85060a144c28cad1255264e1418285125e32b44c94bc5978a25b45f1c2bf10d12f1642682bb058221b216ac283050a26e449c84b1040e07a20e4c84d05060a1414382d512fa263446c89b510f60af448188a9179a189431685ed173607240a18145002a0ee41f1816d0cb2109c48d4903909a263415e8033004e0a14143890313360514141828707720f8c0e8891b12b3016c0b64903909a263415e8033004e23e448d8175109a26341428287028a240c31a85ed026207e44b2490387720f8c5e2885b85ca0a8a3ffc05100e518c61d0830e85ab240c4ac886910fa072c013884d05aa21b42d882bb0c4a0a521d8c1cb10b60ec431882d5909a0a141438143028a00bc00a83b910da21c416f82bb05ca18220e5c02710b60b5421287ff039607242f085ed0259216e42683e510d91ffe2bc82830b060a14143816f10b60ee421f814b002a05920e5c027109a04c42f585df052a0aec43641c985060a140e581c90ffd216e141828702de05d40b3885a92b3240c42941d1884e0a0c1428055052a189432c85af03a607443ff4903909a240c4b688cb004e0b0414a862d0bda2ebc0fc895896ff17ac2ef8bcc9207240c4638021057e00cc484c8f10529241601088fa92070afc019801f0c4e22cc5d788ff83f22552313c627057e2f32313c01f07ca0afc0198287050218b431385c50bda16d4022812d081602940b78487037d23ee15f8033116523e6141828711eb10f4033816c91e318b42e2804691df22cc0964889841e0a14143888907660512475c01f03fa2eba444c889041d239e1e38c37175d22ce346804691130a14143829f001e) (q (ReplayFast.packedGroup 6 0xd242dd4655814a121c18545bb936624e44d18c15064a25ea2dcc56f0afa0b34200c51917f50d2e48082b713150d26452880f12be0d244bd8979004a22941e289311346014c1c9834b136210041888770880310941e28393072220d416c83130c5e16ec31286690b720a542008448869724c44d1897912fe12f403584410e020d2c38188d686970e3c1c9811706960c4441b883b0b161514349865517ee22c2381c97900d60e4c1c8883510860c4c08b8391020e258c381825b04da0ea43f68207126d1c06220893113460e3c08b8391072a041c22d8701062220f44188703132620fa380c38f07260e543808837105e20e44c9c12108da1a6e2ca869b073125fe1c983910f820c443df497991ae05f44b1434992be0d241908931004a0f14029838f072221dc16082950c5a17344bc897f00ee0dc441e4349926201ac1c78117072225dc1a4883d06e2041c381498d919205f44ab497f80a624c41a4836b12ee25e41e2802500ee17343168295058221da4bcc8d502fa258234dc69b0919257e498899713320c844b948db878e008c09845b7896202ec10381ec85470f4c2db4035806a0fa4151402b80562de44d248ab871e0e5416680b1060d22964c9897f114a26bc49c898c914b0e3c1c8837f114a041445548a587220e3c1bf837d12be264c4bf83cb11b62674212844100a6009445289789327257c22085770ade0e3c1c8880f1336264a4d2c5770ade0e3c1c8899b8ab20df24c9c993134e203c4dd8323135d264e1c9839106320c5c0098b8e931f15541be495f936e257c4b389af101e25fc498898d8642269a4b3c555053d257e4db89bb1272269c48e832512fd24761ee838c91b70e441ca88db179622aa46dc959123a014449389b7084e01ac1c7839111b60f340c080230316257c4b3837f12f314e44db80f71889259e4db8181053e257e4b389b700d615dc2b78117135e1574083854301f61ba24acc391072a019c21e82e2928312c40f6493f871e0e441bf493b8a720e0249acb7504890a7e1c7839106f900461c8839505ba0b6c00883b5053d0c7e1c98391063d24be1c98391072a0abc15883b9002a0b8a48bc091187124362bb856f071a203c1ee85589163041c38048a58306259a16ac2d5115622c449a8939114a243449785c50cce245c19084ff1942229a458c939114a0c94458493987260e4444f42d585aa24d6010885085ab0b544554931895e0c5a16ac1f1121a0f1416a8886913f02f418c488b9116227a497c393072a21445d38047113e00c4445c2b71115249e1c88395123710c416d4917878a0e4c1ca8c93113e0adc44583e7081a2436160885092071f243e183690f8123e629a80f3048d23c601d8be091d716745d1440b98b6102a470cc79063523760b989ec91a714a41ae48cf8866118a465c19918dd230e2f1812c916f10c416f48b3887a0b82457c199028d22b60bf8a6291470e8418240b585ca0b5a039c05300e5013e05a804f0b5d22761be80e9070904e61f3803102710b5e029842505ad2256213817b0bed22461f282bf0819223e2b9856b10f713542ac460789f60cd22f9c01505bd16de0138130875b008c00f89c6875302dc0fc81db115a04c209dc13b075204ac2f18b7d0c0a22ba09dc1d70c0e16dc2f481288017081c6364009911e00240fc88948013225443d802707a604c42f18b7d0c0a22cc2f9862f0bde0154448820d001207641d684a3095204ec45180350fa22272004c0550016002405b813b11460eac2578beb068e0b62459c055046222bc1068890915f075c0ea83af00160552456c6050bc522860588088911b1554444c3db09bd178602a8283050e04dc09a85e10b5e108c026816c90f705bc0b8817f111a30a44564871884e1132344c24f0f21188631086889003164c14747fd876a135e1de84d68de70a0c14282810ffa200413386f2888f00f400d41bf837e3244223820711c1119e0c48086888f06fc65b88c7064a234a0dfc1c5037e0f4c1e88889189d102621384488033004c00c8084837f102465b8283050a2dd44308c230776128c1de83b703e2119c4be889912ea2554438891302e204ac2f585e90bce170c338866b10d2007c43d895502e226142bc8571050e0a0422381bf031226042ac853f0646131c4bc84ff020a105c19f8384888f121c24c8447130121ee02a8031014a010243ac24f098d1a0609b814f0cb1111e29f8427088d119e1428283184607c401384670d0217b40974467850a2dd465b846711460c94457487185060a1c4ac4467850a0a0c61181f110c20edc1de84a307762dd465b887b10e20c94263895f0a7214fc4d4818908cd21c602a88710062009c09785eb0b8626e40208047014a0ae443a8341093e0c3a43dc4ff004e0a141418c2303e221841db83bb16ea32dc02a812f0bd6170c43d887510e22206018804690f7269419289b890eb0ae420e4409996e015414182850812009c5ba8c2303e22ebc4388031058222ca438c875064a2202204c283050a10240f88c2288130a0c1428c2311321024095816f193621c2204c05507ce17942da889910f6102424380b110d921ee43d8889840e261243dc503128921b61438281038121360c0812c8c830b0414a4633973e11222f9c88d11f22282108c4af0635083e118891280ab083c10880548a370144029891311f2) (ReplayFast.packedGroup 6 0xf2c5c4484382f2329a1cdc3870735076e1e981da907305ec41c483f803e22321d6c0270759036e12d80da8b1b047c2c646238b32188a41dc3c510f920e6028842702a520d61a782e0906302e4069482f804e04ba3fbc3ef115d1a4e21683d5077d19761f882b28cab00e408d400980122262320c117022a18e625a81ec8c3f0e5404c811a8b5f0fe404544a9887a019c1bc82e088f711ec1df4315811a1ec41ce431380ca0d5417042e380b605aa162c0e10c3e0e620ecc3fd03b2203c16282d513050b160ec880f056e2324435801f11f622340bf8956854b0d0c26e41d9854a076415b83c507fa00444438897058a009c0ff8cb0858b0ff40088850854b0ff40ec82338022224a0ecc2b703b20f1449c88d5004e0b8c097890510ed076615b83fd03b20b5446f8951046607fc4b4423385760f141fe82d511be009c09785eb0b862e9c43f41d9856e0c8411981d9054a0b144a781ff12c50b160f88029020a18e416e42a583e200a446088d7020a231406981f3017622f2119c021004e21520ecc321078a0d240ec82330b62196415d834907260e44189831509520a943fb8033040e217a119c38f0722178c097865511ad07661e28423084a0764468812f120a21ca015c23300550ade1fe80110b5e0e3c1c98391072a24e42bb82c5056e19044b783210caa262a320c3fd002216bc49c8577072a0e4c16282b7101e1c0c1918325131600ac4b742c587fa24e42bb88f70c821c0c19288f3058a1002320c3fd127215dc00885af071e0e4411988f30642195448043a5991a0a521a4c3e507ce0e941c9857d072a190432e8703069207d434982b7043e2dd44744693874a0f941a481ff12b519761d2820306911956082837e8aef0e4c1ca88fd056e26221d2c65507ce0f9432086930cba0e942bb856f07fa00442d7834901762dd41038029003e082c069812f020a17a4306822d09fe136c16a855c8cab0f9c1f2869307fa00442d78349003e1954200465d8afa08741f383e5074a0f8c1fe8011069216bc349801f025e17ac2e1882f11ee20c4160865c9063011c0178148905f0e4c1ca82af17ae0ae45ce469387260e5443782b710b1195615c83a5025e17ac2ef86550cbb22ac41a4655874a0a52320c393072a252415b88ec8b5f0e4c1ca888a875317bc2de434987260e5442142e3927225340ff896085bb0b740fa81ff12510b764a181f912490b5600882d5016e203c44d42d5802202dc16a41fd8062321a05bc38f072a127405b41db804e0a520ecc391072a017417140b781620c2a026c105127d004605b892703b2013405b88a503b6235c0fe8011119107f649c832111a9076e4ac88b90022232401283c103b607f414a41db884e05ec028802503b50b6e62d865c853f316c14a41fd85720aec160892f10dd076646f804d816e22940fe804d05ba076414f8939135507661c9839507ce0f940ec429f8752256414f83c707220e541a4842305b50ea64ac829f00460f1c461434996fa19642fb84a9094a08bc49e85b713790b7602680b712b207f414f8023114a0f1c4268427071e0e542f585e70b9619ac3ff86550891013605b895903fa0a7c035891f009a062c48889590dce24fc07d8918809b03dc01189590aee045c1238911009a17ac5cd83c903f224842db890e809b172c1c8839505ba013403b429f830205cc48f41fd924e02da0ebc60503ad076e1c783910b5d02de1a48391071e076c0fe80b70c820ea40298425114a0f0414f8539089a19b42e5807701ee0dfa14fc29f069119061d488a5016e0f044688641109a229443985eb0bbe0f04407887d12e5190645289a112ba24e44cb84a5078214fc1e482050bd219c441784c68b5f18b431485cd0cd601dc226842b81ee24ea1d4c023003a215205bc0b70046237a05bc8a5016e18b42f6888d11bd02de43f899f016e229446f83c711860ea402983c70b5e04b405985eb0b86172c215802d0c82260a215c3a9071e0e5406980f700e2011c05282b9060d02de02980b687530e4c1ca8033006207664c882b7120d02de0f88939135622942be89510856081c4b488df043a24f41e3802311b602dc25483a90bc616bc1188605005e247c0ec820d1062241a215c5770ade0e3c1c88559019a0e020fec1db03fa25a40be88de87630b041d841fd8306060446241db8692076c0fe842b127223544b3832511c510ae4b3817d03fa25ac49c832512c107f648e898c83b70d240ed8967123a24e441f41db92720e3c1c8898f004622941e3891d03b6261c646883883b7008c45283c71076076c41c862d0bda236c102869283b722941e3883b123a25cc4bb8835125a02dc25481fd11b6178c302865903b60764211842b045e24540c38bf311e608344a3483b923a229418f883b0e22061c41f83c7004622c42f185eb0bbe20e44b9898712ee20d448a84a50856196241cc56f0afa146441c48b1804622361e3812c90870f9c1f288b5056e233241fc8c911c60c9446a483b8962081c4464839852a0ae45fd45bb824e16641478bb917f916e662e8294880315bc2be840086930d242dc85ba905f140c4a545bb8b760d24417893910720c9c4d648398b760d24190882e906b0e4c1ca83e707ca23cc15b896e906306640a1482f930e24e419189768e070e4c1ca890b056e2652380c0bb03d91a4e0fe89288b77)))) (q (q (ReplayFast.packedGroup 6 0x8d4053410f8c2e043a26bc3db09ae1182344ca8302f22a92308c78f0d121e6a2fec02d053117c609385f0846f104c207808a821317f45e386110c3208dc0848b9683b30764452485790ae04a2467c187119d1d36365875f04b61d32474c77f0f0a0db436b46d586e21b52085c367021522d60ae8be890f70f4c4cb484d803e2eba405c3cd10991a1627a86848b6714a42d9476989f6087a3acc3f911690fae24883ea8da7060453c46d18916256a2c0c581030205ec53e4581949205d451a45078d9e1d3c12687568917123424544d98f5e202c37344bd958a260c539448d830605e40bf8a2e8917122c5198175148d122e0c089b488d72a9452f817315ad047e032835701e9025e1e984d88127125c0588097012606a417c88f30b02243c0d8857b0eb2141c4a78339043e0e84066846b0916270408f448b8da61b3436186d101ae1b1a08fc5750ada11ac2ae855b088212f424687770916047c3ae458187e624dc2c0448d8eaa1da408fc11f09191d6617f80928b0315d42b68559099a21ec0d485810c8f0fcc0a245818b0616042b6857b043e11ec1f9892f031510de113873f049a1b1a0d1c7550ed6089c3a14093812e024c058818b086e25840d180b1031602bc2ba856d0ab2133421b887b077e0fc40d485830b02033c04a8bad0235024e04b842d08ba024c1f5894f060a26bc057847f0c8e13341df46478aea15b406689270ab5024e17a8093012e06c40c38759019a191a3acc207176d191e220846b133e269c323875881270cec04b85750ada0824066855b17de0dfc4748113012622dc1b148e9885a160c2ba85810ada15ec0c381a911f2121447988e917ce087a246c48d12ad191e36b8781131e191a0d1c3f3034526361a68766812f0a4404b898d0376120c4518966931b0a4404b857b05fe26ec4c689bd1393087c4e0c7790eae089c3a249bd8aea15b44db83650ab926ee169894e93732a6c52c817315a526d60bd818314f526264da8988936f1d5c2dd8774936b05ec0c089ce935f0bb418249ad8eaa1c3c4d5c2630d9926a64e182c114a91d1e3ac8747044e1e0a4d3c12702421b2a04bc291012e15d42b6871909aa156c0dd8483114526964e482bb139519f616082bd16c5123633e848c934705c44e049a1971a22da4cfc7770d3a1dd204bc2f50e32243c04b84d5076e0b1c2c185810af62634067811b012a087c48080ef11d208224cec3270642289236ac3670da9266e0bb89ce879f0f3c56342a38546307c0ed4999878e2dba4cbc3cb078a2b124c9c3c7079a0f4c5ac43eb87d60f5420d4991866a0d124c7c7590dae09343a8498d83420a440dd4989938205d44df498382e62b9246ec9cd11ba27724bfc01f175604ba458cbcd004222c24bcc18117a1030e25d80c292e7278c0ba89d292d32b440ba8a9292c315d42b6855910f625824b3c5750ada15724b0c4cd08f5257e3268bc7122d249e1bf83450b06309c1a8892692bb297c0c08aa492b7298456c8173154d202e12682630f49095e12b880a92b331e418c49578b2e0a3a34fc3d3074912362cb848c8be31a7c2f84951857a29aa34ec5950d39253e2b6857b1297134428c48d182e623424a4c15718e523a647481ee84ab0954405493f8d06181a310c62118f524f6216845e873f049c1cf4937885a19fe22e83be8a8b19fc2a240c381860c72498c1dd043924be21b8b8492530aa401e42a7854e00f2493c57b0669202612988088a930dcc2a44921899a078410448e98b06160447448f78aea15b447b491f849e1bda48cc24d102d122e202858f0915025604a803c922b10dc0b6491187e20aba487c3b3076a121213cc4e304f1242e5ae82bd16ad0cb62c185810543016402b811a821f138c150810f0659241e21b8168920b018c08d4901818e006a47ec015056523ee1b487ec8c170fc4305450787d6106a13cc11f04ce09e4310850691ef0dec2ae48f387760ef424248ed80160872371c6e30dbe09343c746e384be0924371452386ea148a425c5750ada156238cc42d08c511ee23f847a8a0f161c25f85068dcb09b4372468583c2087231ecab7057a2ac22a3c4050e310b9e42584c30fe9035e04880d705cd148e2a3852301fd16fe26287f28a9331542a442e7854213a417345b386f23042284c1dd17250cae06b832a8917122c342850885cf18f4173407986e6099c03c43618b7e16ca076c36106ba03b418d410f821e0b9a475c2c1057e2aaa020cc8500810f961f288e691d302fc08d45f796fa17da470c5430a7e2c8a075c0f301d60c7246fc01f107e0afc0198baa91b728ac5ac82bd16c10e9601383a491a3008c46687fe8007008c00188cd994a04b231bc63705b121ee2ba856d10f5230e54989d305822a6245ccb2514020b045884445888a208245ac03b028d22c65e7804a915f11143bd461d944228b415d8a1a80eb049c03a460b85da00ec15942178c3a182c10b47ab86720aba311c2bf05822d4203ccbfd1772188a03ac5990d3e188a001c079000601d2342c6850ce9068e0d184848f471e8c13082490f551e8e3d182550f69225e38e824f0e15222e3e487a5049e1eba43ec75f04b21d32205c40b052921ce3af826f0d9521be00a816890bf24c44704009837e0022162c36705891a4e1f586928c8302fc3204315824a0c52426c0231099216614188ea90ab) (ReplayFast.packedGroup 6 0xd862b9855a86570d84023431186220caa32fc58b04ca2ff43488c608c9f285c50e82bb144d16a62d48bc28bbb096c2ee461b8486176e2b48bc28a8b1514327428d8bb60a3206dc61b01b5045e08b85848c7f12740e1461587a620ba302c48705ca0c322f7c1dd0435029e0468125014d178609287b1180516ee092869a8b03049434e453f80de1a1a29dc9c5134626fa291c4c50a45146e59f8b4306422cba280cb1f058227f225bc2bf169d12660518b8280f301e43ba447186ea1c12233c6d511d110be2a9854f0b0910a617488b680f31b3c03c877a884710b42178584882f134c1f041d1876a07421f4c99310f62acc1e08ab087b3132426783be81370a1c04d806502350f3e1e283e708150d3e35682270d510b6e16082db1075030e1a780c2874f14341a2435388720d4c17043a585d224ba1aac35502060dfa1bcc49f083d0d2e1ef84de85cf2e4c6028344853713c410f427786e216ea13ac93f172509ce1da83bd09bd071e0e38ae684e30e4c61e4231896a07ba115c3b708bd085616382f084270ecc1dd84de841f05140a183b910dd083624e846483af03a42d98379178207562338106839f059402f8904839b30740544191877a07b410e418f896e0b9a0a9c0c30c0d054621882e080130024442414f947a05c4528413b830628c2088c89704ca092c40b4109878a0f3a07cc779080a1dda038c3b9076a1062027c58115be2acc0b98a68800b25540e681f1021205bc463805505060a1c002891311ea061c0c289711302226421283cd1736146c0118bd50bd614e429f85cb130a01dc07b825b040e1bcc14d8944800b0a0c00282311256013c2db8984809f04240a68005046224ac0df806b0316231c0118285050632d44ba81cd03e201541e8863f094a178c2f485ef0ce2183443089450776013c03884ff0a0625f424c8417059621a44b683e918c901c643a822a809f04240b788c7000a08c449581bf050a0a0c65a8975004618fc0e681f1128a01542f486710bc62df425283d10a3611c40278659026e054a027c2870502053c3914005850a0a0c002892b196a25d446381bf0046146c0e681f1021205bc02a884f04ee251409485e30bd617a45be85cb0c2a05440aa8191031e10a409d8135042a084c006804f016607bc258898500e203e4088865f051214ec139407184ea01c4138853b02461a2a09dc283050a1cfa002c1cd03e204240b788c700aa00144a2820d02560e9c09d4005839a07c4084816f118e01542f18605128a08340eb800503a907364638283039a073c4aa81f90e59073e0e688c7041e226401188ff039d083e0848185041d073e0e6810902de231c141828712aa08c448988f5030e06144b88981113210941e68b9b0a362f542f5825b0a0107361418285184624aa084c8c7039e008c28d834b02120e9402a8283050a308c49583d90e1207340e3813510ad0f6614282870f12071c3c541cf874a22640df8c9b041e24aa084c3a507b224ac08488991936083a084c1f1118e0a1c140802302122e6c0988981195e052a084c51b05020a140e7879d050e1e2c0f883a5118e0a0c2f185e70c5e19ac2f089130f5230a40b389711302108c1e682d717aa0ec42248917049e147408445e187b224ac1d2823112a9073e1ec892b03e225541d281cf039a231c1418287050208c44898c291936059c4c0889908460f345cd802317aa178c2f6824f0bc21e321ecc1f1074a231c02a8283050e0a040df802310c2081c4a2895509460ef44c2816707a204a448985e30bd219c41ec84710d021e32238c24f044e131a1ecc28505021e7412680cd0dc10e96141870b06972554463817f02e226046148912841f083c4aa42cf8f421ebc11387c68537083449540d788e2035a05bcc431955011646b8045016e22ac4bd40b7816e0f4c1d28878808b21e44c589b307a2229c1a58023016e0e3c1ca812d12c617ac4bd85c300220f6402280a5059d011602282b905350d2e1c98395006200cc1a5498b92c6262c4bd42cf893e0b3c186498b87be229c65d801092c702dc1e983a5874a0ae41c9839505820af445289bd131502de4b1817d02fe229c05b89b092af0f1c41f8c35112119260258bb912ad17561b58c690baa0382321c6490c85120614384810b0926f61f682ae937703c463e49b587b6117a4d7c0f30a6a09124cfc3df052d265e0798ba8931f14b429883be930717b4405496183321d62406c02d1019124e249858492b70ee4231494f83062e42233c05d0052119a1d8c42505b10ebe01883b083af0834094813b0bc60ebc0eb49378992133c23d4459850a13c42c2445388a61162459c067116524be01d8936881f104c20783be89df13bc28c48eb95b62b7415f89e68c7b24bc475863c926f0fe4159492f93b6275c15d89d88b7f12d40f444b7897e16fa259c4b709661612279c4f30b0a12dc19a492786462ab234cc3251579188625684ab0b090a3e09185930c420a3a048c0910d3117c62cc85f0882f0f5420b490f89da13ac1df467f88aa19fa2d3c5a717851e3e2d18c0909d6132428c404988220122025c5951905012620a808a8003012c00080488cf70abc488867587ea1612322c321064e2da230bc0cb018a0a1c603811b01ca3092110cc2b0441163e01c82b0851b048c146410f88da163c202848f0cea19ec322810e846b)) (q (ReplayFast.packedGroup 6 0xc6e1a4831a90d723c463b486780220ad2432c31f09ba0ecc27e482389e6050a27bc4f7134a0b044a8465f8242047435a44f794ca299c15f89c684e309c427b83be8c431884411436986d2197a42dc3bd02d50ea61d4804690b30f6433a42b389020aca428c4f909ea0efa426c16b077a07ba21cc439025520c64f98afb057a2bf2311c00510ca0b044b242bb91b6188c50c82bb143d1a2e47588310d1627a2418c2bb057a27aa3c4c90f0a31199e3c486671655200e4d48a568f431c0c2b986e08ee70c9c5a5474182660154165821908460efa2e2c5c500011c0e268868d8b36156233dc5730ad21462338c87304c6099436e4667966e0b0450346558aa20c7a205c3c50815192615080868c73313408d46378176006a055c0ab0235188611288028c2f263c1ae4615804623340118072808b0604022460d884a18da2f4c2cb03d516162c285e914da05cc57145e982ea060452545e5847e05aa2dfc23f02d914ce1418533025516d602980448b4303bc00d4585946e2ae40bd8a7e8afb0194170457784962dc22b7c2850235158606380cf180d05860b088f88a23066445544f3806e046a263c21b0ed22fba25ac2d50967040408d44ad80c6046a251c3db111209cc25584ad08b21182249c7410e5632643f9401180221952240c0110c9111660088492889f00443d0442f802216fa04dc0110135108e0088422881b004421744018022113a0e7c011039d08c60088230872b00442404393802225621c8c01109e50e3e008863886fb004430b42a180220a821a4c01109650c7e0088620862f004433d42dd8022116216ac01110610b4600888588597004425a42b7802231d2119c011187508b600885a0841700445f341fd802215820ecc01117b104be00885108173004405c412b8022161208dc011023501360088655056501165cd8023193d00ae1dd83b708350046097801110d601342da82dd012d0046095812f0ee601141c7839300560d1442882d1002104ae026812f0b6a08cc27f81fd0a2a22940ec82d510ce0f1c206887f0cce05fc2f6812a83fb07f42b7857d0a320b4449c812f10ed07f6097893903fa145434b887683fb13fc026812f0b6a0b742b7857d114a14641a4899f11ce009c435404d825e0e3c1c982b903fa0d1428a8011009a21420fec2b9071e0e544728400825f07f415c82b7046616d400f82dd0ade0e3c1c9857d068a13fc28c82cb0d2e23141e8812f0bd219c4306822d041616d41e882dd0ee601141c7839106fa0dfc29c80cd018a131c25181eb062d07f63b98045071e0e441be890d056e16d400f82dd063e18542f585c303fa2e9c34641fd8b6a0c9416e86150bd6170c1e9801f03fa2e9c49c8576863f0e441c78773008a0df429c82b7046616d400f82dd130e0c7c1e8812f0bd617a42e18671098e140c45282cb174e25ba15bc5b5101e013446388a500220adc44d45b58bca1c0c2da88a50a2a1a5c4718325119117961c7857d0b6a2294165893911ad16d61fe8011110e01363b9804d00890ade1e982dd056e0b044bf80a507a60b741c78395069221342f285b510b60c2a441c1990315218e1db84188e0724e446a468d85ba1c0c4c383d303f908ce4608863071e0e4c4418345057208cc4a3889312a60b4c34641fd803e07f2346c2dd114a0764346884c84671dcc0228697005608ca449c939064a2532441c939129a13fc44185150d2e254c19289469107007c16e8773008a229400883491126239c01582c1128d21de4418877064a21aa465c2d3083d22f61dd84dc9103060434f468d8d1a007c44042dd85ba22f44a98943040a230245ec2dd119624942be88bd03b204cc10f8b74917b0f5c16e88cb117a2492465c2dd119607e446048d785a62642465c2dd128523164418987057a265245ec51500150b7645e88c50afa07641eb851511da0b72462c57d0266087c16e88bd917a238c10088c4917b080c0ff896a85bb2dd416e88bd03e6231241dc17510e1129e1f7841a85970e4c1ca82cb137912961d7883a862f128c25284a7062e24ca463c51505a62fea3b9c38f0eea0e441b387728d1f1a3c3fa48b7877a0edc23142b7806200cc15b431f894a129c4bb831f1259149618e84af0a4a156a269c283071e167c2958648801f0a6414b800f07660aca24dc84f1261124e24d84928997134c26583be8d1f23ec3f74535811a1a3a122c0f30a6a0d7c5f782449157019c21e8168914f07b40fd489985ee0be40e1489796022bfc1908afa910b028400d487b8cfe057c44783be8d1f0494347487987de0fb422348758a52156233ac57b0ada1462095c1ff025519261f8867481c303841884117822a045a2a4c1210a9116660938648873f16641cf410987a60422437c187119515262c5854890bf12bc42f42a781420a9a434c59f185d071e1248223038d21860128caa8c87049c34d40e18c86038242bc5290ab511f623e81a4909f15ac5e1482f865e23c23d8c19903751e8628685130b091e76082878d80ba1a52206c3e7078e10323c5c4ed07f514ce2978533081d117e1ea845e8f131e2450282bf165d1e2615e82bb141d1cfe15f8b088e4727dc15d89fe8de70af41608b1689d325cc500431189d20c42370c59b12951ab64c488dc8d2315d42ad468b85822b82261c4c304520a3a343c52b17e11a0659683251679) (q (ReplayFast.packedGroup 6 0x17ce05d838e875f296c5218a5f075e2712158c2af05620ee42f946f38e7e1bcc3914167953a059a2fdc2eb02350c0645f81f912450b8e49c81c7045a04ec171830087cf2bec56589f316062a441f3883f186a17ea239c47308ea21623a7c74f0e0e236c38648e18cf622922a0c8e1165215045904951890e0f3e5818afb13e60b041e7494b8d9e01bc3574929886a2ef2098c4270261017602b805c8a931ad435086b90a921aaa471c0a11251102e2058a568e7f2c3c39f89f4916b238c3ab440b93862954010840b1481222e030811a88170f9c205475f8a921ca2205ca570816295232ac6550a961204604474f8e9e1d7c12e873c8a7f1dbc35787750d9e14fc3bd41118222222a1e7cb0313e62bec5658021079d1d3e13582650e5d1c963ab82490e9d009e010802713a513be4b48b1086030c04277872483c722d412181e3048e006c089803c86a700541a9486583561d6213bc7750eae09dc36746338ade124a042c2a1010904c61e686330261057e0af83be90bb217410447318eaa1cc4114876a8eff24bc4a5477d91e217ba0e3c70d0e121c1c0e3870a8da72194095465f829e1c420dbc9ad036d175639c877d0dae1d443bf865f0ba9089638d8709044a1c1a35bc1a30da50d3e1a786b6929b028460d494b8ed20abc1e2c3f5043d0ebe1e283af1799028e24180a2928f059404440a38146069240fcc31077d083e0cc820e902f04ac24084fc89df05e40bf8a78860313bc54d413b8276205c1808a9a888b111440f494582ee29e217dc1c305f606e24a1c8f918e60dfa17dc0af034904ee40b82fb027524fe14881c2920f06744834939850224ce14381b88d3b11bc34e492d87da106a457c5a3038507b647481ec9043127c0e1481794a62a440c08b0484c322bc3bb425584aa20820ddc24904c2205a0dcc1b902ca06ea482c4f1120924ae0be8a72924b25745a449058c5624123c1cc810f05247e3b682670d99122e2f88774829f122c0a74905920a076248cc4310625245e1d98c1291e707b4479838e9227118c23245a58b4a167c26d490d87b6108c2a58460920b04fc3c547638e5e17c439c40eb81d6181a05fc0bf0ec607a207cc0f90ec123fe21a82e091fb166c28c443987b20e0221ac435087123ee0e889b484df09bc13187e88c4f0ecc313475d8876179222fc78108bd1d6e3ae875a91eb166c2ad48ed81261032431c43b089d1e1e2788bd281872e4c06186068f030ee41da841a8ea70eec43146d98db21e1c3c085490ea51d76202875c88c70f6c2a8842308c51bf61d9895a84570ef411546eb840a0a8a299c5a30a651b8e37586e28dcb1bf437246eb84ba1baa41dc3cd107507be25c81ee841704cc105428d823a0a32291c26d0a45190e23686428bab094c2ea48eb8f8617c43d746838e6612ee3ab82290ef103ae25d80eb0d0501d63ba80750ead101e203811a91d302fc08d48e78d9a1db4133875491cb168c28c48e38e6609843bd474d91c61d34133891891c71b7448f86ca8f77157c43a837e8b17162c50647ad80c605b22c5cb431546255c59a45458b161514601479f8f761eb4113879e91b7098438e47b58a022c32138c27102551ba63cd88db0f2118463d186108dcb1ba437287b48a93096c2a448dd8b3a15723dcc7b90be21eb20dac4f3028d05960da81650e21236e13386de91af14ac45246e18dc21e8246ac0c901a2006a374c26104be1ba2022c051008923363e18b710f5d1b863c784ed0dc1132e2398475099619d2463c133028a082e02a820a918b1db43b383730d9923060b989e4915728e40bb8a808de305f40b88a4c8ddb1bf437682650de11bde12582630ded07be11e80bf03dd1bae12582630dd521f65298a9102e62b3a078cad514ba05cc55140ef81e203bc29b4407937615f214fc3c5053e101a41ec37106de1b7236ac6d5107a0dac3824165893a059203cc0790ead1d8e141811a8e870f642ac46898d1205fc344817515ad010600f80408db71b6c36382270d951c965678a9102ea2c12368c1f109b5053e368814f02ee05f454244ef95a605c458243039386274c0c08a00860305f452c42fb82fe060452941b78eaa2dc43b34165816205920d7c7310eaa088c3a1416586060c0417d8165035e06dc27744bd891612f2277c7550ece13bc5b8817102ee05e451e44ef8eaa1d9c3b18725091b257c1cf41658606059424f81b7182a013c460848d063b1dd418bcb710ead059618e85a306020bec0b781af015e127c24b8165182a21f20b2c16505060e4411f8317089e13ba1c8c01111890d665988a1105822d2218ec4a106020bec1ac8285063a24bc3b488ab043d0c761808303015e125c25083590ade0d1414284fb0c0e0e4409580c1063922ae2b9831686b306dc45588c6863b0cd41ac831c91931d3c3ba85770ead231e05889c10da5230646e82c109791b4e4dc88c102f61b4a460ca3102ea2912455c2fb060202c40d780af093e125c2508c1502de22ac0b2828311820ee42408169047e0054462cc270561230614182af009a08fc1998116905320a41a6881891571d8443ec63d0576060427b411182de044443e4167807a31320b2c16702ca0ee447e48a58b3a156237ec25d04d209ac37e489b903217c4414489390a20872443c06302d521fe1ea887280bb01741784877819e2402439c42308c1) (ReplayFast.packedGroup 6 0x15fc13841af886215f205fc0bf03d5058e05185ab09310586143830b093210c4175840680f312041df4059827a0df2010c1dd126215cc121401987660ee41dd87011125004e00985a3093e01e4239801908b61e3c22b84510f161e2432a85a712650066009849f00f22384009829b0042016403c84c903d2127c1a185a9003206bc0b086230e6607cc0ff88ba82c3127c00c85a900260a6c010834300f211cc02c84c903d2133c2868341067a13fc0b2844f03b214a41f1878b02c20c1c06582ab05de18e20b0c1650baa0c5c0b081f303fe2a3454582db13a1058639686c5049a1cba0afc6e30e5e09a4365407980f206cc0108013068222d418e4079892e004c24f85a300f20164010829b192e10bc1a085a702bd01e624f80130b4601e402c802100320d0c19e829b0b4e09cc49c831f089e137c29b81af0e9e0ecc07488670ccd057e0fd81c70e5a1cbc2bb873880f3004c2d3834104f1016624f801300b2057c23980790d0d057e02c8021093e004c2d1829b02c2039c0b1823302be114c44484ed0a31058e2ba89350ce9057e009849f00b20d041a1833d02c2039c0d980210032168c14d81630a320f84276815e82c706bc11982830a1a137c5d983b310ce199c31e81ff0e6e1cbc39587390e6a0e7c328831082c3004c02c83410e09016624e8013093e016423988e100f314341684059893e004c2d383410686008400c829b02ca0c1c0d7874f0cce0bbc15b82788043004c24f802103660d0437080cd04f1008624e802080af187433e8b53057e2d6a010c5a9093e004c26585a30536105c49c832d0372066c01085190f1213ac0b1885c8043113c21d811b00c6179200cc49d0032127c0098341068616a42d180211136230c24b816f067a0a6c27f83e7031609dc06680c501961d8c0fc80570506079c49140578de60c6c40385e915d6040c57483210f69008600c8013068216a4133401980d6004c27f8165004205bc0d983430682127c1f38019019a01ec0808c25060e02843b1811b037e0c0200cc18502ca015c3d0801916e5015e462874d11f20e0423387b48043015c4a34013802600840d980cd0d0600840098165019a06cc3ab86af0e661de426187710672122a010c49d00f2004c01082910b3a058406580c509260164142821b043e039c2bd838e82c3004c010807902c2031414883631446311c2af8941043e0b8a1b1c013004201e40b0829106f6099e09d88ea82c30314148859d020a1574623855f0a56087c58e849305c501e6066801280b31f9c60381b8804301642d48013019a008415c849f09261da410f874f068a13e43338899055d016624f85a9002603343a789508043127400980cd004201642d4873080b3004c065805900f2041c54e8c4d058e00f203cc01300af032c0b2810100ae021a010c013019a127c26d818f16522c4c5938acd14060f040108031121101662d48013037224e4026c0c50196040c603811a8027127c243805900f2004c02681b308b60d8c0b0816f0a72200c45c844b0cde17b4133436380260ae41d0873f009a06cc1d08365138226da133c80b1185013624e83cf0b5201e40b0849f00f216a41e78013057201641d0804d057613dc333818312a5013615c8165191611dc49c83a1103e15cc4e4401380f2167413385a900260d8c22d81a30e621da410f84f9111e311c02683a1074d0d8e24f80590b52004c0b285f510321edc4d583ae84af1bdc12b86fa8027127403c859d05e60bf42d4826700b205841bf80130a52197c249821b043e131c2bd818b170e265c32083628cbf01e42ce82670b521b040b0cc471391004e2ce82f305fa0dfc29488750eaa124c10d821f09ea131c26e81b9076a05844a08013002e31fc32f416182c20b7c4cb47558b3a1b0617e837f10ea14fe4e082070435099e2d487570ec217c45d04079893e14fc0d980790d821d5417b82b90eae1dec367826713811b0636087558a7e1c160d982798eae1dd43bd8bed0d9d01e624f853f036609e403c83a10f6a1a563bd83750d9d09e629f81b300f20ce417e87650ed61db436682790ea914fe29f871084cf099c3ce453f82ca252c24f80590a7e1a5417b85a905720f3c27b877f13811a5638285a90d291c162d483cf13821a0c10d81dd119114fe29f86c185fa1d8234ac7c90dce1f0c5f687ae8a7f14fc388406f8d8201bc382453f8b5206dc17981650a7d11c641e847110910f3e02c849f02ca121c1e7440b92961c421e7c7111296200c2054059893a0f3c2ce805902ca15742bc8956879f251c0d983cf02ca270434a828505410f3e4a38165093e06cc24383cf0506255e1508694879f1d341e748a582ca0c1a02bc0570fcf24e408d479d8efe199a196c1b9092e22fa02cc165011206240b2869500ae016400c879d00d6046c1968b730af206fc1d082090fce0e141bf84cd19160d8c3e882f0903f1674452812b06660e9a3f3c2fd06760e141bf859d10ea14a4108836282cf059c08346218c421fcc3f382270fa5057e119815f103d255602f811a92a71cfc167404d81161562008c0110236013404e801a900f004408d805f0035188631082230452201a473c851043d23163aa88e7118a263246dc8190d7e20ac41284c30fd512b602f84ac917f15840d2481f8466207a42cc7930f8e08a43d7473f8ed20d12391c2a118bd))))) (q (q (q (ReplayFast.packedGroup 6 0x3c637985ad059d03061a2882f074a182c199840d11a61b54078854705dd011616a8939015e046c02285fd113a029406084ff067a23c4000844481830f840528345065203042bb8444818305940528759105e0e941fc81ad0c2e0d6407c86d50dca0dda022c2d5127202bc08d85fb0bfa01142cd867b0aad01162fe83e1068a01145c9822701d6181c04985090181089e3ac83a50c160fe42d781ad087e0efc0f2814f044d01162fe80a50b56011414885d507861ada16ac16505aa107c2fd80a30c3b169c0dc45fb82ca0c1216acc150bb60b540b284650beb1d842f4c711097b1ab402782c10979176e3b4829b06890b5614882d48aaf19d41f0855706aa10fc3c442d5927202bc2c282d5005a19e40b281b905f6028c2ba865d0bb619d41f5868c8bb7107c2cc81b68b0b0594148809305f50f061d988bc81db14a407641ed86c208740f688f90daa06fc07887950f2e1e44321879886a30d541bf822706a2265a1aec91918ed0ab600a82ad085203d4045835c81d703ac5c94001897a1ab42c283c30782000444845d58f3e1ee22bbc4bd0d5a16141e1857719290946137879704a20d343c845d180c623a411c884c8b8b1ea407988b28567018c11c885b03d9058e1a282b302c60cd22e1c84f043d16d640486f88ae315c462c426f8dca09ba000c665000109be13786e8888b01143db4359918a23341ac844516e22112229c21908a5166637985ad0449011631e868b09ee0aec2cc80448b5b18f4345817309ed1666379863d0406015a2c0c8f1034a028c488457d89320c12231c8fb116e118a1e1c4bd0d5a0afc2c243c1878e0f0c1e08ac88aef171431a437786ee29ba298c35f0f5205ac298835c86ef2b045b5837716c915662f887828a93060c51d45478e36151c38744fd8af21562275c7bf0f8e1edc3e2810f0f790956397834d0e7106ee0dd825489c31f2437386bb0f4a30b43e1426f84de1bb2231c6fd09fa118a147c4bf051d13660148648898f2fe40de4079884601e225ac6d501e10d261a48816890303341c243d9809a1192113c22711990e9e21183a6872b0f64487839487cf2c0454b81f915d9082e2a8854b08aa0f6c44988e70962082a1d6c34309b50c5e06281dc85df0c5c177404d893a0cfc1a1804d030e047c454829107cd090e5518af503ea2c02026c04d07b6061c1a1833f09ba136c22d82910aa20704143831f0342090a026c49d009906fe1d681bf040207fc56141e198e207840fd8283059501361a1804c870322a44da85130a1a108a1bbc1810b69093e12787a2865b00a425a426b8b361d0a0f0c4e103f503c60f088ab01e109764cd89d484af313408342518f361b7c1b98796849f0974128826b1021079e05d81e684672a1c58941e789c20e040f3422b927e1192113c25709b1088643e817d1289047e08f84650522047c0e14215858e12620fec59f06ee215a0a8c1af11160542070c2710f2612040fe85f10fb61fec3fc80e10fa507f63f98621044e15dc3e641f3856e1c020f0c6f101e1047e02680cd023d013619f804c83bb04cc02a81fc809b047c026822b03ba11040f9811f009a08ac0ee84c70312061c08f804d045607841198a9d0382124c02c822083c3031406581030382301c31941dd83f61c0405d84e10196039c2b78477061506fe5518203168d04a63fa87e1049e1f62026c11f0252115406580c5180e0cfc143804d0236115c57c821482c715ac0df41298522070208fc1290bb6058c0948bc30ada0cfc0c38129034e110408f824711f2044c0d78214823f1dd42a486d9023e13aa0b1c291025304a419f868304ed058624987628253070419f8209123a04a40f081dd0afa0e1419d8be50e9a1a541714129867e082414385610676046c0f781290c4e08ac2d684fd090604aa094c33f04120a1c2b0811b019e021419d8bef03e224740b782b908ba061c0b1832d117e16ac0b0802f0251058e1aa81628907120c18543ad95122c02094c1eb075a04a42f585c3008e0b6e16d85d08aff280c4fa832513f515f622e845510a2248433f81c1027e087a034c0e500d112162d58499090912063ea87e50f9e03843f142c385861204185432d88ae24f2084c32d02122ad41e18ab08a6f0be43d5452596662ce415e8a1289db159434d41f3834e07ca275c7210eea1d7c36144cd8dfe0dac41344cb820e288c3d644c78fe21af43f085990fdd130e2a58551099a082a126c7d70fbe0934377448b8132228a10ac215061512163ac81430c8e00dc178448188ee0bc21d3c3a7025511de04e888488e7092437a40c181820bc222bc56d0d21114e474823086c315ac1b0442f8492205220bc9a11235101e2aa88a887cf152c26685510486082e105867e86270c4c2fd43e386820c3a1e7c3d512590ebe081811a874f082c2424243848607021cfc45d0116156a1c0c4b918e50d9e40e8367103508f608d823d03d90cb608483d1078e2d6a180caa90d3e2cca0f5c30103d60cb21b1c0a303810c5e3228316865b249c55a431796aa0c8c5ad43118ee62cba180cac30d322aba177cb6d16ae0c945b342e38d022d1a16dc99d142a0c8c50d42718fda0d9c3f74269834a0702133cc010a49058e0e081630615090e051830a8467288c38041f38e761ce4353871f023f11bc2c040c18182047a0f5c32706422afa0dfc5730af6) (ReplayFast.packedGroup 6 0x1d626d829100e9018e00580c50196011402180af0236039404a8001019a0adc4a0821b01d232740208165035206c403a83410a26143418282ed01ae018a03ac1650782124c29b8075161e2c7c1908b1a80b323fc2be40458002002c06280cb019a010c0b28041015e046c15b80e501d2059c4a0809b00b20d0460285a7041e011202cc4db052206e43d880590b321d8204dc00b018a033415b89410236032c0208165035202641a08c050a1a144c0a28647077203ac182409989b60f040a2821d0416311a022c5130a1a23fc18282f101ae24dc0a78111119901062e983ae8003002c066804302ca0294000833d06720c1404c861f056e03940748c250552238c13a848515f2054445980ad07720ef40a28beb008a06b40f640018016010c08580a5015e046c15b80e501d230941c9802f000223c404d80a505f21dfc020409b8bb601060848c710081000600580cb019a02bc15b804302160594078816700020d0417c84e703721ec402c809b18e21faa000c00b0086042c06580cd015e059c078811b01d20adc0b280a5068a038427f867b0b4e17140a8800111ea1844466410b82ca122c1d740f18016031406580cd008605940d480af02360adc1d78167015a03841a082f9074623cc08781fb0fd503860788344815b03a40a888b3031501d6128889a80870d0c00580cd015a0b34057800b01960bfc19d82b902ca0b1c15b811b075e03a46268167005e01d40218291035a11940e7814f0f7e1e943e387c102161f0a021c00b019a059405281b90f620164611849301c207ec1f384630f4e010c4664075801603a406680a502de06c403a868304ee09c41b385f1085d08fe2e9832c815b02b41964153835208fa093c3cd12f2202a049c24d0b6a097c239400b8162054c220800b012606a40d8833f02ca1d5c39387770eea049c34e4277952e27f458a88df163d054e005809303520bd40d8833f031605343ab87270ede12343ba40f38a0e0c7203ac68300e9035e289850d084616441c0847f0a96113a031c0630315024e00581a90362024c0b2834101ad03ae17880c180ca030408b40d7863a1dd436787770e4e1d5c13c8507134e097c34e852b0e66110438140938ec2035c60a80af0ade059420f800b036206a413b82f9068a176c27d8759066a054c07580f306ae0bc433380930e9909de0b283050672043e0b287790eee1dc4087876e81af035c17c800b0362270413b40d782ca002c0d483050ec20ce406b872680c7018c08b843b0b7d09462ac875a847f1eb40c5422795e227c415e8af283d71c3438b87130e161c5409382c482a7054c5c94161859a308205cc3c1028d002e058800a8083010416d404387d2010a020c04103d5010e274804309dd025601d801a80170254169800b015e059405c850f0a2e169c076c93903721e0408d819d00c6179409540b982ca107a04ac00b015e059404a833905f20e8c1d08b8702c230a44678465116e0f6c07680b90236018c07a823f0ab50586005809505f20e841d18341067e0ce40578165182a13ac0b08c4b127203e405c811b00c614c407a823f09ce146c2ae867082c3059449c80f90172046c1778063120e0c6a06bc76f0e8a035c3b84095801602bc0b28939012a1104219811b00c631bc437816b035a08fc07982390436233c1bf83db03f608240b088f504a21cdc39c873d06d21cba04ac0951272002c05782270236018c483875d089d089e04a8939001602bc0b2811b0b4e1ec414d85d1036d07b62a382cf161e2c6c1928b26812b24e400580af03da06b40cc811b00c6089c1638711012a21dc159813b0436124a113c06302ca0c141a285db0e22238c43b8493027507b60f68939001602bc0dc811b00c60a443fe816883db24e400580af03da06b40cc811b00c6089c163809510ee0acc10d8160844f176c2e8816083db24e400580af0236073c11c81b7841207ec3994161841207ec0b041638172046c2d081ce81e30cf41a1867510d5013e0c189d480170594005833f0682107c0058341067e0be419c8165009e306437e85370ec2026e2d684ea809f0cfc2fe85f4808b0f0c04d400b82ca011400582d30a2a107a005c045127202bc0b2804f02be135c14881b902ca135c203800b05ea0cec42f88b703da1c42005c2910a9615441ed8345101e02e408d800b176e2e4c0db80f1068a16ac19782ad014611f40b1415f87b624e4289850d121a21cc21185a7072a06e2027c045101e013a077c83d0f85013e38883e9014a12f40274045927202bc08d804505720b3417a82d306860cec077816508ca029404d871081df24e405780ef044e0a440dc81a10e22059414888b717ca057c10481ed0a9e154c476894308a507b620b80ed0969057e37e88b7088219e40a481ed06ca153c20689430432057c0fd8254844f029404d829106a2157a077c1650b0a0a4417d857b0aea115c10f894318e2058204dc109009f1ab4458804e808b24e4057811b02ca0b54022841f00561e0419e88f10136169c0dc8495080203bc2fd849901830d6c170409b82ca107c19e88f1127202bc08d80b9052206e424a84010a5214ac07a809b0af901160b2804508ca011416a8939015e046c0b280c1067a166c33a88f10a320d741b040c1808a305416a8939015e046c0b28345060a030414881b9093205441ab81b70c0e)) (q (ReplayFast.packedGroup 6 0x125415440db980a079408b84df00aa09d41eb83b50766075c08b85a7035a09bc1a0829b180a13c400084ff0386168c1a182dd17660cf411d843911e2077c06d814e84eb169c14d81a10371075e60281e50536075c1f98275085a0f6c1df41d7822e30140f281d7055a169c00088af05b90ab6444867a83af169c278800103ae0aa629981c2822f169c08b429985e203aa0efc0ef0b15045e02a84f101c2168c60281df12621a141a0829b000216dc06780cd0a32302c6068413081e228408d8bf9045a108c08b843b029e1382143c4f10002070c24f88e481c7015406280cb0206038a142c05508010a0e00088208503015431c427d85d20ac20e4c3cb0392192a13cc3cb052909de13b8279155206045a6427982fa060c5644277947e22b453a42758d2619d2138c479090509a60008343061d099602a855507010156134826505320152134c02d00a909961668054825b0f4c012812d0bd6179c33585cb0bc62df4468826510c1099e24e863080ab000402a8133050e0a0403f4265823a2e5441c889510c221c41ba85890bba17645df4261895e1f4212ec32f0421013e4df804f13b9065e237819684b70efc04584230ab9096624b830e81cb03941964111879a0442076c34301d907ce06681f2847b15e411e40838052020c07284b284a30a14482423d897208f2127c0010d4906ee0dd8128849b28c434f8a54849709f42c384e50acd05de51d8a8302ee11aa124c3db009a1182120c0010c61049e163804185d20102058c18901610446029880b0c1a10940c0811106da049a11fc9830c7502c624e8465016224fa119cb930e821da2109c8f10146163c2c0420f89ce0c3a105c20b04662c8a105c20b16320c94586420b950e0c8c58541f9988e259c0ec41198ad615cc2bd80ae81cb24e42c182810002046402a813301ca07b60b0801283d700040e041e7830a288c0d3816c83a715045838b010a7a2c1206fc52103a6037a031c3cb00c5075e2c1856d0af6124443f41d580020c220e7c24f039e1fa43cd824b0fb9073e29c861104b209943ea41b181ce079c12041ad868200041a180c501ce0a0c08d80cb08ee0c1a0d4c8e5038505ce1098c0a82d305f40fc82a282cf008c0b987fe82c7223c428415f8b5206f20aac0010d45052e2938c4080ef2e6c2f585cb0bc618bc011842500a60b645ed8077068e10aa042c001010904561e382bf006601d206dc0010e45032602887b30b9219ac44a807704b621c2057c12b089e314c5d84081861608b416f407f80260702022c045012a3062022c80f008901263158914808b212c2af8161031612a41c685fd076a0114016805f0e9202bc3438bb501760b0a022c55f075e2bbc27e4043808a0624022849f00fe020406d886d00be04144b3804900860f5c5fa8291061611dc07240438192010a024c50b0b360c3c1858049126e04aa072c18504d1036e02281050abd0116000804507aa127c1eb80e501b60452072c045082a127c02f80d180020c3a022c49f01ca00040c5804508320fb414881c10336056406881159776062c459811481a3106402180d1019221e208ac2910382126402f830a81cb127c022841f012b00040264045893e0254000804d094e0f3c43680450133032c0b340958b4e000424f886d031607040ad819d121e0764208849f00be0c3a022c04d0089003e007892f0025017e02f809508622be41bd800103a9025602f837b012a0be45e480b1020d025602f859f06f6075c2b8855d188e24a42938af9020d017e02f809503120262071c4770235026660a80cd06820a442d9859f06f623dc2b8855f0aba311c64e831f0a561c0404c4095819a0d0414885b30b3e0dec6358107022a038c0a5809511ee157c623838f101e026610e89c102be225a04ac05f06f6041c07180e5153a31ac066834108b6055400080cb184a0c240b1809505e2126422b85b70131058e22d815500020c2419c845d08aa0dec08381150b3e239c0b382ab05da0e7c04586d282bf1c94399415585fe013202fc05f02a70a44087405f86820a4406685b30b3e0dec2af855d188e259c2b88c9d0a56149c2f98c150002017c10e84d9029e1e4c16787af0f4a092444b414b8b3e0dec64e82668223008c301807c821f000431f410b800206f2078c0a3061903b600083e281d7229418240e18002070a06dc2c9083d035e2138154815b2c341518a96814b00942dc8c3281371e143a886d701b6163203ec023025901d600f88ee8037032c062801b189a255202fc0cb018a016400a805f06fa058a031c543089901660b58169180e0ada020c3a1114a228a005c49f1195002624e830e800b14ec12e817d1181000e130871080030164000800b019a0a1c1408165000a010400140058a2a010a001c001127205bc02c880f00120014005805501ee02940a5800311b212944294059801603340008283050a31c4399404180fe06e2000c00b000201f40668040808b107c3c083d507d6117c487840c800302bc0b28001008a107c2d3878100160cf41a0850f0a2e032c062811b056e0394074887908360f540a981b901da160402c404585a60002021c75318a10106062823e800302c402185fd0086002c06580c5008a02bc00080cd02ca046c02082b701ca03a44a08095193a086c0318075067a0d042d3815f03d6053c443890710c5) (q (ReplayFast.packedGroup 6 0x127401e40458226301c6068019050d00f60ce804300360c5c0048059019a003c0d5803d09960ee41de81450e020b9a01ec043062e062a00dc03d0036003c000804501e20702022c03d0036010c06280cb001e12740c58101022e11dc075403d8036010c000803d03da02ba01ec00100360314065800f0382301c13881a48037010c0078001003606ac01e817d061500f600d80430002003c0d5830e8037010c0c28009099600040a583b50196095c54e803d101a004a004c0010086006c026800f0011006e08180cd018a328c021818b008a0a0c00d40458002031406581030086033403d8059077a1c0416e81c106ca003c10d8013008a0d2c638807080f7010c06680c51946040c0c580590e92045a038c12904a90166038804301ce315c007805903662f0c2b48a8f048e079c071807980020c2a038c04301ce031406580cd180e25241c4856f0a5e02fa02cc0430002070424e80c5019a01c402c818a80e300040e0804301ce032c0ae8c250506198c0094059836207740e94043818a032c0218059056d010e06280cb0086045c02ccc0704e9010e0658c4d01ca057c5e1856b008604f410f40438086033407285a709b616a407481010206047c06280cb001e308c0fd87f30d1e01e40a7813b00f609dc02c850300e208345b54079844a01e2072c0e90206010c066800f039e01ec0438903160101ee07481010206010c08f80cd018a032c007814f00b20ef4139819b0d1e08f2021c11f019a03140658001052206e40e18c0706fa11e403d859d022e039416180150c82237402181bb0236053c0e3427582be06e208fc2ad000218fc06680010b4e0a442d48275023d0ab611a810e854f0af410f428185be2db20e9c0c5019a086c0e9821e833b003c068417d818a032c23b82a7050105e6106895c82cb059449840178ad6005a060c2ad018101561f8805480c30b1c030416b82260aca064c1790191059627c82d4823706740b58527023501ee5da816500ba235a027c07b009e06040be8a10857b086c27a8700855f248433f42ab8a121df2137c0fb0d9d0886045864c82e308845228a3102e2294a0bbc46b02ee05c40be8a4e82bf00040af424b970e10f415f423d968a2a8c0c08a5c846b000427385a9061d08c6492820d12562b12106c17f0a9107e6101850307c905262a5814883e7000411e815283cb000408f41d38ad615cc2bd8c7303c906b6072818a826305d4098419b83e2229a0adcb01141a2d1c6448aa28297070c0ad81c0816f02dc20441498aa2046a0a0c3ef07aa1d02021cc4700860d82097c157038504160828001030e0a4431f4105830e0832057c04d0315027e17884991299026609e8786810b164c11a407f8052021203dc9cd137e05fc4e2407983a61e6a02ec5b7189201741ef83b3096202ec14881f3019630340cd807e802f08641fb8149002e08c202ec0390962033426e405585da0aba024c54b0aa2010c08d826f00920f6c38c40498a96010c137805f000201341874043819a12ac1ed84dd0073133c01c854b00861144487826e8087166c26880390a96010c26780ae808700e42a585550992133c2cd857b0c5624dc03c82c9000206f40c48098807306b401c84c9099e166c021850d0002032c024854d023618ac26340498522166c2ae81f904ae041c2938887013e06e2021c50d000200e40c580430b361324267805f00360b2c024811b025e15340a581ab0282092c02a40398992133c2cd81050202259c02e804300f60c5c08b8c2500720152125c2ab0615017602e81d680cb0194125429980ca108213dc0651701088e032827a81b70194330408b80ca196a02cc2cb00b1021e42c870701b61c34111870880bb133c2d184c917f20b8460b805d035615cc29482bd0a56022c26883410686004c4328019028600dc14c405d899e0b8404584c917f2305c00983f9128e017c1a1816501d60174014808685c3133c2648bf904a1002e28a800a84b3000412c42a1801e19e213cc029020a021211ec04d04cd01961c583870ee20ce43ba406188520ba40308065054108b60128278837715cc11e821c80af27d434f89d2801f0cfc19c8341019a17f4007811301d208b427380e70206017c26d818f03762d1c5a083211665003e0008339018a032c08b84e708ee0cfc2fe80cd0682017c184800f09b6127c0c7805711b50b7e5148ac3022a2d7a11ac12304690b76603811685ab1a14010887b1261015662383fb00a90b3e15c841e841f1274184818706c606cc107425b8b12148a02ac05504b5046602a811883f301540fc408580aa0212165c055095902be02a80ae8103015404042c980aa0e9a00dc05500350ace02a82b280f3015403c41b580aa06d2162c0550691054602a8150858701541d742bf80aa0c4a15ec0551251004602a80108563015418d42ad80aa10d2154c05512250a8602a8390850f0154411428380aa13ca055c055015509d602a84a284df015422c425180aa113a11dc055084508c602a8230845b01541c941e580aa0e3a0efc0550541076602a82ca83530154116412f80aa0762095c055025d046e02a812a822f015408d40db81b613c408b88fd099e3014258834305360cf447882510c39036e0d48c0501b616da0ebc5a701c106a62d38286822f169c14140db81b6169c278800103520a6c2d384f10002) (ReplayFast.packedGroup 6 0x4a202dc6cf05420e841d185fd00b60ad402a84d3122e04a2021c011001e1b3c00082a107420e8c2fe83410672040c021805b978609143ab889f04be225c3338229001621041b582e280870ce400082a1020600441d185fd0682003c5e1850706f2199a008c00106820ce427380aa80030e841a083790ec200440008073068217f419c800f09ce010c47883f51391004603985fd001e010c273801100020d042fe833911e2016c29f83e0802301cc2fe800f0022010e333801589ee09bc080401189ce010c0008341018e033c19c800f002223c415a8113002a02b406685ef138102b613e8616808700041a080c70bfa0ce4007831901e22f945f783bb076e107405684e7135e010c47889c8815b0ce41a08bef018e03c410e800109ce068a000c341018e17f419c80ad063203c41088be517de08741dd83b70a5a107419c84e703fa1d5c00086f30746015416240ad80e617f400786cf03e2082c00584e70eae225c283826306be043458685010159043607d88030999041604d81ea81bf305400940cb806203262138051003a011c19585bd0b822df432c80c901be035a037c2e500f100f603787c2807700e42cd83410012046a01cc34104d213242678bf9019616a424e810509a200e4286834304a20b4414b80130b5e00f4021803a807b13242678bf904a2032c26880390b520d0c14b80130b5e14a428681050daa040401e8828820b169c26484cf021a2fe4082410d8a9a094206ac0d51805013e027810c81e315ec07840c1893a030205bc17b016d04a60f881e0823f05d4096411b81ba1eea088c02f00e9005e24e80e10312005a006c00d01f3139c06e400d8222127420f80f9116a0032088c34101b9043624e81d5093a02540eb810d093a0792086c3db012a127408c82a8802f005c02d4049893a062402440dd893a034424e80dd012a054a07ec0fd021a1782083cc15153d041631581ea8077017c61f803b0fd6157c2db8869099a090a01dc6cf0fd6094c4094001800200ea04dc001013502fe00080be815f0004057401b8002006a07fc001029503d6000840a81bb00041ec40c180020922037c00100dd02ce000878c816300041a740ab8002236a04bc0010619024e00086b081130004357408380021aa2040c0010d5501fe00086be80fb000435a407b80021ae2030c0010d650176238874d00f5014e3b683750d99013e1ed8c6708f60522002c005182a2812020c001070a0bac040401f80a6122407b84250c4a18a4317866b05b221541a3893a800b2754039801f009e0414002401f80c20a4c0208a0d064e0c84509869f003e282a020c07300c2003402e85ed138a009414983a100fa2844440803705720104333407d80c20034000849d04ce27cc13282b9058e284c0fc8a0680e7002403f406980020024044404980020122030c2d300c21a5c50240618016284c24f806080830104504406180020c9c3188a0c80bb0f1c41f807d1389006633c8019028d010e2838666807b12740218092807720b441586bf051e209200bc001002e127401e81c0802f061c00081a7033e068400b8001012a2e9200bc095093a00ec24c830f002e32cc26181fd0b3e08240d781d917be19fc09f885c802f0f6c10483a302a2045c47c8017018100ee24e8777012a00ec1fc85ab11e20aac157807307ba01843b0805d061d01863a688d500c201a2039c49d04660e8c187405b8002016c04a820e80bb003433380e5066e084a02dc001093a08aa01fc0250796014c1d8848900e62e6442a851d023a037412d4037879618b431d866f045a0ae407a402385720e94333400d801a2d240118c15165e09e45a180370622146c00fc2610ccd0036552800d05720b3459780b100b61a7a006c0b1154a306459783d3141e007c0008a5f00b601f42f5805d0cce018459d80530c2a00fc006826701662d0c28d825d0621017660c869f165d00de552869f006e025a02dc10502ed00de01b86888047297c5528b490462008c60a8b2f1102199c0938b430a36098418840239016179c33585eb0b96178c31783cd00462cec0888053084a01cc24482d7173211341d8811d01ba11b407f85d916ed00de0bc805b154a05bc0f88029160607d41018af7169618dc0b58b7501562e2c041805d181e00dc14d81d0820723c41e282b48203193c48582c1096d01c61e8807081eb000416b8605173101de0c0807681e315ac19882b081d313b42a240e7845a2f344e140e5880a1de2022c02d0089038e10e8893180a311c3fe40d398962fbc10440cd822e031c07a40cb846e04aa062c5630aca123a05fc18b037901262328049011102be35086b506e61ae204dc12f014500860ab802080f70d3404d4071879a266202cc85d03d1013619d8bee808b02ec00480d2808706a429582d108ea09aa00dc15903be02ba004c0010086002400d803d809a08d200dc001018a032c00d8477008600240d9800f0615006e0218009034e033402181ad022e016406680090036170c61185a70f5a314c0db401b8086002402c80c5019a0c5c0c581a700360b2c0b6401b8772051442781908013016402180cb019a003c000800900360c5c01e82b9009a01140cc81c10996041c12b83b5077a10ec074802f0e020a9446e81fb0d1e04a40ad40458002010c01e804d019a032c0628059003601140d6403d833a)))) (q (q (ReplayFast.packedGroup 6 0xfc3ba85950e4e11bc004827f0002169c24d8bc30ef215ac10f813306760064090801f00f602bc04080930736147c2718220803f00fc2378014803300fc2378155002b0a2c300804a8027010c5ee4011810a0cfc00080cf018e12041488037180e045c1aa806e800300440128011058e0002008c087067e008c0088009002a0eb4148801301e50056043833f004600443998015052200dc020808f03f5005600a808706860cfc004807d02de006200ac2d3010d0046039807d010e025c0048679067e02540c587f7013602541f4818b057205bc3998011002a092c00f830103fe2ad401989de803f08041018107000a2a84553801f146500461f482b9000e004404e824b0092093204ec733002b00540df409b810e002433c807d012a220c1a180b8809301245498a9b003e2a52024c69f0091025e16680878e66021c016829d008a07ea019c1cb00662aea048c00b036d021e03b800900fa1ccc3668097010e024204bc7330eae097c5b8800f0ecd02460b78291105a09b42d3877909820c02047c2a71845021e14885a709b501f603e8085800200a203ec00d0e21007e00f8bcc804b0b1c014401f8c5a1734012801e80ef003c02d40678e3a069c394405b857200a2006c16f006a016c03e81b7001201dc1cb806705220cec122846702de01a400680bb029e06fc11c8733022e033c23b802280fb0a44004838280b72f0c2b4806702de0d0c14887fd0ce6136c02d8207019e031c30d82cb00f30b1c223406782de09d40338077072e008a03bc33f0ee901be10a802280cf018c02d816f01461ea410a406382de017e11a803480b7016c02f800d029d017e0b7819904e9016e0b7806880af063413a4055827200c41d440518b4e0de2027c4e70069012608a8b088087032c0cb401380260412020c013013500fe0098776807b004c3e2403b802603fa01cc01301d9000e00980028057004c0154037802607aa01ac01301c100a600980d08047004c03c40158abe11c2009c5a900260d0c0118757002a00a434180090d9e1dd45ff87110d9e1d5c5b88bed0a0e05943bd40298eae17c43ab801305e6005406f8133106601f4423808f0246200404280090c3200f45e381ab01221f2a011c7570026005406f8133004617c403e880502460d0c19d8847106e085c400402380260d0c4e040138026037c00a80eb046a0964004802300520bc424c8113013a028425081b510ee0fdc079868305a205ca014c0df0ec23054039849d0eb2127c0d589610bd1008e06f8013182a005407582590ec2008c3ac8073035625840b887108047027c379401585fa0002009c49f182a00dc17b82f3006a004c01c84a10082008c01f80430356002400a8029070a030c01d8344802b01cc00a4043893a0aec03984f70de6004c0dc8511010e063434581f10cae18f2020c03705e61d8201fc03705e608d201cc2e9006f01cc5c3849d006a062c388403580e612740a7816f0a22037a014c8c706a6050a00cc471070a063c1404011961e2a64592888114ad003607c816f021d001e00389f5005a001c33189f4800f001c500800d07420372006c00d14060c9c4fe400d800e2804024800714020374008800d074227f2006c00d000e28041ed80dd064227ec0698337197100464e180071402037402f81f313fa09bc002400d800e28041ed80dd0b4a046411d800d03e600e44fe804f064212bc4fd400d81820032003c293005200444fe89d3000e0c9c00c402993a600140bf8029002227f41498327064201a450189fb006a002c13080bd0de607745bd82a2802309e400889f91386274c01f880a80230a4c0088067087a20d4282857f00161bcc01b8004807f179c33585eb0b96178c31784410606270c4e9803f074201da00cc2931386274c0098a030016202c44089ff0eee178c15c80e50de618bc00c8341012d00de14989c30306015a01ac0350016280c4fa832704f227f201ac9e1002627d44ff89d3004e01a40b78185111a00144f185e30bce109c2d8866b00c627f41d0824100f20ae416382e5006a27da00cc2e505d20b5c4fc401193ea270c4f1817b0022280c00583cb0032171c312866910c2039c43883750de601044fe85f9024e0e8401b89f88033004450189c313c601440bd8b7d003101060088a0313c6270c0bd80510033035c11785b713de210c00240119386278c22089d3000e0104009818d017d001e4fa89c303020044243800707fa002c5018019023e278a020c8390cae2df433484c5107500660cc81eb000a169c16786ea800f121c0c0813313ea00941e589ff00320a5415186250c5a18a40f88b7d0b621734335804313c606644b0810b03d627dc00284e7040a05a450189ef017625045ba823902ba086402080a5000e01bc304404181ee03ec13689fd10aa27e402081168087060441c816710c202340cb811d0399006611f82b90de60e9449780b513f1004622089c3060627d44e9801113c600941e58961000a00642258449129e14e41d58a03001627fc379829f054613fc368401993ea19b433785df0bda076c1e486f30016280a008c025079601445ca80b7026219a407b81f116fa20e406b8679031a08bc00c8142801f0cfc000c0010e66003c19c800106820e8c15080110086016c61185fd1786141c02a86671062089c00581f70a49015615a80550782) (ReplayFast.packedGroup 4 0x1a005c001002e002c0188561019e045c01f805106f200ac0128035067a01640f7815704260a140d081e2807f0b4c00b402580a20de401a8517053606840cc809902820092019c0dd043e058c0194017801a000400b8207006a139c06e80110abe1c7400485a701de017c3bc82c7097e0a0200bc001040e005a019c05d0ead005e0848031002200cc00880310ac2002408b80d9034e1d5c01f80170b2e157c03b807f123e1b34029828c80670ae4026801b05b6044443b4031806e09d40098234804b077c0c5402380c6016c387401f834e1c9a00cc18d00a900360068062802b157c26a85b701c5004e004816f067e0ae4393803f05221dd42ca8019002a055436e86c7024a169c3bc80130d9211c406a401389ca0494237808d0b2a09fc28f822300ca09ec14c80db0b9e17fc20183ff0c26029c00980a8802b0cfc14880190eea1c9c2d387790112002400a8121007e11bc0b782b9011a007c1b98c630bae16ec18a85350c9a110c0368031008e2f1c2de85f70329007e01f808d0242165423782b904fe1d2c2728137026a007c3268653178e183c04584690cee065406280a70152323c20180c8803f00fc238839c802b048401f846f002a00fc2ca846f04fe01ec057808309ca0e643268bc70446022c0c980810a3a053447c80608033)) (q (ReplayFast.packedGroup 3 0x400281cb020d001e1668001006e0634004816f05722a6c0038a93030a009c53c81c901662a52003c001153200dc00382b9110628c453b801d003200da000c00f001607c4000400b802e002c04840178012005c01a804f00d203d4148801108e2000c538401780121ccc0678017101e0fa40b7801100e6062c1658901005e01dc03a80050d3e1b3c4e380fb142d005e00581b6801f003c06e400b802e01140054017801605840058017006a139c1668022802f005c273800b059a00a200bc00f040e002c0168757006e05bc34b81c501ba062c44180710076055c0ac8637007201dc004802f0ef200cc03a8005086e) (q (ReplayFast.packedGroup 2 0x401e40038002000a004c0010069001e000824e800b1c5c000c08505a60004002801e80030d0c04a8000800b0634009400180120cfc00382b90eae00dc25d87330ac20b341f48011019e031c00d8877005e0004144800500d6002c01080150e99002e36d80b10e8e0dc407e4005806e006c44180788003) (ReplayFast.packedGroup 1 0x909ce00340048291000e001401c81250012002c00080670ef212fc1b7800301d1000600080568017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18933 : (runProg 6 (evenMask 217) (s18933,get4 s18933 0) p18933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h74 h76 h82 h84 h88 h94 h102 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u74 Z595 74) 76) 108)
  have u80 := (R u108 (R u76 (R u74 Z604 74) 76) 108)
  have u68 := (R u108 (R u76 (R u74 Z606 74) 76) 108)
  have u92 := (R u108 (R u76 (R u74 Z607 74) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u42 := (R (R (R (R (R Z5278 u20 20) u38 38) u84 84) u102 102) u106 106)
  have good : Claims4 f s18933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5597,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1301,(R (R Z6827 u68 68) u92 92),Z1301,Z1301⟩,Z2653,Z3542⟩,⟨⟨Z290,(R Z6026 u68 68),Z290,Z290⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7198 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2850 127),Z3849⟩,⟨⟨(R u74 Z702 74),Z6280,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u104 Z2075 104),(R (R Z7639 u92 92) u94 94),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3080,(R (R Z5159 u38 38) u102 102)⟩,⟨⟨Z1095,Z6562,Z1095,Z1095⟩,(R Z2397 u106 106),(R u127 Z3260 127),(R (R Z5307 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5724 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1393 u75 75),(R Z6855 u68 68),(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R Z2699 u84 84),Z3619⟩,⟨⟨(R u79 Z344 79),Z6070,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1770,(R (R Z7240 u82 82) u94 94),Z1770,Z1770⟩,(R u104 (R u88 Z2905 88) 104),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u15 Z762 15),Z6348,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2141 42),(R Z7683 u92 92),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u63 Z3137 63),(R (R Z5210 u20 20) u84 84)⟩,⟨⟨(R u88 Z1162 88),Z6628,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u108 (R u104 Z2491 104) 108),(R u127 Z3294 127),(R (R Z5343 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5809 u38 38) u102 102),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1494 u94 94),(R Z6920 u92 92),(R Z1494 u94 94),(R Z1494 u94 94)⟩,Z2753,Z3716⟩,⟨⟨(R u65 Z450 65),(R (R Z6188 u82 82) u92 92),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1834,(R Z7287 u82 82),Z1834,Z1834⟩,Z2978,(R (R Z4872 u38 38) u102 102)⟩,⟨⟨Z962,(R (R Z6450 u92 92) u94 94),Z962,Z962⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7722 u94 94),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3196,(R (R Z5236 u20 20) u84 84)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6716 u68 68),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u49 Z2542 49),Z3353,(R (R Z5385 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5982 u68 68) u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1513,(R Z6990 u94 94),Z1513,Z1513⟩,Z2801,Z3774⟩,⟨⟨(R u15 Z634 15),(R Z6230 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7458,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R Z3017 u106 106),Z5075⟩,⟨⟨Z1063,(R Z6512 u94 94),Z1063,Z1063⟩,⟨Z2345,Z7794,Z2345,Z2345⟩,(R Z3229 u94 94),(R (R (R (R Z5268 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1265,(R (R Z6767 u68 68) u92 92),Z1265,Z1265⟩,(R Z2593 u82 82),Z3465,(R (R Z5533 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5653,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R Z6831 u68 68) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,(R Z2669 u20 20),Z3559⟩,⟨⟨(R Z297 u102 102),Z6038,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1619,(R (R Z7216 u82 82) u94 94),Z1619,Z1619⟩,Z2870,Z3864⟩,⟨⟨(R u15 Z726 15),Z6290,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z7643 u92 92),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R Z3097 u44 44),(R (R Z5195 u20 20) u84 84)⟩,⟨⟨(R u88 Z1118 88),Z6580,(R u88 Z1118 88),(R u88 Z1118 88)⟩,(R u63 (R u15 Z2417 15) 63),(R u63 Z3266 63),Z5313⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5757 u38 38) u102 102),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1407,(R Z6880 u68 68),Z1407,Z1407⟩,(R u49 Z2718 49),Z3635⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6090,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1809,(R (R Z7247 u82 82) u94 94),Z1809,Z1809⟩,(R u49 Z2932 49),(R (R Z4771 u20 20) u84 84)⟩,⟨⟨(R (R Z885 u17 17) u20 20),(R Z6408 u94 94),(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨Z2189,(R Z7687 u92 92),Z2189,Z2189⟩,(R u127 Z3153 127),(R (R Z5221 u20 20) u84 84)⟩,⟨⟨(R u88 Z1211 88),Z6666,(R u88 Z1211 88),(R u88 Z1211 88)⟩,(R u49 Z2511 49),(R u127 Z3299 127),Z5359⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5813 u38 38) u102 102),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1501,Z6936,Z1501,Z1501⟩,(R Z2776 u38 38),Z3735⟩,⟨⟨(R u74 Z491 74),(R Z6196 u82 82),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u104 Z1850 104),(R Z7292 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2992,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6460 u92 92),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2300,(R Z7730 u94 94),Z2300,Z2300⟩,Z3201,(R (R Z5245 u20 20) u84 84)⟩,⟨⟨Z1239,(R Z6722 u68 68),Z1239,Z1239⟩,(R u49 Z2546 49),Z3375,(R (R Z5389 u38 38) u102 102)⟩⟩,⟨⟨⟨Z244,(R Z5990 u68 68),Z244,Z244⟩,⟨Z1517,Z6999,Z1517,Z1517⟩,(R Z2805 u102 102),Z3810⟩,⟨⟨(R u79 Z648 79),Z6244,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z2004 104),(R Z7568 u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u63 Z3037 63),Z5087⟩,⟨⟨(R Z1072 u81 81),(R Z6528 u94 94),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2351,Z7841,Z2351,Z2351⟩,(R u127 Z3248 127),(R (R Z5274 u20 20) u84 84)⟩,⟨⟨(R Z1283 u81 81),(R Z6784 u68 68),(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u49 Z2610 49),Z3493,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5662,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1345,(R (R Z6837 u68 68) u94 94),Z1345,Z1345⟩,Z2681,Z3591⟩,⟨⟨(R u15 Z320 15),(R Z6054 u92 92),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z7227 u82 82) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,Z2886,Z3875⟩,⟨⟨(R u15 Z741 15),(R Z6308 u94 94),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u42 Z2084 42),(R Z7650 u92 92),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3108,(R (R (R (R Z5199 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1142,Z6596,Z1142,Z1142⟩,(R u127 (R u79 Z2443 79) 127),(R u63 Z3270 63),Z5329⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5791 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1452,(R (R Z6905 u82 82) u92 92),Z1452,Z1452⟩,(R u113 Z2732 113),Z3644⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z6100,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1813 u97 97),(R Z7254 u82 82),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2947 113),(R (R Z4778 u20 20) u84 84)⟩,⟨⟨(R Z889 u17 17),Z6426,(R Z889 u17 17),(R Z889 u17 17)⟩,⟨(R u108 Z2218 108),(R Z7695 u94 94),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3164 127),(R (R Z5225 u20 20) u84 84)⟩,⟨⟨(R u88 Z1222 88),Z6696,(R u88 Z1222 88),(R u88 Z1222 88)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3318,Z5368⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5956 u68 68),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1505,Z6944,Z1505,Z1505⟩,Z2781,Z3760⟩,⟨⟨(R u74 Z502 74),(R Z6204 u82 82),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u108 Z1858 108),(R Z7424 u92 92),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z3004,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R Z1044 u17 17),(R Z6488 u92 92),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2328,Z7739,Z2328,Z2328⟩,Z3214,(R (R Z5254 u20 20) u84 84)⟩,⟨⟨Z1251,(R (R Z6751 u68 68) u82 82),Z1251,Z1251⟩,(R u49 Z2550 49),Z3395,(R (R Z5512 u38 38) u102 102)⟩⟩,⟨⟨⟨Z268,(R Z5998 u68 68),Z268,Z268⟩,⟨Z1521,Z7032,Z1521,Z1521⟩,(R u63 Z2826 63),Z3823⟩,⟨⟨(R u79 Z659 79),Z6254,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2029,(R Z7578 u94 94),Z2029,Z2029⟩,(R u127 Z3051 127),Z5114⟩,⟨⟨Z1081,Z6538,Z1081,Z1081⟩,(R u42 Z2361 42),(R u127 Z3252 127),(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1288,(R (R Z6807 u68 68) u94 94),Z1288,Z1288⟩,(R u113 Z2632 113),Z3501,(R (R Z5556 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5708 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1382,(R Z6846 u68 68),Z1382,Z1382⟩,(R Z2695 u84 84),Z3614⟩,⟨⟨(R u79 Z335 79),Z6062,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R Z7235 u82 82) u92 92),(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,(R u88 Z2898 88),Z3881⟩,⟨⟨(R u79 Z754 79),Z6336,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7674 u92 92),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R Z3119 u92 92),(R (R Z5205 u20 20) u84 84)⟩,⟨⟨(R u88 Z1156 88),Z6616,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R Z2476 u40 40) u44 44),(R u63 Z3274 63),Z5337⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5804 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1490,(R Z6913 u82 82),Z1490,Z1490⟩,(R u113 Z2743 113),Z3668⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6176 u82 82),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1818,(R Z7263 u82 82),Z1818,Z1818⟩,(R u113 Z2956 113),(R (R Z4783 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z6438,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7704 u94 94),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3177,(R (R Z5231 u20 20) u84 84)⟩,⟨⟨(R u88 (R Z1229 u84 84) 88),Z6706,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,(R u113 Z2530 113),Z3325,Z5378⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5968 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1509,(R Z6980 u92 92),Z1509,Z1509⟩,Z2792,Z3765⟩,⟨⟨Z618,(R Z6222 u82 82),Z618,Z618⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7442 u94 94),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z3013,(R (R Z5070 u20 20) u84 84)⟩,⟨⟨Z1052,(R Z6498 u94 94),Z1052,Z1052⟩,⟨Z2340,Z7766,Z2340,Z2340⟩,(R Z3225 u94 94),(R (R Z5264 u20 20) u84 84)⟩,⟨⟨(R Z1259 u17 17),(R (R Z6755 u68 68) u82 82),(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u113 Z2570 113),Z3455,(R (R Z5523 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z6016 u68 68),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7190 u82 82) u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2841 127),Z3830⟩,⟨⟨Z685,Z6262,Z685,Z685⟩,⟨(R u104 Z2065 104),(R Z7587 u94 94),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u127 Z3062 127),Z5138⟩,⟨⟨Z1085,Z6554,Z1085,Z1085⟩,Z2384,(R u127 Z3256 127),(R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1293,(R (R Z6821 u68 68) u92 92),Z1293,Z1293⟩,(R u113 Z2636 113),Z3525,Z5573⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5604,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1303,(R (R Z6828 u68 68) u92 92),Z1303,Z1303⟩,Z2658,Z3543⟩,⟨⟨Z294,(R Z6028 u68 68),Z294,Z294⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7199 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2852 127),Z3854⟩,⟨⟨(R u74 Z704 74),Z6282,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u104 Z2076 104),(R (R Z7640 u92 92) u94 94),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3086,(R (R Z5160 u38 38) u102 102)⟩,⟨⟨Z1096,Z6564,Z1096,Z1096⟩,(R (R Z2399 u102 102) u106 106),(R u127 Z3261 127),(R (R Z5308 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5748,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1395,(R Z6870 u68 68),Z1395,Z1395⟩,Z2700,Z3620⟩,⟨⟨(R u79 Z346 79),Z6078,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1788 u33 33),(R (R Z7244 u82 82) u94 94),(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2912,(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R u15 Z766 15),(R Z6402 u92 92),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2142 42),(R Z7684 u92 92),(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u63 Z3140 63),(R (R Z5211 u20 20) u84 84)⟩,⟨⟨Z1168,Z6660,Z1168,Z1168⟩,(R u108 (R u104 Z2497 104) 108),(R u127 Z3295 127),Z5352⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5810 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1495 u94 94),(R Z6921 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2755,Z3718⟩,⟨⟨(R u65 Z452 65),(R (R Z6190 u82 82) u94 94),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u104 Z1845 104),(R Z7289 u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u42 Z2981 42),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z6452 u92 92) u94 94),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z7727 u94 94),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3197,(R (R Z5237 u20 20) u84 84)⟩,⟨⟨(R u88 (R Z1234 u84 84) 88),(R (R Z6719 u68 68) u92 92),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,(R u49 Z2543 49),Z3357,(R (R Z5386 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5984 u68 68) u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1514,(R Z6991 u94 94),Z1514,Z1514⟩,(R Z2802 u102 102),Z3794⟩,⟨⟨(R u79 Z645 79),(R Z6232 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1923 u97 97),Z7459,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u63 Z3024 63),Z5076⟩,⟨⟨Z1064,(R Z6520 u94 94),Z1064,Z1064⟩,⟨Z2347,Z7795,Z2347,Z2347⟩,(R u63 Z3232 63),(R (R Z5269 u20 20) u84 84)⟩,⟨⟨Z1267,(R (R Z6781 u68 68) u92 92),Z1267,Z1267⟩,Z2594,Z3488,Z5536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5654 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1341,(R (R Z6833 u68 68) u94 94),Z1341,Z1341⟩,(R Z2670 u20 20),Z3575⟩,⟨⟨(R Z299 u102 102),Z6040,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1629,(R Z7217 u82 82),Z1629,Z1629⟩,(R Z2880 u40 40),Z3866⟩,⟨⟨(R u15 Z727 15),Z6292,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7646 u92 92),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z3099,(R (R Z5196 u20 20) u84 84)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z6588,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,(R u63 (R u15 Z2420 15) 63),(R u63 Z3267 63),Z5314⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5759 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1416 u20 20),(R Z6881 u68 68),(R Z1416 u20 20),(R Z1416 u20 20)⟩,(R u49 Z2719 49),Z3639⟩,⟨⟨(R u88 Z382 88),Z6092,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1810,(R Z7248 u82 82),Z1810,Z1810⟩,(R u113 Z2940 113),(R (R Z4772 u20 20) u84 84)⟩,⟨⟨(R (R Z886 u17 17) u20 20),Z6410,(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨(R Z2212 u44 44),(R Z7688 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3154 127),(R (R Z5222 u20 20) u84 84)⟩,⟨⟨(R u88 Z1212 88),Z6668,(R u88 Z1212 88),(R u88 Z1212 88)⟩,(R u49 Z2514 49),(R u127 Z3300 127),Z5362⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5816 u38 38) u102 102),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1502,Z6937,Z1502,Z1502⟩,(R Z2777 u38 38),Z3756⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z6198 u82 82),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R u108 Z1852 108),(R (R Z7332 u92 92) u94 94),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2995,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R Z969 u81 81),(R Z6464 u92 92),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2312,(R Z7731 u94 94),Z2312,Z2312⟩,Z3208,(R (R Z5246 u20 20) u84 84)⟩,⟨⟨Z1242,(R Z6728 u68 68),Z1242,Z1242⟩,(R u49 Z2547 49),Z3378,(R (R Z5477 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,(R Z5992 u68 68),Z247,Z247⟩,⟨Z1518,Z7006,Z1518,Z1518⟩,Z2806,Z3813⟩,⟨⟨(R u79 Z656 79),(R Z6246 u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z2007 104),(R Z7572 u92 92),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3045 127),Z5103⟩,⟨⟨(R Z1074 u81 81),(R Z6532 u94 94),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u42 Z2355 42),Z7849,(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u127 Z3249 127),(R (R Z5275 u20 20) u84 84)⟩,⟨⟨(R Z1285 u81 81),(R Z6790 u68 68),(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u113 Z2621 113),Z3495,(R (R Z5542 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5663 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1349,(R (R Z6838 u68 68) u94 94),Z1349,Z1349⟩,Z2684,Z3596⟩,⟨⟨(R u79 Z328 79),(R Z6056 u92 92),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1712,(R (R Z7228 u82 82) u92 92),Z1712,Z1712⟩,(R u88 Z2889 88),Z3878⟩,⟨⟨(R u79 Z748 79),Z6310,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u42 Z2086 42),(R Z7651 u92 92),(R u42 Z2086 42),(R u42 Z2086 42)⟩,(R u108 Z3109 108),(R (R Z5202 u20 20) u84 84)⟩,⟨⟨(R Z1151 u24 24),Z6598,(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u127 (R u79 Z2446 79) 127),(R u63 Z3271 63),(R (R Z5331 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5792 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1454,(R (R Z6906 u82 82) u94 94),Z1454,Z1454⟩,(R u113 Z2733 113),Z3649⟩,⟨⟨Z406,(R Z6170 u82 82),Z406,Z406⟩,⟨(R Z1814 u97 97),(R Z7255 u82 82),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2952 113),(R (R Z4779 u20 20) u84 84)⟩,⟨⟨Z917,Z6428,Z917,Z917⟩,⟨(R u108 Z2223 108),(R Z7696 u94 94),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3165 127),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u88 Z1223 88),Z6700,(R u88 Z1223 88),(R u88 Z1223 88)⟩,(R u113 Z2525 113),Z3319,Z5369⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5962 u68 68) u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1506,(R (R Z6971 u92 92) u94 94),Z1506,Z1506⟩,Z2783,Z3761⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R Z6210 u82 82),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z7432 u92 92),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,Z3006,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R Z1046 u17 17),(R Z6492 u92 92),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2329,Z7740,Z2329,Z2329⟩,Z3217,(R (R Z5255 u20 20) u84 84)⟩,⟨⟨Z1254,(R (R (R Z6752 u68 68) u82 82) u92 92),Z1254,Z1254⟩,(R u49 Z2551 49),Z3397,Z5517⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z6000 u68 68),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1522,Z7034,Z1522,Z1522⟩,(R u127 Z2834 127),Z3826⟩,⟨⟨(R u79 Z660 79),Z6256,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z2062 104),(R Z7579 u94 94),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u127 Z3056 127),Z5115⟩,⟨⟨Z1082,Z6540,Z1082,Z1082⟩,Z2364,(R u127 Z3253 127),(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1289,(R (R (R Z6818 u68 68) u92 92) u94 94),Z1289,Z1289⟩,(R u113 Z2633 113),Z3517,(R (R Z5557 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5720 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z6847 u68 68),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,(R Z2696 u84 84),Z3615⟩,⟨⟨(R u79 Z340 79),Z6064,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7236 u82 82) u92 92),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u88 Z2900 88),Z3884⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z6338,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7675 u92 92),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3124,(R (R Z5206 u20 20) u84 84)⟩,⟨⟨(R u88 Z1158 88),Z6618,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R Z2477 u44 44),(R u127 Z3291 127),Z5339⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5806 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1491,(R Z6914 u82 82),Z1491,Z1491⟩,(R u113 Z2744 113),Z3670⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z6182 u82 82),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1821,(R Z7264 u82 82),Z1821,Z1821⟩,(R u113 Z2958 113),(R (R Z4790 u38 38) u102 102)⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6442,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z7709 u94 94),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3190,(R (R Z5232 u20 20) u84 84)⟩,⟨⟨(R u88 (R Z1230 u84 84) 88),Z6708,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,(R u113 Z2531 113),Z3326,Z5380⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5970 u68 68),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1510,(R Z6982 u94 94),Z1510,Z1510⟩,Z2794,Z3767⟩,⟨⟨(R u15 Z621 15),(R Z6224 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7444,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R Z3014 u106 106),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z1053,(R Z6500 u94 94),Z1053,Z1053⟩,⟨Z2341,Z7767,Z2341,Z2341⟩,(R Z3226 u94 94),(R (R Z5265 u20 20) u84 84)⟩,⟨⟨(R Z1260 u17 17),(R (R Z6761 u68 68) u82 82),(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u113 Z2572 113),Z3456,Z5528⟩⟩,⟨⟨⟨Z281,(R Z6018 u68 68),Z281,Z281⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7191 u82 82) u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2846 127),Z3831⟩,⟨⟨Z691,Z6270,Z691,Z691⟩,⟨(R u104 Z2066 104),(R (R Z7633 u92 92) u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u127 Z3063 127),(R (R Z5139 u38 38) u102 102)⟩,⟨⟨Z1086,Z6556,Z1086,Z1086⟩,Z2390,(R u127 Z3257 127),(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1295,(R (R Z6823 u68 68) u92 92),Z1295,Z1295⟩,Z2645,Z3536,Z5577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5621 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1306,(R (R Z6829 u68 68) u94 94),Z1306,Z1306⟩,Z2664,Z3553⟩,⟨⟨(R Z295 u102 102),(R Z6034 u82 82),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7200 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2855,Z3860⟩,⟨⟨(R u74 Z715 74),Z6286,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z7641 u92 92) u94 94),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,Z3089,(R (R Z5161 u38 38) u102 102)⟩,⟨⟨(R u88 Z1105 88),Z6566,(R u88 Z1105 88),(R u88 Z1105 88)⟩,(R (R Z2400 u102 102) u106 106),(R u127 Z3263 127),(R (R Z5309 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5755 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1398,(R Z6873 u68 68),Z1398,Z1398⟩,(R u49 Z2706 49),Z3632⟩,⟨⟨Z353,Z6080,Z353,Z353⟩,⟨(R Z1789 u33 33),(R (R Z7245 u82 82) u94 94),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2920 49),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨(R u15 Z767 15),(R Z6404 u92 92),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2144 42),(R Z7685 u92 92),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u127 Z3151 127),(R (R Z5212 u20 20) u84 84)⟩,⟨⟨Z1181,Z6662,Z1181,Z1181⟩,(R u49 Z2509 49),(R u127 Z3296 127),(R (R Z5354 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5811 u38 38) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1496 u94 94),(R Z6934 u92 92),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2768,Z3719⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R Z6192 u82 82) u94 94),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u108 Z1846 108),(R Z7290 u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u42 Z2984 42),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6454 u92 92),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z7728 u94 94),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3198,(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1235,(R (R Z6720 u68 68) u94 94),Z1235,Z1235⟩,(R u49 Z2544 49),Z3359,(R (R Z5387 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5986 u68 68) u94 94),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1515,Z6992,Z1515,Z1515⟩,(R Z2803 u102 102),Z3799⟩,⟨⟨(R u79 Z646 79),Z6234,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1977,Z7486,Z1977,Z1977⟩,(R u63 Z3025 63),Z5077⟩,⟨⟨(R Z1070 u81 81),(R Z6522 u94 94),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2348,Z7812,Z2348,Z2348⟩,(R u63 Z3238 63),(R (R Z5271 u20 20) u84 84)⟩,⟨⟨Z1274,(R (R Z6782 u68 68) u94 94),Z1274,Z1274⟩,(R u49 Z2597 49),Z3489,Z5537⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5658,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1343,(R (R Z6835 u68 68) u94 94),Z1343,Z1343⟩,(R Z2671 u20 20),Z3585⟩,⟨⟨(R u15 Z308 15),Z6042,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1630 u24 24),(R Z7224 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2883 u24 24) u40 40),Z3868⟩,⟨⟨(R u15 Z732 15),Z6298,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2081 104),(R Z7648 u92 92),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u108 Z3100 108),(R (R Z5197 u20 20) u84 84)⟩,⟨⟨Z1129,Z6590,Z1129,Z1129⟩,(R u63 (R u15 Z2421 15) 63),(R u63 Z3268 63),Z5316⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5760 u38 38) u102 102),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z6882 u68 68),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,(R u113 Z2727 113),Z3641⟩,⟨⟨(R u104 Z383 104),Z6094,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1811,(R Z7251 u82 82),Z1811,Z1811⟩,(R u113 Z2943 113),(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R (R Z887 u17 17) u20 20),Z6412,(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨(R Z2214 u44 44),(R Z7693 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3162 127),(R (R Z5223 u20 20) u84 84)⟩,⟨⟨(R u88 Z1216 88),Z6672,(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u49 Z2515 49),Z3316,Z5363⟩⟩,⟨⟨⟨Z194,Z5891,Z194,Z194⟩,⟨Z1503,Z6942,Z1503,Z1503⟩,(R Z2778 u38 38),Z3758⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R Z6200 u82 82),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z7342 u92 92),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,Z2998,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z6472 u92 92),Z1023,Z1023⟩,⟨Z2318,(R Z7732 u94 94),Z2318,Z2318⟩,Z3209,(R (R Z5247 u20 20) u84 84)⟩,⟨⟨Z1247,(R Z6729 u68 68),Z1247,Z1247⟩,(R u49 Z2548 49),Z3380,Z5509⟩⟩,⟨⟨⟨Z258,(R Z5994 u68 68),Z258,Z258⟩,⟨Z1519,Z7007,Z1519,Z1519⟩,(R u63 Z2814 63),Z3816⟩,⟨⟨(R u79 Z657 79),(R Z6248 u92 92),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2009 104),(R Z7574 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3049 127),Z5104⟩,⟨⟨(R Z1075 u81 81),Z6534,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2358,Z7850,Z2358,Z2358⟩,(R u127 Z3250 127),(R (R Z5276 u20 20) u84 84)⟩,⟨⟨(R Z1286 u81 81),(R Z6791 u68 68),(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u113 Z2623 113),Z3496,(R (R Z5554 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5676 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1350,(R Z6842 u68 68),Z1350,Z1350⟩,Z2687,Z3602⟩,⟨⟨(R u79 Z331 79),(R Z6058 u94 94),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R Z7230 u82 82) u92 92),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R u88 Z2892 88),Z3879⟩,⟨⟨(R u79 Z749 79),Z6312,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u42 Z2089 42),(R Z7656 u92 92),(R u42 Z2089 42),(R u42 Z2089 42)⟩,(R u108 Z3111 108),(R (R Z5203 u20 20) u84 84)⟩,⟨⟨(R Z1153 u24 24),Z6600,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u127 (R u79 Z2447 79) 127),(R u63 Z3272 63),Z5332⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5802 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1470,(R Z6907 u82 82),Z1470,Z1470⟩,(R u113 Z2738 113),Z3651⟩,⟨⟨(R u1 Z424 1),(R Z6172 u82 82),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1815 u97 97),(R Z7256 u82 82),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2953 113),(R (R Z4780 u20 20) u84 84)⟩,⟨⟨Z934,Z6434,Z934,Z934⟩,⟨(R Z2241 u75 75),(R Z7701 u94 94),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u127 Z3166 127),(R (R Z5229 u20 20) u84 84)⟩,⟨⟨(R u88 Z1224 88),Z6702,(R u88 Z1224 88),(R u88 Z1224 88)⟩,(R u113 Z2526 113),Z3320,Z5372⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5964 u68 68) u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1507,(R Z6972 u92 92),Z1507,Z1507⟩,Z2788,Z3762⟩,⟨⟨(R u15 Z524 15),(R Z6212 u82 82),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1871,(R Z7440 u94 94),Z1871,Z1871⟩,Z3009,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R Z1048 u17 17),(R Z6494 u94 94),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2330,Z7756,Z2330,Z2330⟩,Z3220,(R (R Z5258 u20 20) u84 84)⟩,⟨⟨(R Z1256 u17 17),(R (R (R Z6753 u68 68) u82 82) u94 94),(R Z1256 u17 17),(R Z1256 u17 17)⟩,(R u113 Z2568 113),Z3451,Z5521⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z6006 u68 68),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1525,Z7036,Z1525,Z1525⟩,(R u127 Z2837 127),Z3828⟩,⟨⟨Z669,Z6258,Z669,Z669⟩,⟨(R u104 Z2063 104),(R Z7584 u94 94),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u127 Z3057 127),Z5128⟩,⟨⟨Z1083,Z6546,Z1083,Z1083⟩,(R u42 Z2367 42),(R u127 Z3254 127),(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1290,(R (R Z6819 u68 68) u92 92),Z1290,Z1290⟩,(R u113 Z2634 113),Z3521,(R (R Z5558 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5721 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z6852 u68 68),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,(R Z2697 u84 84),Z3616⟩,⟨⟨(R u79 Z341 79),Z6066,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z7237 u82 82) u92 92),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u104 (R u88 Z2901 88) 104),Z3885⟩,⟨⟨(R u15 Z760 15),Z6340,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7677 u92 92),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u63 Z3127 63),(R (R Z5207 u20 20) u84 84)⟩,⟨⟨(R u88 Z1159 88),Z6620,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R Z2478 u40 40),(R u127 Z3292 127),Z5341⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z5807 u38 38) u102 102),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1492,(R Z6915 u82 82),Z1492,Z1492⟩,(R u113 Z2745 113),Z3683⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6184 u82 82),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1822,(R Z7279 u82 82),Z1822,Z1822⟩,Z2965,(R (R Z4817 u38 38) u102 102)⟩,⟨⟨Z960,Z6444,Z960,Z960⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7719 u94 94),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3194,(R (R Z5234 u20 20) u84 84)⟩,⟨⟨(R u88 (R Z1231 u84 84) 88),Z6712,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,(R u113 Z2534 113),Z3351,(R (R Z5382 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5978 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1511,(R Z6988 u94 94),Z1511,Z1511⟩,Z2797,Z3769⟩,⟨⟨(R u15 Z622 15),(R Z6226 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z7450,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z3015 u106 106),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z1057,(R Z6504 u94 94),Z1057,Z1057⟩,⟨Z2342,Z7791,Z2342,Z2342⟩,(R Z3227 u94 94),(R (R Z5266 u20 20) u84 84)⟩,⟨⟨Z1262,(R (R Z6762 u68 68) u82 82),Z1262,Z1262⟩,(R u113 Z2573 113),Z3458,Z5531⟩⟩,⟨⟨⟨Z284,(R Z6022 u68 68),Z284,Z284⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7192 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2847 127),Z3832⟩,⟨⟨(R Z693 u10 10),Z6272,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u104 Z2073 104),(R (R Z7634 u92 92) u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3068,Z5147⟩,⟨⟨Z1093,Z6558,Z1093,Z1093⟩,(R (R Z2395 u102 102) u106 106),(R u127 Z3258 127),(R (R Z5299 u20 20) u84 84)⟩,⟨⟨Z1297,(R (R Z6825 u68 68) u92 92),Z1297,Z1297⟩,Z2647,Z3538,Z5587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5648,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u74 Z1324 74),(R (R Z6830 u68 68) u94 94),(R u74 Z1324 74),(R u74 Z1324 74)⟩,Z2668,Z3557⟩,⟨⟨(R Z296 u102 102),(R Z6036 u82 82),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7215 u82 82) u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2859,Z3861⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z6288,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z7642 u92 92) u94 94),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R Z3094 u44 44),(R (R Z5194 u20 20) u84 84)⟩,⟨⟨(R u88 Z1106 88),Z6568,(R u88 Z1106 88),(R u88 Z1106 88)⟩,(R u63 (R u15 Z2411 15) 63),(R u63 Z3265 63),(R (R Z5311 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5756 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1401,(R Z6878 u68 68),Z1401,Z1401⟩,(R u49 Z2707 49),Z3633⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6088,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1798,(R (R Z7246 u82 82) u94 94),Z1798,Z1798⟩,(R u49 Z2921 49),(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R u15 Z768 15),(R Z6406 u94 94),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2153 42),(R Z7686 u92 92),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u127 Z3152 127),(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R u88 Z1210 88),Z6664,(R u88 Z1210 88),(R u88 Z1210 88)⟩,(R u49 Z2510 49),(R u127 Z3297 127),Z5358⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5812 u38 38) u102 102),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1497 u94 94),(R Z6935 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2775,Z3733⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R Z6194 u82 82),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z7291 u82 82),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,Z2987,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6456 u92 92),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2295,(R Z7729 u94 94),Z2295,Z2295⟩,Z3200,(R (R Z5243 u20 20) u84 84)⟩,⟨⟨Z1236,(R Z6721 u68 68),Z1236,Z1236⟩,(R u49 Z2545 49),Z3372,(R (R Z5388 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5988 u68 68) u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1516,Z6998,Z1516,Z1516⟩,(R Z2804 u102 102),Z3800⟩,⟨⟨(R u79 Z647 79),Z6242,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2002 u40 40),(R (R Z7567 u92 92) u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3031 63),(R (R Z5079 u38 38) u102 102)⟩,⟨⟨(R Z1071 u81 81),(R Z6524 u94 94),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u42 Z2349 42),Z7837,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u63 Z3247 63),(R (R Z5273 u20 20) u84 84)⟩,⟨⟨(R Z1282 u81 81),(R Z6783 u68 68),(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u49 Z2598 49),Z3491,Z5538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5659,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1344,(R (R Z6836 u68 68) u94 94),Z1344,Z1344⟩,Z2678,Z3589⟩,⟨⟨(R u15 Z309 15),Z6050,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1631 u24 24),(R Z7226 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R Z2884 u24 24) u40 40),Z3874⟩,⟨⟨(R u15 Z735 15),Z6300,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z7649 u92 92),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u108 Z3105 108),(R (R Z5198 u20 20) u84 84)⟩,⟨⟨Z1141,Z6594,Z1141,Z1141⟩,(R u127 (R u79 Z2437 79) 127),(R u63 Z3269 63),Z5328⟩⟩,⟨⟨⟨Z88,(R (R Z5790 u38 38) u102 102),Z88,Z88⟩,⟨Z1447,(R Z6902 u82 82),Z1447,Z1447⟩,(R u113 Z2731 113),Z3642⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z6098,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1812 u97 97),(R Z7253 u82 82),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2946 113),(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z888 u17 17) u20 20),Z6414,(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨(R u108 Z2217 108),(R Z7694 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3163 127),(R (R Z5224 u20 20) u84 84)⟩,⟨⟨(R u88 Z1218 88),Z6692,(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u49 Z2518 49),Z3317,(R (R Z5364 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5915,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1504,Z6943,Z1504,Z1504⟩,(R Z2779 u38 38),Z3759⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R Z6202 u82 82),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R u104 Z1856 104),(R (R Z7423 u92 92) u94 94),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3002,(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1038,(R Z6480 u92 92),Z1038,Z1038⟩,⟨Z2326,Z7737,Z2326,Z2326⟩,Z3211,(R (R (R (R Z5249 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1248,(R (R Z6749 u68 68) u82 82),Z1248,Z1248⟩,(R u49 Z2549 49),Z3392,Z5510⟩⟩,⟨⟨⟨Z261,(R Z5996 u68 68),Z261,Z261⟩,⟨Z1520,Z7031,Z1520,Z1520⟩,(R u63 Z2815 63),Z3817⟩,⟨⟨(R u79 Z658 79),(R Z6250 u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z2010 104),(R Z7577 u92 92),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3050 127),Z5105⟩,⟨⟨Z1076,Z6536,Z1076,Z1076⟩,⟨(R u42 Z2360 42),Z7852,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u127 Z3251 127),(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R Z1287 u81 81),(R (R Z6806 u68 68) u92 92),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2624 113),Z3498,(R (R Z5555 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5679 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1366,(R Z6844 u68 68),Z1366,Z1366⟩,Z2694,Z3613⟩,⟨⟨(R u79 Z334 79),(R Z6060 u94 94),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R Z7234 u82 82) u92 92),(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,(R u104 (R u88 Z2895 88) 104),Z3880⟩,⟨⟨(R u79 Z750 79),Z6314,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7657 u92 92),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u108 Z3114 108),(R (R Z5204 u20 20) u84 84)⟩,⟨⟨(R Z1154 u24 24),Z6608,(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2454,(R u63 Z3273 63),Z5336⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5803 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1471,(R Z6908 u82 82),Z1471,Z1471⟩,(R u113 Z2739 113),Z3661⟩,⟨⟨(R u1 Z426 1),(R Z6174 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1817 u97 97),(R Z7262 u82 82),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2955 113),(R (R Z4782 u20 20) u84 84)⟩,⟨⟨Z935,Z6436,Z935,Z935⟩,⟨(R u108 Z2274 108),(R Z7702 u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3175,(R (R Z5230 u20 20) u84 84)⟩,⟨⟨(R u88 Z1228 88),Z6704,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u113 Z2527 113),Z3324,(R (R Z5373 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5966 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1508,(R Z6979 u92 92),Z1508,Z1508⟩,Z2790,Z3763⟩,⟨⟨(R u15 Z531 15),(R Z6220 u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7441 u94 94),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R Z3012 u106 106),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨Z1051,(R Z6496 u94 94),Z1051,Z1051⟩,⟨Z2339,Z7763,Z2339,Z2339⟩,Z3224,(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨(R Z1257 u17 17),(R (R Z6754 u68 68) u82 82),(R Z1257 u17 17),(R Z1257 u17 17)⟩,(R u113 Z2569 113),Z3452,Z5522⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6008 u68 68),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1553,(R (R Z7176 u82 82) u92 92),Z1553,Z1553⟩,(R u127 Z2840 127),Z3829⟩,⟨⟨Z671,Z6260,Z671,Z671⟩,⟨(R u104 Z2064 104),(R Z7585 u94 94),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u127 Z3061 127),(R (R Z5129 u38 38) u102 102)⟩,⟨⟨Z1084,Z6548,Z1084,Z1084⟩,Z2377,(R u127 Z3255 127),(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102)⟩,⟨⟨Z1292,(R (R Z6820 u68 68) u92 92),Z1292,Z1292⟩,(R u113 Z2635 113),Z3524,Z5572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5722 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z6854 u68 68),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,(R Z2698 u84 84),Z3618⟩,⟨⟨(R u79 Z343 79),Z6068,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R Z7238 u82 82) u94 94),(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,(R u104 (R u88 Z2904 88) 104),Z3886⟩,⟨⟨(R u15 Z761 15),Z6344,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2135 u97 97),(R Z7682 u92 92),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3128 63),(R (R Z5208 u20 20) u84 84)⟩,⟨⟨(R u88 Z1161 88),Z6624,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R (R Z2479 u40 40) u44 44),(R u127 Z3293 127),Z5342⟩⟩,⟨⟨⟨Z148,(R (R Z5808 u38 38) u102 102),Z148,Z148⟩,⟨Z1493,(R Z6916 u82 82),Z1493,Z1493⟩,Z2750,Z3686⟩,⟨⟨(R u65 Z449 65),(R (R Z6186 u82 82) u92 92),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1828,(R Z7282 u82 82),Z1828,Z1828⟩,(R u42 Z2977 42),(R (R Z4859 u38 38) u102 102)⟩,⟨⟨Z961,Z6446,Z961,Z961⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z7720 u94 94),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3195,(R (R Z5235 u20 20) u84 84)⟩,⟨⟨(R u88 Z1232 88),(R (R Z6714 u68 68) u82 82),(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3352,(R (R Z5384 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5980 u68 68),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1512,(R Z6989 u94 94),Z1512,Z1512⟩,(R Z2800 u102 102),Z3773⟩,⟨⟨(R u15 Z630 15),(R Z6228 u82 82),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7451,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R Z3016 u106 106),Z5074⟩,⟨⟨Z1058,(R Z6510 u94 94),Z1058,Z1058⟩,⟨Z2344,Z7793,Z2344,Z2344⟩,(R Z3228 u94 94),(R (R Z5267 u20 20) u84 84)⟩,⟨⟨Z1264,(R (R Z6763 u68 68) u82 82),Z1264,Z1264⟩,(R u113 Z2575 113),Z3460,Z5532⟩⟩,⟨⟨⟨Z287,(R Z6024 u68 68),Z287,Z287⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7193 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2849 127),Z3847⟩,⟨⟨(R Z694 u10 10),Z6278,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u104 Z2074 104),(R (R Z7637 u92 92) u94 94),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3071,(R (R Z5148 u38 38) u102 102)⟩,⟨⟨Z1094,Z6560,Z1094,Z1094⟩,(R (R Z2396 u102 102) u106 106),(R u127 Z3259 127),(R (R Z5303 u20 20) u84 84)⟩,⟨⟨Z1299,(R (R Z6826 u68 68) u92 92),Z1299,Z1299⟩,Z2652,Z3540,(R (R Z5589 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18933 ok18933)
