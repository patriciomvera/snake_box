import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 846751500763168776) (lf 57349)) (node (lf 1368103) (lf 1008913531129298998) (lf 108856617779248) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 6420223628153316507676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131957033582760) (lf 119861129461846) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 5033385995) (lf 3309923) (lf 891794094777827348) (lf 5033385995)) (node (lf 4093992997) (lf 1008926176385433690) (lf 972880880853516348) (lf 4093992997)) (node (lf 102158438020455122562727954) (lf 1080956277062271016) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 105013292859412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29138736029701) (lf 954870333050617872) (lf 101158828245028) (lf 29138736029701)) (node (lf 29140480991253) (lf 8264925050528321617936) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061472918) (lf 116559910174766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245757) (lf 1044926379995160614) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 963877533915988008) (lf 6936804525309719674918) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 1134986279257047056) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821465) (lf 1135030259721961524) (lf 17248821465) (lf 17248821465)) (node (lf 3440913) (lf 891816086688284732) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597575) (lf 3293509) (lf 765686708007419912) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1135009371618508858) (lf 118754504278064) (lf 8486285992611741450374)) (node (lf 1630403) (lf 783712105122873372) (lf 1630403) (lf 1630403)) (node (lf 7584211051) (lf 8265096221399022469198) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3309941) (lf 828743699860488212) (lf 3154255887)) (node (lf 91277957943849737030778894) (lf 756683904919994384) (lf 9002956972751445442630) (lf 91277957943849737030778894)) (node (lf 51133264076883) (lf 9298023796645367906344) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 972858889748545556) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 107214597963800) (lf 1098976173398310948) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 7822239221555506102288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622509781) (lf 8855419035764380090414) (lf 123709622509781) (lf 123709622509781)) (node (lf 909407) (lf 122607492284464) (lf 909407) (lf 909407))) (node (node (lf 221207) (lf 13087653934) (lf 6936777505910978658346) (lf 221207)) (node (lf 7010609527555859234970) (lf 864786790262095896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 8855392018564662329398) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 127550328922180) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3162451) (lf 8560262102494514708488) (lf 1105927)) (node (lf 57727649128485) (lf 14362632278) (lf 1098976173398458418) (lf 57727649128485)) (node (lf 963883583311200390) (lf 113260167282716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856946281) (lf 1008926171352268890) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 3506557) (lf 9002902902068126203924) (lf 26939175854089)) (node (lf 4362477609) (lf 6420169578360718196752) (lf 4362477609) (lf 4362477609)) (node (lf 64327672045637) (lf 9298140890235679752232) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643491687329514818043960) (lf 105015708942372) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48929945329673) (lf 138549404860440) (lf 115454224400420) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 8043645186436697161744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868826) (lf 12482723892) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1827007) (lf 127558314950704) (lf 1827007) (lf 1827007))) (node (node (lf 1237135) (lf 105564055535668) (lf 846774590507466800) (lf 1237135)) (node (lf 4362575925) (lf 8053489688) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 1008908579166224442) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 7248535626) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3490139) (lf 81371108507668) (lf 1122313)) (node (lf 1044936279962468488) (lf 981897981551394894) (lf 972878680756518968) (lf 1044936279962468488)) (node (lf 1071978770998018190) (lf 95668786282536) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 122604673695752) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 783715955024183312) (lf 91264028819492) (lf 5570207763)) (node (lf 92487031319405306755432466) (lf 7084306408210998558736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254343) (lf 7084369475098456277038) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315739) (lf 127550328922148) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 7248511012) (lf 10537361555)) (node (lf 31339638497305) (lf 8265096187314162008080) (lf 31339638497305) (lf 31339638497305)) (node (lf 12839492374438441811996) (lf 983092) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17248952545) (lf 105015709040696) (lf 17248952545) (lf 17248952545))) (node (node (lf 12953329821) (lf 123158389325876) (lf 1044936275599491120) (lf 12953329821)) (node (lf 1135012671898730652) (lf 14227767320) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 1008911877701107776) (lf 16577781959) (lf 16577781959)) (node (lf 3326257) (lf 127550328922204) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 1044909887320260616) (lf 90119)) (node (lf 88859811120685952419553314) (lf 107214598504502) (lf 1098987168514752560) (lf 88859811120685952419553314)) (node (lf 106115557171361) (lf 92369446043676) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742795) (lf 138552827412566) (lf 7315742795) (lf 7315742795))) (node (node (lf 1400971) (lf 3309929) (lf 81370034864148) (lf 1400971)) (node (lf 7315267621) (lf 1135026965952036954) (lf 1044938474891575356) (lf 7315267621)) (node (lf 118211795902611) (lf 7084387486198430908456) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 860280997248581652) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371656237074) (lf 1008895936393117712) (lf 4966449188) (lf 83418980840616371656237074)) (node (lf 33538930286613) (lf 819734300642934800) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 138550143057966) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060609606975676) (lf 105014769352746) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361557) (lf 1080956280485314600) (lf 8560262118987189125158) (lf 10537361557)) (node (lf 94905178124558541550665770) (lf 10469212184) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 7896044233139708969014) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 103361341546556) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3227975) (lf 846751500763267080) (lf 1335443)) (node (lf 26940786663461) (lf 13087801408) (lf 134148203970608) (lf 26940786663461)) (node (lf 1459221259480481796) (lf 954848888547082268) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 8265123242996786741326) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3408249) (lf 846758098772656148) (lf 5301985295)) (node (lf 131403384938639) (lf 837748699420622864) (lf 9002984000946279481426) (lf 131403384938639)) (node (lf 51132995625029) (lf 123156577386536) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 1044916484390510612) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 1597464) (lf 101161244229668) (lf 5838675991)) (node (lf 65424633258023) (lf 819734305072136208) (lf 65424633258023) (lf 65424633258023)) (node (lf 15034163414) (lf 9298167915131978907694) (lf 15034163414) (lf 15034163414)) (node (lf 2105583) (lf 6375899184) (lf 2105583) (lf 2105583))) (node (node (lf 778263) (lf 954870335063883822) (lf 828755796099006506) (lf 778263)) (node (lf 9224227823600260169882) (lf 963865983540641816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 1008906380142968886) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 945864779774967878) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 765693303332306964) (lf 4764803079)) (node (lf 31339370061833) (lf 15033983072) (lf 9002983983354093436978) (lf 31339370061833)) (node (lf 58829979639883) (lf 123155772080156) (lf 58829979639883) (lf 58829979639883)) (node (lf 70926084153393) (lf 1135039055815180400) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1225005489071464462) (lf 3408255) (lf 9002956945263654748180) (lf 1225005489071464462)) (node (lf 7583834161) (lf 7084252365015470014480) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400518164) (lf 9298239969427482083368) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389615731) (lf 12818350116) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252200188107210772) (lf 878297595318222876) (lf 7248314404) (lf 84628054252200188107210772)) (node (lf 1515577) (lf 9298023783451228373008) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 12885426228) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 134148203995184) (lf 8658067569) (lf 8658067569))) (node (node (lf 1318945) (lf 1597492) (lf 972875381952888880) (lf 1318945)) (node (lf 8389140541) (lf 1080963973643681816) (lf 8389140541) (lf 8389140541)) (node (lf 16376463589) (lf 116561118134336) (lf 16376463589) (lf 16376463589)) (node (lf 3375401) (lf 115455097012306) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 747678909252026388) (lf 9740061023700435124228)) (node (lf 3959808043) (lf 113262784872526) (lf 1098979471933538360) (lf 3959808043)) (node (lf 16175079631) (lf 8264925063722461151272) (lf 16175079631) (lf 16175079631)) (node (lf 16443662515) (lf 74773166587912) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 79169333919760) (lf 91266713174052) (lf 12013707411)) (node (lf 837769598262853778) (lf 8043537100045640073232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748167) (lf 8264961095818015064110) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 14966161444) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 1134996726765027356) (lf 765703199339659302) (lf 12550627475)) (node (lf 66524816023593) (lf 8265105194513416765456) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 1008919572671742004) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 122607895134264) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453062800) (lf 131954482479156) (lf 972880879511109680) (lf 1008911880453062800)) (node (lf 532543) (lf 16107044888) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 117661569302606) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326259) (lf 127550597431391) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 6789149491433807593480) (lf 1106053)) (node (lf 96218610196615) (lf 13087752250) (lf 134148203823152) (lf 96218610196615)) (node (lf 9445602264933595545760) (lf 783712100559470620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250155) (lf 138553095848026) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187979) (lf 3375473) (lf 6789203541226405904404) (lf 1187979)) (node (lf 1351139265865924644) (lf 1135030262339436640) (lf 972892974139195460) (lf 1351139265865924644)) (node (lf 133605092909203) (lf 8264979106917989695528) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754132) (lf 860285395295158292) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 117108525670547) (lf 107212048367632) (lf 127550328537124) (lf 117108525670547)) (node (lf 64325255864341) (lf 927820693310439440) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882073) (lf 8265096203806836424750) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056891) (lf 891817740988891178) (lf 1056891) (lf 1056891))) (node (node (lf 103914654638229) (lf 1135014319756378152) (lf 846770192460939306) (lf 103914654638229)) (node (lf 103916399648923) (lf 92362466721816) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 8265006136212335362102) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 14965882948) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 1044909887320358920) (lf 2483101701)) (node (lf 31339370061863) (lf 1080969474624847936) (lf 6936804531906789441586) (lf 31339370061863)) (node (lf 12027736550504854511682) (lf 7896026204447548293148) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194287) (lf 9298167936022699835476) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3506553) (lf 846758101054357524) (lf 13892722831)) (node (lf 1071961176664227982) (lf 954842291477086224) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 7822347321140702724136) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295481) (lf 1098983322371915796) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429642899) (lf 117660831105048) (lf 103358656905252) (lf 14429642899)) (node (lf 101717107957927) (lf 8043618164838932889616) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 864791188308672564) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056431) (lf 122608834625584) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 93465736675370) (lf 1319063)) (node (lf 35738222026781) (lf 95665565057048) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 123157785346106) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 108858899685446) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 846758097832935444) (lf 11208302727)) (node (lf 89462576903014139050622984) (lf 16107724912) (lf 846777892263657528) (lf 89462576903014139050622984)) (node (lf 99740291233317385788735498) (lf 8855392004271011168284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194345) (lf 105012487553032) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187983) (lf 3539327) (lf 9002983966861419020308) (lf 1187983)) (node (lf 62126769446929) (lf 8043483056850111528976) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771093) (lf 11677368366) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255332443) (lf 122608834625572) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 837759151358033948) (lf 118753161986084) (lf 1269787)) (node (lf 66524279136309) (lf 119856431841296) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057749) (lf 105561169854516) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 972875382422962226) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830173) (lf 116553870237748) (lf 1098976173398310960) (lf 6509830173)) (node (lf 68723570810909) (lf 1080966172666970136) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449927719) (lf 131954281152576) (lf 7449927719) (lf 7449927719)) (node (lf 3440941) (lf 1098993770618060882) (lf 3440941) (lf 3440941)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 765693305077186580) (lf 92918464454791)) (node (lf 837765199679471754) (lf 1080980471888609364) (lf 1098981670956597308) (lf 837765199679471754)) (node (lf 1843345) (lf 819747494782468136) (lf 1843345) (lf 1843345)) (node (lf 16846315699) (lf 1004418174752014344) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 837759150552727568) (lf 846770192460890148) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 9297915697060171284496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 8264979110216524578862) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 860288695038050342) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 92369915904040) (lf 846767993437683750) (lf 14698373275)) (node (lf 105565532897448) (lf 8855419019271705673744) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827031) (lf 981901273039798324) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 105015709237304) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 878304194132918326) (lf 1098981670956531760) (lf 417827)) (node (lf 1581247) (lf 1080981565829988376) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 13825409102) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506485) (lf 6567707497755597504520) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 8560036922513145774088) (lf 1597573)) (node (lf 100617059360903) (lf 1080966176089964602) (lf 115455969345584) (lf 100617059360903)) (node (lf 565315) (lf 7822203199355556839452) (lf 565315) (lf 565315)) (node (lf 7584194661) (lf 16107110512) (lf 7584194661) (lf 7584194661))) (node (node (lf 1286289) (lf 3506545) (lf 7969795161945964691476) (lf 1286289)) (node (lf 25841409253391) (lf 1135039058432458864) (lf 1098997064119550020) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 7822284270745919422504) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 81370236354580) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747794) (lf 95668450738200) (lf 846774590507466788) (lf 116558702747794)) (node (lf 64324987297813) (lf 1080943082922737680) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769369) (lf 8265105211006091182126) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007727) (lf 93465736896554) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 819750800632234030) (lf 93464662769706) (lf 270363)) (node (lf 138001394393243) (lf 92367030124568) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 123157516910646) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 122610042732612) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 7969822176946659196936) (lf 4630814725)) (node (lf 57728185999399) (lf 13826023502) (lf 846774593728774194) (lf 57728185999399)) (node (lf 98531217821735768159698950) (lf 105563585773596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 981902374564741206) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3375485) (lf 972858889278619668) (lf 13892706439)) (node (lf 7583703087) (lf 1080943082922508304) (lf 7583703087) (lf 7583703087)) (node (lf 51133264076821) (lf 9298113868637915480104) (lf 51133264076821) (lf 51133264076821)) (node (lf 66527500640313) (lf 12818186276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963870385950048390) (lf 131952334995480) (lf 103360267517988) (lf 963870385950048390)) (node (lf 135802102669479) (lf 9297996761853464100880) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 1008906378532012084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 118753631862832) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 100066497314868) (lf 1098971775352143914) (lf 1269911)) (node (lf 68723570860085) (lf 426008) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258149) (lf 8855392020763685584954) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 122610042732618) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 945837291111481364) (lf 11208417415)) (node (lf 128105521160329) (lf 16912449603) (lf 101162318069816) (lf 128105521160329)) (node (lf 12322920488879339913230) (lf 1080949680529866780) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 1004393985495842824) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 734172510832263184) (lf 1098959680724369428) (lf 10805715081)) (node (lf 63225878454323) (lf 9297861653864642740240) (lf 63225878454323) (lf 63225878454323)) (node (lf 134154714497172) (lf 981880382318608430) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980599027) (lf 122609640030244) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 13087506460) (lf 118753430536228) (lf 3959644179)) (node (lf 66524279136281) (lf 138548129792016) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861204) (lf 14362001460) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657838145) (lf 1044932977064927282) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346513) (lf 119859854393396) (lf 101160036270128) (lf 4362346513)) (node (lf 139100906021021) (lf 1008911876090232856) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 954868682172563520) (lf 15638257863) (lf 15638257863)) (node (lf 3440943) (lf 118754504335448) (lf 3440943) (lf 3440943)))) (node (node (node (lf 756683911430455428) (lf 3162467) (lf 801722100888240148) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 1008923975214694486) (lf 7969939299124273365052) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 954855485616848936) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159669) (lf 1044909887320743944) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1220629) (lf 10939924496) (lf 1044928579017981988) (lf 1220629)) (node (lf 64325255864371) (lf 7084333429808762830864) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164759) (lf 8265006131814288850990) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419772) (lf 1004418176765280294) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129505521685) (lf 864783498371137576) (lf 91265639514150) (lf 51129505521685)) (node (lf 12886417576) (lf 1008885489422041104) (lf 12886417576) (lf 12886417576)) (node (lf 12986944728738600517664) (lf 1008926169741606964) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211529) (lf 1098983324787834936) (lf 3211529) (lf 3211529))) (node (node (lf 3557105701) (lf 927848737836482614) (lf 6174572592) (lf 3557105701)) (node (lf 1581121) (lf 123153356161048) (lf 1581121) (lf 1581121)) (node (lf 131957033582820) (lf 123159530176596) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506487) (lf 765686706262540296) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3473723) (lf 74771354386440) (lf 90117)) (node (lf 30239724216359) (lf 1080963977066709046) (lf 972886377069330480) (lf 30239724216359)) (node (lf 96718788228421268288241696) (lf 756690502795198492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957033566376) (lf 123159664394326) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 5033517067) (lf 3342691) (lf 81368826904596) (lf 5033517067)) (node (lf 7315218469) (lf 1080983768276009050) (lf 9002983988851651575868) (lf 7315218469)) (node (lf 102158438020456222074355730) (lf 1134999473396023336) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 81370236092436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 963859940119330832) (lf 103358119936036) (lf 46732801155093)) (node (lf 64324987412517) (lf 8855220860888101011472) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 123156980039726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719037) (lf 91266713640998) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164998020239958042) (lf 981891932425502760) (lf 8560118003799113007142) (lf 10478164998020239958042)) (node (lf 67623924949019) (lf 783712100156669976) (lf 67623924949019) (lf 67623924949019)) (node (lf 15101272225) (lf 1135039055815114804) (lf 15101272225) (lf 15101272225)) (node (lf 3457297) (lf 972880879981101116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3342661) (lf 765686710691774472) (lf 1204363)) (node (lf 8486322021408760414342) (lf 12885426211) (lf 1098997064119550000) (lf 8486322021408760414342)) (node (lf 1728707) (lf 9297942725255005323292) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 8855392031758801862734) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3342709) (lf 828743701471100948) (lf 5301739535)) (node (lf 96218744414351) (lf 783705503086870544) (lf 9002983994349209714758) (lf 96218744414351)) (node (lf 48933972369477) (lf 116559507521576) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 105013293318164) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910035) (lf 107214866432024) (lf 846777889042399268) (lf 1677910035)) (node (lf 1499191) (lf 8043600150440423374864) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 981880384332185646) (lf 123159866687700) (lf 123159866687700)) (node (lf 115457138689183988937637950) (lf 105015708942384) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 927848737299611694) (lf 801734199408476202) (lf 221199)) (node (lf 9224227824150620029098) (lf 11677319192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 8855401025763917086774) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 12818677828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3195219) (lf 972852293551194120) (lf 1006706695)) (node (lf 31338833158153) (lf 14362894422) (lf 9002902918560800620594) (lf 31338833158153)) (node (lf 1035941177349128326) (lf 116558702215196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856913457) (lf 9298239996915272777818) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26940249612297) (lf 3539325) (lf 972858889278668820) (lf 26940249612297)) (node (lf 3288670225) (lf 702640710196887568) (lf 3288670225) (lf 3288670225)) (node (lf 51132995510293) (lf 8855446054063609479208) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445145505848) (lf 101161445556260) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092846101) (lf 756694358065217564) (lf 118753161936932) (lf 48932092846101)) (node (lf 9076653869361651925142) (lf 8265006115321614434320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 137453853434010) (lf 954865381221548084) (lf 137453853434010) (lf 137453853434010)) (node (lf 9445859000902036996286) (lf 12818677808) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 107215269134388) (lf 97861098684464) (lf 1564815)) (node (lf 35738221977629) (lf 864791188308672536) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 1080966173204283450) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 972892974609006674) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271623) (lf 3178845) (lf 1098959680723779604) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 1008919577168183374) (lf 8560262128882793775160) (lf 1044936279962468488)) (node (lf 1843407) (lf 7822203205952626606120) (lf 1843407) (lf 1843407)) (node (lf 16577896691) (lf 801715506838388744) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 878297594512916496) (lf 972868784883023908) (lf 5570453523)) (node (lf 92487031319406406267060242) (lf 92368640737296) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 103366625961301253300994070) (lf 100067235512366) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315707) (lf 127558314950692) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 1080953531236483100) (lf 127550597431332) (lf 10537361547)) (node (lf 66524279119913) (lf 8855391997673941401616) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 16912449588) (lf 1826911) (lf 1826911)) (node (lf 17248952513) (lf 101161445654584) (lf 17248952513) (lf 17248952513))) (node (node (lf 15100813469) (lf 131948911951907) (lf 101162317971504) (lf 15100813469)) (node (lf 138551150198940) (lf 14362001432) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 1080969471739166784) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 7248535644) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 74774038741000) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1135007172595253302) (lf 118753161986096) (lf 88859811084653856798556166)) (node (lf 141300197728441) (lf 7822176177757792567324) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742763) (lf 123159932829786) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3342697) (lf 1044916484390125588) (lf 11476787339)) (node (lf 7315365937) (lf 1080987068958376032) (lf 1098981670956924988) (lf 7315365937)) (node (lf 133605361361107) (lf 102265856147496) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 105013292957716) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980840614172431630340) (lf 1008913528579162128) (lf 115454224236580) (lf 83418980840614172431630340)) (node (lf 64325524332597) (lf 837748699420852240) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106603545) (lf 7822347324439237607470) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754468946108) (lf 860285396771553322) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 103914386186389) (lf 1080971124227833896) (lf 9002983976757023670310) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 1008892084880637976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 105565330604086) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 1099000917242314812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3293511) (lf 74771354484744) (lf 1597587)) (node (lf 31338833174565) (lf 927847087293972544) (lf 127550597431344) (lf 31338833174565)) (node (lf 11953940565910645915652) (lf 1008892084880834588) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194347) (lf 8855446074954330406990) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3424633) (lf 7748479269057321205780) (lf 9731956875)) (node (lf 855780147877691534) (lf 864770297587499024) (lf 1098993765584699474) (lf 855780147877691534)) (node (lf 64327672045651) (lf 131952670539816) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 105013293449236) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175955) (lf 113262784528408) (lf 1044936275599491108) (lf 3691175955)) (node (lf 93696104730989123407855654) (lf 9297978747454954586128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15034163412) (lf 1080959576134516782) (lf 15034163412) (lf 15034163412)) (node (lf 2105567) (lf 14965833776) (lf 2105567) (lf 2105567))) (node (node (lf 778255) (lf 963877534318641198) (lf 828755797172748330) (lf 778255)) (node (lf 1548349) (lf 981880382318559256) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1080963974181027894) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 972886377539240006) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 81367081975828) (lf 4765048839)) (node (lf 57728186064937) (lf 16107044899) (lf 1098976173398655026) (lf 57728186064937)) (node (lf 12175328519692063694914) (lf 131951865233436) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 12818571332) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035244966473436872712) (lf 3441023) (lf 972858889547218964) (lf 10035244966473436872712)) (node (lf 7583703057) (lf 85771570872336) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771155) (lf 819750793317351470) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389615723) (lf 6375899172) (lf 8389615723) (lf 8389615723))) (node (node (lf 84628054252196339615170568) (lf 89620667072540) (lf 134148203773988) (lf 84628054252196339615170568)) (node (lf 35737953558581) (lf 113259361976336) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 954868679756480564) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 105015306387506) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830105) (lf 113260637044788) (lf 97862709297200) (lf 2214830105)) (node (lf 68723839311901) (lf 100063611633688) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 117660629778496) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 122609640112210) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 765693303735009300) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 963886881576763476) (lf 1044936275868319800) (lf 102816082649227)) (node (lf 15101190289) (lf 8855220874082240544808) (lf 15101190289) (lf 15101190289)) (node (lf 16577880275) (lf 122604673859592) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 107212047810576) (lf 93461709930532) (lf 14161191059)) (node (lf 1089973376620322978) (lf 8264898028930557345808) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804250415315) (lf 8855256906177794457646) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 134153237332004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 6936741474914936373286) (lf 14698111123)) (node (lf 66524816023577) (lf 8855401004873196158992) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 1080977167783411764) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1004418177973239864) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 138549404860468) (lf 103360267518000) (lf 1335331)) (node (lf 516155) (lf 983064) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 119860592590926) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375413) (lf 127558314983528) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 747672309497905160) (lf 1138821)) (node (lf 127005338443943) (lf 954870335869190202) (lf 972892974139195440) (lf 127005338443943)) (node (lf 1153027620231151776) (lf 6715398554930970476572) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 137454927306922) (lf 131956428636256) (lf 137454927306922) (lf 137454927306922))) (node (node (lf 1286283) (lf 3441009) (lf 6936777493816350752788) (lf 1286283)) (node (lf 1351139265865973796) (lf 1135030264486920288) (lf 115454895603780) (lf 1351139265865973796)) (node (lf 133605361344659) (lf 8855274917277769089064) (lf 133605361344659) (lf 133605361344659)) (node (lf 134706416615636) (lf 801722103908155412) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117108525670533) (lf 1134996725959720976) (lf 7248150564) (lf 117108525670533)) (node (lf 33538661720085) (lf 954842291477315600) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769429) (lf 8855392014166615818286) (lf 66526963769429) (lf 66526963769429)) (node (lf 1056887) (lf 891806191083634730) (lf 1056887) (lf 1056887))) (node (node (lf 12684894365) (lf 95668450787374) (lf 93463052156970) (lf 12684894365)) (node (lf 138001394393267) (lf 864783491727163416) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 8855301946572114755638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 115455096930372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 74774038839304) (lf 4630585349)) (node (lf 26940786663433) (lf 107215269593152) (lf 828760194145517618) (lf 26940786663433)) (node (lf 12027664488512300269574) (lf 8855256896282189807644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943823) (lf 1080980466855444564) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3539321) (lf 9002857866071852417044) (lf 11745222795)) (node (lf 3288719401) (lf 963849490866044944) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158293) (lf 8043735271623384268840) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077785) (lf 91265840758820) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159239) (lf 119859854393368) (lf 891816085010481188) (lf 12282159239)) (node (lf 101717107957911) (lf 8264979093723850162192) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978123) (lf 12214255668) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056415) (lf 6375948336) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 1080971124630487086) (lf 891806191956049962) (lf 1319055)) (node (lf 68723839311931) (lf 1135002771930857496) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 131953878499386) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 122608834936902) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 81368424153108) (lf 13355786375)) (node (lf 101716168335497) (lf 1597560) (lf 945857082321043512) (lf 101716168335497)) (node (lf 1695823) (lf 8855401011470265925660) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 74773166325768) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715081) (lf 123156241842243) (lf 1098959680724238356) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 8264843985735028801552) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 134154915848402) (lf 927837185984856110) (lf 134154915848402) (lf 134154915848402)) (node (lf 8255332411) (lf 6375948324) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946378259) (lf 878304192388087836) (lf 972892974139195428) (lf 1946378259)) (node (lf 35737953558553) (lf 123154966773776) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 1135012667535654964) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 1004421476105519154) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214797329) (lf 116561319460916) (lf 846777889042399280) (lf 2214797329)) (node (lf 8389107741) (lf 102262634922008) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 12885884992) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 118753631895640) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 765693305479839764) (lf 92918464454789)) (node (lf 1053944579064422562) (lf 116561319755860) (lf 891816087560699964) (lf 1053944579064422562)) (node (lf 1974417) (lf 837761893560385576) (lf 1974417) (lf 1974417)) (node (lf 16309182643) (lf 972852292678778888) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 878304191582781456) (lf 93463052107812) (lf 14161240211)) (node (lf 33538930286643) (lf 783705503489703952) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415255) (lf 8855274920576303972398) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329366077) (lf 91265841004582) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 107213658423336) (lf 91264028901414) (lf 8043618171440365453450)) (node (lf 105565532897448) (lf 981863891657768976) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827023) (lf 1008922871206674484) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 101161445851192) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 878307492667850806) (lf 108856349327408) (lf 1368227)) (node (lf 1564859) (lf 1080983764853276696) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 138552290541646) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359031) (lf 666607518889443336) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 747672312182259720) (lf 1138823)) (node (lf 127005875364007) (lf 1080971125435793466) (lf 1098993765584617520) (lf 127005875364007)) (node (lf 581699) (lf 8043564128240474112028) (lf 581699) (lf 581699)) (node (lf 8389533805) (lf 138554572243056) (lf 8389533805) (lf 8389533805))) (node (node (lf 1286277) (lf 3539313) (lf 801722104780570644) (lf 1286277)) (node (lf 91276186993368266130636814) (lf 138549404860536) (lf 134148203970628) (lf 91276186993368266130636814)) (node (lf 8929206032956583854226) (lf 8043645199630836695080) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147507) (lf 891794096455729172) (lf 8121147507) (lf 8121147507))) (node (node (lf 116558232961156) (lf 107214061027352) (lf 97861098684452) (lf 116558232961156)) (node (lf 93091568025198314593337380) (lf 1134986279256490000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900407449987498068) (lf 8855401021365870575662) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1007711) (lf 1098983323848310826) (lf 1007711) (lf 1007711))) (node (node (lf 270359) (lf 878301994572759086) (lf 1044928579018031146) (lf 270359)) (node (lf 102816351084699) (lf 95661001654296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 131953610063926) (lf 1876163) (lf 1876163)) (node (lf 3244315) (lf 12818546756) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122437) (lf 3457359) (lf 8560117987306438590472) (lf 1122437)) (node (lf 57727112241161) (lf 14227767331) (lf 9002857882564526833714) (lf 57727112241161)) (node (lf 127008023109831) (lf 8265006121918684200988) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 8855446079352376918102) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3391869) (lf 81370035027988) (lf 13892968591)) (node (lf 35737416622097) (lf 79172890460176) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610181) (lf 8855401018067335692328) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943320) (lf 14965669924) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13745439023113) (lf 131954482479128) (lf 1044938474622779428) (lf 13745439023113)) (node (lf 100617327796375) (lf 105562780467216) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 1080963973643681844) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 122610042732592) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 107214597963828) (lf 1044928579286925354) (lf 1269903)) (node (lf 4094124061) (lf 116553870114840) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 963872582892437562) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 6376095818) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 972858889278357524) (lf 13355901063)) (node (lf 101166412513416) (lf 16913031292) (lf 1098979471933341752) (lf 101166412513416)) (node (lf 16040714439) (lf 9298239962830412316700) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 860280996443275272) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 878287698908119056) (lf 91262686642212) (lf 1204243)) (node (lf 63225878470707) (lf 6420223621556246741008) (lf 63225878470707) (lf 63225878470707)) (node (lf 134154915848340) (lf 1008901980485484590) (lf 134154915848340) (lf 134154915848340)) (node (lf 16980599019) (lf 118753631862820) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644171) (lf 954870333855924252) (lf 1044953867785797668) (lf 3959644171)) (node (lf 35737953542185) (lf 8265069165716397735952) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839366271999406669852) (lf 14630469684) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050865) (lf 105015306715186) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830161) (lf 123151745187875) (lf 945857082320945200) (lf 6509830161)) (node (lf 139101174472861) (lf 1080969471201902616) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638257831) (lf 8855401031261475225664) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 122610042896472) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92368171745412) (lf 3195235) (lf 828743699055116308) (lf 92368171745412)) (node (lf 3288686629) (lf 1008923977362178134) (lf 945859283089244220) (lf 3288686629)) (node (lf 102158438020456222141603906) (lf 963862685005807656) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 105012488142856) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944596496403) (lf 13087408144) (lf 93465736462372) (lf 15944596496403)) (node (lf 33538661834789) (lf 95667175669776) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798002144061571270) (lf 8855301942174068244526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 972868785353195558) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 11275624488) (lf 1044926379994775590) (lf 51131384569877)) (node (lf 1531963) (lf 9298167898639304491024) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 1080983764853276724) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293449) (lf 1099000916973879352) (lf 3293449) (lf 3293449))) (node (node (lf 3557072901) (lf 954870335600754742) (lf 127550328700976) (lf 3557072901)) (node (lf 35738222010417) (lf 1135030259721961496) (lf 35738222010417) (lf 35738222010417)) (node (lf 1080992019110461608) (lf 131955623329876) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522871) (lf 74770012209160) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 972852292208590856) (lf 155653)) (node (lf 30239724199943) (lf 1080971125167358006) (lf 108857825738800) (lf 30239724199943)) (node (lf 96718788228421268288176160) (lf 6862945485923151052828) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925227) (lf 131955757547606) (lf 1925227) (lf 1925227))) (node (node (lf 1171595) (lf 3178857) (lf 945837291111579668) (lf 1171595)) (node (lf 7315365931) (lf 119859854639194) (lf 103361341521980) (lf 7315365931)) (node (lf 120410953392339) (lf 100066832859176) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434528969722038816768052) (lf 122605478903828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801187861) (lf 981874338628845584) (lf 4563796004) (lf 46732801187861)) (node (lf 64324987412501) (lf 783705508053106704) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 131953073193006) (lf 1777753) (lf 1777753)) (node (lf 140754468946164) (lf 122606687453222) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10478164998020038606868) (lf 1008898686447255592) (lf 846767996659007526) (lf 10478164998020038606868)) (node (lf 67623924883483) (lf 819740897712504856) (lf 67623924883483) (lf 67623924883483)) (node (lf 1153045214564909216) (lf 7084387493895012302902) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490065) (lf 103360469106748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3162439) (lf 801715503818473480) (lf 1335435)) (node (lf 8486322024707295297670) (lf 12886237248) (lf 127550328897584) (lf 8486322024707295297670)) (node (lf 1459221260487139394) (lf 864776894657495068) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584211023) (lf 8043744299713359953998) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3252619) (lf 828743702544842772) (lf 5301723147)) (node (lf 131403384971431) (lf 79168327057424) (lf 1098993765584617546) (lf 131403384971431)) (node (lf 64327403610195) (lf 117659019165736) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880279) (lf 81370236551188) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910023) (lf 107215269134360) (lf 101159633616932) (lf 1677910023)) (node (lf 31339772796967) (lf 8264961079325340647440) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866687700) (lf 8855446057362144362542) (lf 123159866687700) (lf 123159866687700)) (node (lf 2105595) (lf 103360468844592) (lf 2105595) (lf 2105595))) (node (node (lf 778267) (lf 954858784151683107) (lf 6936804527508742930474) (lf 778267)) (node (lf 9224227824150620029082) (lf 927837185984806936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 981884782378696758) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 7248535620) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3227987) (lf 1044909887589253128) (lf 1543577607)) (node (lf 57728185999397) (lf 14631329882) (lf 8560262125584258891826) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 117658213859356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084186217) (lf 1080987063925211232) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035244966473436872712) (lf 3359103) (lf 7969939277134040809492) (lf 10035244966473436872712)) (node (lf 7583703081) (lf 6715317483540607893520) (lf 7583703081) (lf 7583703081)) (node (lf 64327672045589) (lf 1008898683561574440) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 122607894986788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48932092846089) (lf 878294296783290396) (lf 6174572580) (lf 48932092846089)) (node (lf 9076653869361651826838) (lf 8855301925681393827856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 1008908577555300404) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105473) (lf 7248535600) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 1335348) (lf 97861501337648) (lf 1826959)) (node (lf 68723839311925) (lf 12214255640) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778560549) (lf 9298239979323086733370) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 1004421478253002834) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3244381) (lf 747678905225494548) (lf 22541666230281)) (node (lf 127555698237576) (lf 1008919579315667022) (lf 972878681830260792) (lf 127555698237576)) (node (lf 1974479) (lf 7895990182247599030312) (lf 1974479) (lf 1974479)) (node (lf 16846332147) (lf 1004400582565707784) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 79168327147536) (lf 91265639432228) (lf 10134659219)) (node (lf 102816619585683) (lf 7822176171160722800656) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 7822239238048180518958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 12818677796) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 89620667629596) (lf 1099005860212703268) (lf 12550643867)) (node (lf 66524279119897) (lf 954842293893496848) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 954876376337989684) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 122607895085112) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 131952334995508) (lf 1098979471933243440) (lf 12953329809)) (node (lf 138551351550108) (lf 14630469656) (lf 138551351550108) (lf 138551351550108)) (node (lf 15503777959) (lf 9298239982621621616704) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 134153237332060) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 1098953083654012936) (lf 155659)) (node (lf 88859811120682653817520134) (lf 864793393975787578) (lf 127550328750128) (lf 88859811120682653817520134)) (node (lf 869299194305118368) (lf 8264898035527627112476) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181262891) (lf 131956025983066) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3244397) (lf 81371108605972) (lf 11476885643)) (node (lf 7315365925) (lf 123156242038880) (lf 972886377069330500) (lf 7315365925)) (node (lf 120410819158163) (lf 7822257249148155150376) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135041812513980628) (lf 81370236190740) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83418980840616371454885892) (lf 1080953530431176720) (lf 118753161773092) (lf 83418980840616371454885892)) (node (lf 31339638464533) (lf 864770297587728400) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769431) (lf 8265069182209072152622) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105000128700) (lf 860288695306485802) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12684861595) (lf 92369916461096) (lf 801734195516145706) (lf 12684861595)) (node (lf 94905178124558541550600218) (lf 1080949679992307736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 7896071254737473241142) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 108858027065412) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 972852292208689160) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 954870336271843392) (lf 1099005860212703280) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 1080949679992504348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194343) (lf 1080977168320561230) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3449251) (lf 7969840197942238478356) (lf 9731956871)) (node (lf 1071961176664260774) (lf 9663873040) (lf 118754504310872) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 11275272232) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 81371108990996) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 116561319460888) (lf 101162317971492) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 102264245534736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 9298239972726016966702) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 108856349286448) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 981891932828155950) (lf 846770195682263082) (lf 86441664369572614215221262)) (node (lf 35738222026805) (lf 1008901980485435416) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 105565599039546) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 108858027245638) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 801722100888141844) (lf 9597689991)) (node (lf 57727649128457) (lf 16107462768) (lf 1098976173398786098) (lf 57727649128457)) (node (lf 12175256455500754599946) (lf 10469965852) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242032) (lf 122610042732607) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1225005489071464456) (lf 3473791) (lf 8560262109091584475156) (lf 1225005489071464456)) (node (lf 35737416572945) (lf 7600761199080276983824) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307530389) (lf 837765192095268910) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615707) (lf 14965833764) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210760) (lf 107212853116956) (lf 108858899480612) (lf 84628054252200188107210760)) (node (lf 31339772813353) (lf 116557896908816) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294557) (lf 1008911876090232884) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 97862910771250) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830097) (lf 113262784528436) (lf 1044932977064558640) (lf 2214830097)) (node (lf 4094074909) (lf 12482723864) (lf 4094074909) (lf 4094074909)) (node (lf 7047274567) (lf 119859653066816) (lf 7047274567) (lf 7047274567)) (node (lf 3506473) (lf 1044950569250971730) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9740061028098951421958) (lf 3408225) (lf 6789167512429386874900) (lf 9740061028098951421958)) (node (lf 129205167055019) (lf 981901280086278228) (lf 972880879511175228) (lf 129205167055019)) (node (lf 16174932113) (lf 783718702192640040) (lf 16174932113) (lf 16174932113)) (node (lf 16577880243) (lf 74773166637064) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 819744752043212816) (lf 801734195516096548) (lf 12013723795)) (node (lf 1089971177395601554) (lf 8855193839290336739344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441748119) (lf 819750797746552878) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 122606686961702) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 783718705078321192) (lf 765703203366191142) (lf 12550627467)) (node (lf 66524279021593) (lf 963849493148254224) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 1135020364117164084) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 972878680957845560) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 138551552344116) (lf 1044938474622779440) (lf 303139)) (node (lf 516151) (lf 16912449560) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 123159127523406) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391797) (lf 666607514057605128) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 7969741112153366380552) (lf 1204357)) (node (lf 100616656707719) (lf 1008908582051905594) (lf 115454895603760) (lf 100616656707719)) (node (lf 1153027620231119008) (lf 6862972507520915324956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584194667) (lf 15033368672) (lf 7584194667) (lf 7584194667))) (node (node (lf 10537279621) (lf 3457393) (lf 801722102096216084) (lf 10537279621)) (node (lf 1433647) (lf 131952335061104) (lf 1098993765584617540) (lf 1433647)) (node (lf 8929206034056162730178) (lf 837761897721184296) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 860288693830090772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85771907383428) (lf 1135014318145765392) (lf 134148203610148) (lf 85771907383428)) (node (lf 64325524299813) (lf 981863889644191760) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332287332377) (lf 954858786567913518) (lf 53332287332377) (lf 53332287332377)) (node (lf 1056863) (lf 105014769713194) (lf 1056863) (lf 1056863))) (node (node (lf 12684861589) (lf 95662008336430) (lf 891806189405732906) (lf 12684861589)) (node (lf 103916399583387) (lf 11274616856) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 864791192066850870) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 122609640030276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 1098953083654111240) (lf 2483200005)) (node (lf 57727649128487) (lf 1135012670153392192) (lf 9002839868166017318962) (lf 57727649128487)) (node (lf 12027736546106338197510) (lf 102265050841116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943791) (lf 9298239993616737894484) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3187075) (lf 81368827068436) (lf 13892706443)) (node (lf 4362477615) (lf 981863889643962384) (lf 4362477615) (lf 4362477615)) (node (lf 51133264076869) (lf 8855392010868080934952) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306077753) (lf 122606686879780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 123156241842200) (lf 103359059558436) (lf 14429642887)) (node (lf 135802102669491) (lf 8855274904083629555728) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 954863182198259764) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056383) (lf 115455096930352) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 95668451344430) (lf 972870984175124522) (lf 1564833)) (node (lf 4094124085) (lf 100059182432280) (lf 4094124085) (lf 4094124085)) (node (lf 7852597349) (lf 12483231802) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 115455096930378) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 891794094777729044) (lf 11208351879)) (node (lf 128105521160359) (lf 16912449571) (lf 972878680487919672) (lf 128105521160359)) (node (lf 61028197556295) (lf 8855419025868775440412) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541480) (lf 122604673597448) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1187977) (lf 89619861536784) (lf 1044916484659019796) (lf 1187977)) (node (lf 1466419) (lf 8855139796094808195088) (lf 1466419) (lf 1466419)) (node (lf 118761551708308) (lf 954858784151732270) (lf 118761551708308) (lf 118761551708308)) (node (lf 8255266875) (lf 115461539381284) (lf 8255266875) (lf 8255266875))) (node (node (lf 3959660571) (lf 864780749122306076) (lf 115454895603748) (lf 3959660571)) (node (lf 66524816023607) (lf 131951059927056) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 13825065012) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 105015306584114) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346521) (lf 117660831105076) (lf 101159633616944) (lf 4362346521)) (node (lf 106115557187741) (lf 12885426200) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040927463) (lf 138551351017536) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 122610042765400) (lf 3359023) (lf 3359023)))) (node (node (node (lf 756683911430455428) (lf 3514795) (lf 7969759133148945661972) (lf 756683911430455428)) (node (lf 1053937981793255562) (lf 1135023667417153620) (lf 972880879511224380) (lf 1053937981793255562)) (node (lf 131956429406352) (lf 864783491727261736) (lf 131956429406352) (lf 131956429406352)) (node (lf 9224480056519836713138) (lf 1004421473286946824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 864780748316999696) (lf 891806189405683748) (lf 14161436819)) (node (lf 31339638579237) (lf 6715398548333900709904) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 837765196256067630) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 122606687125542) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 837761900606865448) (lf 891803990382477350) (lf 1286173)) (node (lf 12886417590) (lf 9298140877041540218896) (lf 12886417590) (lf 12886417590)) (node (lf 1843297) (lf 1080980466318344244) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 122607895281720) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 12215148598) (lf 115454224400432) (lf 1400995)) (node (lf 1564855) (lf 119854821228568) (lf 1564855) (lf 1564855)) (node (lf 132506789404841) (lf 117661971955796) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408183) (lf 9002677715489687502856) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 765686706665242632) (lf 1204359)) (node (lf 6715398561535624495238) (lf 102265521111098) (lf 118753430536240) (lf 6715398561535624495238)) (node (lf 614467) (lf 8264925057125391384604) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 16912449656) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 85771571773572) (lf 3178869) (lf 9002812830075578630164) (lf 85771571773572)) (node (lf 91277957943850287122169870) (lf 138551552344184) (lf 127550597431364) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 8265006128515753967656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 81370236403732) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 10939170840) (lf 891810587452260388) (lf 954848892909928580)) (node (lf 93091568025198314593337364) (lf 7084369458605781860368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438565912) (lf 963865985822670894) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 974959) (lf 97860763140144) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 837765199141748782) (lf 93465736511530) (lf 270351)) (node (lf 138001260109979) (lf 819750793317302296) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 12214796342) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 6376095812) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 828737105475076104) (lf 10000343173)) (node (lf 31339370061861) (lf 14228414548) (lf 945853783786160178) (lf 31339370061861)) (node (lf 118211393151111) (lf 8855301932278463594524) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855513644349823500462) (lf 1080981566367072342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 81371108769812) (lf 7600842263877932630150)) (node (lf 62126769446959) (lf 1134986279256260624) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 8855419032465845207080) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950943288) (lf 97862910623780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143619751945) (lf 10939727896) (lf 103361341259812) (lf 18143619751945)) (node (lf 135801968418983) (lf 7822284257551779889168) (lf 135801968418983) (lf 135801968418983)) (node (lf 137453853434066) (lf 100063611633716) (lf 137453853434066) (lf 137453853434066)) (node (lf 1958111) (lf 12818546736) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 102265520603188) (lf 1098971775352274986) (lf 1564827)) (node (lf 8389107771) (lf 123151745187864) (lf 8389107771) (lf 8389107771)) (node (lf 7315693637) (lf 981886981401952314) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 127550328922186) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 81370034765844) (lf 13356032135)) (node (lf 127555698237606) (lf 954876383787122766) (lf 972878680487968824) (lf 127555698237606)) (node (lf 13893165199) (lf 783718697629237288) (lf 13893165199) (lf 13893165199)) (node (lf 7986896979) (lf 105012487651336) (lf 7986896979) (lf 7986896979))) (node (node (lf 1812111379) (lf 756694357259911184) (lf 828753594659684388) (lf 1812111379)) (node (lf 63225878437907) (lf 756683905725431824) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 1080959575597154350) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 122610042732580) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 118754504278052) (lf 6107389979)) (node (lf 35737953542169) (lf 927820696129224720) (lf 35737953542169) (lf 35737953542169)) (node (lf 105181121531399715726983196) (lf 15033172020) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050849) (lf 1099000916571226162) (lf 17249050849) (lf 17249050849))) (node (node (lf 6510092321) (lf 123156241842228) (lf 972878680487821360) (lf 6510092321)) (node (lf 105565801365660) (lf 105561169854488) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911047) (lf 8855419045659984740416) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1099000919121363032) (lf 3506479) (lf 3506479)))) (node (node (node (lf 92368641532038) (lf 3228003) (lf 846758097833033748) (lf 92368641532038)) (node (lf 4094042155) (lf 117660831383638) (lf 9002956967253887303740) (lf 4094042155)) (node (lf 102157552558725185994768402) (lf 981877083783725096) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 74774039224328) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004497941) (lf 927831143100301328) (lf 1098971775351734308) (lf 29139004497941)) (node (lf 33538661834773) (lf 7822203192758487072784) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191327264458147414166) (lf 864786794020339758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 1004421475300212774) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478020867438799962132) (lf 13087604776) (lf 91266713255974) (lf 10478020867438799962132)) (node (lf 33539064487979) (lf 1080943083460100112) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 1135026961187029044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 103360468910140) (lf 3326217) (lf 3326217))) (node (node (lf 6778429477) (lf 981891933365026870) (lf 7248314416) (lf 6778429477)) (node (lf 70922862567473) (lf 131949449314328) (lf 70922862567473) (lf 70922862567473)) (node (lf 1080992019110461608) (lf 14228062292) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359035) (lf 801715503818375176) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 74772964999176) (lf 286725)) (node (lf 56628540203047) (lf 100066497855542) (lf 108858899480624) (lf 56628540203047)) (node (lf 96718788228421268019740704) (lf 7084306414808068325404) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8255283307) (lf 14362280022) (lf 8255283307) (lf 8255283307))) (node (node (lf 1269899) (lf 3211625) (lf 972858889278455828) (lf 1269899)) (node (lf 4094042149) (lf 1135026963804553306) (lf 1098981670956793916) (lf 4094042149)) (node (lf 133605092925651) (lf 7896026211044618059816) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676543674628493180980) (lf 747678908379611156) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980732527781374738436) (lf 981891930814890000) (lf 108856349163556) (lf 83418980732527781374738436)) (node (lf 33538930286629) (lf 9297942718657935556624) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 11677925422) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606975676) (lf 1099000915765919782) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10478164998020239958036) (lf 1008913530189774888) (lf 972868784883269670) (lf 10478164998020239958036)) (node (lf 94902964506261946789871642) (lf 864776894657298456) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 7822257256844736544822) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 105015977803836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3211591) (lf 828737101985349640) (lf 1597579)) (node (lf 1384489) (lf 12885450816) (lf 7248511024) (lf 1384489)) (node (lf 1459212463387459588) (lf 10469408796) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7584210991) (lf 8265105228598277226574) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 3375481) (lf 9002839851673342902292) (lf 5301723143)) (node (lf 131403384971407) (lf 819734300642705424) (lf 972892974407680082) (lf 131403384971407)) (node (lf 48933972369429) (lf 119858042454056) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880247) (lf 1044940126843371540) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 1335320) (lf 972878680487821348) (lf 3691192343)) (node (lf 30239992635415) (lf 8855256889685120040976) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564376788) (lf 1008901982096457774) (lf 14564376788) (lf 14564376788)) (node (lf 2105591) (lf 12818350128) (lf 2105591) (lf 2105591))) (node (node (lf 188431) (lf 954858784151855150) (lf 828755794488393770) (lf 188431)) (node (lf 9224227824150619963546) (lf 954858784151683096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 8855446061760190873654) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 134153237332036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 9003056017858387312648) (lf 2617319431)) (node (lf 57727112224777) (lf 15033720928) (lf 972875383295377458) (lf 57727112224777)) (node (lf 8486466157489704943750) (lf 119857237147676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722695729) (lf 9298240000213807661152) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1225005488064806920) (lf 3383707) (lf 945837291782946836) (lf 1225005488064806920)) (node (lf 4362477585) (lf 6862891436130552741904) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 1080956277599633448) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 105015977410596) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 783715955829489692) (lf 127550328700964) (lf 84626873552489231146975240)) (node (lf 9076653868811560468630) (lf 864770301345923088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 1080966172666970164) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 134153237332016) (lf 8658067577) (lf 8658067577))) (node (node (lf 8191210140627507527822) (lf 548916) (lf 945853783786012720) (lf 8191210140627507527822)) (node (lf 4362575901) (lf 981884780365135896) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 113262583201856) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 115461539463250) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79790579942186610048679940) (lf 3277149) (lf 6936723450620822208532) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 1080977173353726030) (lf 101162318266424) (lf 1400875)) (node (lf 1695889) (lf 8043564134837543878696) (lf 1695889) (lf 1695889)) (node (lf 16443662547) (lf 828737104602660872) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 89619861766160) (lf 1044926379994693668) (lf 10403094675)) (node (lf 133603213631667) (lf 7895963147455695224848) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 8043600166933097791534) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 7248535588) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 107212853674012) (lf 134148204101668) (lf 14698127515)) (node (lf 35737953443865) (lf 9298113855443775946768) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 981897974504865844) (lf 778331) (lf 778331)) (node (lf 1157563658807279808) (lf 101161445703736) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15101075617) (lf 131948912074804) (lf 103358656905264) (lf 15101075617)) (node (lf 1564735) (lf 15033171992) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 116562057658446) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 134155384815708) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 747672308155727880) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 12483584058) (lf 7248363568) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 8855193845887406506012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 14630715482) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537279627) (lf 3285391) (lf 1098959680723877908) (lf 10537279627)) (node (lf 1351139265865973802) (lf 123158389522528) (lf 118753161986116) (lf 1351139265865973802)) (node (lf 133605361377491) (lf 8043618178033072422952) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908754148) (lf 122605479002132) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 83418980840616371656237060) (lf 89619862323216) (lf 6174408740) (lf 83418980840616371656237060)) (node (lf 64325255864357) (lf 9664102416) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348761) (lf 927837188803641390) (lf 53332287348761) (lf 53332287348761)) (node (lf 140754468896956) (lf 105014769516586) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10805813397) (lf 1134999476013858856) (lf 828755793683021866) (lf 10805813397)) (node (lf 103916399648939) (lf 783718697226534936) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 8043645207327418089526) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 6375948356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 74772965097480) (lf 1409359877)) (node (lf 57727112241189) (lf 981890282822516800) (lf 134148204101680) (lf 57727112241189)) (node (lf 1630279) (lf 100066027552796) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 9298140914424935563348) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 3473785) (lf 846758099980615700) (lf 11745239183)) (node (lf 1071961176664260750) (lf 927820693310210064) (lf 1098997064119582808) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 138549740404776) (lf 64327135158341) (lf 64327135158341)) (node (lf 1112522164304265398) (lf 122605479493652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282159251) (lf 117658683621400) (lf 1098979471933243428) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 7822257235954015617040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1135002771931463726) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 108858027065392) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 1008901984982138926) (lf 9002857878166480322602) (lf 1319067)) (node (lf 4362575931) (lf 1080959575597105176) (lf 4362575931) (lf 4362575931)) (node (lf 8929278100447367282850) (lf 8855301948771138011194) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 1044943972181205062) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 828743699055018004) (lf 10134560903)) (node (lf 57728185999369) (lf 16107044931) (lf 846777891189915704) (lf 57728185999369)) (node (lf 12175328519691862294538) (lf 138548935098396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323209264) (lf 666607518017028104) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9731956873) (lf 3506559) (lf 972858890620960788) (lf 9731956873)) (node (lf 62125695639569) (lf 7822122127965194256400) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470319253) (lf 864786790262145070) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 108858027065380) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107194376) (lf 878301993364799516) (lf 1098987168514752548) (lf 84628054252200188107194376)) (node (lf 31339772813337) (lf 117657408552976) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 1080969471201902644) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 122607492431922) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346525) (lf 116553870114851) (lf 97863783039024) (lf 4362346525)) (node (lf 8389107765) (lf 981886979388424216) (lf 8389107765) (lf 8389107765)) (node (lf 7047274535) (lf 123158187999296) (lf 7047274535) (lf 7047274535)) (node (lf 3391789) (lf 115455969452114) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061028098951421956) (lf 3440993) (lf 6936741465019331723284) (lf 9740061028098951421956)) (node (lf 129205167022219) (lf 1008922877850550356) (lf 103361341325372) (lf 129205167022219)) (node (lf 1974497) (lf 9297942731852075089960) (lf 1974497) (lf 1974497)) (node (lf 16846315731) (lf 945830694914506760) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 878301992559493136) (lf 828755793682972708) (lf 14161207443)) (node (lf 1089973376418857106) (lf 756683910288834576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415303) (lf 9297978763947629002798) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732019293) (lf 1004400584578973734) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698111115) (lf 878297596123529256) (lf 828753594659766310) (lf 14698111115)) (node (lf 106115288719529) (lf 8265123208911926280208) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 963886874261880884) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 1004421476508172344) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 837769597188259894) (lf 103361341259824) (lf 319523)) (node (lf 516143) (lf 116556286296088) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 131955220676686) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424565) (lf 666607514862911496) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 747672311108517896) (lf 1335429)) (node (lf 127005875314855) (lf 1008913531397734458) (lf 1044950569250865200) (lf 127005875314855)) (node (lf 1597507) (lf 95667980976156) (lf 1597507) (lf 1597507)) (node (lf 8389501035) (lf 138553498501216) (lf 8389501035) (lf 8389501035))) (node (node (lf 1187973) (lf 3482023) (lf 7305712375291212873748) (lf 1187973)) (node (lf 26941189349415) (lf 131954482544752) (lf 118753430536260) (lf 26941189349415)) (node (lf 8043744303020015894674) (lf 105564391079976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138554908639444) (lf 105013293121556) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 954848892909928580) (lf 107212852920344) (lf 828760191729549348) (lf 954848892909928580)) (node (lf 64325524299797) (lf 1008885487811067920) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426865689) (lf 9298113871936450363438) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007735) (lf 1044940128319766570) (lf 1007735) (lf 1007735))) (node (node (lf 846764701413228692) (lf 107214061076526) (lf 972870983906361386) (lf 846764701413228692)) (node (lf 138001394393259) (lf 1080956277062172696) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 113261912113206) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 118753631862852) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 9002812823478508863496) (lf 4630683653)) (node (lf 31338833174537) (lf 13825761358) (lf 7969840214434912895026) (lf 31338833174537)) (node (lf 12027736550504384708614) (lf 8855274910680699322396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911055) (lf 8265123247394833252438) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3219847) (lf 945837291111743508) (lf 11745222791)) (node (lf 3288719377) (lf 1008885487810838544) (lf 3288719377) (lf 3288719377)) (node (lf 64327672078421) (lf 954855488033030184) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305946681) (lf 105014769303588) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429905047) (lf 123158389325848) (lf 972880879511109668) (lf 14429905047)) (node (lf 101717107859607) (lf 837748703581650960) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 981884780365135924) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023663) (lf 122609640030256) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 107214061633582) (lf 972870985248866346) (lf 1826977)) (node (lf 33539064504349) (lf 105557411659800) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 138550948364346) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 118753631862858) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 81368826806292) (lf 13355835527)) (node (lf 128104447402121) (lf 16912769148) (lf 101161244327992) (lf 128104447402121)) (node (lf 12322920488879339945998) (lf 8855446047466539712540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 747672311309844488) (lf 1990771) (lf 1990771))) (node (node (lf 1319057) (lf 107212047581200) (lf 9003056024455457079316) (lf 1319057)) (node (lf 32439284441139) (lf 702640714760290320) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098997070630109332) (lf 963865983540690990) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8255135803) (lf 115455096930340) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 10940022812) (lf 115455969345572) (lf 6107144219)) (node (lf 66524279136297) (lf 9664659472) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 14227767348) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 97862910967858) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830169) (lf 119857706909748) (lf 891813885987192880) (lf 6509830169)) (node (lf 139101174472891) (lf 981890277923356696) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577798375) (lf 8855392024062220468288) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 1044953867785855064) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79174032212100) (lf 3539297) (lf 765693307761541140) (lf 79174032212100)) (node (lf 1053944578863022218) (lf 981902379597906006) (lf 103361341374524) (lf 1053944578863022218)) (node (lf 1728595) (lf 11274715176) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 74773166784520) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 878307490117713936) (lf 972870983906312228) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 6862972500923845558288) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 105564793733166) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 91265841053734) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069845) (lf 878304193193394216) (lf 972868784883105830) (lf 51129237069845)) (node (lf 12416630952) (lf 8855446040869469945872) (lf 12416630952) (lf 12416630952)) (node (lf 12987084341976450695256) (lf 1135023662652096564) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3178761) (lf 1044936275599810616) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 13087719478) (lf 118753161936944) (lf 1466531)) (node (lf 1564847) (lf 1080987063388209176) (lf 1564847) (lf 1564847)) (node (lf 132506789388457) (lf 119860995244116) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 747672307484622856) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 6936741458422261956616) (lf 1335431)) (node (lf 8486322024707362447522) (lf 107214866939962) (lf 1044953867785797680) (lf 8486322024707362447522)) (node (lf 680003) (lf 8855220867485170778140) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 8043735292514105196622) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3277173) (lf 6936804515414115024916) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 702640708586242064) (lf 134148204101700) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 8855301938875533361192) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 945860935041040404) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558702747780) (lf 13086654488) (lf 972875381952888868) (lf 116558702747780)) (node (lf 93091568007182266614972436) (lf 100065222246416) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900403601495457816) (lf 8265123225404600696878) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 974911) (lf 105015306240048) (lf 974911) (lf 974911))) (node (node (lf 778273) (lf 11678277678) (lf 1098971775351783466) (lf 778273)) (node (lf 138001260044443) (lf 837765192095219736) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 138550679928886) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 14966030404) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1220741) (lf 3539279) (lf 846751503984590856) (lf 1220741)) (node (lf 26940786647049) (lf 14228676692) (lf 972875381953036338) (lf 26940786647049)) (node (lf 1035945575865442498) (lf 9298023790048298139676) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974385) (lf 1135024762164019286) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3441021) (lf 1098959680724041748) (lf 1187857)) (node (lf 62125695688721) (lf 6198808649475800924176) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327403610133) (lf 981877085797302312) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 122607492284452) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759285257) (lf 13087211544) (lf 1098981670956531748) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 7896071233846752313360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244826) (lf 1135007169977434164) (lf 122060489244826) (lf 122060489244826)) (node (lf 1958079) (lf 127556167467056) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 107214866432052) (lf 828760191729549360) (lf 1826971)) (node (lf 68723570860061) (lf 131948911951896) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 8855446063959214129210) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 12818677834) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 1044916484390027284) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 963883583041880142) (lf 7969939296925250109496) (lf 127554691580040)) (node (lf 16040714383) (lf 7084333443002902364200) (lf 16040714383) (lf 16040714383)) (node (lf 8255332403) (lf 74773166424072) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 878294295977984016) (lf 846767993437601828) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 6862945479326081286160) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587207) (lf 1135002771930906670) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 6376095780) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 981891931620196380) (lf 1098997064119549988) (lf 85232590957988797898440714)) (node (lf 66524816023605) (lf 8043735258429244735504) (lf 66524816023605) (lf 66524816023605)) (node (lf 12839492372788973043740) (lf 16107044916) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050817) (lf 860290895269298232) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805813393) (lf 123151745310772) (lf 101161244229680) (lf 10805813393)) (node (lf 138551351550138) (lf 13825064984) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040911015) (lf 8855446067257749012544) (lf 16040911015) (lf 16040911015)) (node (lf 3309873) (lf 127556167467100) (lf 3309873) (lf 3309873)))) (node (node (node (lf 92368641532036) (lf 3260771) (lf 81368424251412) (lf 92368641532036)) (node (lf 7315267627) (lf 1008926174237950042) (lf 972880879779774524) (lf 7315267627)) (node (lf 102158438002440724053245970) (lf 1008898681950601256) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 122604674187272) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190542357) (lf 954852740864573456) (lf 97859890708516) (lf 46731190542357)) (node (lf 64325524299827) (lf 8043564121643404345360) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061571222) (lf 113261375242286) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 122606687322150) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478164982626875818004) (lf 954870334661230632) (lf 1098969576328527910) (lf 10478164982626875818004)) (node (lf 32439015923739) (lf 9298239956233342550032) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450662432) (lf 1080987063388209204) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3408145) (lf 122608163520572) (lf 3408145) (lf 3408145))) (node (node (lf 88255274414891845003001860) (lf 1008906383028650038) (lf 134148203774000) (lf 88255274414891845003001860)) (node (lf 96716463925156082222497824) (lf 1135039055815114776) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108541542568) (lf 138552693194836) (lf 128108541542568) (lf 128108541542568)) (node (lf 3391803) (lf 828737101985251336) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p33343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10fa220c4210881126e211849a89f715c427d44fd8ae213f2207c3f1081d10461f88410881b0fc420645418ade150229fc56f0a7d150e2b78542a79310849e44495884612529b6c1e126d94bfe2b892fea67307dc99c530b87ea4c2a972c1f325c94fb62e3868e8f13037c16f878902194fae0a493e990de1e564568794a7cf073406281a302f90abe10e82230bbe0aba9f2c0eb02394f8e0329032a7c307143a153df855602dc05780748f571eac0d653dd806e10aa9edc10d27b34dec21553d78b421a3a3e5c8ad0f954f563fc885590ea21523fbc8ad0fed4f4e02a81c6a7a318c432a48a180ca409a342c6850856208445053cf81be49f29e6c1e108251e363c688a0a7971d0c15481c6a79301742f28446a78f02dc059802c8857106421553c58aca1d642bd53c385860b145a253c1a782129425f84bb216d4f069e084b3095e42e29e0d0c5098e4a4224cc42309312176259929290a31d442b4914508f2217442f88c7117a21ac4289377033613929dfc7510a26154c9da81d110ee06043d3c8170f4d4e9e0ee93a6a77b0b1c1648aeca28b057436b84790a71450636f83a2a0b341648a09053095a45122bfc5650afd4eee2ed85fea77318b431585aea76f21bc455c8ad11554ed62b281d10aa615ea9d9c5db0bf54ec685f9299094e4a529d7d0d3253612c495553ad8e4e1cbc382527d883200dc085937b085512663398498a4e342cc93e84b124e1126607a8498a7572fac0328b56a7531d6c99d939b0b5d4e9e2b287590af64d0c20253a597f233140328b78874b0fcc1d253a380a201d29d0c0eb09354e7e9cf84a90942450a9cfd153096a4502292c5710ada14929cec051044512562b7857109294e6e2f185df0e850b7e0f882dea7330afc67e5397884603ac24c51558dbe0e9282cd15520b212a482e5155898612c48aa533b8eb64cea9cac75f08214e4e2118498a72322243bdc8690ef54e3e21085d908854e360f985db043d0e9e1f983a6a7170fcc36f83a6a7131d1c33f86fa85630fdc158538787e2078420653858b6e17ca9c1c2ad270318e431a85aea6ff137c28f44278832109a9bec5110a1e385220ac765082935462db842a9a7b41ec813814123b92f065e18bc11aa234c41b58d3c9aa30d4c1ac8d5097832f0c5e08bb506aa2eda216c5bd0859208643488208f1b21a43c6537b90461e3e404878ea5a717949695379820a06029bbc5130af54dd61f8876503ce10429b9c75f0e154dc63b281e708254dbe31383ef057e028414e536d87b64dae3af8412a6d3189c30d864ca6cf1d3420153658aca1d542be536383ca104a3c4c7890fc722d43f15361a0fe05048fb529fa6c2170c2df929ea6c345242dd914aa1c308fc11990e0a6bf44141169172a6bb03d424e432d87da0cb29adc77910354d061f49340a6b300cc21453578842015c05d8446a6ab15c496c802d02c2071a3eac8c70fa94d4e2b2857d02fe4d46436934f917a1e7a9a6c6db0db216ba110c1f304414b4e0f992d2a6970fc420a53498b8e17ea9a3c6e1091615029a2c56503ba4d042be9343902621ce43a8872a6830774203533f807e039c016533d8dae05741c546e787e61b9c99dc62b0e8516162b68584a67319cc07a82eca66f0c1426380df02194cd62dc81fea667174c0258436a66301a4997c7b70ef322dc3bc532d81aa01e2995c0e9265300fc993c19502294c9636f8742a6471d6c38253218dba1c1298fc76b10314c762cd859508854c6e37884c50d0d4c6604e8189031e071a98bc04f009a00449889315872a071a989c81d111b229444653118326034c04e530fa24e499414491dc8ee31dc444f8686a61b19dc2e4530b8d5a04dc1a1482f905e22d440c53098036004c03b53078036004c982c0d500ed4c0e2e08037098e10b2980c6710dd20bba97fc6ad026e13fa97ec1d1035a15ec3d488c710d54bee08692f98f761e2e447878aa5ef04a434f92f5829a1b0c979c79910ea22c2978c4d102314bbe0d981b105621cdc1a252ed8c620ac2975c3ed024e1a8419786c325d31fcc46388a6823f1b742a04119823e005408c407f8112027203ec07f002201f2972c5db04aa0cdc02c82228f8f039c08a4007800e00143e340e781ce03940e347c1a5ca1f02973c3f7055d1c3e2b9863b08c11c3638687250e1d4b360fb92cc8f8f196c16f47758eea1f1a415c8691055209645a882e8ed71dac41252e5916a2212971c09d110f008c08a48478ee2211a3b6c76d110d1f9e3b887e6904f1db441347e59066229442247c38f8622dc3f252e1916e1f0a41ac5c722950aae1fb82aa8ee71dcc41a52df916a1f0296ec0eb099a047296dc8710f07225c3c152d9826204d401652d7826604bc016441387e2104a96ac6dd02ce1502969c05d044536561ea81e1082510161f4840497bb03a4176469780e201cc01646918d2e16643484bc3a5a22f741b2835117852f769688d95069e2f72968c35f06960d745e552cf83e60a8c1385253a59e128425a9252a59f4954254925ea59b03a433482eca5970cc41ba52c983e616841738224a58b4b14185830722294b1e396872502ca0e92962d101062a4792961c35d06be24fa960c72d0e564afe02a92bd80b2071a95dc2bd05a22c1295cc03f02394ade25184b5218d4ad620c84bd084d4ace142828b051a43aa958c1dd0805) (ReplayFast.packedGroup 6 0x60ca4fc7a51025527605180c8a937511c21554998d124ee2a4bc84f10d615faa4ac76326c5524e04a935482c305840b1802ca92307949b5548f86760bb2a46c7830f59522e0b2938aa9131c743265487832e071c96b92cca90b0284a1ed43d10e1520e393872f0e1552063ae947f8dbe1c2aa3ec269232151ee35287428cdb19b43a1547983c251de3b18412a8eb18a414e54738eda1edaa38c8130f5f21cc2bf47738ee61ebaa37c05300ed51b605082bb019151ae2aa94698e9615f2a33c731074d51960aa86cf0719518e3a684050dfa518644f880ca8bf09a41c6545d813e068ca13545b8dba5002a2cd4050c99515e312945581464cda9f4c57f27d20532a29c7250a854ea63aa93a927e1514615582b10c6a09daa27c7950f0151362e2944b8072512621281ff288f1efc4115445a5b615faa21d40302995106054845891971554465543f8dd21502465c1d105964fc44658871034650f63c180c8a8770054176543985760284a1bc405286b50840645433a6720ea2461c1710a851eae9a787aa8f4f1bf43d388c2a863057436b838ca7874f0c064542f8242071aa16c051044145a61419168a8574ea42be54198bb60882a00c1670a85232e0e8941891231b3c465862704d222443ea87fd28020a72a14c1710dd2150aa13c38d04ce4b9aa12c1cf28471d5c20254218f0a204aa0fc571090a4b523e9c0af25cd0a4e20282930fa62042a0ec7590809506e3458704a8334fc4a0bd3510305505605793f6a8271d6420293430af950462e385fea81f05540c1540da6a215f2a05c6dd0a85502640a889aa80f4d3c3c95405913215faa01c799102550060d1838ca7ff00ec9fed34500f14fee312864ea7f315f444cc87311314fde31892e6a7eb18ec97353f38c520a7a3c3c0cb0f0e193a9e5c0cd27871e0c3d153b1908e207a9d4c6fd2707227c4365377847644429b4c3f108294d9e21488210f5d4d7e43e886aa6b31dbc435535380ca03329a2c04d009e071a99dc1ad11014cde064864d0f0f1e1c44d46858b821a1299ac88f0b254c6e05180caa63344142e09114a62f225432653118c620ab297ec0f50ce60bba97bc1f327514bbe1fb93caa5d700fc98c52b58aca4bf2958c01b262d0abe0f982ae90a31a7c428514587ee4e0a870c1d126a5354628892f691a34f049d848cfa1c24d7a466c75126ed232e3a4936891930d6497548c78b764c6a45ec3e9268922ee16093c2916f159c8a248b580663542456c6db267522961f49366885b1064216489788324d620dac1b525dd21d60f6933490d300ec9884861806e4cda203c3e9080d0a761f7829c88a31074228457d8aca15f2218c41b086110de20d8436865f0fb4197420d83de0832104c1ef0411082e0f7820a853f0fbc14f429b87de0a6a195c3ed06550e261f5838885430fbc15041ff83da07fa171c1f105c50b860f882e0902f0fa4958440387d2100a200c3e908010ffe1f483fe88531064214447f806e4ad2212c4190849107e20f847e8867106c2194435883610d221cc41b087111ee20f847a8907107c241447d883e11f222bc56b08ad1ea640b87a8902b205c40a4807902e201a3fdc8170ff51e1e40b8786835b21d40d647a590ea1e9241ec8751079202643a88608f0b21d43c2479990ea1e623f0c8090fc11efe40487be8efb20243be47e990121fa2424c8691091225644b88949077225c41d47db912e1f6a3e9c8970fa52136456884c8fdf22b43f74853915a214a44fc8bd1175217e45e885e8fff22f43ff47ed917a1fb23e7c8bd0f9d21f6463887c8edf231c3b7484f918e213a41bc8c7106d1ff646387fc8fe7231c3f9488f911e227a433c88f10cd216e447885a82bf22940af4865914a2192419c8a51065216645b88588f6722d43d94769916a1da2420c8b510811c8e4668722918b2344391488391921c8a440c8cf0e4521fe465872290fb2314391459390fe164a43dc87d0b2521e643d85928f6721e42c947b19106164a3d7c8810b2506b63d881ac8f5b1ebc0d647a98f6606b23cdc7ad03591dbe3d481ac82bf1e6c0af400f8ede003a3b4c769001d1e7e0e885650afa21b445e879f02aa060445d86cf0df621ac46387fd060a0e2a1c3c3eb070d0e2e1f5838a871b0fac1c645398ace14e2272c56909c9138e2b484e289cf15a427344598ad61162226c41d0899113e20e844e889710742254481883e12022bdc5650af515de2b285768af315942bc52b7897a4ada9e2c1dd278945061f99140823f15bc08f539587e24e5220ac1e708294e760f9939ca2ab0fcc8aa53a188464e829f8c1db26c94d063ac9340a6bb19cc9ae530388324c0a9f7c1e30b094c76029931ca60307dc980533d87d64cf2999c41b26654d1e2b79346a5db0fdc97642ad87ee0ab2230c57308c109c60fa827084eb07d413a427383ea09ca29ec56f0a792f760fb8bdc86830fd41a0434587ea0d121a3c3f5068d0ea61f983a887470fcc1d143a187e60e82111c1f30445087e0f9821e844b07cc112427783ea09da967c08b259d0ba60fb82e885db07dc176449d8846127224bc423092d08760f9821c888b108422245038ae2140a280c5710a0113fe2b884fe867f0fd419f434387ea0d0a6cac3f31b290bc60fb82f085d707dc17542ef83ee0bba13cc1f504f1111e210844688871084221443f8842)) (q (ReplayFast.packedGroup 6 0xf4464a55278062090c2e1830f2a4b01ac997d32f03fd109e023803300d64d6c213543f82e250fa65fc74b197d02ae05580ad0059548ea108406aa431aac1a352c18e524b04158549d83b65272a8fc6a3025a0cbaa8ec2b128a21ca46ca546587a609a4a32551b8aaa060aa8cc1290d3e1392a8bc7f71001545689e903f047e47ba441c7ff110541169159045047e458aa89c243222154462e2842a8f4f0efc3d3550faa1e092c11e9162aa1f444c122922aaa1b5434a87912b047e4782a87c24d048e4402a86d027207609047ff4e3f8a32143c71f533f811207d499f550b8a0a146428684fb17c5505e0e881570a92505c2bd460383a2180aa7bc35929ed54261ac81272a0f1a84197550597ce4df69be8e02a9e753cc5f553fb8bda4feaa81c1370a054fa60eb93e8aa031b343e554ff83ae0532a7ed4fb1c0e14645f154fb8a1a143c5f554f98d3e1afaa7bc12729e103ce07980ef038d53d628a8dfca9e7144c5f054f18ea2075c28c93e8a9df07541e2874d06ba100aa76c3f302ca071aa47c165074d4b26964948ea9b704b4a6d54eb875e50c61349430a9d30e34a748404a83b09a41d786d702ba50741c694e98ffe2032a73c08904e9522e1ec948aa9cb0774a0e54e38dae05743fe838ca9c305948aa54df8cd21a4aa65c1570a9a4de2691c6d71a45180e0aa86d70a920e34a6581828c0318042ca8602a87b50f4a3554d1816e0864158548da91a0322a67c03b013952fe24284fea7974f2c0be53598aca143c09493590afd03060aa83eb039a05f43d0879d0f2a1dbc0608146a7fb4ff40b582e8a913011c10654538c76514a9fed33927fa0baaa2ec61104ed515e0d0838ca85703f40e5818091971e643fc41639196058c6e953fd8ce215029f1c03d00ed4e96097833e9c830aac13592d69b534d1403b483b85ca4f1a20ac83b10e1058e3768d6102c61a446d48b7d16ca1a0c20a83d526e22de42a89286882b2cdc20a8aba917f0b5c99e44158d9e1a0c3a483f1020633145bc84150692186c37c88bf0fde0c7419082d703f22ca41b78aee998b15440eb8cc497a704b45e94da982c61bb43488d611c320b2c30d8da91bf9370607482e89b7704dc2804da98d0648ba662c515197f15ec64ad3830df5058e0b18b5697a715a41f586a305ae281e196898d8ff62312401c0a30142343a3e6c49d09b1058e0b184631c32186c165874917d637c40e9945682c7058c5ab47cb8e9650aa37ec2b1042208641bb41639c321bf465f87cb02c60f54165861b23dd09469e382b082c732fc1a4874907e23704367861b0f9a358466281f9059637045fc93a503a64ff40a881bb02c6348c1288d268f9b0b2c6e083491ac20dbc5fc8da905ae049c3e68e41297e473a3e6c2cb1b824cf440088030fee2254a44832c8f97151c165861b0f960f548f747cb9c1e059c9a382cb0c365384177809b07e235843e583770f9a281c4488bd3131a3252503cd61176231b44c6c1f900ca4ff23e6c7c929be07d40f9893d131a4f7c9f147cb8f92186c16581db0e920fc41b787cb299e1f345e98cf5290a15fc28794d11b751f3616588911a0d1f2e5038a1d05ae473a3e4c4230a7d0946a28820104a21f343e487cb0f0a1ff444980cb0c9a187ca2e53fd81363aec9fe8ffaa9bf4f1ca6f54e182ce1236246853ea9bf15bc0e392d7066e536439882b0a99f15bc9e381c7299e1cc431a94d9005a09dc02c82aaa99f0ac4108853f090a04e26d2c2d7238132fe37e840d07aa32fc6e082cb0c3622446938da517f1514e05d82b09b4b514ca668da4a8a73584a708cc49b4b3584a678da89a4709a49b794c9071932fe9a5840d07aa151c6d294df05964d2c6b08d2329c2514c65f54e186c236f60fc91009b4b1c94a008dbc9a47186c9a58d611122348ca6794531b49533e1a791e29a474d2c3928727081a0f54a6689b5136e348c0b3934729b2150404d92d7091a533aa6fcbf528a7059ca2946fda62e537c37e82cb23d51bf63a48d6107aa3704165861b0d9e1bf445c87fd29c20dbc66281f9221d53866e08d611b520b5c99e91cb297e3902a6fc7491ac210341ea8dc10596186c36791df0dfa22e43ea8bf9069e0d846d48cc5299a349c134936ea9bb069c06554db8d460cb2a68c4850a7d232e6268b571196534470c54d982de150aa6bc03d00ee535600e8114a9a3385423194d0a80f501c0be54d1859653446f886250e920734a69c61b266d53460518df0907f1ea441f544fa89e051aa67c2ef068553361b7934b29871c9c39494c2a9971e9440254c98ffe1f5a3d3c1550d9e1e9c0c153a98f2a1e6a98bc61b05961d2c9f893a910e21c6498b54c7807e01faa62c03f01391e7e2aa879e919731343a58d6103a21554a35879f10da227c4658b7d166e186c37e86cd28522dca465c1d128d621b49a78d610aaa232c0c380fd17f9530610782ad05561cdca60477388b2115c2e68773089d530e10782b1298307041a254bf85d60ba40789346a97b121497f54bb8bca0174222415982b20e2a9fac0bb27e952e63b6881aa96f02ec23a54b580c208042f38262a9671cd438554b19782474aa21d443080d52be3ca880f080d52b69a78182a8270774a0954ab81d2046aa54c5970b4e1a4aa53c8c304e1138e28781290afe138ca52c85310dd528e96b837690bf217c43654a1880a) (ReplayFast.packedGroup 6 0x1afa751c75b26493a7e2db84750c7e109474bd4b90be13a565b4957c9d23012c1054e8b8bb6182a503c6a1140d3a263ff838a9cf739ec18183051fd939ee7f883191ff9392e07e8be0932b107c00584368f871b7429e47bd849a445221ac5cd009210d2305c331044517462e7948887cf17342f9438186620bb2194c6ad2a0508269d8842a840b00e4a884203840a080cacb87352a9e558410485c50072127ca4d85c500723d0c72d42db9e2e1afa104c2091d560c047ad420984120a0c74442098602563a102d5970e6a396c1fa83f11e963a5c102832506ea3d82102ce5b2abe00d418080df1cb63a541044203ab2e1cd472d82031e963a5cab080350602037c787820505b60ca473d82088653557c72d420986521ed40ff858b0b0e0b7c3e1820886534b7c3f187bc85b7565c74895611e1e1cd47a58301006a392c72d81ef07e60f9c1fa83f707e20c941948f611d163a7c4ca8ccd199e0dcc6b0838105b6089c3a98fa30d7e16fc30588a703fe21f43da85d10f653a7e2628f9a9d2b55847784e919d161cd47a5830107ee3352102c7351e963a5c18083f7040a3354745d5611e1e39ec72d42059d2e12e47cd4203ab2e1cd41018e91040608147458e95098613042548ea71d62556474f4e95840608147458ea30962131c7f28fdf2ab23f1a745cf0b1cb6173c11785c50072553c74a832505ea07fc3da92df1d160822785ce5b045e171401c83f507e20c0426181ff0f6a4b7c1ba8e5b0b9e3dc4192944904113c260e794a0840b558474484c31e29080eab082031d125584785830107ee0fc46a58cd5056a3c22101cfbf1e22020c72d83f705063d6c18080df2a7633542e28039083207bc10182052afd54ee1f983f507ee361c1348ce49f7f0a0c7df4fd181c63f42a24c2971e793f4633084809f4f55ec4404f79aac23c3a7aac14100d53cfe15f820a9d170a5c7454e919d22130c7aa4f1b8ea61afc2038f17902a22ca775d385111220842124ed5807655b23d8c2e10fd21ec2764c753080d3ade29784809d031dd441147bd8412163c16f47358f7a558c1f983f507e20ba46e082eb004619a474083df0e6a1cb43824e8187e6169c1fb82791d6e3bac76a8ec91d0212c472d8ec7062e3c5c14b8eb89e2f0fdc26c8cd48f7b0b543de85c50b863e9a3ded53b2aaa3c5cab187bd0962131cabb8fd08f7b00e478d8f3f0f7a3cfc01c944907e60fd41868f789e7f3cfc72d4f1bab0e55dc7a3827b2ac23c6aac4c22d03fd561e1fa83f106e60c6401c822728913c5e1f983f51e2e0baaac1d3b1083d3c5e74585a71e2e09ec74447bd863207fc3de882126053de6aae8f78aaef0fcc1fa955caabf08a479355559e4e558413d8f0eaa770fcc1fa8dc09e8707fc79fc22904563c8a78bc3f307ee09ca788c27b1d153bc67878e7b852e3c9a72dcef12b4a396c7888e7b2b2e09ec7a14f11ab1a3c2a73dd5972b123bc272dcf3f2b2e3c5c2dc8ef107ea0fdcad98e5b2a760144ac98227044a167cac38f432b520bd4aaa4e5b9e7e56cc77895a52b2e3c5c2dc84291e22396c1418e7a9e23208c3df8ef12b4a3cfcacb8f170b7255dc12395831e220a0caaf4f3fab2e3bc401c95ae9e2f56dc7788f3f2b2e09ec78b541d856a507278bd5a51e2d56fe15b82c719f556f62e685f0ab7701449f155b79de20fd41fb938d04aa56dcad68ec0ab73199c9c955b787ea3bc41fb938d04aa56b4ad48f22ab6b0654a6255b39de23b24ad7d5af1e4d56c66c583591ba556be13d95a51e1d56b61fa83f1178156ae019842b26b601a2ad4c27b2b4a3c32ad3c14117cd56961f983f507ee55ce139957304e1568e3fb879aab4303549f1559f825253e4aced2f30291565e1fa83f11782565a9e7c4c7279d566e024806aaa4b00d409f82432a4956662d3868eab2f0dd476055958022007408d559384a654eaac8c049027e01aaac7c2831e1556361f983f507ee562e17582e90b4200741124fa787e60fd47d3955d1e95562639a83f30e7e0fd41fb95870b3e184c112801b04e1561e1f983f705120a0c1398f08ab0b208444b55838062173402483f507e2208c40d877d0f7e1db403488750be20bd416583751e45557e1f983f110ea0c0417d8eab2abe3e1aac0c031060621d2a9fd53f118d51cea3985f0aaff1da43da81fe8f5f1ebc3fc4b698a2214645b4557d96da2aec2878b78aaf715ac05481acaaf32a9c1aa8aaa909321243de557787ea0fdcabac5e500ba0892ab9c59f00360892ab8c5cd086155be041860d089d55b60299304aad71fe4ab4c7990291559e333868caacb1d1c464556387e60fd407a867305e155861f983f72aa1557e0ca83dcaabb19a4175555b8046046aaa9d55303fd556633395578b8e1a4aaaac8752aa71ef44108428aaa30224138554f87ea0fc41ba554d8b9a552e0248436a5f300d4085c10b25f207faaa4c5cd2709551e33080e3083d551601e9543899e5506075811a9de30fd41f8837517823bc2a9fc88f0f7554f633393a0aa770fd41fb8051043954662889518aa730f14452553787d61b3c43e5535aa6a35241d98d40aa6b0ee41e28dacaa671fcc40555318eae07641689436892316842218490aa5f07d40f982ac89231244281466d8ce219b2a96c6a105ae0d44195552b8d121a2c9c055298e4e1cdc32a4c958a8e1b343a581d128d6))) (q (q (ReplayFast.packedGroup 6 0x3a147578f0f1da2042c15792cd0662107e20f8edd1f8a3dbc12295690ada15cc7ea95932abe3a7c06a8e74883f15c42b789950d723dac26f8e011ed214bc7ba41b78c92107c24a810b0b6e3c3c0db8f5301be49f41808edc836f107c15784370216125478785b71fe23f1476e80e124fa0c340db8f6e8c93107c24a810b0b6e1ce493e80db01c21924399944b1db11ce620f84370216125476885b7006e10ac40d876d103e216c40c8841055e10bc2b68739107e28ec7f88bf52a162f9a5fad54926fe1cca41fc05101be0bdc180883f1d8a19241298015265928eeab4856d0ae63c8475f824101aa3a7a41fc3011db2137ca3a46d181be0c0493e46498ae215bc298c6670939107e157843700a2042c24a8f0f1da216dc01b842b10361db42b8856f083e199c24e80150a623d6c03d82272a91158e02880768a6316dc01b842b10361db441f8f3b0c8e3f6a20fc10b092a3c3c76885b7006e10ac40d876d10461efc40c88410ed619dcab4856317ea39347e280e1107e14c4218847d083e1894368865d1dba3cec324824110fe17cc2c688ab0d7d20feab485f11dba090479d453182523c3c5fa8fc501c2393408584951da216dc01b842b103203e420d856d0ac615bc2b98fd509aa37e451d8df71bce075c29785310c4a029441f4bf5892a3c3c07c84d50ada15c473f44378216125478785b7006e10ac41187bf0f1e03e42b68571086e39ac5fa84d51cff37d42878df89cd715c42b7842326ba39ac73a8f531dba0c04ad94e6b8ade199c2b8849d01b6108c9ae856d0282399472a8301021a3d746ac4bf5892a3c3c7688e752abe3c3cab144a78cd20e0221bcf0f021612542db80370856208c3c7856d0ade2f845f28be7086e15b45f3857117c653ec7ea443781f215c42b7854909aa041c33380db0939042e787856d0ae23e6473f810b086e39aa085ce7f1e1e15c42b78bf51f2a199c24e8ecd01b6005424a85b9006a129c08582af00a23e640a18f6504a601ea5face7f1d9a129c7688f0f1f32137c2b88d5882172fd40854e7f9e1e3e647688e851d5e3e5426f8f9f0ae215bc700852f1f213966334868e948300d497d81fe8e833ba41238e7e8e673b641208f368b1b0c340ff44978ea2505a157c2af1e1e3bf2157c2af1de910de0a08be729f62f8a157ced10a0a55a42db87411cb23a1475a81ed086e3be424b84cf055e265221bc41b0ae2137c2518a41148610ac40c876b1082163421b87b3008219643308f070e663bba72cceff0e823b442db8495085620643b595690ada15c42b78f051c02380c21b8549008201246228e590136026403b4f058e823b442db84950856208c3c7856d0ae215bc26f8ef908464d7477780df1e623d74782927c9ebb143c7a7c0fd1ab93cc606f810d1e0b0c0475a474180723ad2395c00108550abe78386b31df906de39581b700a2094c198860b06e61684175841306621d040e282ae894f1d040e2831906260c3418084a71e0e3e2c7bd8f5d00a2094c198860b0b4256ba292c25306620dda253c301061a0c4c77a8f7f1eca3d3c12986690e7a07140288331043a0bac1c792e6892b127c292849f094e12547828fe7097e3f52782c4c509723f72253c4a7097212b47e244a79f96129c7ea4eed805e5642768ceed0ae215cc7684eed9dda0a242b885731e093bb62b885731e624f2477655b7832a03a408e55af85d60abe1c782aeaafb00741765569aad255f42e685cb051256baad9c24703fd56be79885710ae610faac0c2472b014e76129939cab534b7c3bb55698ae215ccab44e618482091c7304733807e1ccc0df80e9293600b40449327074d564e2549592905b1df4416559389423e62aa9c0392aa53abe26784969d0b3a14757558f86620baa747c03908513a1674282891d1d56363b59332a8070d740a494030805561e1ae8d60aaef55dc62d54b9a9724e1271ac6811c6955fe011811caafb15c42b985cf0b9a3c12abbc5491c8d55b607481149f67173c023823b04153c167d993c91e0955a62e785cd1da33ad49e48ed0a88b07743ac840726864f1271ccc4d0a92385229ac5351c7126562b685711c2a53ec703483f907e115a2c6c5910b1a2652795c0a303b6511406547f1aad21fc25fac2411e5514d62878bf48a6714d4299933aaac7093479d555f809217342db856d0ae63a7c05f95aaaaab091cacd553b807a094c7a154a18a5e3f42a4dc66901d20bbaa44c6bb115621fa982c03b260951d6330841ea8ab4edc3614d5186da3542a24c82f08594fc63048845108e20cc40f844f000610b29bec6090a5e112a992c771103d0b6616c87b29fd71bb434747698cd20bba053c01b0139029605280a70ed13d0645586c29dc73d047f582891dc53ff604482769fe315c42b78f3e9fcb0e3c1ee478d8f1a1a1a7efc0a928e93f1e9bd810690b3147442c881a9f7f1d549f888999132193a7cdc6d7110622fa7b8c75708013d860ee87590d9a151c1e2953928c21bea7adc56d0ae214649be4f4b86460dda785c8230efa3c2a7a1c05100f53c2e785959a892f15c42b78496892b199c24a449781d6125a79fc42326b93c5618c81fe9e2317c479f80689e1f15b42b885289e17206c3b688230efa20643b585cd086a01242f880690c4a0b2c0e994549de31d2c37f4eb18eba4fba755c5650aa219f44668ea7a76e) (ReplayFast.packedGroup 6 0x83c1ba5533a90a4532970c0492b5521e6a8495330805181e970860710f154961ca808d28a153d60ea94f4aa371cfc39e82ed05d60e4407681c6aa270224155550ba7d615faa81c1492a0306840be54f58a3251c29eac59b0e621cf439480af0e0a4f52a76c1950231525e39f873d032a1f1aa38c75928e2205a9c8d39100d1521e0f2934aa90b0124a1d54398dae4d7a971c19525c5509e011809ca7ab0f7c1f2808f032653b496b8374994302641f24b4981e61272461c0fd01810c2e2cb87310e52230c1859439051609fc89d912321e2171c0448707227e09d41528b49284e1ca420793d49693103c16482cb0c3632845a480d504b55156a2a857ea87350e42e3828b227550e61459438a8eb1a843614f418d423d02a35c6a1131950e639887290e0e16642cb85b1227644fc898827f21e23ff40448275054a437ca35822704b250e4800804728ea3744163943b806650eaa3ac2c90c363752a35c27f21e2165c0448275054a437c3948ca128ea104c9e681e5299e4004119946b199151d63948ca128d633241608de4a8db014c9c75363858e0b0c64f4ca185920b2c30d82c515e24d8c650546b8de244e2a1dc06926bb4d6c44b4c25a76e15fa603c16507490c2e4618729227a3094603840f225a459c1fd830b1a9130962e39162980f44f42cc85970e621ca43838c0704fa43ec0448ffd28723094164935ca8731cc43948413279a0dbc0d781e5013a50ec1d24c25a27a1ca49ae913d0596309284bc49f2b5530fe05782aa984b30946a98b49079a026461f4c2587a60f3c61280991619301e39887290e0e44f49ae8729058a425c603543790e222543255427a84e0d7c1ae8bfca84f35841b58bbea7bb208479853d59bca378c33f8d4ea77b0f3c6ea537f85920ae467e536780664c760238fb32b5201a297dc0530885230e2f3859b0b2e1cfc398873d1186089c98e828b04fe43c40448ffd0b9244c413a863b054a0a9c12f90df00760354a6792fb02ca00dc1d29051031e521a98ec8c3044e179c2cb85b10e621ca489e827d0e1617248a490fb011209d4152931ca6bb4d741e783c907a630b49e68d4ea6bb360c1e683c118b64f346f253599d2e10a29a9c4670c794cb622d8ebaa583173c960531da1d2097c98e8819084a127c348531d8b2e4b7c13e90fb011209d414a863b1cfe4c74025914ca5f7173c2cb85b10b2a18f498e82952266012c1058e8108514ac62cb85952561230e2cb87310e521c2c461828b04fa43ec0448275054a43a411a9097180e33241e98c0e980f0b241658c070826079457883d3157d230e39887290e1644e489e864704fe43c40448ffd04ea0a9486f8235212e3324607854f118632f2603cca107a6301a96ac1d11f3d4b26198957d0c154b060198f311e23011c40c882310364b7c3be876d1e214ac61528221003609d293ec08d04e9490e1528272a1831cc4394870aa12f02649de93cd193e3fc61658ae09fcf1444acf4fdd83ae4d6237ec0b70df93f5616594849f970764a1b4fc5839a4d4a726c4a91c99141e2a285069f7316dca254eab8e8e3aaa7cfc5472a013e6618695249f2b01649644f9183a2546a662c74b198922461de88909f170764a1c48518a1a21423cfc3b90f3d3d4e15b8f529eff12ec783493183a224c22f7c5490bdd3dee2dc95b2855f1434157458d806a16320dbc4ad036d3dd62db93dc9d470fcc7514f6f87de55ea7b5c51929e93da605b92c09ecb0764a3648cd8aca2332747c5c51d1d3bd612b8ef49d5f1d8c9a5413382663aba730c6ad1cc1174611d85d09ebb0744a3548b5883222d240bc759102d3d6e267953c8adf15bc96a4f538566237279bc01700324ee2798c5b7112d092ea86823d04964022790c4bd08553c1e2e0842a9e0b0224026805125623bfea2882709dfb039c08e4ef9807a046a6ddc6ad1b753bd62e393ba9ddf17542eb87429d57144c7554ee98d420cb276cc089010a4b9a20ac57d082a1162768c4851d9b059c2a04ebf8dc23afa762c05b08813afe0b3848f0a81124600e813109213aee2ee84429d6f1cfc39b8571026a140475ac057038d3abe10a83449d3f092412795129d0b037c5204e7f8b9e082a73ace7506060c048604e75a12e0c649214e5d9cb608b41148e5c9ce319b41774e6b83aa0522732c12d0d460d2c16b84e527aa536a730d503026e132c28049318a9215ea497c92f126216ba72ac1cf03b2075454f44378a1a10da726c52f2942157c432884497eb14542a990ca9477074c0eb8b78932b0b5c18e48bd8c6616ba41fc75911791d060f387650b091ce639487310e091cce0f084108c9305440dd94268bdf055c26f45078a0e22dc42f85788ae707440c044df83a2060a21bc75129f1107e43b88152681106e32d82de855f1d440eb94972a3106de0708eb682173c3c768841b2ad2042c2db81b71d0a3abc21b82af1dba3f6c7e28f5303da00e433093670c123ee2157c437036e3a147578f0f02163a142f78ed1055e106c20f953b0ae63afc76c864909be198407184a32b0515ce2db80390852206441188410efa15ccaaa8e711cca137caa345ef8b6e3b44157841b0ada15c47ad841f2a7617bc44488210c9200e421585150a16380a324ce551db2128c45a45ef8b6e55a4aa485ef0e82191c7308eba8ae7128c25a8fca892b0654a634437836e)) (q (ReplayFast.packedGroup 6 0x577caff8aa506a22a9aaffc35906ca2c22aefcb291ac20d3c55d55b395de0b2c6634eb786da2ae20afc15f06160eac39887291d6e4da49a59487035e078423a85430c76573c16582b916022b045518aff2b662c1287acac1154603f45794bc99792358469d8359177d2f2687a836506a22f2287acdab069e2ff275bc15f261a089c12d88350b2a116c2d882a52bbe3adc87a80492b9202fca1d4b45968a0b2416582b915f14dfe9bf95ff2b7d4dfe16482b926fd57feaff82b506be34aaaffcbdb06ca378a9bfd37f17420d946674235abfe40ec11a9010abff09341199182846309241188ff6a29f11c4294511d88e2373a0afc15f01aa57fa82ad14f20aa0c1488e4eb79d6e452287ad0f504fe4532aeacd2d056e2dfaae4d5d52b915806043957cabff057c6d4830aabfb4bf41a34da9a61200ecabe93090e7e1cf401d88691b514d8e63b8ff1972a03f46044f0580764e8c7824aed95da0b2c15c82c515b522ee9b188bb05923fc2afcc03b2a9302bc2048f432a91192e1ea94ce82bf165c2ca815f0c964d4aaf1c349106a0dbcae282b91c322fa470995cbab96357aae2cd031a0e2e8c668957b89e2338a75bc27f21e520d6ae287df85920ae467b464b8616057c75b860104aa30fc08080af052a089c2e380bf0692165c2d885950c960fe420484471ffa0f5cabd8e1905a6357c70d87df0cfe208441a557b811211c439f873d038e171c05f859b0e6255ec04b95f9292e4b642a1861b09b638247088e171c3a2fb46ff8479055d192e1d5864b1ba2578cafdc4711c25578eaf194708c97171c2f382c91ba611c41648dcf0c9614645ea464b8e9e0b2439887290c3e02646e78c3903a215fc43888950c96186c3828dd4abf3171c2d891492016459c8ae914d09764b8267dccfb05920ae41628c5eabdf57b465582b31a0957b615c82c518c14c363f895ee9d6f057c9868eb6abc757345f4530d8b2e16549a9825f261a0d241078d9b08e2384c6af8be909e23862986c5970b2a4d4c2ca825f08b6089c05f85b12bc543e60b883a89d6f165c75b95fb1d6e057c18585970e6257b465590f925623ff408083d707aa312c6af8e1b261a11c47098543192a3832af6ceb72bda57e2afdd4e7195643e6aef824d21f2458aafcceb7195533ee67d8c9f056a31aaafbc05d044157d67fb8235201157be65595ed8582374275bc15f1d6e0c2aaaad35b00dd3ade16282b918c23adc3f8553380b2555275bc2c5057202fc2cb8eb7187e3ff41eb8caf0c36458c80590e926ce452275bc2c50b621654958845b2a651fc616282c9192d057e18595ef0fe2057c1a482c72bda37441b787411d6e18ec23a55f397d257c670c85191c2557be3f88b54abdb0b0c3f88caaabd7457413f90f6a0bf417c3239060abd3456c323915c8fe30ae416582c902be2cec3f8874108e91fc631d8afa82bf57a45aa87f10c0257a41a485970b2a057c31e8b4506de118c75b415f8fe218042e395e90692187c31d84750e72057cae447f1abd20eacaf595cf16aa0b1c12f850506921cc4394861f0c76083c15284752bbe030c6e88d9b1abe02045f48e190e0a1a2c09387f11bf557aeae395e9abd2180412a85c705960b1439c95eb0c362d62af5c5b12292402caeb90e8abd30ae416585b10b2a579c12f845b15f60b1416595e3854a54ceaef95e32a664522af3c2c52bcb0b2c57155e38c8e43e613f90f8aa2702cca8955e18b9e3ecc3e0c7c10be1577e8058ff984fe3fe2aeece7b201921e63a981d510f1576e0ea95d988063c5c36155d7808e50eaaeac2cb05922ceaaafc6810206145c86847f1ab5e040c3f855258252049c6d14ea78cfe3a9c2bf4e358cfe53e2527c1d702c5292e33f8e3482c71a84755415f86de0202080c1bb2a4a0aaa06ec1631c9102065aa8e191b362fa45258a4f1abe37bc70d83ed024e1a84aaf800f8cfe1d1c051856b03a61afc45888a70f3220f40d6953710fa05240a6845701ba020436680fd0202018c0af800e960705c40b383e295db575457682b31605575615b82c318d5574e55c82b7175d574658c82b719b9573e5aa82b71a0939061c882ee907720ec0e08e4090771cfc39e8737038e20ec1a355cd8a323862a79cf6b29e5572e2788d9aab8b374415a8d04ab7f353c15a8cdc89e3075c2784eb7856e34ac6758cdd175e3adc6924b45ab7e2d1415a8b029d6f076c278c5190d42049c3a895c4888f3adc2788446ab932d541638dd099f70b041598cfaab8f2d541618caaa6c74d8c45d8aecab8b15fc43795638f2a1fdc45595c4a6af1b3c5e9531d805e4c72223c63b0e7e1cf422393570036558aae2cee902920c1435f55c38eee01a2ae0cd611aba2ee46138d5b2b67146424b531585ae3ba275bc63b1d6d13c631d873f0e7a13c475d801b016e4c5286bc1030d02435c32390d8ab5f040c3408320a7bf1d1c33f86be9e0b1cfc39e803b00ea3c149ef55a98d42049c99d559fa5ca071aac9c75103ae14642bf40a78022029aac8c12f05dd560e1c78ffcaafb063404e52e3807e4b8aabdc529012e4b6241ac835112e4032ab4d537114d558e02d9315a8a24c541554eb79d7610fc00d80b71d6e51441ca82aa90571f144159332aabf14143a0554980f61cfc39e801b268a552461f5555866e088aa38c1dd28e1116e22d805d088555261ca9450aa7b) (q (ReplayFast.packedGroup 6 0x4f5401f909a8be71cc4394928b0e0e19fc70d45b185922f52033d32f00cd111e144827b061618ec05f82270b62080412a8211054a406c75d91bb006246cc037877d111656f416491b122390c2e31d826504b6171c1008211054a46f480d8ebb2356549c02491b285a716740af827b05120aa405f8d4f044e0c2c2f98295088e0fe416987e1111603540f280af0e52104c11385970b6216546af94972136171c12f82a508b641a48dd44478b3a0aa4223830b02be0a1c3bb47b780921de69c895bc8eef0d246e88e1929ea57ea2f9c4470b2e165431e859d055211acaf18d4e888f1ca42ce82a9290e0c2c0af827b0512353c22385f304ba0a9410791ab1ba20d4c6cd45f38e52521c2f98257187e171c03880af0b3a166c2cb873f0e621cf406995131ffa4cfc34b8169038e03b41d2909b1abd17ce12d82a5041e581c8d544478e52167467082a88617111c185859d02be09ec14482a9017e353c2cc872929fe07941b784132c2e4d4c057951b01aa089c2d8859504be0804152845b203646ec8d191b3006201242e680690eee1df43bc876b11161edcaa685f31ef6560426e8511060246f48db90772c43134429353538b3a4d4c154561f81aa097ab0bc72903ca104c2cb85c701a2585484d9497807e525ab0ac4711ab953fe22382c90b3a44741545437812e4b5a810c73f0e7a1cdc1a3839b038d111e18583490b3a057c1548d4f0b361cfc39e8729088e40840f28413286e02bc8d8825f020201cc0e3812129fe53ec28c8e072a264b62a7fc0610eaa4fa28d8c63b0eaa09ec14482270b6208041298211054a406c75d91bb236600c47858f31236150de185859d1a9e0aa4223902106de15d41a482b92b894d4e2cb859526a540860eb875506920b242ca87372a9215fc41a886f0c761e54a9e825f187e018497d94ff024e04a46e596151b15111e0eb8575061616740af827b05120aa46a7859b0b2e1654394861f0e6e179c2e382552042079420994370a0a53ec28c95e31c0e358422395130a02426c01f92d8a043075c164861f2a9250da185c59d05520b2415c815f04f60a246a7830b0e52521caa480d52041552628c8dd286170b2415c859d02be09ec14482870552353cb0f830b2c2d3386a43883486171ca4a43859b0b2e1cfc39e85c7204201c412b830b19c202bc61f8bc124a2034c99f909b1a9133e635083590d85338639494870b2e33f4670835929ce46aa185c0730e52521c2ce8737068a06e41858cf8a0431ca4a4380bf044e16c412d820119f218ec10882a5041e406c75d91ab20422f0c8d9954903fd33e62cb85950c7a11ac67c561f8512187c0eb94370bce585e06a8264a86f1d54a1b857ea7534ea40a454858ff2049ca4252f58d42049c97a561584a616742cd8329026e0d1c07a92fd04d61a5ab09d53d04bd57e629584850a51573e2e98438aa93012499854858f320532a16c13706894b5601c81fe9b53007403b48c386460dd2154cd4f02be57246d482a9050e187c5aa8be92b9e18ec6f7856b08ea4dc49b4834906de357c6cd8081024e0f6c1eb8c4b118636ca80dd023054a406a6d4c7291b524c249e694ce85530a2415452b1881e4d2c0f083e285530b2c15c827b15f616642cb863b08ea4dc49b481e706de4b8c154825f0b8e4ac2154c2a5055241dca8d8b0f0602468a958d09b161d45b61ec870aa0d356f48d95021806200e48104e918ba63a4281bc2ed074939060788e409feb073c1e588a49e0b03cc24d4d4f9e0a057c144827b1a9e3fd4114823f206e41a42cb859529ce50b48b64ff59e0a11c47fa8caa830f1ca40f28413011e06340c34ff585723c146a7815f04f60a241438c610e52079420994872bf202bc04880990e52079420980bf0e623fd408094510a860f5c6048ca9194e4b546574ff58b62165410092b108b640dc8d894852365353e0af87f11fea0b040fc8d4ea06f408c958901a9feb1fc46554e7b9cf63fd41809036a81b07442a4940d0bdd41a604b872903ca104caa4948691832c0c2a1418783ca1ca4a4380af20d254720c2c1850332061a37fc67f0e921e843d288ab11824e2437f87172c2d584629093eeab071214a1f414f8d8a22c43cc814b829e066c0a552c1820a4efa86ac1a1030142f6b088c809e0b3c140af50698e621cf439487372a664bba782cf052c2a0b14782d61311764b8cac185c72bca3204144827b2c3e303c57685b11e0a2e5c07e90d5217a3fcc83b92c1256241a2b0fc6770756165c1ed83d519923ff464990770d9e0c041c48cc70ffa1d1cb0ec8b90df1586e2908740ab07584c97185972bca3204144827b2137426c18c8301237a560c926509ba1b241dc1818ffd071e426ab0cc5551eba4d440c356178c8e1af2b09c8bb0e52104c9e681b10366584cb0b88bb0e524f34b0c8c81181e2e5c143828901fa42c2b0cd60f2c220a1c14482cb216203f45505617858a58560fc8b1985862c62b09c73f0e7a4bac443c03f110d58461658adcac1f0b141658abe8f3f1d2c3cf560d888602dc155560b800210a2b04ce4517fa143c71e5591abbe0b2c5e4420b8ba6012c415820a9077374c1648e188617166c2cc8737036a0d1441d95910681057e0af80d50615581e6e88d9b06a62fa2185c30b1b52057ab02c2c905962d1a877c27f21dd580e0b48696abff34ac15b8b7cabbf) (ReplayFast.packedGroup 6 0x1cdc09b9625065210849c081f303ee0d1ab12c6350c721cdc21194cd270207cc1a34af1ac4a0b141658af09de3075c3a585150aa215ec436889f10de1fbc1e781030d063bc41448320a9970f0ca654ebb8e6e04cc98581371d765334281445b8bba116ab5dc1cf0786100ab5cc1f304b55ade0ed857ead6b040cb5856b38b42169c31e41538d7e16d40a94af9ad224ee20a9c6a1024e0fbc3a381cb0fe61dbc43e95091dd2054c57c56b1824e1a84ace448f891e15bab49c73f0e621cf439b93b925ee07d40fb9692ad5f0b9c9dc56ad88ee214ca8c527d85ce0e8c93e83a4ad571d2c07e855521a95aa609b8487068e57dc1945693ad260d1ab53c6770e715a9639884850a790b6e1b594ef0cfe0b6aa5ac1d72c6e4edca5a566788ee599ab51c3b7018152d628c875129695a8601393b8ad3f075cb44569d8e8e0744b40569b8b5218f2b4cc44306515a5e0aa83b726f15a560a892b4ad2706e41d456918e621ca43448704ad1f11dca8c568d839603f4ace568b807e0452b44c1270d4259bab43c1f303ee0d02b42c60f29cd5a0e39887290e115a061e89680a1ab072c2bd886f10da1e549a790d502915a062aa867f0af315e42bd567f8baa17e2b3ec36f290d22f631b88bcacf70b9c1a1567984161162b3bc7470cfa1afab3ac8b1114e20f43f9845904160cba866d0cf0c8e4332766c48b1d9959ce9798e6aace307d40f981f702020ea2096c8ab025a19dca7c566f82061a04ace566d841e59a409b92fb068e5334194566b891619d2b34c20f04bd599e33b8674accb121cb31c4ff09f604d422154f78846108427d531d824e53dc185931d28e953360fb84230ce616ba0dac36f299a083c0da54b5861653dca5a947489cb00ec03d412d8d4604b4398873710a61fdc27256618d121c22a6dc305223d4fae28a81d701fe4fac9da471383ea07cc61f414f820617b43a785170d02053a362d2d90a01139627294db08ee0b5433a46c18d8a1c4c360565f890e13ea125c24b04925432b2ed65d056a5962b2eccf7056e2cea667cccf056e2c32b2dc0bd038d595e33f87512cad596657d82c719ed220e16b888298db1fcc7744aef95de0b0c1598b0495df31b415b8aeeacaf15dc2bcc86f10da22ac44f86bf0e2e4e2226fc4df0af159560458274abd738746ff86811ac5232e465832ca36f46dcaf556539a5234bc66f965189e233bab26d64d1a2a593e3418d60ac9b19fc33e8cd4ac9703f4626564984020972b23c6cf07115916455889f2a4d53d61b594f4aa4f19fca935643ac860b041598cf6ac87318415a8c96a36f09ec14491b6ac830904114901895f31b2c3d8c2070f61057e57c847302bd58f61268233047e439a811c27b204558b63458738998b075c755867d0e2e331257cd62d15f2057c318963cac7f2a8c15a8aaaac7b2cec15a8afa830b03fc0c2562d95f2057c31882c7056e33daaced59d0d7d2be657c8b0f15f22ab4b168af902be2d5c2fb846f0c5e1cdcb1e836f02663aec5a983650a324c3c294852b1cc21722b1ecb5306ca58ee2788b1eac73159c7cd562b99d20b5c678561d81fa58aaa0dc3650ea21464b0e4af9856e057c3188ba302be11bc15b86311a06057cb16846f056e18c43948af903c24d2c1a4836f2b892be60af863103a60adc398872919a2305c07e962b1a12506c6808af91a0d58de28c96358ea215fab19c023003a02f2503c56b0d9e0b5c0938a06a1c34fac2bc4af98aa6074c07e83650a321d44870950a95b758cc56d82c105662be256dd63315b60ad4570563385860b1c15b8c5eac632bec1598ae2ac5b057c318962d05860acc57d562d82be58b4571562f826e0d1ab16c631056e3182b15c3d12c312b7656e82c305662bca56ecadd056e3172b14cc6f056e2bc2b13d5e31985544ea899450abf757ec607562599920b0c5bf5623ac4a588c616562581fa03fc6ba56238206314298ed31d2a15263635083ed0e52187c6ca936d1b7e391c16b86cf0e8e2634774561d879a588a37fc7290c3e36549b68b3316f61b3ca9b867f2c390606350874f0756055c7cd8b3307ae2dec2a786ff0301588e0eb857f10da4d3ca80c0fd2a02542a7cdc3ed1f35585e15c82cb15e5581e107825cabf70b0c56a55e385862ddaaeec1d703a62baaad9c2c52b654d4616282b918b9137e9a884de905b0124aa6882d00d139ee73d95dca62b560415b8ceb262a33caac0cb27166a4c560939314aa4f1be438b86beaa37331c1618b7c96332c6485e54ff96ee0adc692540f95aa0adc60f5407858a32b29eac2b905962c129a9c2b905962bd299ac2b905962bea997c2cb16ad46f60d78540a3772f6c1638ab8a36711c45aa51b19c32145c6fd488391060e22870c1a121c1468e0dc8346a137049c774506983a20eeca074bf397ee2e34a0b8bf2a0ab1d44185501b824e39d607e87769a9f1a7c273430b83ae0c2a670c7550afd1f8609381488f5f39d482a47778396501c0a445f3a66a1a1a223c25f041e0dd4132430baa1214643d742d3826a0892154c5b117d1057e2ce82a901aa0b4c2ce815f04f60a241548d4f0b321ca49a980af0616111c0f2836f0826525ca8d85f304be0a9483b91a306022ee22f9c5970e52104ca4b85c721362ee2223c59d02be353c144827b05a64d4c18582870552165c223825f0b8e16c470c8d5f0be6))))) (q (q (q (ReplayFast.packedGroup 6 0x11c410c80811c2906061658b57010308640c08b61030e11c40c0863116c24db4394861f0c7608640c3898d03c24d2c1a48080931b18c40da95c6830f18c431d8e2b0ad626346d381b5030e589a4c6c7291afe07849a58349024e26325b0cb610c6206046af4b6196d211c45b4936906924dc431881810c76187c5b08b7b036a312c3a085211b361a84a928505039603f40a487910fe60cb416b808116c70f5c6d94b6196d218c40c0863b23622d845bd81b518964dc41eb962326d20d241d581cb1b36049c0a48b630f261a043f689951b652dee31895c696d3086431881811c2526063a3898096c72d8c6dc8e230ad65a8a5b0d6231496281e08c86910dff418c2d8c28921b1060610c81812c2a06042d88187036a08643948d9526da521c1a4874f0c76187c2388db11c2e36646f683eb140d061e31c81868b63060410c96150dfe06042d882190e52079420983d707561c4c3a7815f16c211c431d87310c3e1cdc6d88a491b3237b49c0952b0d4215ac7cd86751c152d86394948706921d3c2388d99189237e435081270396145cb3749818396145c07f867d2d611bfe37f84710301242e245943e8dff08646ae85b10e520604a4383490e261d3c10c815f0dfe18e431d8737149236646248e1727021a8409381cb01fa19fcace85052cca541237fc2190a560464348955f1bf116c639481812cfa086423882c51951060616582190c761ca430f818103c24db46ca934b0692579c0da86ff161e1d3c16585b12c222c7c5ac8b4f26ae2cb22d8c2cb12160b2c58f86a10e9e2d2c5ac8b4d13022cb20c0c21902be2da40c082cb0b622c3c9b883d726d20d243a782cb16c21d042828b1f0d42049c39c86770d121afc45387f3065a0b5c47988f127012d861d5874f059622a4249890b8a2e2d32249c12709262d845638acf1dd21a0408187f50fda2652454c2cb163d16c61658b0f0e6208640af86312cfe2da40c0937107c659c49b4834907561d3c16585b10e82141447d9381163e1a845ac861b0cfe1afc45388a90fe6227ca8486f904021b34080934716a116c616581190d22435c56780fd0b610606165863b02be242c4848b2527020d640c04b69858a06d4af24b6189260b5c56349818ad655a4b3b46ff8e524f341d5936d0e9e2d6c5928b1716f615ac350861b0dfd16c65b381190d22186c33f90d88927072c09386a101fa59bc0a48b2f0f220b5c63641818e9e0b2c394861f0e6e2d6c5928b1715a615ac0e580fd0926141428b8b6916c2121c27f81b90362104c0c0934716dd124e09386a102925ac43c886770cfe1fcc5bd832d2d060f5c16b8b32843308643188be9092608642d8449384322fac10c863109262fa233ac48b27fa19d2249c15f043226041628b950e2618c4b3f86390c761cdc494938109261414a7994fb2cca2f8a249c71312524e040da8bc50ea21ca40f284130756521c1a480af0c721cfc39e849300e201cc9ce8c3f0202071c82f813917c6008c09694512a3a21bc1eb8b891eba2fb282fcbc50d422ee4494863b17be1d442b282950e62187c39b84dd09224b64b07826b0d7e0ba45e686770d023e6c33a8be1090a2f92249c71312524e0439481e508260eac3988099012e2e24048849704be2f94108853d092600b24c0c63104322fa410c87f185962ab210cc2190c62386410c82c91ba61ca43f8948706921c4c10c9407036a1d5431d863902be1cdc6ce8a53024e4e044c0806125f64fa428294f329f6597c70349818c621ca43f881e5082608646b080af280e057cb3f8099292e313412f80fd054a417a3f8d32f043308643f8815f0c6259fc4c0931d06920d641b596071b254c764c082270fe2572c05f8631052a528c98e8d9aa947260431895cb02be59fc06a9668a85f19a43844981843218c49864219ab961fc4389851902be18c4a178a5104324e023f8c15f13021fc416486312cfe528c1a483592c0e362aa51c98105920b14ae580bf052a528cb3c8d8aa947057c4c087f1059218c4b3f86350c7218ec39b96692cda0184a7881291b9526064c0942f8e52572c0f284130756521c1a48713015e14640af86312cfe15d431d8737285e025c04894a304be4e0415282112c4950be1a4873f0e7a018412994f1020250baa51c1d72c6e21b49a781b50a321d4412f809904020c2c4dd9501129d2606ae58729290e0ddc4c08519043315d431d85ab0e52521c1bb81e508261c4c057873f0e7a1cdc04b80912946071c08082a5043258968db802d092214a24c0c729290e0d24389815f270258944c055cb8c625724318963b2d8206d4ac895caad8318c4ae3963b8596579c0da95df2c762c3a98ec1d72c6e21bc45585190ea24c72b5fc27f21e1417e82f96bd851209ec83b567983ae58dc43788ab0a321d5498e5675a7d60684b3a552790da227c43788ab079e549aa2bc1d72c6e21ac3fe886f11561fbc1b285190d02040cad786bf2a1609ec38b9456aceb03fc9df550183ae5402a93c61b2a4d5606593835901fa5604b5854b586b252d2ac0cb27024e19dc33f8b7f26da5a0c1eb8ad52b0203f4ab55563824e1a84ab1560f916221cc2bf819d033659d2afdc8372cf127ce492835913e5260628c875103ae18e41628973130204a4a8580fd030e251285ec8df0596262a58cd0bd058a2c62ad9d60f2bf5546ead9951aac4b) (ReplayFast.packedGroup 6 0x2040af81d70ea214640968c1f1292251c608862b0c5a16bc1b2821918261a84093966f2d22306210cc18726da020409687df183e057c4a4862d0c56251c2d785190ea21cc43948737043252441eb8c152d2230441d5875128ae306210cd36d15823004b5b836f10d64d2c20787fd035e06c41d583d70686305416a94cd267a150460d412d830e1f7c0408219025a0d941ac8cca825b1ddc316862b01021f7c0c3821902be05fc096949107560f5c1858993132e3354b4885ae861705fc28c87510e6203f486a854912de0c2cb4893b9133a31944cc430b8a321d440eb8ce52d4e5ac2096c62d0c5e18ac28c875102be187c45f822728362bcc4c9899719a6332cb5b85af01460c2c437886b025a57ea3bbc0810fbe061c10c85190ea2075c66e8bc919d603f409396b1029219dc3c896830fe60f5c77482d719e508669b6815f0e520864a4394912cfa0d241d583d702fe2d843bb88e11326265c57c8cd491c314643a8873101fa43542a488e32d223cdc4b793b9005225b408a88e092df108c29e89ac91c72da408c88e183f21fc6824827f20c11dde28c875119ba1fc467980fd02aa43542a48d212d4a346c0948776843314640af87310e521cdc10c862b0c5a23841a483652696103c0d781b107560d0c24b94cd0a823362470c62d0c5e18ac3a8815f0e521cdc45f836f02664d2c20781b107ae0d0ca66941b15e6334c66680a307d60554b4c8fdd19ad22fe0bf875126da057c56e83cd117e1ce43448f37013a0094b5048bf96d20b0c57e4219a83633720c3c0810fbe061c10c84730132307a10cc729030e079420983ab290e1f7c04084730692349469685192d5633720c3c7df0102061c1a4836506b21ca4207934b03c206c40af95d119961cdcb438343132e5abc1f141878fbe02040af87310e52187c0c3896f0432260431788bf135e26c46948c1d1a1a33a49dc87471b2a4f342b586a11d9a33c466d83ab1f36347a45fd6530a321d440eb87310e52263447188e115e62b0457a93b9079e558c6ca8ecd10022bdc45f8afe931b14643a885650e52187c6368d95279a0eac4c686a109e23334b5b953710d5263639889991336332c9dc8ecd2cae151c67349819a4a307c6968ceb0aca075c3a885191b2a0fb43508cf30d9e574420ad56310fd08664b7815f0432340c0e58519131a089c20a8b072d3a2bca20ad6530a321d4431781cb0c3e5a742aa8ccb1326265c669857b2772028c437812d0616082c20a496f8e5226945bd89a703c24d2c1b7896f16020b0c634496f83ae14640af8729134e07846ca93cd26960eac1b78add13021cc433f896f11c6238457b93b90d9e3b3465f854715fd25be39882c312de25b49dc8ecd2cae151c63349a782be1ca439b8949128e30049dc836f2696103c0d8967b07c526960af81cb043218ac317862d134a2c046948cdb05861d1c33f80fd18d23f9c1b78ebb1a3126960e5851902ea057c3948737131a0dbc9a5840f2d0e06c41f1834305ce3cdc9dc8027013926363a88add2d02260663782c3160d08666928d2d0a325a74ae841878fbe0204394861f030e26044c6862f134a145c4d393cd075608645808d2919d2336c0e987470cfa5ad210cc5170ea208624d3cac11846304c60e81db02c5269657e8d11134a269c68b8ce51a1614641f686a1024e003c66a498d9a4a34b46898a4f19d526064c6817f1a522604674418781021ca45038b77030e0dbc9a5840f03c20eac6118cc51839061e60093cd15ba0eac0c382c316023bc45834187830e31a2600cac1058630025bbcafd18320b0c0f08b7718c52dee60f8aed03c22dde1b7934a940f02040ba898d01fe020408c8691140e0dbc853964d0d02337a503c08115ba1a04503498d8396344468b87510a325a0466a47f19a4a344c0bfc75102fd1f7e04087df01020ae46838081266a11c43f88081266a0ae45bb898d0e5259f4a43834926da0ae45bd8c1d18db30442788c1296f70ae466887292cfa0ae4a4883ab07ae521c1a48b7b19e233a4632c15520352dee394967d290e0d2415c957a96ef1ca404082c505724cd43f8936d29220eac5bb874f290e0d2463493511802075c28c80fd21aa152463396a518ca04a4a854b778e9e521c1a48b692cfa2ddc28b85191a212dde3a78b77183a3044609969f18312dde3a781cb16ee59d407f8cdb19d21a04b584b779a2233942788cd496d331a4631967518011fc604082b90fe2341a5b0c60f04e51fc63f8808108e24cd23f8c63f010220d415c87f1131b146468147f18e524cd4a4383490e9e0ae416287f118d234a4b3e8ce919b61a84093867f0d7e229c3f9832d2c563654b468c1c8fe30ae46688729266a521caf6967d06920ae4b2881d70e52521c1a4874f2a4e58da10cc1d7198a33bcb448cde830f318c6628c6e82ff14640eb855301fe4ed49f5886d03424d3c0bf40dd9bbe0b1c5bb4081810211c406e418182521a7c28b83652cdd020604082190c62384a040c2c90102086488e80dd810218c4ae4408181ba020410c847117cd037631880dd01022fa206ec7f101030fe410c863101020604722937103ce0eac0c3936d08e203720c3c631043202040c08e4526d24dc40f3863b1c5a15ac62c81870c6208642388e44830f0d241d583f916fa546c0da8dab1ac2037409380fd07ae5a8c6e141818302)) (q (ReplayFast.packedGroup 6 0x236c57c84928b6b0d9415b817f043223b44778af9164115e604080c101f604b420a862b26da0adc0af87310e52104c0d7857916c216d456288d911b62b1c16b93b904d20ed4a1791a08b6b0d9415b87310e5205fc1e6821911da23bc59094990e1115e61d3915504ea008ca1782ec882b18b4315936d056e0acc0af873f0e621cf43948737082a0eac2bc836f269606bc0d88343068a53342da88db25ee19a439c45b586ca14643a8873f0e621cf439b817f01fa43542a48541120e2d7cb4892f68af30d94316862b157e237446f817f0b5e5a44572441586ca4db4207836f157e237446f817f0b5e598457242918c561cc439483d7081e49f41b788df2d2504b607d936d01820adc15987df0102057c394812d290e52441a483ab07ae0a446618c571afe36fcb3e826902aa369c16b909b2a2e0e1a148d49107ae1ca4a43834926da1bb415983ef0e62187c39b856503ae1d4428c8291185a279c64089e913ca278c6a3817f2cfa09a40aa8d751a761a8409382071ad622f434482e70cea35ea173c565287224c2103c6a107de02a47b787dd1162220415094750d7e1b4c36a82070b6a17ca148c5190ea2075c2b2949107ae0eac394948706924db4159861f05220b9c6cd86a12ac6200410c8c3704d20b5c7cd909b070e31543fc815110aa047c23b84852a32314a10cc7510a321a84b53821886171a24b3542e78a321d440eb82e70d42049cb378c5118ca36e2173cc3302fe3682148c5190ea21ca4a4383492cfa303c649817f01fa055465a90d50a9232f4b528cbb025239d2096d4ff0a321d449b68ad503962bb439487372ba20d9407e83cd21aa1524ac08b7106de4d2c20781af03620f5c08f92fd068503ee09680c101f611cc148421981fa072c35f959d1162068410c4291856e2d4a099c72906de061c958412d81f6030415987df01021ca4a7f8cc3290e59f41a48da71afe02643ef8e470cfe1d1c62b81cb01fa57c4b5840fb818203ec04087df025a18ac317862d08e604ca0a9c67f0ea215e2099c5190ea2075c2b282b702be1cc4394861f02664ac41a4815306de0a4456c8913122a2c6c59c8b2b0b5e0ed435081271f3659bc5ba8ecd16cd0a463a881d70aca0adc1f7829115862c2c5848b1111ce23ac36786a1024e058c05485af11022c4c0d68ecd02ba2c52148c5190ea2075c2b282b707de0f3c778867f052215e428c875103ae15942a3830b0d42558c43f86cf165e23c447982e716610c2e47688ef16422c8c173cecd0b5d0a465638ac50d9e1a8420a41538a32075c15b82b32c522b741e78ef10cfe2afc46e8ae511be2b7c2d786cf1d9a32fc2a38ae8826714643a881d70aca0adc15983ef0e52187c6ca88d915b22b0c55f88db159a16bc1b28ef10152061c5678ac50d42049cab1887f0f361b340a8934715a104b63a885650e52187c096809903ca104c1d59487069214643a881d70aca0acc1f78c5b185a303c33f967d18661a84ab196b10d7e1f44437887f114e15ec37787f32a12426c14b8301052104b615b83ef0e52187cae88ad516fe2bb41b281e11b2a4d2c59a836f0d9e4c54a358b2681f705d428c875101820acc1f787df0102057c394812d03ca521c209834907c605fc07d862b0c5e04cc0a982e7061635dc6b68d3f0152049c33d890b1af919ee2a4815725690c2e3a8851902ea0f8c1d581d70aaa15ec437886d0fee4d3c24b830b02a23e42185c73129ce0ea416a9339213650fc69b42e78e6218bc173862b06164ee2173c3ef03ea07dc4dc89eb05ce272a185c3ef004e00ac4f689bb139a09d417682e78aaa049c05496950751054e31683490a321d440eb87310e6e0dbc4b98c8312e231e42aa93b90af60b9c43796a910a622ac63d84372cce5462099c1750e52079420983e30756521c1a485190ea2075c39880fd2d0243542a481532cfa0c2c33d93b90266242c7084133826638ba33dc1f503ee43e4543430b884650fc54441539322263c65c8cc112164ee207dc1750e52079420983e306f60eaca4383490a321d440eb856507de187c0a989e713c6360c64085552cfa15ec86a8d3b10de21ac07d86a1024e1fdc455887d0d7e542477486c90d9619ec3d8415382ea1ca40f2841307c60eaca4383490a321d440eb873101fa5a0486a8cc92aee59f47218133a9b205c4a1f94a7286504b60ba82b70fbe02040af87290e6e04b4099834906ca577c207968715ba23ac1f18187277104ce31785190ea2075c2b282b702be187c0bf813316362b7447388eb162223944748555277202a42bd865710de21ac45587fd28ca2c2c0c38b090d42054ca3a41878e521cdc1b782e7269606c41a141338a321d440eb8729079a03f4b4090d516ce244c48a854927722dd49a381af1606104a096c5190ea2075c5bf95d106ca5a02060c18726da1f7c040812d1a4a307466d862b0c5e072c1b283cd01fa34342b580c119d2049c0998b0129220f5c678962b02aa3ba43fc82198f4a05f2099d36d183a336c07e87310e525a8c67883d7082606bca7383a68183020409687df1a4a18bc0c3936d183a336c07e815f136218b431589af0b5e1ca439b80c116025244b3e83d718d22d840fc969102321fc2060cd0d0ad64db460e80fd079a0d941618c6906de04cc9a5840f03620f5c1a18cf1299a030409496991a3104b60c3936d0fbe) (q (ReplayFast.packedGroup 6 0x587c068818d27364af411244598e5203ec0f284130756521c1a481330fbe061c7248c591ac211c472295cd2d55105626a84db0cce1a3a1c3c42309a50c2ea6684d685433dac70a421988e203ea0c3c0c101f506061e683d31aa5058e09980810fbe3412060c471018104ce23980fb8102057c07d812503020adc15c8abb11aa235c55c93b902662a940c3936d153e0f3410c8aa902aa4b04b488ab08267060407d82b705722ae40af88d511ae4ee41598aa1157602040928abd02662a7c0b1818788de2ada099cabd0e8e18bc557856b07de1ca430f8d9528f22aa41d58aa502661b3c1348aa70d42220a0b1c0fb03020adc55d874705722ae43178aaf0ad6057c46a88d727720acc55083ef0102049430f873703a20a445548187154a2a9caef969d0d42058c282850d15622acc485848709fe2ad409081570d9a3e9a148c55528ca20143d290688303020407d8bb115460b2c5d7818108de2eb20c0c15f1232246c55182cb175e4ee41618b8f024a06049b68b9b17060f3410c8b9f02aa4b04b488ba684331cc439483d70e0e51dc33481af22a906063178ba50ea215ac48c891b27721ca430f8bb303022e0c0f08d9528f23abc5cf83ab173604cc1a486cf173a2f4c3508ba91f363afc5d5418183b6246448d93b90e620f4c7ae961910da4d3c2f78f91175605442a0848b173604145d34125ac7e0adc1638ba081f702043ef965d01f657fc237815f024a0204b2e80fb04320adc48787df2bfe24449dc8b810c5e2d7457787290c3e28ec5bc874b03022b5c0f08d9528f23abc59b83ab1ac204cc1a486cf04d22ca45e9812705ae2db41c48ebf100a2dcc0ae8f6e83030494040965d01f6086415b8b81056e2de451d8180843302043ef81252cba03ecaff8aef160a11bc040815f136a26dc9dc8d2f1a4e086461081e11d5e04cc1a495c48433074c0c0d61d1ac10496092808104325962092c08104320a445a282b7056a04942378b42824b057c15a82b711ea2d1447b93b915b6089c586830b15920a841b2851903ae1d44340810303022cfc2478b410a8a23344378795109a22ac0a4814b09921b0409285b728750c2e1b2817f05435a4459e429185222c141638cfc85230adc15a8b4684331f7c04087290c3e1cdc9b682192bfe18bc1488a3b1ac20c2c6108b051a1e349c1e680fd100615ac1508eaf081e06c41eb8cf507d605540be879d106e1dbc22c8129024e10bc68e8ced26164bf428142a195de35849b68c2101fa057c4da89b727720d241b78ced024e0a84b488d148617086415b8b56854314542a990e0852302043ef821908de57fa10cd36d0fbe0204060937126d20eac1eb846f06922bb4ae8940f06de072c07e93150ff21fd43d287ff04320adc59a8b2704d2055416b8386843333cc0aa817c81f7030423780fb056e1f7c5aa420795f60b0c63040fb81821f7c040846f1a0903060af87290c3e03041f782b301f61bb49b6812d0c5e0a44a43949106920eac1eb8219054230ac6b489df13b631fc6a281cb0ad602a4b3e826902aa34e420a81271ede1dbc4028791071a052438880ff040d0a8610c808101f60a44a4883d716c20eac3949487069204b49b680c102be0a846248415061636c220ac62d0c5e1cdc28285172a0a598c5248df9148e121c9dc430b82aa09a407e85f3203627fc5008af8854352441eb936d0566057c394967d130a261c6068c91277203f41348492843303ec148949107ae1ca4a438349025a4db406082b302be086420a967d184e187c3178d4104d214643a881d70aca1bb41f787310e6e05fc0aa85791a661a8417382a1139627346b393b927fa0c2a150c1270a321d440eb856501523dbc3ee82a103de271c10345799a6a273c4e885791ac910564b9897118064ee40bf969118f1086604080fb052252441eb8b6107561ca4a438349025a4db4060815f082a08642788c2e843314643a8873102fe086407e90d50a9216d413485f32d2218ac211853d13f918ae4fa93b88be7046429590748b6b27c44f78af91b0d1056a4883d716c20eac394948706924db4159815f2cfa10546028943128a09a49dc849302065a446054493ad2216d220ac5190ea20acc398817f01fa43542a4841504d216d4b488493084614f44c144939e6e4ee40148115092516d608c8493a0920a2483b441592ea25dc57c8c8c852304b431780fb01820adc040829116b615ac0548b1726da0adc56981cb05662bac1f7836501fa0f3420a83d716c22ccc134815509260dbc592812705ae06b4402838689274b8c8364415a6da2b4c1e680fd07de1cc4394840f08260dbc0d78b25082a2d84599826905ae41bc6e091a0882b2c9409383650396455416a93390a82426c5b787f902ae06b2148c12d0c5e03ec9b686ed01820adc040861f0aca075c3a88519082a0a4424983d71586577c0bf85b489274db415b8ac30e52103c1a482910a321d440eb85650c5e1bb415b861f02fe124c2dac8e511d22c445858b0904d205542bcc127040d124e3948413035e18bc1f7873122aa2c4458493390152049c2a0867b16290a46317936d056e0acc0af87290c3e1cdc14884932696103c0d883ab06860d145888ac316160b5410080a904d2055415094c9070d124e1b78adc882b14643a8812d01f64db406082b702be0d9420a857907560f5c2da8ac511b2) (ReplayFast.packedGroup 6 0x18023bcc0490c8e16cc126877897633abc0d992ec9757038406f923c97530ecc62d4ba7805e3c825d2c0ed1f292e860ee941c91230ae444848518a8a2142592c5c51649264e0e98992973b0d6484d4b8f8c5251025c5c60f248512463528490970b00cc7bf4b7f80623dea5bdc6ad28592dde2f295f696eb0f64a7045338ace14ca5b9ce131c1a15246254b718a0614a25b7c61d2626109235bc6b50d6e1ae4916407b802e007c03d4b6d91a24f0425e84a321912da60dc854096cf10ac5afc55910cb219440e4b5dab1a20625adc5c52aa52d1e5a3908f098241fa5a3c4c5098647fa5a0c74f1fcd2cfe0ab8155191d2cbe8ee9263049a40e2326c75527f21932581cb2f16052cf664b8cad06d62e5259cd02723c208ec8b74ae98b7201245744b37a0824054117900496674114598d033048e444a557d42328122aba597d63d2c8257d2595c243201d08e65958b1720123fdc11c8ffe962f2c5c122822b20312c5e58b903a96572cac12782370486439a595cb2921ba08ec8954b29848e08b48c14b258b7a16dc8b14b238b7216fc2e2929c9643177c1104b17845e404258ad3190b8617148ff4b1184764d9a586c65b0d0d2c2e8cb828324412c0e585903116063fea585cb0b26ee436a585c247045a45ea584d031048a3fea582d10725c24412581c247045e403a580d0331ff60a0c80e4aff845a443257ec3290a512be65ea85151b912bd66568ca90a322e52579ccad1946144c6544133854a04ca577d05b027e449a574c031266207fa573c89700665552342c037098e1a123e8c4730fa125c6339897095bb16fc0ff4ad98b7a4a7a569d03f251244f493780331e62511c7bd4ac7940e2b1a568d11123360a0c9154acda3260a0c8824ac9a20e0a0c8ca4a07a566467414091128b6b281c2da4ac7a32247bc141910289bf074426f4ac586b25ac22dac8030b69276e3a989db080d1ec61348fde8a1314243d88dfd0a16381a560c73f0e7a3c1255fd0c7095e42ea2b9c1570a9215ca150d4f305422f9a55ec757080d27ce280867491d323a41b589f2955f1d5c32646b5a3ba487c35a922295531d54a2c4aa781fe2fd2544c5191b9d293e0ee87590afe4d0ca724a3b812250da519cc490a322e22503c80303aa073c5c549f58a56122429449b98a0a26e24f8c7511d4d10de3a8850d184a10da4e1c9c31dd1201e1f586a106a20b5c46287fb100e279e774838b83420e2a4f1c67d0a26154465f49dfa7064e224edcf170d81274678b93de939f01dc12f49cda612097a007c3650a221a7c094800e9397012c10647778eee09924e3c3650a325aaa38dc0fd024e0d6416b81552d46426c38d89c39d121fd2445c78f111526e63158674936b099419b825e935f58b457c49a788de2d4a4d2c67f0e8e07641af9539133b3c5ca7c49999292097a4c9c1d503962b224c6d51f17c5261e84f92310602448a4c2c1dd0afd030639f873d01824f4c112498184ca09742b1c03b0ac525de3a8869f0a1a51524b9c19303d125c607a849a92df35241b28bd4917f1a841aa88be92db012cae74949807601da4a3c9472af20dac1ac8b1c928f2d1c55d83531651251633f868116cd0af648682bd11e9250e21e805e924b072c07e950292335a7470d4915922a24646f182bb1a55246695d9398922b2df495d8b46854353cc15085171bf1242e07584d291ef4bf4a4d84d491e740841ba48ef970e0d545c244df82aa137a474c9f306aa2482472c37504b9238e0b6960291c314ac98748df8ea6100a46dd60911be236c5fb48df8a32144471d48db8a1a2fc2466c66905d922fe3a995d88f3b57a486683010f39220e3a995da81830164060484d8d3e1a846d1480383ba07440eb8b868fbf358c6ae85471ab51f46233848e8f63145c2888df48a132f845f1850917d51e769228647248d1dde965825e8e0f36ec33a46ef8b8e59fa36ac5dd087d122e2ca848a8d97007c00d8011042a4b5c02f46c98182097a362cde5187a0efc6d7467b8ea607547f34675a9fa5412315d4f70d8917ce2f992c31ac20dac48f45f3938628cc1b289248b6b2f640e58c3a8af30dac1af8bb8861719a418544c9822a1362249c7530eae3862247c73f0e621cf43948eef2cfe122e2cb863c890f16f4a1d4459839e0f0cb5d949f02f90ace2d1969a81831cfc398873d0e520302043c087010a071a10cccbb05962b9a103d5e72b8d061e078839105d105fe02b844282c7081c15b963082bf408c80541338c1e09d2096c08d038d03069cd822481030304040812d05722e8a096c0c102662fa207dd4f32a090306099816305661f7c07d8081025a33ec0608cc6825b057c0998081025a4db441a412d82be04cc0b182b50fbe02040bf8219025a378cadf937f187a377c0e580fd079a1d4428c90d50a923774b528ddb02523f9c0a486770f225a0c42783dd2a3211dca1f412d8432057c09987df01f61ca40f29487082659f409683d706920eac62c8dab1b86358472281552b9a406a0bfc13302c60ad43ef80810432061c6f1937f187a375c0bf8dde830f08640af81330fbe03ec39481e5290e104cb3e812d06920eac1eb8c591b56370c6b08e331c8a055428a901a82bf057c040813319f6058c15987df030e331a0afc133010220d409980fb0e520794209967d08b203ec040815f0e7e1cc439e87292cfe)))) (q (q (ReplayFast.packedGroup 6 0x46c7bc4f7f8b56166c349870c9ef70c5488f4f79a15242bc29790aa9ed71ce432a4f4f8ec651dc75f934a9e6f55245ea4f278766278a790d0b1227a0c649454f179e2e0c546ef4f179e2e418c17f904c9e2f0bf418b91209e0b357428c8bb89de3119c673449b8cd6126a6e2c4e909b1336eaf68caa8f9715540e887ca914b336c4524cfb9b8a33ea771c0872cb5271e1e889c69d133a242094dc5917630de0408e42977f434482d830321312ea6b118b8d020a2efa362c6c5175230dc1e58dc497530ec45d44ecd8b2e566275fccdf08161d0a60dc0f525fd2c96333849a96472c8c59291490b66451a5becc1b2c0a2df275dc6ad06ed3ae685f84b721753a9e13a82710c220e9274bc4250b9e3a5a68dc1f500a6108401d8d1a9d1306cc1584e75806e10a2728c5b70b9e4d62723c03709864f6a721c0af056114e60ab85389c77076cb1a4e2f8eb64f42084d3d9021138b6356962e9c574744180908e8b6338ac18085b1211d38ae8e882892499388ea5c8f30914b22948a54e1f8eba161206cc0d92611381e2d085990bf13796111938d00aa4b9a6f1c303062a0c648494ddf9bbe0c04189923a9bbf42cc17d909c9bbb083c1584ddba842031a6ebc1272b462e7242fc3b1284914e60e8854926ca217c29c4dc18f0a0322085c10b0cc536fe2b8947a9b7316842cc85fe891b127c08c8b46833b04dc356930b068e083c1bc416b82d61232066c0e70235031e063819d0199316e3a7880f102222ac44a8c5b0d8536be1f681270f51369e72d8e5104663ae26d1c0a32a6136860fc8ffa9b1f0adc05080c89b0f1d8c2074d7b8dbe4dca6b6cce71b7535ae18291149ad31d8ca434d678b2a168434a4d53879e4c5a6a8c3b9025504b6138808b025933d6115822d204d2cae595916e993b0d8403281d301fa513c7e248998eaa22646314c6f9faa318a607c14b17270754a574aff81c633d24f3c72f0a0523962d2859d0bf1229666d9241060242fa2fdc59f0b2e17ea445c5a50b3a17ea400c59f0fd7165c2fc46bd8ea604a4b398c6e87174ee432a43899f463c9c13f8f78865707540ec8ab686371d341af88a5101e5914406422f8cb212020d4c23315fd066e5cb8c0f01fa3202095c35105ae1b3c3a3867f13ce1fac45c831b0df204ac4008283071104ae33f86cf0e8e0b5c1a889e711721be437d86a1114e1af42d985e70fd626549ef8505063600d41c5819b114a0c8c3fb832b173a3ba411785cf035204ac403861f0c82222c5c988e517b2353c5fb48e58402179c3a088e4972732743a08b92911712e42aa8107111617c264eccc3193a353e3b1865483370d4416b819a93cf1fcc3fe89e69a8f15540e88cbe9a8b318c9a18c68916f152c45b4d4196ea05940cb803f295518e61fb86390e8533e62ec843e82df05bc67c4d3f83ca10325ebc5c70bf12f1e5eb836b06aa2f1a5ebcbd706b2363a69dc6fb28c2237a69bcc491e9e2f9a69ac4851bf134be2e3868c99f305ac01646e599f24ba45ce46e18dc21b942d74d2d8ad6159c2b28e290a42387a695c0170052045a694c0132afd349e2eb86a50b5d000e2b585670005183601e946e810715ac2b380830c1a1142687cd171a1e3462692c31916fd34862b585691bd1000e414876b1066206422680030851347e25d84c11fa534662b385651a3134762b385690cb211ea68dc0890059346637885589a2f15ac2b38609089534562b585692ae1344e9d88d118ace15a4070847c9a1f20944314d0d8ed65532685c1b109f933f6024843299eb198416f444f8c12113a273cce1294a139a197c6990e6e0cbc10082b099e3074c0328d5099230b1c6484cef88da02bc9768ce780ba339a676d2bf0449336e66d831906064252674cbb900ca2c3a673c5e508853396354850099bf0e5ca2e4cdd8cfe31da66dd053060a446a66cc63125da331e66382ac99af167c2cb85fe99a719b41754ccdabd619bc6ab867f1bf92a766048065171127b66668a75153a1a044f64ccd8cde29cc33f89d29997567c976466f8cfa593a335c66f0cd61d0a664c6a50e8619bc2814cc7816609da662d38f0bb205fc02e92ec8ccb176c11146638cca198c3a14cc184a601f265dc255277526760ec8753133a101a0c1c1cd07a6060a65cc6df075132460ec83c90809323e0888113278d32360ec82c719070ebc2024c7b81524fca636c1d918d931be34f85110d8531b6a9180ca98d30b4455e4c65825214446a74c638eaa5ada62dc71d0c9d01be1b5934080db01bc000806c98af17843a14c559dde17e2629cc210c0130b6a9a8c2c8dab52ec158863b0da93146a97802d278e01441584c338602429a4d2c9a5195d14c626d853109a930b66ea83ad1b6d30aea9180c8984716843494c2184b6176c2fc4c1f8bb217e25bec2c716f930764328560983758146f14c19982a35241e48d62982b0f049de4c138b4e2f72608c5a102fd2d1e5a391f92452131c8444c0d898647d24d2cc77194a32b457189a5192d270e8fc9215096242220cdc19b0332270a1c5c80f10161fdc3fe838b0659301639887250ca93006398872517c619525fac1371b764bfc5bb95fc853b0ad41d782690eae189c5fa829d033a068ca744bf58fae1f543ff880b071a0664a114be38bea17dc9a6410b82163b8a087c5c50962038497c4109821e00140844bc984aa) (ReplayFast.packedGroup 6 0x1dd480e868c8c9300ac00c811505e6192421187c88eeb19242118eb10eea1f2626a89d28eeb0d2433b8421084603e44f0891f0ea2075cb588fe713760ca44ea42f38b5600ac2cd801908461a3c34986ed09aa03e408a817505e607ec17d81fd032a4082179c423228645448049152809706a4013902300960bcc17b82f5226e413482d404ba04616ac2cd884520724a3c94b8423252214bc53a8421251a343401085a329421f2442584d50eea1fa40258aff230e0c8c1aa81c50449211601385a9084640648a8915322b2038c330852f273e120442588450fd220cc170956f06f609dc87b50198b56166c80c9039893e1a4a80cc42313a6135481d905920320a1c81c920aa0b306a4013904d832a0354a62503ba55a0a2490e5039a426082601c85c50411406601c85c5084649e480c92749a1b34346b05023a24e49542e28039207519260158019093e046c21190390c9212b426192909a1b34341809023207140ee211925524be49749309253041140e621190b909aa430c86290cb0a5e12a43e450239a1a07ec17d81fd060240840158019264d40860158019084649b493c9275215a046c24f9019a4fe082610494a0a01339348ac4d0da012108c8a991512286456468694a127e2457280ac5c525a929d680a9142890705941d0420d8ad2159c241404b8096174c1068323064a4b3491f47c9884629b453987c90c3e14f453a81af0e4a16147d15015847a47da807d3010a794026211939f22b106a680481c50352009c2d48275236d40260d482c7059223ec2398a509a1b108c8a8852f22a525f60e289a08cf7343440c41a9a21a06a48ee920b0846484c2d5802b13920bd48e482ef06f6403a0d4d02d0352482c2119213139225f433b900923920c0433d89f705ae403e4c5852f243919ee1a4842108460ca41b78a4314a628a433d8928a0130d242d5802b05da0cc41b7825f14a628a449485e703aa276a4bec423242647dc91184af09a628fa0d4c59b12fa44340d4824722ee4eec90f4e818b7a225a5b6d31f08552a9e9ae806a9397174c4e5496b9d223a04747495388464f0494c873da1a212c495441df8a0a2db20e2c73d038a077c553494f92a625ac6a8894e954f11c4553473d83be07145148a7329220f5c01385a904ee1f4c39e8737282a02bca28875f290e0eac0f283f7005600840b981c7066e04e4a7b850508e225645248a451276505a4f6c3cd26f1077e0e28a290b5600ac2cd80270b52108c9b6861f03be0bb47ca82770d1e1f4c3948081279a06544f641df8c3e4db42d5859b004e16a421181b50d1e077c1ea82770fa6065404089ed89b227b480a41df815e009ca8e81df004216a42d18413081a1ca430587d304ee3e561ea8f948f0f378c6ef42cf8e9e028c31282cf0bda1e1a7eec33904452a5e28c8a688f57049c1f687ab28552816094850f27d1262e2118a11287e29124c1ca01065229ea0e2c8fb145240249b681c4927724ec5478755152d24ee3a78751151507164c181b503c240640e284230b56166c34784d91316065401582ed08264b1c9b88349004e16a413b8ac705962a2c4f48a05152e13c449d498b8b52403a4c1d0190c3e0fdc2d58021004e16a42d189830c621d8c6ca82770dd63364973822306724f824c1c61f145a260c4c5847493234b6ca4e498b8b56009c2d4801926e20f54abe86eb1fb9260e211898b1322260c85e861b241e48642979226a03b16ac2cd84230d1e134a80cc1c503c210342d5859b08461a3c7bf4fd583c20f6c9ca469583a656a20e2d01d0c3e07842d58021004e16a42d1936d0d2a18c43b18d95269609dc3758cd92a664b9c11181bb038a3f5234ac59b26da408430f85ab00561a5481183d505de065480c5023945a4dc423a5021a6da27b280ed36d13da16ac2cd936d03c21a340da861f00564074757840d07aa06541789018a03b16ac2cd936d0d1a06d430f802b0b520064176811b2032403e3b18d95201d406680a84232032416416585b113d140661658a70a02b108c5a392112452486c2978a6ca01f4f4412a8cd8a013009c00c809c9fef00ac00c84231ef13f76010859b0b4600642b6936903ce1d9403c85fd1606088ca998fd499e31d3c2f68cf09fab0ce49774aa98c4a2aa2553c5ab0056166c00c8423022a1a3c26c852b147e25645248aa712513e8e7d185570aaa29ba7d1c95b0aa225827bfc19509b13de608a84d494e7108c3e14a2d8c76108405d8460942706e40d881968f5b4a9c94b84af255d192621192a7252e12c4865461f82ce1f221fec4210c3e18942308a5c859b3de40b28a1303760b3453783fd145a3e8c3ac8f7f058e0ebc7e543fda8f23de40dd809912023dfc1668a6f02ca284c1f5816714da054453881db0ace0b2c1fe948c859b02647bc890126e228b416683fd9f4e24b2166c15103b2059450983eb03763dfc0b38a6d0ace1eb43c181ad1162201436b948d1eca0b4416689a914e225fc97686310ec2083c32493ef27a227ec1fd83fd0a0a179ca3a8a729eff108405080a31efd3f1628c8a729f4f1084211812702523e427d1c09912013e6e05d870e9f2b4b1c9e64f799ef2274a7c8c9fb065229aa7bfca5d0e1e26a27bccf7f14ea0f3c01580191ef229bc0f1811b032d3de62d5859b1efe1a5453a87c914da151c94385470056006421191390632)) (q (ReplayFast.packedGroup 6 0x7746414121949224ec529804b065a048447d8467059a18943138a5d134621442a281c512360d549e2944510de190c7a042cd9276294c02584210846132416682e78d3e1a847c842cd8dae159c1f5832d10fa0b9c435895b130a0b341ed8a28899324ec36b856707d6294c19688510a8a15dc435887d0d32012c29594f7148504860ae86d70ace0fac529804b065a076c631886b02421a7c28384c882430cb4631886b0ace294c025842108460484535832913f61a84264c87d0c4a189c5338a5c82430cb4631886b0ace15140908a7509921a8443e86250c4e297c51689aa89930cb4631886b03b615cc43e8fbf0d6235140f681c5108904861968c6310ee21ac0ed8421084613242b9887d0d32140c09087a90142028c29b45738c4a189c29bc91b145a2112264c32d18c621ac0ed86a110fa189c4d081c506aa351220fc6250c5226ca18fc42108461a7c35087f88097012c529412381fa15ca025c1231492012c494959310de22ac210842306521d4419689f7024e0d6418e80f90d420c7a20bc32d0d7e1a844fb4387883e261218ec1d72a15012e091832d122e16a42d1804b0b3616ac497812314920cb421180612b2621bc3ca852909aa03e40a5836513a9048e02581230eba290c21084230a42342c2c241fd8ea224c20d4c077035105263af948680972724494832d029206a403083650d3e048c01580190846134c26a8677009603e408a814b1d621e4c3cc87ed11620c7435f83ab078224eca3c8a288293048c0a48a290d3e04a41c383ad075607f4508875b28fd0e1e0ea875306ca0cb421184032806203c07c88ab063f0e1c35f41fd829228a40ea875307d204a41b2869f0ad21374091832d084614a43ae81fd0cee136407c94031cd61af41d583ad0f221e54384880f0d8e1b7c203887d0c86286a0feca290ea60d940ea832d29f222cc40a83c108050526091936d02461f240a481cb12b1052634f8365025200640158115082e0fe40e280270b5209d4376849f065a108c0a487910f261e6442787ed1162546463284d90cee3f9c360874f09920c7c0fe81fb0a6e41c4839842b0a5e2d7a18fc31f0642415c82983cd1c9914de0fe81f903f60a0418e95bd110a22244208821294210ac85a44c98b9a42ec82e85b7007210ac40d876d03f217c220bc32d08461d440eb959d070f19dc26c41238246296a18dc3d509050b6e8c791010506478a0f6c1db18dd048e4e48537145217cc499859b0b561a3c1968123127e53bc40788130f2a21cc16d896703da187c5478a850a8e4f1216dc02b0032108c0ba84c883db0cb4211838709b2148407c8a7d025239aa091c74d065a048c0f693df1166205440b8c91125624da0f6c5ab0b3616a42d1842108461a7c350892f06522482091c67f0e9a0cb420b842329de075416d880f10160c6c38b869b0d3a1a843ca87ef0ffa185c56c84d901f239ac190831d0342048c0f682830b260e343f382e28a6f16ac2cd868f005600642118537099123ae1b0836d1ac114de2cd85ab0d1e14dc2118f7e8a6f0fe40e285371ac2247c4cb8747013223ac0e9947901420adc4f4862729a514de2cd8933203a16ac347895d0cfe187c5428099122225f4547846f0a42118c29b8a6892fb0fe40e289b7056e151c8f5495d804e16a41fc81c504ea46bc89f827b23e124ce01385a907560f240e28a2904ea0f3c1de83d3137e2534a4787251b29215621084230d3e1a844c146cd8ad2159c53b45378ad624a45298a51148623ec52281290e8e1a7c31280a303a61b3449988812676215441e95190a6e115a499c3e907de25f2495c47111ad248e1b58ff49237108421189f90652297a48bc52903512116210842313360ca44d547f994ee0ca44fe47f5865a351c65f81d7122d0cb60158019084614144ae87f51376135407c8115084614144ae87f513761354196901c8feb34344ae432d8a0a21142108423065216ac015801902360bb42698b750cee0cb41a48fd517810cb64ae85050842108c42284fd036253dc39385850e6e0704230892b0e5e14f409086990652246c49f8a09150a358450f81d702ba0b5c19687f90fea3dbc3f689b7132a0eb40e2491b92ba14142108423108a13f40d894f70e4e161439b81c108c224ac2b5872f0a7a048434c83290a321d444908933123e248c1f686d705ae3ba43fa87f70fda21fc4ca8629075a246a4aec5050842108c42284fd036253dc393858502420ca40158019126e2a3c500851706b23c2426984d50cee03e4966895d152604544f08b75142e0b5c77487f50fda26541d68a97a6da28a24aec4230a0a211421084fd036253dc3938585126e2a3c28b8f0909a616ac2cd8fea908b14142d5859b0b52168c4228a97125e29ec4ae8eb1203a29f428b8a6a92bb1414015801908463de44228a9712ba16a42d1859b0b5624bc0158019084629ac08b80ff256e42ec25090b6952f141454b8ff71f892a5e2828a971d6240747e24a97926e1444547492b94ca2a5c4954d0d8a2a3432804c74d18d926c6312862714ca28b44d8491b838a246a7e2c9290a1628fa784cfc514dd3436289893e94eb0b4415f81c51355299e51689a893773f1449648459486143c49447e98c4e299a3e4c0fd12b11dd61638f088c9346dc585910c85e746dc56341bf837e1d0a025cd0d00960bcc32485ab0b36) (q (ReplayFast.packedGroup 6 0x468a095d16b21be0a0c8c240798b3a01e4a4a81e50b5a07dc0fa84130e4a1a3c1d1857b034a026409583b913c9069603c9495153204ae21181f505722b1a03cc42303ee07d403c84110b5604ac2d18a030aee0c6c4f7861b077a09a48d6412b8b56108c1f785f30c4e1d2409588e71ac2247405086a103a60efc2d489bd0d9e185c0d28723118a1f6c3fd936f06fe2e7230bc4230c4e02840e982bf07de3c94ad445a988460fbc0fb81f5038a0e8c1d085a913ad0efe2d583bf07a6252a1dfc1f703ea0efa095c59d0b5a1a3c0fb802903ea005c0958f17022a0efe18d857a825716ac2ce85ad0d1e17cc211812b057e07dc0fa83b906360efc33f91f0877f07dc6d28a1c877307dc0148017022a0efc33f8de312ca24f407e9050825707dc01481f5002e0ee4487812b0cfe23c41df831b022917ce30b85a30be6243230bc5a313c917ce21180a103ee07d42d18939152a074c6a88a19038a0c6c1d08a8312c605442b3854f07a21eaa2d5c0790822244c50585ab0b462a62208c1f703e60dbc1a0833f0e4e06c420845ab9282074c54d874f0846189c05083590b564dc41c18a908b571d3c211862707de07dc0fa81c507460e8454385a98d8e05442b395a880f301e447c85a912f501e652b801708463d4c012809d03ee07d418d8017003e01e42d589751b4226f22d5c42303ea0ef4134901e8b53019449343b983ee07d447383b907a223c418d88d88b47009400b94790139166e2cd83b5079a25422cdc9bd0776252a2bdc57b137a0ef44f5457b879e0ed45104577804a005c04e44e189c2240a1c1d59310de1fdc43b886b0aca0fb427886a1173a36bc4de838310f915ce0f981f52621153665c83dc8a6f028c6364507875e0f1c4a844a59c5a149a23cca35077a283222ac5ad0b3a1a3a211c99f08431c4ca9781f303ea4c4400f859d03e6005cb3f80771606097c4bd441fad7e44f220bc0fd00ca052a201d34f101a0ffa1fec7490c361be20a3c1d300ca051a1dfc1f71bbe44fa0e2c17103890ece28c8152875313a4a5d438d874a0e8430894e6870f08ec12390e286fb568406a9307009e0134975432d9c2e31242a78e0a863f17142db9110859b00dc16642e7806e0384166cfc70855077e9e088d103be1cf2159c4bb094a4a4a13cc4b7096a128494a41fd83a2073c0e68b42838b07dc0fa86e9075106a609f8143205904863ac8386822f095c2fe404b99ea2caa015c74b0af5009e1ea8732804300cc5534019803225641968a53004e292408b898b03fa21b49a781d1009628fc2a6815713da272200cc099004e012c1968021003214ac0d4402788e200ac08b804b0b36009c00c8a11013a1b7c3ae83d916ea537c384402b94b600ac090854b022e262a015c12114a619f409085ab0b36012c346802b0032108c08d93ae8243012c51f411d8d420d5435f4117809628fc0908279022e11c42108423077e0ca423785ab0b520dec30f86eb0ada294c17387470d9e0fac33e811d038a28a41f8876508c6107c15987430d320b34178c34926d10b3620b88a710fa159c522411d8d9e0fe41d988e9023a07640ea88d6823b19f43a3832d080634ec407854b11560c7cb3b411794a6012c08b895b0b56166c090868d06f60cb401580190842108c08e894d12a6253c194852684f30b9c367811714a6012c13c896112b63e8c33e894d07721fd213cc2e70096187c13c8a6f1502152c1c642798c3e0b9c529804b04f229b42a382cd13f635444e942798c3e294c17385ab0b36012c090868d06f600ac01385a9084619f42a883fd275e0b340e282f104f2492c8dc837d032a4a1a20fc41f0fd2268a1fec6cf03ba3c9a1c6c2e714a60b345008d5113c10b3652982e70e8e1b3c1f5804b065a108421183290d9a0ff41668a6f14da057422a8a5d08f2201440988810c5226a40e283b3102e0da41c6834912fe099ca60447990e615da22ac32d145a119c23289a9120229c4631862726bd0ff6210842306521b3452982e70e8e1b3c2d5859b0096048434683eb0cfa0ff453d8855150222dc23c8809254a4a844408455136229942328a8a87fb0b9c529867d0842108c19483230e8e1b3c1fe8a7702ba0ef44f186fb03ba22e40e287fd28be21121fec6cd05ce294c42883fd077227621fec8510d3e19f43a386cf13c61bec0ed81dd1172241c0e2953708ce26b43148a60877f11c428342e78242296a08bc12114b6012c08b8557147d045e0258117125a045c16683bf14a61d1c367815506f60fac02580270b5209dc17389a9145a071452e89230eea15ac405890110fa02bc1fe941514e10b9e7d381cb02aa519440287a51ede060c52e84671201045e1df8a530cfa16ac2cd804b02421a34211802b02ea006408b927106f60f8a090ca73024211c4173850780960cb401080190a4e06a2173c12107d6291436b82e708de05742b38a530842108c194892914a223ec4fb874f0c4a028c34a42e79472118c09042cd94a6012c210842305cd04865298121059a2a043a8846514c2141c23989068a0f0cb4b5b886b10ee1f5440a8c8d038a26b413482b71fbd132643887831b1d0b36524804b147e0dec02580270b52151413b852b065a46d48ac828325590486528893b009604845368a81065a0b344af81d10aa64ed4436934f2d2e2762166ca9705920cb44c28877102a) (ReplayFast.packedGroup 6 0x512a1adc35b17a915c601e81148adb385c71f8bec821300dc08444fb8b860c0ca2544558ada15c4787867508a908be227800d045d13862e183031619115679d8edd05123f6a1dfc74f100d0e0e1ae8bfa84a30774286869f04a10afe094831c852f075c1b2843684d307743fa41eb8c3e00620e2cb771b7506b62e084c10de24c94216419989f604c427e40298b8e3962007c00f1389005e18c9090801f23e4014800f002d00a615b8422802f00940fb8029002e066488a90ff060a4c9c825419983324c9c715419986060c64993907880f747948808303237d003e0078465004a0eac2118199035a01ec4c488dd12f21d5c7c5407b833201ea0d6c455004a0f6c2bb41998b3a16942fc81ac80eb076c064401f890a13f2007c01f08460714050800f004a0eaca988a24803f07ac0cc8957004a0f54007801f002e01dc31f84230b3a169413485fd00ea263c448897484d316740f985a50bf2097a0f5c199004a07ac1ed895683d707140cc89570dda108c050800f057e00941d59531070507160cc800f0c7e009421188d9038a244c1ed83d9052e0e0c478829d0d8e1b5ca008904838b18fc0f58297038907ae012842307aa1fea0e2c4230c4e00941d588f50c362abc0ea88d4834b423c83c8303209501ee445807a833305d42bb40a9a69e060a007c577004a06941ed8a57004a06941ea80a9100a108c1d583ef03ee07ac0f98199038a298c4698a1513ba18a41348fdf0fae1ffcb2382d713fe38b453c8935001e2a320e2c02507aa283c51b8423038a1f743d841c58f0a52720ccc0250756108c1f781f703e623f448488f111ce15ac314874b0d9e09a47ef87dd0fae1f6c439883d0ffe1c8c5c7964728be0b5c0cc88ed0afe38b427041a58152201401283ab0846069447e890911ea15ac3148759149e5394a098813101620f45c783bf122615442a388ff120a059c0e2853f11e212142709536877f009421183d928b623c45d08904834b009421181a507060efc5488a6307b228541348fdf0fae516c3ff94eb14fd0efe211802507561d647c54383804a0eac2118a2b146a0f6450682691fbe1f5ca2d87ff286228ba0d2ca47144a1d2c01283ab1f16108a054c1a5149a2014012842303c20f541ed8763077e4d2c1a4836f056e23f4489890911aa243c47680a90c521d2c0eb8382900b11bc52647fb912223c23fcc05b1d691fd61648aae8fdb0b1c7e547e9a27e0c1488c47e7817200b23e4c1a702991eae1e394128f53076c4f147998a8e329a27dc4fb1b761a94176448181c2120239ec5a3115a17e238dc5210b0a06c4a5f47099056272a08bc5db022d1bee0178f548bbb177462b425186be2744a9c401980320942370c0190dc11be600c8d26871700641c5416f803205ba375c01918a11b3600c8c008d97006464746bd8032524a0b0c01902c11ade00c8be28d63006451d469d803226ba34dc01911c51a5e00c86ca8d2b006445e468d803254aa055c0190155190e00c933e8c3f00649c0461780324ee22f9c0192289177e00c93548b5f00649a645ad80324b5a2d5c01925b116a600c8696805b006401645a3803216ba2cdd3d52bfd15ee6b590fe80f7089c0f9807b160506fe0de81be861716641854075844e01d2159c4b70565082625482088a0f0eac78b410b9cb6042a278c22919e90c6e18d8b16890739746d344798c623772195c1dd065510460ec8c68877f3d4c21143bb8112337a1dcc019052a108c9e343b5876e1c6a185c5a106150ebe1a89562875b0d3c80d43a186921ada1bfc36b11050d4e1e896aa829f0db40a7434b86ca56ba18dc24316510af61238ae88183177c06042bb839e532a15ac35310f108de1b284f08257012c86d9101046e3fea03cc5bd0c39009603c8099004901e6012807926da04aa14cc15d1a450a5e211829705760afc5184297857a108a095c12b052e108c0fa81a528f90a5e012807926da0a5c14c83ad13890a6614b81f703ea01e48a083c113790a5e0fb81f500f2450450683b5138106b600f81f3002e273a03ac01f03e6005c03a8b02825707dc0fa80792282283a012c12b004a09f413d831a804b07dc0fa8079228206b40128297141900960128017053202720d6c1f5035a0eec87882b5064f0a248d642b583ea06b41dd91908533524403c41ad8aee07dc0fa80792282166c21181ad12c60ae40fa9190835b07dc0fa80792282108ca4a81ad12a90a5e0fb81f500f2450421181ad856a141c8c841a588460ad415b88f4825707d4563407983ea01e40f9812b00f207d40d290f1235a0a2456341a5884607d414b8ac680f3069403c81f703ea0f241e98479090625520d2c07903ee07d451a81a5075e0f1c510848312d1069621185ad03ee16740fa89eb034a288413491a121e20c0c34791ae834b108c03c8a35056a07d48c88327069201e451a8423056a07dc0fa83a102ca25a40e783ff102607145438567034a282c0a88079146a25a40e789eb08460fbc01481f3002e250408a812701fa06b414c9066864f108c03c8a35056a07dc0fa837f04d228840e283a1034a05945438151141625a42b381cf13d60d2c193881307fd0dfe03c8a3503ea469454d836b12810c9e21183ef03ee07cc0fa834b246246048d28327053206b218dc42303e607d488190f1052e437a0d2c1f703e607d41d183a10e5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c4261830d0602494491c867324f60b9c0db852f028204f42c7865d0ab6157c4f88e22927b0224404818f00b2190a49dc09d298a00548588f21061a0c0492884a7247124e615a8b2685830b041618b3a925b131c49649379b920b1c5a6492d86325132482cc97058e2b8a46ec0810561236605b894884fb09f423a47b78b9a248213ed3712b91059604087d2824b04940b2827d07e25254a3b876328f206bc3db968529ce0224138807f0dce0e3400a83350b251ede3db89270f6e107a13ec16508e659720b2c1650f6e236413e828b08da43ea46cc7b702ca44f413f90f108db2004a73426f8fca52820b2c7b7024a0594236827d051643ec80591632d0a539c126859f1646452446c80bf04de353c66d825f06de0894020943a91b35a14b2e8d4f125511b60b287b7024a44ec800913d0b66191c126827f21e25a142368d4f125602fc89880331e621de446e8cab2266236486f446d8f6e44f489d85b302ca4004b2e80bf226200cc798877911ba20d489990df08da339a0b2c7b7120a09f414590fb1dca0592482c7b71d8e44f413f90f102cb0224138892d01aa00eca6781e102ca2412496c0d52cb924aea7385a70b3e02241388aed04be0dbc1128011003a01fc1c08f94924f09f449649218b6e4d6246cc36f2ae90c9e02385cf049a00cc2db83268f6f0a1c13d82890f6e23648d694e70b3e165c23985f891b31edc144827b050e04948d68f872d0a539c044859f0b2e09c42ff85f92cba0dbca3b876328f206bc03f838d002a164a3dbc28904f60a1c0928921017e03548d692892a2a40fca7385b90b3e49bc3db94952922336c1b7825f1d9a0894945804111b256aa3dbc28705124a2449080d5207e00c42dc9515017e20d4b21863f08da097c67387b724e52486144827b050e04948d692892d0a539c12085b90b4e1844937965d1a9e2bb41b793731d9a4a2c46c944b1e420c0c5ee9238864f57842f882b727210496493812512562484132825b0bb6539c2cb965d1b0e17e2092c125064e107a49ad309299d0c9e092827b064d248601d965d270e2482499c96f1ba524c64028224925f014c4a4412584fa0a1c092892d851643ea092c125125634fcb214125824a249e69f826f88e620d2092c08929ce09c414582871dca249c1fd8025125a2d1449794cf007605941c6846f1262063c09290610286457413780510a522decad8426f84de2f02498c27102ca0094415802d01d2065a497c92d011209c4a73859f05160a1c7728927004a096c805892f024a04fc83094c5007e06241c686d104de2142497c08905160a1c77283fb036206cc40490610612333a496c08905160a1c4939387298a533c830900b061204fc55282b7173524ae56d8d8715d9249e4938287051644b2494c0e90059249e891828924a11bde37886f723e1243e33a86488af7243c2bd49119222249c5528105153d249e07f8103158524465588b1301fa2b3a097c76905d604bc48849238b5e1c12188c30d0622445248ecd87123a3aba137c2e504de00b2490d3090139247e7828d60923b4c24434491b9ad2180248bc6e10a79244e42094a092230d142eb85f8921f0c64715490d9592481a484d10f23320a0c91349078b8600d478a4905905601da43dc5ab09f9174e82d8289219d146e42d851a8b770dac5ef41efa40645dc2e981ee8b2719b4176453b8a7606fa20ec6e10a8508be8869087060247220f7d2212426482c8bb921d244607bc2dd8609083a14bc32c887b0b2620cc423822e92070244016490186260c5484748ff977e0c64180924891fb0c1c17a91c091f715542a38c468fd305a40164249827e0924573406fab264d0c03747878f0e1fa482848f984d605b4a3392e6916f22dc11f8241208d23d61c792fc91e312d428e48ed86065622368c05900aa071a339c0f50ce60e0216fc4c7006a3c1c40f888f10321f8c06f865b0da21384ab282de91d3091ca2648e389863dd2292d13d11c60c04292923891c700dc21588190fc6238c191833115fe48e2368c5c50da1239e9458f21098e5132471c25306ed237612685cf1e212186263886126f63c1a46cc4c12509213e42788d78312071a46ac4ff0262046a469cd9906b22f9a462c8c511a2432426090b691a312a425590be918b2afc86948bd87e20ce419b8885117302340e348b7a22a48b41239034915b035c32147f98ff222b40a28141209d22b67ff81431fd91fe6577900488ab11543fc489188aa4ffa2eec4550bb91cf622a873c86fb11541be488b88aa334a444c4551dc5126e22a849a910b115475f488388aa3d3a066c455019904b622a812c8c73115431c488188aa332243ec4551ce121e622a8c5490ab1154665408788aa021a335c4550cd5198e22a866290a31154676484f88aa3bf2422c4551ddd20f622a8ea28cdb1154336464388aa190a079c45501e520ae22a9344902f1154977480988aa4baa403c4551159201622a939a8dcf115437347c788aa1f1a073c45501cd1d0e22a8742838f11540e3440386923a7c1258b088577073c1e1840305751ffe22a866b16911fee22a81890f8d1fd622a87f908851f7601d8f428fb7372c2878bd48bfb17042fe47d78062011c116806a8f6309547454723956e2acc2868aba8daf0044a6a45fd860a4f3a2d2cbe517ce151c5f6459d81322d122bbc5c5061a) (ReplayFast.packedGroup 6 0xe5429e81728fe35af43f848218b924eb448283e28d7f21a446c40dda0aa0372164c1512b91037606e82c91041054606a825f0422083c109826507ee016422380811db21f4c442815103ca02bc14a842307ee0f5435e8ffd0b4e1aba0a8c47104be084422383f7015e079404087d30c8601641328ed9110a102c1a4820f04260804493810b0d5e05441d684d501e613e424281c7072a05ca1d6c6910d260f5c2cb8ffc82a319dc34c829508460fdc02c83ab0a0a14ac27584f3038e05441ca83e30d16245cae086bf17d631341d68d9c8d7f24ec35f88a712721fcc5e2952d179924ee3a787511c2524e645888a710e61fccac995091b31249e49084db0102016476c8cdf0b9224841fb82a1124e1abc336866b03be355c3ce8dfa924f0a5421183f71b7e168c13693ad07c5248629589118a5213ac26c4905852a108c1fb826d072a168c0e38dbf02710ad64828d9b056a3742482c2c920aa362a473cdcf0592384a46ec211129123664158948915322a46cd48ad963a0b2c6c9482185962d0a40ec05907560b1c16489388f1b01641d582cb0e9e2c7c5a58b510f1a2cb23edcb57059638623c7c4f30a511e3631296388ef72fac6b0877b05963924722835318b11dee5c08b7906a62b5a39fc73f0ef62d941658e328ef71dec1658a4b1ae91dee4a28b128e7f19bc39f8b81059639223bcc29508460fdc13b85ab0d351cfe340866f1b060b2c58d469b872a071a32ec7db1b9d191e6af82cb161d178e48882cb0a4b588c5d48be0883f2d645a98f9f16a11036985852887f71adc38543a786b22f62193c72d0e7e1952086c78d02190b06012869b074d0a96852903d02824992145c0891d4d09f62f18fdc84931d6c0dbc0810ca9030e06182c9237504960a2813f219d030e55582cb17b501b61008e5b038e16b44284059824a01b4a29824900b20a5413e92ed036651dc160856311b2097c66280c30516437c8989001226616f474895850f89030e124812500da514c13e92ed036651dc2b188d904b60d2412f8cc50582016414a90e92292402c0198047064e45341058e910f8a1dec03482c70186374c4bb846f1b9d01b609283f70492107c151850b0a4a0164036913d226216f401b81b70c7e0a941fd8d8704aa44e42149135103a182444693bb0c3a171c378913e87f701640368125083e0a8c12482a511ce40040db913d226216f41fb850b0a4a0b042b18255224600dc232842919ce208c899877d1dd90a960db812507ee092420f82a30a16149402c806d226200dc1528d4f22760b0431f84651242339c2e69132836f0164036913d0492103489d8647104101b609283f70492107c151850b0a4a0a9402c828b00da06dc1fd8d8728f209548b0817b18120b0c56543fb85160164092841f0546092415283f70a16149403681b70ac609541fd912c8ac70b0448241b785164f446a787450eb60b0460a81810ac605d459191632292402c32e81b7098645820dbc037116a208c785878f229a04341d480e122ad01b609283f70492107c151850b0a4a01648a48037040209f4206820708c62c8c113820f042210a44a48823201620843be82cb036e01b2124c125015e2374239824882c3088c0b085ad038d092606b80d5024a02bc05f841f00b20fdc3bc8927261a084412a86430a4a22b48919001227a44c42de8248915b1de44568927979234fa456c05905161de406b8125015e107c1fb930d04220954321912d0a4a0fee1fd83091a911de606b80d5024a02bc05f841f00b20fdc4569001227a44ec1268647195608443218525005e1de47789132915b035405f80590516402c8b1824d08ce339c8a68049164650ec8a447dd91b24bb2207c2570fb910362ed8125083e022410395c9041e0954206840f270e06bc392809d0bf200542cb8599206e3ff2410c201024a081cae4820f26e2366c7098e1920aa2fa23ebc1bb0366065a0c0c7d7030230e23ebc3c9078e313a20fc059124e107a32ecb232292402c8b1865d22b91bae82490fd10c243b232ec24d059b12f40a08ba7059a208c005877d0df5149602c906105164142285c089127a531223fc14108fe4d6c03642e798960f1c6e8428796b20b2c70d41b7963e2d4c82a8b5680b304941438289036e142c02c9185045249bc8c29453017e0a542e289412bae40fa02cc1250a1606dc144828704f646b493780af017e0fdc2e28525207e545406b865d24e60124ad5849f05ce00fc4568059109d0b9e2e290b105ce3e6449f465d8bb602bc1fb8cef00ba22b45eb82e68a4b171415280af01120fdc01d805101a61bac32180f3216249ec32e84b1047a1494928450b836e0a24143827b235a049414a893b28a64614114926f0072250481f827d198a49cc748820b0f8a13743bd88210fae544424f850b0a4e4a024a0d46d12d649ca49dc3f70546239ca8a926f16b6022449d893d21620b9c186893f8b8e32ec92848e78076095c9d141b7824a06dc61b88e6864f0c9c1658b1091cf0a241438125036e514c8c2926f00724a242e78241124218fc13e41b7836e0a24143926f01aa40fc94485b9048202fc233943b19ce0124939465d89625134292830d24a106de144828704f646b4937812505464a2412083f70ac606da173c8e7216106de81f92890b7202245698f3124ee4a1440c881f1082219c49d8175127a)) (q (ReplayFast.packedGroup 6 0x8441098ed90e26521c39293690756025c01685ab0bf203bc29485c703bd01b606a809900b20aa4036810b04b6176c9b481e51d5e0fc42fc85290b320a1c09b930b1c82066a036c10b04b6176cb5c82a9290e1d149b4814903ca3abc092829101a20ae410a809701221fa403642b9855207947579369050d0a4614884d705722eb45d98b9f03a2155430d87a689af0a4415c8b82854b1ebc45292e11cf50a26331866b09ad043e09f810e824b1fe4144812505490f860af827b027e1fc208fc52b2bf2560c08f83e0856b306c98542a988e202042398059075620ec47382a9106a390c107820105691b9e2ec8ce48dc70fcc3a186e70dc51a6e30986f8864f1cbc43440f793ea03da0b4c69b0259042e0b480590216257c19386be92c34c2435f95b504051afe01d960126121afa35ec08f0d790a465c68bd1175e2fdc1488bfe92bb18444ae48698c260542085c95f02d200ec0858059168a5804984894907e221a4415495f81aa05a2374c6e921f1255e3ad865484f7255c8d5827b2259255e14490ee80ff01fc04483d504e1224601d9601112105a6085895702d202046a7965c92bb0e5c139495b8cd64e4a1d9c1d7076525666ea8d490cfe374a493cdb11b32249c6ae495788e605a2495cd5112562cd415b8cf292570b2c15c8af68a7b4d4c29e490fabaa0b2c15c8b069103574c16582b91545158eb0b95d085930b24ae895d301fa503a29ecb27056e33aa164c2cb057243d2143c287059214f470c8be9046e366a29ec2b91746338c11b8d0682d3158c0b4810b0a7a57ba410c2e5015514f61b782648593340c15c8e12850f334415c8d5e83bf136c29e81df104105a62b1810b00b205a4576826512564b8c143936d05921fc2143c10b02d22bb402c856304ca4b8c49587f1050e0f54164462b80225804368421d8da208720b4c169021657ba0b4c56303ca0fc4085805904be0994205808102d20f5c9b695732aea07cc048809708e20a5c2d588810c56201438286130b461a2c29582a10c9118ae2d5872f0dba18ac28189f512a50a5e294890e82d30344085825f2aea158c040826500b2102c0f981e507e20eac04884710132025c49f83e30f8e50a4ae089570fe225643a18207037205a414b867712b603f45f38c9517c9256e60b82b91895256602c872f073226e40e391b70b5614a24abc3bb072a081a4a9c19b010e05ca2b1c10b1069081e402885082bf057c1448ff882cb56940d981648337035c06881c682cb59542cf88508217066c08581650c6250546a7856282cb042c103819b02c9253602c95b50fe122f616295e289cb254c16182c51571066e0cd810b07ee01640448869007613947a1810110551e768979117060a413a211c2c3058a3ada125c953129a2bc4ad989c71631066e4ab810b033602046a782068437102445e419b92b202244ab810b052a108c1fb8059015e079423980810562534445e821b0c864da4a43824b0ebe256c1f1838f26162bd429485d303361e7463b495b812a05824a8caf12a3601641ea8b191ffa19fc2d38ecd05d625424acc10b12ae0ddc9b4824b172a32146548cad046e31da4abc10b1295255655c80fd03960d843a3867f138e418c7f395e30232586c5b542199632254c07e81cb2a361d1c33f89c706ca25447f3894d0eca1d0c356821892a72a841658b9692a32c6402c959106ee44bc91a92e31865253e2828706929b2bac1658cc29297158c375c4732619066699c819884ff0a2413f86eb21e5251626188c48fbb231426393ae8dc71b8c2d1410b821638bc3ee810b128318c46a7493f9c2e23fe47f8e1c927736fc35485a29223358c5f6834f1b3d23fe6b18bed046e367a456c8ad161d23765df88ff29b6457a3eec9111276042c3ee891111ba24ea49ec5a704ed24466508058852f24f414b891109b50a5e295849b17c213f46fe8ccd1bf237d414b8d56927b127c295849b03bd1ea60ed87a90e2e3aaa1d3cd91074e378249dc10b0c62353c22349279aa23852456cacb16b22ab44e38b569043310c07d8dfd1bf2125c6fb481d961e0b1c6a4441f955a107c0eb8b528fb7075c55547238fa61ca4a434125824a3fcc0a1904281bb03cc9c940c381862df440e80dd11591c3e24b8bc68d4f1a9c26184c524b51a9e92b84c724d1191e26090a2897f12f425f84b92535054635586a70b45042e0a8810b04ba237413244f39d2a1c8a085c15101021bf44a4810a8593191c09c80fd18960b2c565420ba316082c9514139955a0b2c5f4410b859201640da815109e60b240408ed90216097c10986fd00b210240da815107ee02743a08015296e4b9c442870f02721abc0e385a70f1b0e547fe470f82a20b24085805925c61d043c683f701023b64a5b92e7110a135427a870f08e91e362f182a10ba5042e16481b502a2016408584f387aa4db4143c7db1152191c1438d511b660b2c596410b8592020476c805902a24b8c282825f04021bf41a481b5013a005449d810b27ea4b9c3f887db1152191c0dd94b70d42148427987f3114e4f7c14383d728161e3462580fd17d113cea84898c8217084c1008409081606d41fb83bb0546221427986af02162082279c4eb09e6249a49dc1510592020476c809d002a0164971825f04261bf4204840b036a0fdc29385e30fe20eec15188851b7e0eb44104927838e) (q (ReplayFast.packedGroup 6 0x8640fc82c3058a25520efc46f1d7614a20b1c05900da02040618ed92b6a040403f807d02c64b9c1f081b31d5e13920b1c10b00fe04e428281010186058c2ed936900b201b40408ed92b6a0eec0ef84e52a3617ec7fe83d507ae56cc1258af116320b14af1842306a5077e9b483f10ec61d0ca08892082c74da4040806d05620ab40d981c11d5e4d2c272951b0e4e1d7c1a28af112a256cc1258b192b220b141a995e28273020403f806d00b204e408083f1081222440618ed92b6a058c27281df02be19240a087f083bf042c2fd806d2a36139402c840b07e202041dd8ffd108a0e3c1ea83d7269256cc5788b190e8208644e388bc82c7030c080846f01023b6402c813908120fc4085807f00da058c315866504fa220c9fa8649198a253a0b1c10b00fe335c04080590272040420580c308de01b476c95b507e233641ea83d70f4d04e602c806d0102030c76c95b5021601fc300807d02021d8c237934b035e06cc0f093f70776150c1bf410180fe252a061c07f00da058a03fc0c303be1d94085807f07ee0164040936904aa0ab41dd88451db222140da806d020204e4ada880110f23ff42cc85c707aa0f5c35785210bc61cfc37f4139818604043a0811e824b0e3c17585a71ff9030e036807f0216030c12a9453020211d2061c07f07ee01b402c86bf024a1414080806d00fe030c0da959104b6080402c85290a56082c1ea83d70ef6560c13d813916a60b2c709427b80da01641d5841f059616a209cc75100da042c2f388c911510496080806d00fe01640408ed92b6a049409c420b810201fc080806d02162004a5b8ffd25cd030e03f83f7020201b402c80c30d7e096a061c06d0402083c06141df8202047e03695c880ff04040368b4500fe4da42cd836f0ac614f408f82c900da016497182870fe1047e0368b45023e016203fc10100fe01640368b4507e21afa03fc06d0202166c5a2805900fe0dbc2b192e30a7a0a1c3f882c9023f4db41ea892b121d01fe03681010b36047c02c888100fe09ec1f083592656103429e407f80da22042cd8b4500b201fca739551007e165c2d383d507ae0b2448785630d1e19fc1b290a6823f01b4080888100da016409295b50112057c13d8145236d04060ef810100b201b41fb86be820311bc0ef83f7021602042fb85f5044e016408f81b5074e0d2412a92ed262202cc442931104ce01b402c81010ec60fdc040800f0216179c1d592e3083a082c282852912421be433b82b904da4db426f85df2b821b0445888731c7631241da8be68417016498892ed0166337c133945302fe1d8c1fb82950102042c2e9936d07aa0ae466c84db0b4e0a8466686af09ba082a2e9c06d00b20eacae087a707ae1c1433b84df0bbe174c5c48be717ca180c5e645df989a385470786031b69174e2e9851918920ed66cc83b51b61174e08585e700b20eac2e986c101fa229c62394e31869137e5968acb16a6180c5a8441f956a2a7c24b8ab6874f077c08f8eaf03664fdc0858bb1040206bc15b81b50ec60fdc04085f70bea01b400785e700b20eac28583bb0e86107434c837f0a0a14a449086f90cee09b41d3841f189a38547078db51c72137a20fc41f116224e44398e3b17cd107e36086bb0ea2234a1d3cb57163e2ab4a5a8b5286ff01641d5812517d62e245f382c797ca1d44a06411f8216077c1fb811f04aa4c44163805907760204085837f0ca61d0a1bfc5290d5a0dd2163c10b03be047c12a94530bea4bb40bf805900da020476c95b525da0704988806d0216179c02c83ab083e0e9c26a847711ea0dd44a78dbb068e1a641bf82c71ba6372c1578dce86ff2d5c1bf8b3a874f107c03682a1126e174c081881c823f047c0ef825b041e1b8c10883a7178209ea1d3c0590a5201b44b980811db20fdc00782a30136177a08fc10b0bea17dc0ef825b041e1b8c29485050422016403680811db256d41d5871327ee0f8413d81bb17d6251c477811f058e1c3c1d347139db2027400a897307760a8c329890507b91b8e02c806d01023b64ada8125083f01b45ea82c715590ade0f08eae84ff1ab433a41df80da01644b0846f02160204389876307e201b402c83ab0dc605d40c9819526da0f5475782b92aa20dbc0ef815f052e1fc4445852b005e1364242872304fe107c15b8d031a0e338c11b8cd08dc701b402c92e302161c4c3f5805900da003c04087630fa617d41f885f707c60ae449086e28fd70164085806d001e020438987d325c61d8c1f887a68fa71d8c1f885f70bea1adc38283d70cc655443d7c6130b451e9e040810b00b20eac1f182b92852136c0ef95c105420e3c46e472380da2ab415b8ba28e2701b4b2e46eb891213f2154c23f04664392036c05900da1bac38982a901023b6405783f701020ddc15887d306722212374d3390dd11c4e03684732bdd1bae08582a900da246a154c6eb00db01640368195007e0aa40f283f101a21f1a335c74f0d8516a65fb8bf30ea22ff2073c0cf01ce16a2036c47100d9135e2e085c515b2459a236c5c70e0221e215cc5c70cc61a3a143c46d021501b623982a90102042c03682551c860dbc14341df89b60a848db406d855202040f2810b00b23abc03687231c86084c0ef83d50fd63ff2148c4bf21a5077e15481e500da02bc1f880590e4605241f18395038e042c0408e431d5e) (ReplayFast.packedGroup 6 0x96c2f046b98d121a2c2d141a99a7a258c0d445e180b217844a686b9011223ac9b4894d06b6259c69e83691729259e23895b4929b23ac23786008d730da43248861058a1ae40af44f989f20372481c4730c0110fe673843e8f8b1c7c17646b98d7205145cc45e191d64dd425fc35b06fd0e8e4c88e3a84634b141d184bf23e106a68ee81a9210d04ae04b8902809704ac119804b046110fe5bd843f1d8a17841a242cba7ba1f12122cb2f059609144a64965a89a3fea1a0c5db1bc905460a8834092c705140a18fee92bf2fa430d8bec92ab3ff40af42cf80ca074c167451b903e1acc28d495183aa2af2166c1f905992536121904092571b44a0c434d857e35ca11ec23d069a2532475c7e9261e1fa44758951123d23ae57a930e8fd324ac47587e9177124ae4958cac92a301646de494d972a0d3c64242f985f243fa3f4c8eb06c62faa25fc30f22050e9638f82ee86ff01641bf43a3a58a474a080cf3702010d364758363069909ae1d183a504d61fa2148c291097d252e6e985ed1ba11e1e6ea8dcf0a8e3732201d535185a358a0b6c16d08050e461998391038d05b6011816d038d141e2838786928f1d543a48e30928b035403e493b804a065469544e589ca45f249cc701108924de0c9818d038d0c9e39b8326918b16549eb423d9ac208f46b08c7106b22e4218bc31720951ebe01b93da8e3f03b438f46ff8dfe231426287ae86db31d4a388c7e847b0db411e492b98ee0d945ca416d868e05b43b449279aba04846a4491ba0fe12a4842490f834a355a486d42925f9205e84088172411242646686690b3703c4076859b05d52416188910120f60c648f248fb9ac231dc2f68d5e869b0d345e548f986260c048e048ef97c2355c07e8c4291db440483d8301237d1a6e3af869a91cf5acc33148d381fa4222188c31120960c3c84748178632441a18bc317222918e631c9533102d0d5e1b595868497092c881423d86ae2ed20d2c23d0349232638c9462917b014c99646b589524aa21d0c3a10d6a478435991e48c3f187c158435b86b62cf2456d10316b6479a454c6cd21fd229e32d90fe914b422c88883012399142ead2850a912300c4476488580b22422287c05912190afe28782be91070f1c3f6486180b22b420b2c2a302c91b3601b8860823b1d4c08e4019aa5e00622b9c5730d99220602c8a068dd70164563430b8b4e0c2a2f9c4210be50a3e02c828e8ce319c43754869816623e2315c2010c5521761f8888490ab0fb46eb42c38586327241dc3d91a8120d61fb8854903b01649f348058e9e4fea3bac3c70ee91fe63568bf48fe3016458547eb8996559a105c059041647a205ec0bd038d0a4625a8290897f1fac25f8eb88fd74a5c94c84c521711f7683f91050602470a30bc473001e185a148c4bb05211f4e8ff9105063241fa3e0c81908551ebe256894525291e9e29489f506511dee1b28dd88edf0d7c1ae8bee8e7f0d745f547238a0a27ca38fc0f1038d08d611a8b388e1f309c3878c4c89230ba424882ea8e27249c70b44ff8b5613fa30bc6170f5d1c3e61a8c4f1aa230ba154c2a9205e45e4116910e8dff4ebc3ee885d11891be626a80f30a6115ee2ba80fa80bf16ac274805e89e303cc24d423f92761d0a11ec0f90af508ce02591011ffe08cc86e404b809613c411f823d20211bae1c982ea812b023c04a802c85530aa480b8229200d1ba6294852b099a0ca2371c39310f91af609a86bc8d870f948e946bf8cc6555a34dc6dd0e850e1e59b8387231208b48ad468f8252510a200c75308011996397869a8a9b15341f2462b9cb62012301ce2d16ee0ca20e2c1c51c590cb619688fb189e152470845e382de14fa2efcf5f1e1a0a04760440387ea16b401681c701e20d1a1b4c4032a190d6e475835b06d23582098c1310dd50da61b68369176d174e8ea91d923be46fc8ed8209220116a688291ff0606470a2cdc3f3038d158e467902a80cf00c4033453d8b9e1f042e844e580b245a486d44df861e513224bc6e9287d108e2de84c10de22dba20fce41068d1036023822d090d0b2602c82c887c318443a143b5992e293c65443a7992e0484654437fa3a6440414691e286a735b471642db8cea253c6738e2c8597456c12790048593077c8fe42c580b22c02143d10323da091c814427ba21a40b490f82bd2405092e83e831923e1082e910828d2219077e02c8acc82c744345ad91f682bf016416d413b8b6e16cc8fe4139806e412a085c5c3148104065ec8a891bc1039e06980e681ef049cab595088187175c2ed863907764c4203fc1c125ca0ac2036c01b2a3a1b5a02cc10b00fe18040808163021601fc061808103be0ab402c840900da0fc431585db0c1609f409c93f5271e4b9c0dd809f25ca3b644a6807d02be0d24ada8505001e0eac23780f70a5214ac0168503093e026cafc8d2d02762fac20f82c3172904ee02c813b027a082c1eb824b2c963582125c10b00da179c02c83ab04960b0c5a88acb092e2d4a125cca90ea2564c437886b11561b0c38f876f167e3022105c24b041632b2125c06d058608664568b528417042c2f38ca9195e1d44ac9886f10d622ac36186c10e3e19fc3b78c0302ae31f20efc0590202058c205808101863b641f88139021601fc03683bb110a21140ef951b0bf64d247fe838f07aa0f5cad98af11632)))) (q (q (ReplayFast.packedGroup 6 0x539c20f421188e6049461f87c483e70cc42cd4187866602340e3412b84be3bc413d836f03ca097c068818726e2104c393812b03e61bac105839f03721c8a0f9c0d103e6141c33982e9174a2dc20f9c2011335061e13d836f03ca097c100840b025611c40c38926825709ec1b7825f042211c406881e5040207cc493871f0255249e4cd82bd80b20692152c9d112ca2c14a2682bd23e509ee238827a81bb11cc05f87c501ba0a9213dc25f1de2249c12f80bf06ea4b2c4a7805911ba09ea493c50504be0d249658059124d017e06b80d109b6136407980d1012200b402f914e883f0dd44f981b9083d27ce0cd83330b5a023c2a646f78dea1bdc91746f3a44e1bcc91447db8fb60e9a426c84d13e3270c4e249ef9b9220fc6fc49eda76e19aa4f5ce0f0bda38324bfcc09189a17b462546ff92fe37e2152c6ff054a355a4f4c90511f526ae4d58ca293cb33348f849e3927a05fa1cfd4e70516169c2cd41bf837e0e7c11a44d789ae4a7a06ec0f301b901760f9805d005927868d491290506499a4eece17149e37524ecc70512eb25d438640dd81ba5acc4ad493d8b2a308a046c08d073624f41d2473b8e76140a3e2c71f0f891cb639694b287830f041e68c3893af52ec67c825e8f8b1f14b5983f28a6b14d465449d5aa1e478c93582412259246670c8c4b1232384a493c1a5124d1f6e29a8121129514d670a85ed1c251436286853482db0fd40b6450d8a1a1f6a29ace390a691f6e62285491c010cae19587da8aff0cac2bf81d3168523e68fe944d2225233e47c825e8aff0cac3ed8bd88ac71d2c2bf42298ac6233c801822920250c7e18f91050b7247ea4e9c023091213fa4e8d111289a47ea0cccdbb03310bee17d9078939f083ca294995932a1362454c1a5115127262db842487ef02045a283f70e8523e6b3480bc8fb7076c3ed4593a0fa23e488143f387e6164a4e2c9c523f125964b2902a915322a4882907f1d0a470a454d44d115244524e2d44d221d270690892290a5e486a4dfc4c10952486a089c113245122a6a2688a9209526f672a8b86937715942b4856b1c4d046e01f811a9373493c89482fb246526de315822492f31d4415f4953a42a12bc91446b590ea16e4a39454b8b7229022a2c6b50a8a36042a58d788dc706f4371461f80b225e21d9c36507650a4628282908843108430f46238e4a188a448c5c311211a6e1f8869a82cb06ec0b242a78c1e0a9a494c1f7125124760078473149904be334812e82c307cc0b042df860a0b7a02fc01100bd02de06b895280db02dc03647798ef209d2332c7370cc911b6381846c909f11cc48e47fb807e213a371c1af0ff50a4e02c82928c471cc437146218c42188c3d946b58d6a35ca366c5190a922f3a089d1f921121b348e541118226044401649b3936645fa078c2ed05d603c49c542a7854e595239dc7270e75012e1b493b3009519c6050885485d31c7c17441878ce2061c10349b3a0ca0c6486d44b3a42a4224259922890f703ac43d49b184b22512252c4a506e906462668afc831706440c5882a8ecf16043b349af802a36a22a0c5b71dd50e4e19a83930e850fce1f982e882df05bc2a049ad9a524f9427f49ab9bf617b46fe49a984be0de245bc5f32ae91b5626988b7093917ce9fa85f288831b5405b80bb088117ce2f98ce70b2a58320cec19d06e9268e9b0902a934344548bf822d206925a629087cc9217063c4b448b79216136a3dec8b722ca1ef4806499b933635724cfc3b90555266e5dc8d6120aa34ca364c36f0d91265e7f783012049265699c81a4932347d48ff84ab23f1263e4e184ad1819263601980371fd91eb63d68dfe9317584c1bc49898662562a17ec2fd11f243fa473c8e70d25261619c8374817b1b4419b80bc930713a49e445f3a7ea339c2f98c11055525fea388dc892a33334911484da21e4894123902e8fcf254408d85ad01d20d1a1cec333066a0e740df81c6859f32bc5ac8bed1be60b3c70d463d8c7a1d0a05ac0b50fcd1a8e4268dab0d4638f24bec387074d2546009955a8c7b18ac31e439d838e0e741d246e18b5a0d1a159cc5b12a109e613c82b28d6b35dc2a38d7084f309e435a84c10dc11ad613c86b5253115162a285511af91eb62a38df68a7f4bfc07d42b38f5a0acc94d84a32555059e0b3853e85ff25f44bf82ff1ef525fe92482fb22bd25f69419237060644da39dc72f0e6e1cec11f459b8b360bb2370c4ab25211506370854092f7164430e497983b650f24b7c751184a1d4435d496789a2555a4a6c45d0fe924e649c94109287539c375445588aa071c3fa80b500590fee3ad83fa9173022c45c4933802a509a475c08729891cfe26086f109910fee239800f07f51a9e35b9322846711bc1194647a3e247bc37891ea87c304d41f04579926615e439f8d608993259c216423384b61fa411943e18172250a131c6a72142191c853423384b608ca11ad56107c23ff2119c235129a08cc02c83a6846b23ac11a82630ec64d2c0d992ed129a11cc26448eb8ec61194475852909ba4d2c0f08473014e4e3c02c91d5204e45bc8f191d716ba3a02264cb9519522b8c6568c612bba132471d496b92de25e44b58bd892f30d941ae8de092eb1b7c1ee496f9ac235341b58bbc92d70d7c5fc49698222062422a802c92cf4c4c03c49638a32383a4a6c50511d7) (ReplayFast.packedGroup 6 0x201a33dd02723aa475c8f0867b1e6106f6186824325f1019e97c800b00cd039e0de80e6838706f43fd408b8386022a05cc0b1017109ee0de827a91b300544e9437d837a0df2321c1bd0c851dbe3ae93208057154401546a98e6e1dba2bfc3d71af51036354840c89ff148427f432b8afe15d4195409d807e027446bc18f037a235a05ec3f5017904be2e3812e8097089c02547e79a5626b2271c03f121511de49d87e6882f1c0c49c436186c2105a07bc35901ed0bf61d582fc84d70094135442f923a516ca00846308ca386c398816702d6384c3a5846708ee121446c8b551c0a11840ed842f09c62fa246cc09b0169233e21f8dba91733b445a8402b83ae1454015438b980a11cc007875b0e0a1a241c5407f84e609dc03f88b88fb71b841bb47498e9e1d2470e4735839607340e78aaa86e3017c1b8473386f2178237bc7db23c1110627784408de7308413246cb8dc20dd235ac0af0841008602380330b7a3cc411d85cf10323944a1d80211c464b7c32281d3158a1742323c2271289177e02c908e8a9b0bd431044fb8b9e1ad2241c05923d50fc6268852b07c304640778690832300fc1f840f381e600fc0118115012603ce0de837d09a2141400794c52b6a06240c781110e1a1b440c8846f0a421604079860109061ccc11c89a481e753140de800f022206240c786d106fa096c01f8191298a11bc0de800f022206240c786d12b6a242c1be83e101e61b2c12f880112850f860c895b526e106460de800f298a04440c4818f0da200fc48595b506fa0f84119819128f20dd21f0c00f298a04440de8189031e1b441be83e0890756d4a6293cd06f10f8629483e108e90fc601183898126045205cc00f037a06cc0e080850172044447542dd8c8e1bdc37941bd8e6a0e240de82dd2b2e01647a38f1f1e7a130427d42dd844e251424141bdaa9e0fd4966956107ea0fc40de8bc10bbd06f6ab081bd07e206542a641598da60b740ac48a982f6391a396c94900a21cb23ffc9af129214ac95c804f009a078c46b477b88e6257a336c66d098612f490e466da10e12d4844408b811612021cec66d073909a631282688d571aac1bb421f8e5e1c9c315821e8edf1c9c19a83f28a8b151490e410f84860c3408746978bb22f5a31ec601277608ca311c03d25b9188602c91d08213050425e81088ac3094c4a244918326253449b4317a5fa0ca4248424b8496240418b445789a23be2168c2d11bb610421dfcbe1077e1dbc3bd43bf9ac20dac6a543478b7e29021a1c1d90189098e15088e081df11bc07742038dbe45b2077c46301dd06fe5a388a8832f080472d8701295218f2077c0ef1d6218842c181972182520c3ae81bf0dd503ce1ba869706f103be758818d0406236423880930136003c07783db07b2160c3ae837506f216b41a180f30e724eb4382823504c50d0e10780bc84c70d1c1568623003a2222079c46d119d03be1ed857908e203bc0ba862107b20f6c10185610aea57240798b230dda127c22b910081e752a44aa40ef8c420f6c1d5826301de37246f38dfb1b4611c45a640ef8eba1c1436c86dd0d8e4eb439c8203031a0f6c1ec83ab0c423ac428285832c2234844b484d913e603cc23b87ff01de0d0c04f89bf1b8e35246e98dad1b16374431283be937f26fca9887ed0ea638624dfcb1f161e2d3c7328b2c8ac315d4376846d1002098c26b8ffd13c21584433881f084a449492c881f040a26fa46cc58301aa23624dfc283234d080e310820281e7160c29380dd09b203440794991962633546b88d750532350a4a9c46f16892196432842a901326444df89528f670654386472d84ba2512371c3f50b5a1b8a35ec0250d791886a2d847108c63ac40ca80930e5a1c34a418f5b0c42134401f800f0b56140c4f188088c43065475896210e19120666f82a70e85115e8ea91df007230742154449844e25141b440a581c200bc2e6876b108218843d9843509021124052845689f313e40e349ef839a4f2a1d0ccfb07411eb602f83788b3727bc3d68df8873b0e742cd49f98b32165496449f784ca17824fad453198927ce26c819707b24bf24f3d4790c01275e08880fa93a31d849f7410d8cb6037c0864385870a4dba4b2c1d50a221a7c1b58f1a926301944a2902c900b25142f042b386d60aca3aac755280a2012493ce13288a3742473c4cd2a811b8e06886e3033523961f8827a91bb35fc1ae8bf68f8f122c47347c58ca21afa38dd2db018d142e02490968a0f12a410244ff890a1c6c2c2872f237913c63a18335111510ee151850a883f38b46738e60881b10ec28042e985d240c2103cf9b08c206ec0d981c113ce081a10fc339043d0e7e5198c4c85d30504845427b807e026413d405f8132017c01f827b81a2035c3e3421184ea09c43088c0682571d0c19c893080bf04ac02f825508e6200410881e508261ca472189428423026438680bf030201648f791e722e240a4206910281bb25a4293405f8256095413d821107ae11cc4008ffd187e102c990847106de079439c93ad08e6239404b8091044e0344233805f09ae13c429584ff13ae0372108c27b08160dbc095825501320f8c0f2847105d211cc47280d108ce017c1089429054223742a2805924390ba6238847311ca14ac02fc09700bd09ee65080970256095423988e51c0e20049d687391c86)) (q (ReplayFast.packedGroup 6 0x14c0268033028a12ac041882f1fc5020e32c85c10856207c4338819104a159c2b2851b0ab23f0437a80831f12125478c44ab80a601340198659095612dc44588d1108212bc68e88652606131c7e7882307521efc7818ee7045a241a25bc053009a00cc32c85c10f8112be32c8fad0a363ec2255c6591d4a146c75640538cb23e942558f9c809b19640298fa51f3a0134255cd0f1f1d01360298e691f3a051432c84b7098a12ac7cb8e99009a3e4a029c1450cb2014c26084af0f56347c73b8fc9009b4f8c311804f009a235a029c0531fc63b7c01c882f91123eea029c65900a600dc28d8e7d0cb200dc28d8145105e3fa42078f030076218c7d8889f10a1218e0a2946e905f00ec32c80370a3620bca378fb080a7051449186591dce3a0c7298d1927c656ec43180531d661dac4288ece9247196401c851b1d5a0df473e48578456137a0a2c14501aa211602c8e5e828b21e432c8923028a211426084af0f563f2401f88e6908b00cc432451b8b82215a0a2c0330cb2347c4448fb7006619645c288450a36207c0a288671a323dcc10b8fe0924701647a248d18f3a227e98f930290cb19642e0842b103e219c4448d191f75215e4328d18908b12ec2b4856510b22e1228ec56b0ad2159428e885710b61dac40f8844898f19647ec8ea11f6e00dc26388889117131c2b48565170a050442c4889a892345a43ec56b0aca26ec2428e2090f3016479448518ad615a44b6407787fa01da422c72b0865146e2b485650a3520be78387ffa63e345228dc51b1e0d1eae26084c71d491e762b5856919f9196602c8f48865320bc68b42078652081a2d8cccd0b6237d2326c1d9185516be02c87aa89cf017c12d42bf80b22412157c52b210d085e23980d500be180210ac0590c361932052c1d702521a7c3a78ce109ce4fa4437886b009222ac41b81290d3e075c27382af0e9e53e44bb82bf27d219642f5802f014a570a095c217042a16bc09545b19b922d344ce8dfc896712cc3ff88d1210910861098420802f1e742d88303002d20ae3ae88078e0a012c4ba47f58e0a012c3fa870c868b26a41a247ff896612b4262921a8feb1b7c07783dc8f8f2c4c6ba8d4b1b463592213ccb1196a32646d18ae486e3109c1b8407f884e01fa034c42700d11f1621387fe8f5b109c3d6418b884e062a248c427092113e621384f88d7b109c35e405f884e017a278c42709e1061e2138186873b109c1ce4391884e0e42103c427040d04ae213812a8edf109c3e2408d884e02321c9c4270725138e21384e28d7f109c35f4417884e105a22ac42708a91d0e213892a8e7b109c4ad43a5884e0e9238fc4270e3d1be621389368db3109c37c423f884e08fa0b4c42702d111b6213846c8513109c14440b7884e02da15cc4270571066e213819a843b109c10e46d1884e1b420b0c42702c11b2621387f48bbb109c2ee4663884e1cf231ac4271115179621388888937109c24d40cd884e0332096c427025917362138878810f109c04345c9884e198a2b1c42710a11106213884487fb109c41543bd884e201a19cc4270e85071e21381c684e752fc2428b68843f109c239800f2646201c35c41e78a6a32bc65581e715c6087c64582731aa631da139c5472852329a10fc53503ce2b8c0ed8caf043e2bd42b1421f8d9e32b4655886d113e0ef466e83fc83cf32b46578535172a02644bf89c718ed012e025936881bb1fa4364404b884e4dc41eb81e71c3e11bc238876500961804236836f0e72222c9718059084e11b40d2842708da1dbc70380ef25c624cc5a389691aad012e0258739084e4dc41eb80ef08e21d9406e893310f9037602585c90eca4dc40258471001e248c971804b0eca1c1436c93ad0ede4dc41eb81e71c3e03bc23882351266029c06e894909ba17342f2825f1c5a0dda025c42726e21c0433b81e71c3e03bc23784710eca18d43318743009609cc290821f06de1abc315825f139a533a10fc349043e25343644273884e012c3b293710e0218d43a181e71c3e0f5c0778471295209cc29384dd09de1732025c4270eca4dc438086350e86198c0f38e1f01de11c4220804b055a18ac19c87c70d5d012e21393710eca1c0431a874303ce387c331867706920f5c077846f08e20eb476c8ffd0a42533c2cf804b0d5e59a4364cc77181232b45718cab194a2e547f881cd168118d69b883d703ce118c238800f1c3e11bc364868d0c6a3ff407785f30a4e1f1e26e85cd90c2143c16480a70b9a2524162954b263e3cc2364c42707ae03bc3b287c716c2127c364894506ee0b14191886105922724053881916424b7c2e884e48d93029c4a486c891bf109c3b496330739108666384208fc3252c64b466b80b24444146922a81cf039c4a245fb8d421204979866a8903072c3f0427d86d6237a059c4270ec618c49768e8901661202025c2270b2e012c2fd86fd04fa2c0a4aac13b287525361138945160524e602c907c87cf5534acd851107cd0f061e08d49078e309a48ec3651c69242e02c91e3050a463a39ac5bf0b7248aa272c05909c919c65c98e6a8a831cd44c989bc884f0164ad6954f1e4508ee27495b880d3194c32882b8808f3cc4411877d10324b7c2e7823b008e3ecc2e88541084e19c403447898cb61e22480ca9d159523ae2db8e968ff727ac653429f8c4e0a7a1fac3f50d5a) (q (ReplayFast.packedGroup 6 0x206440f884110ce188c2ac8e6f0dda132c34840b5899613a429340ab800239a476a8f8c810b12c468988b480af3e5c001c057010621140018879097a05040cf40839daa014a02bc00310f212f401b8ee711123b4a029c0010285000e0018e990006014c0c7805680a7000c0c8805300af00fc02695432ada3e4c7a684ff0105014e029803f009a15ac2b28195004a138caa180cd1f263e7422e84a107c23882029c0011f19000e000804d0006199c029803f099e4e5c02b8085016a021c05584f71f0206549f240b5807e01342678667272e025400780eb2b2a00b2055c04d099e199c9cb80010112021c27b8ecf05023c4a042c1e327c9015e02684cf01d6015c055818f2571015e02684cf0cce4e5c04a800f01d63d6c01f8001010a02d4016887d00ae12d47d640ab809a133c05581b9038502ae02684cf0cce4e5c01f85050002071c27c813509ee1f9c3218ecf032a3c4c1408f80812b03ac01f93e5127606240c78095015604d40e340538006014c06d86590ace15a42b28e031a6a382a06dc56b0ace15a4235811b1bd1014e02980db1c9d046e6f584850cb2379a06dce9d1d5a016e1948e8080a700044978e9a808301342b38569116a206496f884108fa038c06d8e93119a0c8c19884568007000c02c8e8c8007000402680530082171c001820510322094420805b08e6046c60f8fa8823715ac2b3856908fa11ec006859100b21144799405b8006003c02680410b8e014c01f80010ace15941028819103e2094420886702363ea42ec805b0bf24e3c0b784691c15046e2b585670ad211f423d800d01b6164432b8451009a159c2b2968b27da05d4376855d1f75010602980410ace15a47e684a3040a2064420847d01c6036c7ac85c10235016e007803f003a045402d801d007e06240c78454833f15a42b288590409014e76b84a3033e394c0198053108e3b9c40f842c833f000406a860d1d9d01061be8040828701647974041809a159c2b481431cde128c72982051032210423e80e301b6010473141438b6e00cc001842b103221040028053809a159c2b48ed708fa038c06d8ebd0083046ca4d851b119900162db80330856206c3b6881f10ce206442087210ace067c0d587150ad2159412380591e6a11f423d800b01b6163cad593292d1617c40ba93370ab60a347c240038946050a000c001000a000c2574005800200142b585690076014c0de8fcd1d520354075800f000610cc0209307005906f60018d14828712d47e44003881e06f40014053881e00040de81431fae014c218c4c31fa5050e2078001097a014c770840f097a014c00085c5040a147440c81430ed63ddc42885611e010006000840f810620c441384b6800306f400080038ed62064001840f1f6d000e41488330ad6159c00185890895103e7e08fbb0b7a12d421240018ad6159c2b4879d10a210cc21880090002161c2148819104a1134736840f1ded06f600281bd1f6a00140de8f931f9e15ac2b485bd1a2e000c41284331032582a0dec1bd086a39a43ce88291066020e0418fa4886b06f40268fa51f1e345c418882710a234547798ef51f4106f621a85b7037a345221ac4350ed620647478ee1009a10e62659558886b15ac2b385690f3a10cc2188009000201042c384291032209422693051cd906f63b5800310323a3c76940058b1600140268f97037a3a642688438837b1634002856b01c23444421882710a23bcc0de85cb1f42035421a8e688b97214477985cb037b01342e38ef5197639a47d28f63027e3b2c2df81bc8b972144779856b1f4210d47348cc10e591636002849f08723a642568f9c8873162c0028f970b1a038c421882710a23bcc21c87ab1cd110e6026856b0ad20124aa684391f42172c2e385f90cc311bc295458d81f23d34074820c8b1700142c584a11f39162e2c58843104e001425bcd15096e3e822c5c0050ad6159c2b4847d08f6003400585910b1e10e4414883308a23e3a22bc5d11d0d083608d8e98800b15ac2b38569041a128c22b847d08f600142c544578ad615a44218847104e207c21884330b0e1caa106c20d09523f4c10684a90962127c22b80e31086209c37a445788ae1e743b588191e6201347f08f570b8e537a22bce771d4a03544d78456841b083440c876b10821e744288d151a221982106c5670ad21634106445788ae01322c6c843104e1e74428858d1a2a198633086f59a2a214402686f50f823bd406a8e8709a21f123e0cea91e021eae06a95ba8deb1e7472783f100991636421882710a21e7442587bf009a014c37a8e791cae171c9dd8cbb1cfa089c73385bd0b1a394a37ac03700a6210c413885110961efc06a86f51e0233047708f77128a1714113858c8deb2144207842d1e0519867398efb081e3f5a2c5c00b0b162db42194659897a12d475246238962344227fc7e501c509ce27f872704e5146e28d804c8b830134a4d92cd0a3715ac2b385690aca133c268943f25fe38dc2318e2484e71c9413944c78b8e194c22085fe896f21443ce8ef3081e39a2257cd150f3a39e2106c47b08fa162c002842a81c71984071820c895716dc21541458ace159426180370b7a2d9a029c7ff1ee9013632c804d093e014c7d28f9d098a3a64765828d29da3df2041cd171f1d014e026849f0cb213043d58fe31dbe0a34a768f84809b) (ReplayFast.packedGroup 6 0x171c39887290e6e02d410f85cc816b02d402b80030e520264077876f08e9015e02b80b581b6166407190c101d2065405a40e9a182064c04c800f000618dc31986b908be516c56040e38c765a14a4582ef01da430422f86f8816b15bc04c800f000618ecb42948b0c6e18cc35c862f01024db407790c10756016c05a40db8132003c001863b2d0a522c31b86330d7218bc040936d01de1a54333856f21820eac0ca805b0cd2199c04080b5877e264447683750a564bfc07d822e80af02644c0809926da43040c6819300ae020c2234057a182064c0c68099016a097c02b80c0816b43040c98099031a020e1fe894880af097c4da8087017900d601a8139220900d601c803520fd001e2c982fd05f6412a001c003010603bc38683d900ae001c97e930b0155001e00380830f660264001936d001e1ce438680b5168a24141ec83ab0ade12cc26c899080af0264001800f000e1ce438680b507b2020c02b958b05d6381c12e40578f66020c04c800326da003c0038739016a2d1448286ed02ea2f048ef91e5220241ec8df85c3098a015a001c003013203bc31d863108e9000e00380030ae64c8a001c007013203bc386800f08ea3e6ca2994bb0426000c76c809b0b55033e10994bb0b56000a05dc1b32a7a0ac205ac6a712ad020e04c936d0106572438683d9019e4bf405a93ad01061ecc04c80ef09b211d497e84b3038202ec22e89890a0614ac07d81ee819f1ecc02c8175000e089c04240b58e1a0f649b680ef0df20dd409b83372a2602aeaa88296810b135c0df4083800e026400786a70eb63daa027c04f27c5001e3d9800701061d6c30040838e1a020c38286db07b24db47fe801586b6057a003c007002a21843ad805913d2020e9b68378802b1c340c6819326da0f64003875b00b2026407795511ffa516c7b4859f0b4e0054a5b83a4802b06941ad808903260eac04282a30446020c37c8015066e04dc24e85d2810b35844a68379074214141b6408385460582003c70d07b202649b680ef03260634042800701061b4439b8731164218e4224408381de0264386808326da0f640c980850caa1c141dd886100b2022c47d400780b2020c077936d01321c341ec8193010a022c19183ab0dda05d463a8c7f18e607743ac94e510161ff405580b5168e016400380df019e443c0859228800f177c825908b09c2227445187e30f7e001c43a40cf80b2037c067922d0a964452067c0df0cb6106c3c487e3006a22744638292816b188483c90ff2396170c262890714821eec0ac877081570f6463983ab05aa4bf499e856f18f9022e0d283311209021602c83ab129a1ce438286550d8e1b741dd82ad010a0694482831105aa0e7404f808b15c2322464f8c9b0532317a045c08b197a330c6498ba118d5022e02c8f7110161ff4045953115bd022e14e933d18cd021663a8c7319020a7462e40838e72016438683d926da03bc31a86550e0a1b7436d8083129a021415681a518ea31fc6398c7d17423172042c72f12ba022c15840838e1a0f6404c80ef032606347fe821d27ea11d202dc98f1236270a02bc0350219014e067825e809b07f42d78dd516763d7430f886d034652b2006c18108e6003470b8b531b9e1d343f680a3008311946f6400d830211cc006855516b237543ac87ed014611946f9400d830230e402c839f149d002e70b8b531892373c3a6888303461dd2002c5c70b92168a001c18d09210006001800100b23ce2000c00100a601342e385d90bf202ac0008473001e014c2ec804d0b8e15ac2b3856508de119448b8e28800300040058f8d0002002c7678faf00063eac041800d1d3600fc7d688e7000a12a47d4400d8002002c7d780031f56020c02680851f52132c7d686910dda05147d8400b8082020c0018057016a00347eb8edb00163f4a006c0b500ae0104041804d01c600347f08f771f9a043c75484d11f7a020c7bb810f1d5200fc10494ab1eb1003607180b500ae0104041800b1f76016c7f1400b848e00cc2b585670ad2036c25488b511d22064411881b104a21043be876d08fa11ec006800b0b22163c0358451270a0d947b340e3816a015c041804d0ad6159c2b48ee11dae3b7c04284a91d0600fc2688de7147a37d46fb843d0bc502d6020808300c2000c2b480b51db63b8476184e90752093c07140b58006020c0308041016a09141d4831a816b01040418061000615a405a8f6d09d20ea4071c261194902d602b8003009a02d40718b5b061a0bd41838ea11ea23e0c01f84cf2b6d038e265823a816b015c07580f516b60c3417a8e9280af01040418061009a15a402b8fa11d963d8c7ce8247016a3e4c26584e904760ea424c82611de64e947a68325190d02d67d080831d96091c2dc80411ec602d474c811b01d23d3417a80e310922dfa08dc04d00ae3a64268820c816b0c3409f80e1095a4be2020c8790106000c0208fd71db602d47e1811b09523f4a08dc0031f8602140028ea0816b000c02680b51d4200fcaa140b5800610c400188b511d2206418092df1ea24ce433983230ba23bea020c04d07e201047f08ea9023602d47e6411b9dc2188c423881f0a0d010602683f1010602ac06d80851d4a12a402040db80b23cd2055c04d0ad615a426584e91bd2118c2914083800601342b385650156020c7398e5307e239dc72784c3040a))))) (q (q (q (ReplayFast.packedGroup 6 0x17d423982c9051a479c24a815f03fe05843ee415f88e6125483f91050b7e47e4007863f0f6a1ee43f18841111a05bc30e86ed0fd6396402d91f50fba470c5d58fd10a9e057a0b7d07f0b2218142d18ffd0cd2199c1bd87dd23862eac170416da20a16fc239863f23fe1bc4164828d23ce125483f87d3120e1eec3dc888f111a25ec46341598ec205620b0c02900760fea0afca410f5e44120acc73d09361074275853a817700f49f1818b0229005e0ac86530ca211cc4d7825704b22dec1f99309015a018428285e708de213c1be8bc1002e0eac05d890a802f0cac5e0801682b311bc2944017802e35840ac8d4d117e34e20acc75128e234c497a8bb681e30c345dc40ed8ca2134403940e981e624cc95c40d981b211cca6280232d1603662fb8cbb0bea03640c781890da211cc0078093022203a206cc189031e00fc239800f01b203b415a813708a903b645b843b2ae903660c781890da211cc0078dbb01b218c42b140e988e6142406ec0e9298e192206cc03f1b76089476c887b005902ee1fd80bb0301034e01a87dd0992051205dc7d725da0842056c9b11dea02b46c3846f0a522dec07640ad88e62582039c6530d7d01c604494ce80a700ec0fb9491015a171c1ba92cb06f202c419a833300e201cc02980d302d902d633a820a81634b2c4d440ad815a06bc0d8819a815b19a401d80ad12120e9419986df038e0e6c05882c1128902c601d90c1000602b438f89090666071cb458669074a05c40f9803b292211cc1ce875d06f21a4c12f86971cc214a436c40ad8cd206ec01d80b527160bbc97e949b01e20cc405880ad292211c41bc869300a613549c787a6816b19a405d803b29220dd404b80b4819f061c48440bb8d6a02bc0f940b5866607dc0968821030d020e19a833d04b500ee000803b0cd239040fb86b10335015e2c181e8807755741eb838f17820dd40af40018006020c499838f000202d438184650cd20bb405383d71c82555c01d93d108de0cec02b40b58e061c04334868b0716110430b403b8002020c1c793110e06000c232866912660bb405383d71c820eacaab81b7129a11bc05d8af30769000600180831266029c1eb838f05aa02d495c80cf0b8e00ec9fa9429168a25c401a805b1a0203644cc894d18f232dc64c835f129a32cc65b8cb51816326457282c910c213940ab874f039a02840008c6c81b3000c0418933071e00ec9fa80cf0b8e165433482ed014e0cc419d822104ca533c06c80868077033c2e38003010624cc05a92b90cd20bb41eb838f0e061c041d5803b06620cf40cb94c107ee037426e89450bc20da4213805b13060d6c33d40dda726016c22484268077171c49992b90cd20bb41eb838f0e060eac4a6803b01ea0ab41c986ad168a09749c9805b084d00ee2e389330e6e122c4cf82ab007607041a240cfa9be02d6971868b0cd2000c041893305da029c1c781f728520c9c07a8695016a11d205dc25d0666015a05ac1f70cd21a2c34a868d05da390438187010cee173499689491cc214c42c185e5067626d4199823901b9020e334800312660bba02bc1e90bc9011e282853e802b33446ae8b0f03da357a001d36d008e25143998047000602649b680ef0a0a0de402b83d9010602d400a835b0ded0056717895716c2005205ac003008e105c02b40839176105c1244057a6da011c1bc84be80a3412c846828d1271013e12e826500a226da023c0ef008e19d40018057016a03d43758089008e14140418099001e4db446c804f06fe2f046dd8b7b01360172027c083008e141405a8099001e2364a0f800300ae03d4375804f0d121a2c9b6837525fe04dc6dd8f5b1a361f5c05d8b750702097c37385f881770224aa8820f1dfd02d602380bb0006020c344849f044e4db407787272906080c06781590d5a2f0417580b482b303bc33a8046828b473c88983012119033e13f8374808f013c00180830d16015c04c800f26da03bc23a80930136033c02386eb052e1c0c3808613047d033e4e794531f360dd45e080cf06fd011e02780ef0132020c001809326da554413a8b7507b22004a41820b01e6132c2948a130a0624bc3bb40018002011a0a1c001275104e6000885482370004a44410d80025232085c00110fd0406000879a81eb1c0c380833881774db402780992b91013e02c800300ae255c3ad85f50132003c002820307f64db4077804f123e19d408083f525a20dd431a819511d9013e02b875b0006255c2fa8099001e001435b82030106127c113936d01de05d4027837509e20fd429480e9210e4884117910d2392037c1a3404f809e026400780030106015c4ab86890d1617d4331875b000a179c10183fb01de096c05d815f23ba06340c992cf0f1e071a05dc69901324db4077832b000619dc5e0896b07ea0cf44b785291ac203a4117404f8132003c001808300ae255c344868b0bea198c34c875b000a179c10183fb093e4db4077832b044e19dc4d88257135e1da405a8bc112d60fd419f896f0a52013c1178d60816b44048ea819511da5132041c09300ae000c04c936d01761bac0c681930e061c0435f8339010602d205dc0bb000652a413b40bb80ae000c9b6948b07b2080c41d8089295209d405d94c301db2f041bf40e9832a082a071d08d0986489a06dc4dd0cf502d6132898504bd015e02b85d50006) (ReplayFast.packedGroup 6 0x75413e408d83760232106c52104e507d64b484da81070b7c04141e780b227ba0f2c5750a1906be0e086bc811b06bc04641d18e7614a20c3c8c9155d02a630f8f5d034602a4436417199d231da0b5c3d303a2155430d82150e321f2a0b4c009290d05961ef800307b904f628883ae80f731641b58b8c806301ec0b882f92229007e38787131336007c018413184aa017c08a8375118a014ca9040d393b20f9205bc2cb0ba101ce1b782b680cf231408a4049801234fa022c2d70271010e07e81270d420b5c465848080632f346db89c71b69007e2ba879f127d00260248009003e061c1bb401f80920224068800906ee007c77f8b8b0435007e02480d103ca00241bb81f5072a1ac40e3400988e2002401885e701aa097c02481e506de0594044813300be033c02c801f0826524410587251d9a247ca738ffd000e1bf401f826a803f010c00480310bce035412f804906de0594044813300be102c2e483ad1de20794098808903ea026404b85ab0ef2007c0b4826d016d010e00480d500be01240f2836f0062179c12f8165019e080402c80430cea266c13d822e80870224099836f26e21d941dd885d0b9218ac357400983ca0164024803101aa0dbc2f3825f02ca017c1f880350bce2c8c04480cf04be089c0fa80bf0132025c23884670a5214ac67384dd0b56127c26582a5038e140c00381450fba0e543c68699084a0f8c30288190dda034c41286450c82019c4cb882d12aa2b9c7969201210248140048045008604f4299844e80cf3fec41691068063035402f806704f600c2033c473292207fc02ece0727d900c602f804903ca0344067808906de089c02c80bf08160eec02e825f2456229488891cd211640c4099862b00621cd442e85c915ba1abc1d687b509ba127c42080672a8e0ba490b84eb243d01762398072809311cc06a86eb0816017402f836f00922184039c07308da0ae2024c2270bce097c45b850f058a012405f816b006220b426e8471052d05ae16280592226121c164405d81aa0b14239860110c2024404c809708e225fc14b8885059213747988535103215242a9876b0ff626acaa6816b090a143c3e1805d129a079a101c08b1365061e02c802506de11cc30081e501a202240c381ff11f6001c01f86e283ff016433591ec83fb07f46548799195d07f603285a4815b02b430041f79272261c18682f7223107ce0b5900e83df171c62941ed93f24eca0f5c4ab0d6652e2086c043008a04320f4c49f168e4e8440441e38232057c040c08111dd070e40181fd187506fe0c086c2837b444c18191ce836f1a4433785de8357000c348419f8b3e165c0ac419b823224e20cbc44102b106463a9874d1c91062ea9f890680af066c0e3840900ad05c6187854c82c70164813416187da0fa41f58d8482bf016483d41598bf200042ff411597ae0004a08410f8d06177a07fc005098e176c36f8cd88107196c1828684810302040418b8881db1be437540e587aa523a06cc7930f2e4d3c3c1881c81670fac0aa810c810703fc0828bb8810303fc0818c2680f3000412f4073810201e403980d509ce240a03cc07308e62c5422d84710e52035410b8601290e089c03c8bc1041e1f4203cc0bf04c6475c813850b23a901ce23986ee805b358c30d8d5e803b1c6c71d40178cda41fc25c91f680270b6c1ba40118cea253c169872280030004237801080030164009801b0026005c237849f003a17d42fb8473001e18fc32986510512136c2d186050c221054376870b0002034c48f401d802e17d42fb801308e6003c329865100360a2423786750cca198c20a401b88de0a82009c017221a421c2fb85f508e6003c11387f10416004c0b1822f002e11cc4b0902d011244348fb88f5071e049490982711ffa020c97f84b1021e083c05983bd0b61004e88691f7210e089c24f8577289a4774117812506160e3c19a836f0cc60f7a008c011002e19d423980dc8023005c23980dd0026004400d8465271d004615080130bea1194221801d002211cc00784e30229004e239800f005a004c01f85aa802700b400980e5071100b600b85f708e6003c28086650112005c28085f709fa03ac3528473001e199406c802d002207ac039849503320842039c473298900b6075803f0059005e0ac806902be005c01c807902b217d4239800f0c7e1bb43ad86510ede001424f86050991005e0ac80170ca201ca00bc01700b2057c076898d209605640b090ff00f216f488784c30856206442084cb22165284884416d8076396203cc07901da05640b08059028903b61f8815880f301640ac815f0bee17d41138473001e18fc329865101da001401a860502da01e4889904b09861324376806880f318fc113815f02b203b42fa8473001e194432980050c0a172402c9015289a1ee424f80e3111a34bc376807882db181402c910f244e40543dc888d13e201e437687ea82b3089c239805902b22214887922724520a348f58495168e422418c89c482b301640af85f70bea089c0b6865102e251345a38159101105c6329865100b205c4330824b120a06944ca84d907264bf20b8c47301e619820b7c059245e0a0c8cf416d80b2057c00b863f1ff6444c88a80330e7e1824884415988e6003c26680eb02b214aa0afc15f00b247f20afc059044e47e48828017205600c40b685bf0bee)) (q (ReplayFast.packedGroup 6 0x2f667b81211a0502ee24286748173006408c404d850e22b2006c6ed036d002e0c0800d0016013441f8c38815f0a844a840178cda005c8fc40a98aae061204ec5550151026e03283cd06c203f406c40959c2e146404a8b590136027470b40959c2e025404ecdd500b201ba04ace170a32027449f836f0129027602c8e170a3224c4657409b8012025698783651ac50016375819f29ce015410586530c620164239800108de119466280051d121c1c1b94005a9ce003c2ed843b000a0a4438682dd09b637fa049c701032d023e4d780ba810f11ccaf9408584de4df203bc529261d01b6a6e94f080bf4bf41a94057822a23142eb85d501e9011e598824d0482402a011c2550d9500660c7818900be026400c825304aa011c01189b5041e021c23180bc8047008c1ba4047804600640c781890da202640ca8025007e0d240498111019a55040368047296e000c112859d0b42359c0b381e90b35011e036818f031200643688195004a024c01f81112a8224a4011805f0006015c023820f0d220bfc0b3859d0a8901b60c781890032024c011805f04aa094c04c8375088e119405e40238126015c00c819528f2063c20987270e82000c0c486d1004a00fc088954111aa0d24a558022803302640c4818f007e01dc00c40238d2203ec17f80948033017c02b808f010a0dbc0ca8741004a063c01f825f08261ca437580890136514c0368019271e008c4eb409b811206540c4828b182609d2042c08f00be01e412f809b007e0dd402380930132015c0ca80250312063c01f834909c616b402c8dbb038e236c279865d013e021204dc003007e015c0ca8025031e16141ba87270e4a11dca00809309c61b846dd80291c0e1b52023d541008d023e04c805701b9017e04c809b012606540128189031e00fc232805f09c61b2467383770d5611da02fc09b012600fc02c805713a2023c0c78189128a06540128349013a52ac00d805f051610ec4a0897c813b03e41a4811106ee1b446dd894f070e32b46548b9512f2329204dc093031e062402b8195004a00fc04d809d06ee11d42d680b9038d027602b81890136065401f94ab08ea017c145843b28a5026e3a08378812b03e4aa082791aea251c6b7834d1775023e0ca89e706f102163ab864c80bf0a84179405780be149c02b805f813203ca02bc3f1032a00940c4818f007e52ac02b81af012a023c07381c700be02bc472860306e1015e01f94ab00060fc40ca818900ae0e3429593710806254c4f24057832a015c9b8852a80af00fca55819c8047008c43d4055810a016400186ed013a015403482170c02089c7038bc91362135c04d82c9035a221427292e3126613040b98819103e4b7c44780c308ea034c72082ed06660c8c02b89cb08ba143a069c1a5289a229c34340c38b02201a04dc09d00aa01a439c82171792067c04d85830b0201fc1cb8704813711d4a2994e6810b027402a806900b2180411380c30ece0f7c069837502ea01a410b92e3032602141c882e50726117c247809b0771030e02c809d00aa01a410b8601044e381c205836f25c603fc0618b471c0e3654499942907e604d207fc059168e1cc446080ff1b2a24cc1768135834a243c4e281f5065903fe02c80c385d60f8c0ba808480d311b402e4055813a000402a841700d1015604e819f1362141407f80550f1a030c04e847300b204d48fc819f0a0a26c407f805519b20e3c24a8b47034a443c154944c826b02740cf8505136203fc02a878d00b211cc0618cd9071e04d488285a9238647fc8fe82290cb612540c5907e8187000415180c2826b26c402c8205013a067c28280ff00aa1e3409a82a30365081601980391ff506ce23988350812160c4b9413589ae06cc214881925be14144d8809d01fe015414a80590ca6067c66c89f5071e0e5c382813522fe48244d08e90826b18fc09a86f1034a11bc374893e836702740cf8505136203fc02a878d00b2194491791132066130410288230f7e08440d982a300fe45f41c78891239d084600080c3906a10241bc405580020164329865108e618fc2f382ad27ee0b2416292e3018608041a08055006622143058203035a04d4889908d0106473a0d6c16f222904d62118591035903fe26b805908e602744d880ff25c62d1c0b988190ed611bc09a4173858a0b24019842a826b03fc239809d110a4b8c4d882c5000236e402c83ab0692141409a81730006064c0c6874309ca0e9c4ee822d13421bc48894173800201645a388850ca611cc49980a728321194272938f0a1e4ccc00686ff09ba4c843e64135813a11cc07f92e30ca6000432884090a560a5c49084d909ba0ce424484e92bf213b42878087266613943a18399031a05ca07fc19f29cd027604e819f1285027604e80010ca61944012819f026a03fc15c4135813a01642398505026a119438682dd1be62d6470b83a31c3904d6237809d80b21bac0cf94e704221bac10982171c0e2f240cf945308ea160c9b882dd04360a9c7fe8869285202740f482a711e6284c4998214813b190c079809d026a149a10dc213042e2f24a29847526e2160c10886eb1c0e067c158807f043603cc01f94ab0949086e16e87d7168e24cca14821583ea37fa109ce0727da08463758e071792067c38685c729ce3ff4a2986b5290211d20d7c1b1035d06463ab81908377) (q (ReplayFast.packedGroup 6 0x1d1c5f488ab123a357a052c06f1c1a312c05680978096386a037c06f012e386a037c0a500de0834702804b07822fa40948dd100b238642bc84930a2225940dd86710cee203c07c96ad09b1025e052806f012e2fa2052c0b300de118c6f780a3041a381402c80ef1c362fa470c81d30e8e14446af891d1b8222c2037c0b3017e11d40378e1b0166384c217809d189501be0378dd126da02cc05f8475014a2fa2068c3c51abd01be70980591c3201bc5f440b380262d52052ce131896016405280750f0621c4ac98e18815305545b140a5813e068c0d380a11a0a18ec0e5809d1c361a6c6af83cd01fa0b0c0be8cab0f4206d43fb8d9b069e0cba04bcc4b039602a46fd80ad1c1a0834702847102522d54052805901921e044298097016636ca054cc4b07a6072c02c847108c62d546f780a3278602a2067cdc509b5033602c91ec817b17141668108816b480c8fb87b7243d01f6239807d00021cb2027c07b009d02b68d9854f02ae01640e681830f461e0c06480a58146118c6f74097841a3814a1f8be92d1e3862048cb57161e2d4c5ac8b4d078a0774289855102a501ee00093d080d300047174033a44a47e48178033240a1edc8fc40678142028c67f40538a423822027c001180a013a024c72709d61cf2009c091009203543d6805900d201ec04883490242119c033804908e2014c0094093802e355a048c067000601ec03480590092024428280928123019c001807b00d20164024809101270f0452740918122119c0248471123e19d44678bc2812301ec034805901aa02fc09085050bc2089c8ea902708fe09ec0af407b88e211cc709804908e201ec048896b04c5024603d846700d20164033804908e2035429587ad06ea19dc0298353012101ee03d846700d20164033804908e203543d683750cee014c20f809197ce380c4b28e1480f70164024847101aa25ac13d807b204e569c0af407b88e20124033896b261e01dc26e8099093e01a402c86ed01aa477c8f191d5204e4764019842d103e219c2ac852f23b613a433d85e717ce0acc71c40778cea01da034c47100d201246e7406980922f540248d49009211cc6e880492a92075c6708871112a01a41918059009211c406a8473017e119c6e98579144e288c6e380910bce1f8403d9669017901ee0eb8aa90eaa338443588370faa21bc3f78fdf050a0a0c63d8b8f0696029438440698092362c11b8dd280cf016404c8049030211c42da80ad00d2019c233807b012e0e0c6c0407b88e2024a033c0690092019c23880ad009206042338349149e14142b688cf122101a602484711b9e01242398dd100f60124034407b809211cc03d8c3c812f186c04b40ad809202d4056804901320f9406880d704f61bac00380cf049502b6239802d015902d604c81be815b0124238847308ce30646ae8d491abe09a46aa4049809209ec04c800902d2052439288c100b200240a48471015a11c406a832d23be489c817813f0ef502b61969088812711cc46e406788e216d4239846700ce186c049409788e22abc3128dec8127025c04983c904d2310204bc18104d237ca049c5550796061a03dcc3900d305ac6ea40678792504c2aa8c4a80bb384c28a8926808f011c82240578802203c455811c80630dac04a8e170a0a0482014c103021d0096482932b0061001600284630052008c2e38159197617644628005016a10340cc8e2d03624dac1ba400580ae26c40148025000a180423a800902621ac41ba40578052171c0ac88c5127a32ec011875d0e8252042c28375036223dca90402980d2171c00083790816024c03340238b8e015c2c08197004600a4000967f1c0e067c08a93ed0dbe1082011c0290002017403d805701de3134011807b0052000470385c700ae1d74231846d2902025c48a81150bb659fc4b38d61015a0334003858311bd0336097815f03ee05ec4dc40ad822a025c2ed819f00520004011800f0b8e0d240668bc080f701ec04b8023005200045a2407b80ae00a40008e0700f61484aab407b80ae02b4231807a815b015c014800101de017203dc0970046141433b85e700f615046e385bb13b501ee03d80ad012e00a400080230a0a19dc2f3854117821b044ed88af1ba2225404840ad822a176c01480011c0e02b4a908069037245549f640ad80ae00a40008e070b8e05b4a4093ec80f7025c08a85db033e00a40008023001e14142e386770bce02b42a0807b0122224c45586c106920336097815080f737443a989db00f60dac34f8bf080f71aec4598815080e01ec20240ad812e015c08a85d70b8e00a4000967f0046141433b85e7015a036438887170d8e1aec19c88af0eba225406686c481b3058406c874f0c4a024408d889b0d421a7c40a8d891b1a217c61840d98d4637443a980d90236276c314835519d503660ec81cf15a902b60148001012e02b42368375296102b6014800100b9025e02b80290002012c02e40918c4a036202bc4390052000434b8023001e171cb3f819f08ea11840e081d0805302b42e386010c7a015c0024023804611cc06a81ee804700a423985c700ae009404b809101f6520c01193b30fb5008e0129491004503ee239805c8053014c014407b80f60ec46e1836b17a1039e07e815e81bb189c06cc74f0c9d034e08c852502bd033638887190c9d030ea14940107b9) (ReplayFast.packedGroup 6 0x2ac4a08631033e01fc14b400d801a004c5f3800119522d4c0328c49039a00443c0879500262d4c5f38065189234dc6ae8147079a06840f3400d8002003462680131596076c02c89011712564c438878300d900360008013001a1d8c00e8ae3155a2d5cac9886f10da1fbc9a78219161e0f340fc80fd02460c845a88677264100760008059003a141433a82a115ea52f448f83cd003e031c3bf934f0bde258c5f2401f8026019416393aa803b000402c801d003e2fac71d88710f0652742328bde803f000402c8065195a564c3a888710f0601d40d393630639007602c801d195a2fac04d8d60801b004c00581c31676000464b805917aa0194006931b009d00360058bd51b9e1e0c43895931ba5002e000805900260fe4005800d0692007c2a0846f19522d4c5f38c4900ca00443c1881107fe0f0c6ae401f801a0d24005800100b2004c2378ca916a62f9c03284651bda028c80480031c2d004602c931b008100360058013134e002c000805900fa11bc6548be706ce2282005c059001a0484282883f00160004009800f0022000c00f86310e721a74860803b038a15ea00fc5050eb620f419c86dd03ca4bfc232805e8023016400681210aea09fa006c3f900020d6a005c0130eb2002c2ba83f9000201641ad883f0242151c282867505421194a5e8deb16a207f429b400b88de007a000c01107f215e42398059001a01a403d87610016003403d876100d2004400f847300622d5c00080a308ca37c2018c00d00f61d84392874500220fe42bc847300b200c40ec8407101e1fdc000809f034e028c97684790402541c2328d9680030044006807b0e8a0fe42bc805903b2101c40987850002032c030844680632d4c58786ed0cfe09440488f6111722d3a006c46f001a0eac008847300622d5c5a994f5155900c6008800d075600cc68380311a0500ce239801107f215e400683ab0066204c3c28f64806353d45d1400d80220034375847300220fe42bc8033101a1f3c40587d50002033402c826700ae0a3c2d9803115f63f7c2328b4a8063099c239801107f215e4019880b0faa204c3c28001019a089c31f805903b2017405080c500620a6a02ec05d08ca019a02ec0111a0e1d4c1fc857900b2193202bc01107f215e41bf403380b210041ff81d916ad00361fc800d183100c6461853c803f016470e803117d9006e0e98bd4802311bc00d80111b9e007c4ac805900661a4457c852b244500ce2bc8dcf08e62cec0ed89591ba610dc6e58d491baa00ac60c8032809f11946e340339ba63cdcb2b402bab061e1a00fc01b002225646a48dd51ba611cc59d8579000236b420186cf08de373c3d481db1b92301404e84371872372c768878713be51a2008c46f00ae127c02e80010ec6353c316862f2a5230144a082270c7e016400f802b009e01bc1298ce7136e004436b8035016a14a4ac1832d006501be02e847300b201e498489af0ae200046a78079117a089c239863f00de192c0ff406f806a01bc47587b722e901be01a9173220a13ec3e988cd0fb900ae000802a803f000400f802b86de00aa00fc05700ba1c4c49f801f0e1e155424f8001044e18fc02c922511d647e202ec4730002353c4a0807328f207844b0818d018201e202bc0590a561a44057401b800201640018c052a52255c316846f043e006c08c8081055d00ae03e8264805304640408938801b000c1e0400980520034004806f0af2034a014c02b1c3200a45f4402b9c3200240378dfb0056384c28988e08057025c00493691c3201bc6fd800d1896384c289969d1abd003670c8be9001a00a61b28d5e801b3864037800917d246c40018e1b261e149c295802926ea3744068800c805301bc5f491b100124c3c29585270006386c70c83ab001a4da46e8400d89ba01bc6fd867d17d2002402c840103aa276c02b880b0bce366c3ea8b7b0402118c6f7843f18f6341410789450cf500260148c4b00b20d240068e13001237449a0881310e601bc6fd8be9005602ca014c05906920034709800900de37ec2a9805d17d100260048c4b0052357a004c00916aa021c0068e1307560d240378dfb0006386c3d48e1880530034709808707560d240378dfb02ea041470c8513277e02a448c400d810e01bc6fd8d5f0132386c0148c4b07ca041400492e3001900a603780990d22386c6fd8d5f010e2fa40ca8028813303bc6258d5f010e0d240378dfb00b2012c6e883dd057650a47064087810e312c6af806f1bf62fa404c870d1c360064014409980de021c0d58c4a810f357c0378dfb00b205d40828087078637449b88e1317d214ac08c8515210d021e0378dfb1abe04140ba819a80df357c04c8c4b010e032403783d10afe386a037c0bf00de029404c8b730905032605f806f014a02645b98c4b00b236cc1db91ea817f004c0378099189602945f48b7300b2357c97188d281330264059c0031c3502666af80a51c262fa40378e0d0a8e0f3c1d98e18810f026400180a51c2637443ac808716aa01bc7068c4b02ae2dcc3ba4099814a384c6e8806f1c1a016470d854701a257cc9d340879ba20294709806f00b202645b982e7010e4e9a052c47116aa118c02c80a51ba215e42498def015b028c32640a59c3201643b280a52c224fbc5f484711c0a14145aa81d308c637bc05180ad0f020322056c0ef1c36)))) (q (q (ReplayFast.packedGroup 6 0x1646ea8411101e204c3ca8785029a069c1a1402f808200cc000805900ae37543ab802e8083007470b803300fe010405080471baa358c02e8e1100c236dc0ae93690066074c1b78d9f008a3872030c05d1c2201fc02080471baa358c01980a10002189c1f781d300c20dbc6cf8e1d0e921a8409383af0fb2042c080936f0d8e055c13380e5189d018602e8e110082011c6ea8d63003a385c3b2803301420fbc0e9930f004e313c0f180fd02ae14840a181291c11017603f8041008e37546b1801d1c2e1d9402e8db700c24c3c0138c4f03c603f40af84cd287d01866b1803303a600041b78d9f1c3a1d241d787d926de099c24b405d80fe01040238dd51ac600cc05080010c4e0fbc0e9805706de367c70e87490d420b5c1d781390fb20e140854057803a4da470b4047800200cc02081d300b2104405094348083007470b80410012313a020c175006600040208dd50822204c3d2880f0f2a358c0c0892480833424019806300fe01940e9801d1c2e296452a800100b206d46cf80091c3a1d241f686a1024e313c6b1800b01fa021c1d7959d01ee17a42f58641021619e43038e7e801b00346ff402d86ba358a00ec57511fe00b4282801c805b00cc0008e1d1c7621dc40a886b0faa076c02c802d2682023c6ea85e70bda32bc1b781b51a120284b24829e805b387401683631ac500b61a480330002387471d8871112a21ac3ea8059195e0104050829f005a0372020cd09036a15e2004c00300123872016c5e72c91002600480031baa118c016402f83aa101c40787950f9231b2016c00300ae00b402c803306d602b46f9402d80062fb2006c1031ac50026004800308c6011c70e400980b24da4005937107aa0eac1a4876500060dbc019800927de58442828e1d08c601040e980011be638240168d9f14b236dc3a48a550c32185431280a30d3e04f416b8bd32c7204e441c86e50da6056c3b94009800601643488e1d26d2002c0068009005900360058765005d002634080b9001900060008008802b000400a405780020642016c00100590156000806e808f000403440418002257a01fc00111f500f6000880500ba1bca01cc03909b201b426940398e1a00e4075932880730afc01c803d1e7e0af201ec4db09ba13a402c84db00aa26540458203102e0c8c4a6870880731c3400093210ebe047c02b8085034900be0008dfb0c361fd46ff400d805e0694125800d0072191c3de4039a22a2d1c0b783bb011a23d42a184d9138232ca006c905222a092c00681a4805f06941258905222a0094006c16f024a0e3c006402580021802008c00100e9002e012903322262514113802f093e47f4a2691130022002c01784d1245e0094819831500f647ba017c02f245e002c1f88010805f444c012903300162514113803d295606f45ad91fc802348848fe80252066002c017922f0022128caa292188023000400891e3005e48bc8898025206600fc2e380390456045c8be4039a226002c01c944c807f00448f19113001648ac4ea8fb900730c1c02b91ee805f444c01c8025206612ec017917d007e478c4a289b1044e48ac2e781ea807f00bc8be84bb10ae444a017c4bb2226002c01290332a76478c32384de804b00940308047005e002c01f911323fa2d6c00c806d29da478ca5588fc805f0094030800b003227da012c0010022478c8fe80612226090c5ad830f03de48ba008c01900170044012922b2226002c819908d23fa0014917892d045a45f418c84d7005e050408485fd02ea473c02f87b0805f00040059033002200949158005245e47f48469113125a08b48be8227010607b48e740258276002c8fe908d206639d441187bf004a48bc6929112804b002c2f38b33222604ec00591fd211a39d441187bf002240cc0178875062605148f78669004a563c19884a700ce0f541ba4025a11a002c819813b23fa39d440c92df0bce00448be825f1e961742008d1e3211a002c819813f01e2444a005c945044e002a006c36f02c9002e889908d001623e4189807323dd002e07191fc800300044a28011001a0164119800b0bb600040b18115004a01f2005c23300020164005823d25a611bc06d8076803300644438040811f2264670871d13d9012639b8048801f083c007408786b217ea021c3510085014602c8050810b24340f9407f97da32bc0328032802318fc005801106ed004e009864a80fb004c0b840158026005203dc013011d01e600980e880eb004c23a4071802601c2039c01312c101be00987c6801f003c095406d802603ca034c013059d019e009893280bf004c053405d8026535a02bc01325c5013e007868c8083004ca62403780262c3a019c01316b1003e009800e80633ff43078234804b0094118402b802624d200fc037020e1e2c40f8f75085a48aa00dd1cd241a021490b401180020022005c46f0016003600087e880170034005800100b2004c0088c971676373c00d8bd500ca000c6ea874b140a372c2328dc71e564c6c28285150f064bfc1a98dc910e24bf4015857c802300343b18d9500020adc008801f00aa51e409b81e1128204b4295876302ea01641ed8655180a18bc3168ed1006239843748317022638b404587de806305fc076401f83c236eca3c83d50ff2250431885f3033e01fa008c2b7002251e200ece1d012a2fb2008c1e107aa) (ReplayFast.packedGroup 5 0x164324910d00e240b40d489a311d2001490f40078006001c01c80810019001e02c800d01f2003c0038019000600748809103220a0014335888100e2019c7fd88cd094e0c8c05b90da803b016400680f9001e001c00c80030626474c00286eb00e2019c0588d7b0ed1003e02c800d003203e400186ed007623b40a28005114a16cc00781fb03f20a0c18091cb231a3c740388067204a1f7444b84c31046207c3be8867238a0074117801f0abe14b429791c709962c9200fc89710461df407e817902ee2b9c086806a803b016405e86fb08fe05e40bb810c801f00ec02c800d01f200644768005114a007424f80030fba3dd440c8841006a1a2434590ff01be443c0a285b30e021c0c37691090c125284264910b099608bc007801f028200ac7fd400f801a03e402c822f093e443c45280030fba3dd440c884121fe4424a50910b103e216c41287e300ce037c07e802106f20dd40b280c306460dec24e82e309ba0674716865f11e2003c29c96852ade43aa010c419093e019c0f8804b07ae02ec24e84dd0a3e23c42f482d90d990076001806700b2443c01d90ff001a03e400c88ed000a229437691090fba238c2618819103e210443394a122162c942968e4b0abd006617b8309061a440c01d90fe801b000c00c801d0232003401c868b0079007600c805902be007482582f5060e41e401d8938803b0afc00cc00300b20064005801d00ce412c0d2805105061aa48358fe5071e1d7c018401d803201640098939007641e484487010e06002c002908b0b66000c02f8067209607ec0fc828320d601c40448fef20fe3cc440c882310361dac3be876d21060824842801d07ce42042ee844509ea03d4018968507ae262a00ec67700b2421c01084cb0092419409980f480270eac028400d80064bc401c811880132fb4004800d005a3752006c01d1c2e0bc4004c009189e004c0c080011baa1d5c006801d1c2e38746b183e50a2203f422c80291c12055c1068e1080270034282801d0e82385a004c01d0012385a006c03303a6007470b800100b20104009930f004a37543ab8c0f0d1e3824290800c804b01040098163004a36dc00e8e170eca4dd4013807b189e039c6b14013804a36dc02080450026358c00e8e1700b2002462780fd00323fba009c01d1c2e4c1c0099370804b007470b802f008a358c012894500120dbc70e8c4f0086367a012c02f008a010401981d300ae37fc0128d9f290a011a012c01d1c2e00cc000836f195e009470e85ed19e2014c82040579ac600bc02280410002040c0a587910fe6011c1b78caf029e3872023cd631b3e0b5c5ce8e1c808b010401981d30002)) (q (ReplayFast.packedGroup 3 0x3400780050a42358402c804b1056352433b89651ab1003e003800d001e000c08c8059091a016c0408003002624e403387010096030c592400f800630a40258d49078e118c02a400d800e000c02c800d0232024c295800d80b2002c0038003000a003497880230996017c18f9305109a003c1468013220a442c07088a8801f000c9788023000e0164265805f260a213401a849f0016013401d800f009e5a140ef8861058a10b447488192212442c48990fe801f132c011849f00161c0c01d80f5002214a422984ef0036081c12f803e801b0014003800300f2004429480cf1f360052002c49f000e000c033968b09b6) (q (ReplayFast.packedGroup 2 0xc0028505001e00443ae800d1c3e1d044ec81c91a9219dc1ab8d6112ca3b2440987a51ab235242828e1f039208340008c27006e356c1e082d102ae05040be4011800a001c48f400f800a001c6b0800f0a2e355a007c003023200142828059000e005c5dd4005800e00145dc400d800e2ee2002c0070006) (ReplayFast.packedGroup 0 0xb2002c00180090c360002001c059000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33343 : (runProg 6 (evenMask 217) (s33343,get4 s33343 0) p33343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [23, 34] [30] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h70 h76 h82 h88 h90 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u70 Z1954 70) 102) 104)
  have u98 := (R u104 (R u102 (R u70 Z1963 70) 102) 104)
  have u118 := (R u104 (R u102 (R u70 Z1966 70) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R Z6753 u82 82),(R u1 Z3 1)⟩,⟨Z917,Z4456,(R (R Z7531 u88 88) u101 101),Z917⟩,⟨Z1628,Z5058,Z1628,Z1628⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z5774 u36 36) u100 100),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z212 1),Z3773,(R Z7086 u88 88),(R u1 Z212 1)⟩,⟨(R u22 Z1081 22),Z4696,(R Z7725 u118 118),(R u22 Z1081 22)⟩,⟨Z2108,(R Z5232 u90 90),Z2108,Z2108⟩,⟨Z2981,(R Z6102 u82 82),Z2981,Z2981⟩⟩,⟨⟨Z473,Z4024,(R (R Z7203 u82 82) u88 88),Z473⟩,⟨Z1296,Z4809,Z1296,Z1296⟩,⟨Z2240,(R (R Z5466 u36 36) u100 100),Z2240,Z2240⟩,⟨Z3210,Z6283,Z3210,Z3210⟩⟩,⟨⟨Z694,Z4232,Z7332,Z694⟩,⟨Z1465,(R Z4903 u124 124),Z1465,Z1465⟩,⟨(R u104 Z2497 104),(R Z5583 u90 90),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3394,Z6499,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R Z6783 u98 98),(R u65 Z27 65)⟩,⟨Z966,Z4510,(R (R Z7559 u88 88) u118 118),Z966⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5100 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2808 63),Z5819,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,(R Z7108 u98 98),(R u15 Z308 15)⟩,⟨Z1155,(R Z4734 u76 76),Z7786,Z1155⟩,⟨Z2137,Z5267,Z2137,Z2137⟩,⟨(R u63 Z3025 63),Z6151,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R Z4072 u76 76),(R Z7226 u82 82),Z512⟩,⟨Z1314,Z4831,Z1314,Z1314⟩,⟨Z2269,Z5500,Z2269,Z2269⟩,⟨(R u63 Z3244 63),(R Z6352 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4332 u36 36) u100 100),Z7412,(R u15 Z731 15)⟩,⟨Z1494,(R Z4955 u76 76),Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z5635,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,(R Z6559 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z6875,Z88⟩,⟨Z983,(R (R Z4566 u36 36) u100 100),(R Z7596 u98 98),Z983⟩,⟨(R Z1813 u100 100),(R (R Z5149 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2860,(R Z5864 u124 124),Z2860,Z2860⟩⟩,⟨⟨Z359,Z3878,Z7144,Z359⟩,⟨(R u22 Z1193 22),Z4753,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2153,Z5306,Z2153,Z2153⟩,⟨Z3095,(R Z6186 u82 82),Z3095,Z3095⟩⟩,⟨⟨Z580,(R Z4118 u76 76),(R (R Z7251 u82 82) u98 98),Z580⟩,⟨Z1389,Z4854,Z1389,Z1389⟩,⟨(R Z2344 u110 110),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3262 127),(R Z6392 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4378 u90 90),(R Z7490 u88 88),(R u79 Z751 79)⟩,⟨(R u22 Z1511 22),(R (R (R Z4977 u76 76) u90 90) u124 124),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2549 49),(R Z5703 u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R (R Z6623 u101 101) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R Z7051 u82 82) u118 118),Z141⟩,⟨(R Z1020 u82 82),Z4632,(R Z7678 u110 110),(R Z1020 u82 82)⟩,⟨(R Z2029 u101 101),(R (R Z5212 u36 36) u100 100),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u49 Z2932 49),(R Z5976 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3990,(R (R Z7178 u82 82) u98 98),(R u1 Z415 1)⟩,⟨Z1260,Z4773,Z1260,Z1260⟩,⟨Z2197,Z5432,Z2197,Z2197⟩,⟨(R u127 Z3162 127),(R Z6223 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u79 Z645 79)⟩,⟨Z1408,Z4885,Z1408,Z1408⟩,⟨(R Z2374 u38 38),(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3298 127),(R Z6454 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4408 u90 90),(R Z7509 u88 88),(R u79 Z787 79)⟩,⟨(R Z1550 u86 86),(R (R (R Z5014 u36 36) u76 76) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2634 113),(R Z5748 u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3551,(R Z6691 u110 110),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z6761 u82 82),(R u1 Z8 1)⟩,⟨Z939,(R Z4464 u124 124),(R Z7538 u88 88),Z939⟩,⟨Z1644,(R (R Z5063 u36 36) u100 100),Z1644,Z1644⟩,⟨(R u49 Z2706 49),(R (R Z5778 u36 36) u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3799,(R (R Z7091 u88 88) u110 110),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u22 Z1089 22),Z4708,(R Z7730 u118 118),(R u22 Z1089 22)⟩,⟨Z2113,Z5247,Z2113,Z2113⟩,⟨Z2997,Z6110,Z2997,Z2997⟩⟩,⟨⟨Z482,Z4034,(R (R (R Z7207 u82 82) u88 88) u101 101),Z482⟩,⟨Z1300,(R Z4813 u90 90),Z1300,Z1300⟩,⟨Z2245,(R (R Z5472 u36 36) u100 100),Z2245,Z2245⟩,⟨(R Z3226 u110 110),(R Z6294 u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u70 Z702 70),Z4242,Z7389,(R u70 Z702 70)⟩,⟨Z1469,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1469,Z1469⟩,⟨(R u49 Z2510 49),Z5592,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,(R Z6527 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R Z6795 u88 88),(R u65 Z31 65)⟩,⟨Z971,(R (R Z4516 u36 36) u100 100),(R (R Z7563 u88 88) u110 110),Z971⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5108 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z5828,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3859,(R Z7120 u101 101),(R u15 Z320 15)⟩,⟨Z1174,(R Z4739 u76 76),Z7836,Z1174⟩,⟨Z2141,(R (R Z5273 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z6159,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7234 u82 82) u110 110),(R u15 Z519 15)⟩,⟨Z1356,(R Z4836 u124 124),Z1356,Z1356⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5505,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3250 127),(R (R Z6363 u88 88) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4344,(R Z7430 u110 110),(R u15 Z737 15)⟩,⟨Z1499,(R Z4960 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R Z5648 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,Z6579,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,(R Z7038 u82 82),(R u1 Z92 1)⟩,⟨Z987,(R (R Z4576 u36 36) u100 100),Z7626,Z987⟩,⟨Z1885,(R (R Z5153 u36 36) u100 100),Z1885,Z1885⟩,⟨Z2877,(R Z5872 u124 124),Z2877,Z2877⟩⟩,⟨⟨(R (R Z377 u6 6) u40 40),Z3882,Z7162,(R (R Z377 u6 6) u40 40)⟩,⟨(R u22 Z1197 22),Z4757,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2162,Z5311,Z2162,Z2162⟩,⟨(R u63 Z3125 63),(R (R Z6194 u82 82) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z588,Z4132,(R (R (R Z7255 u82 82) u98 98) u118 118),Z588⟩,⟨Z1394,Z4858,Z1394,Z1394⟩,⟨Z2352,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z6399 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z758,(R (R (R Z4384 u36 36) u90 90) u100 100),(R Z7496 u88 88),Z758⟩,⟨(R u22 Z1515 22),(R Z4988 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z5710 u36 36) u100 100),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3508,(R Z6659 u110 110),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R Z7066 u118 118),(R Z164 u36 36)⟩,⟨(R u22 Z1025 22),(R Z4644 u124 124),(R Z7684 u110 110),(R u22 Z1025 22)⟩,⟨(R u104 Z2064 104),Z5218,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2947 113),(R Z5991 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3995 u90 90),(R (R Z7186 u82 82) u118 118),(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),Z4779,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2217,Z5439,Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R (R Z6228 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4186,(R Z7293 u88 88),(R u79 Z656 79)⟩,⟨Z1412,Z4890,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5562 u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z6464 u101 101),Z3317,Z3317⟩⟩,⟨⟨(R Z810 u76 76),(R Z4412 u90 90),(R Z7517 u88 88),(R Z810 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,(R (R Z5762 u36 36) u100 100),Z2652,Z2652⟩,⟨Z3561,(R Z6703 u118 118),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z6767,(R u65 Z19 65)⟩,⟨Z949,(R (R Z4476 u36 36) u100 100),(R (R Z7545 u88 88) u101 101),Z949⟩,⟨Z1655,(R Z5088 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2744 113),(R (R Z5782 u36 36) u100 100),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3826,Z7095,(R u102 (R u70 Z277 70) 102)⟩,⟨(R u22 (R Z1101 u6 6) 22),Z4718,(R Z7754 u98 98),(R u22 (R Z1101 u6 6) 22)⟩,⟨Z2125,Z5254,Z2125,Z2125⟩,⟨(R (R Z3014 u90 90) u124 124),Z6118,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z492,(R Z4044 u124 124),(R (R Z7212 u82 82) u88 88),Z492⟩,⟨Z1304,(R Z4818 u90 90),Z1304,Z1304⟩,⟨Z2252,Z5490,Z2252,Z2252⟩,⟨(R u63 Z3232 63),Z6314,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z709,Z4252,(R Z7400 u88 88),Z709⟩,⟨Z1479,(R (R Z4923 u76 76) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2518 49),Z5604,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R (R Z6540 u98 98) u101 101),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z6803 u88 88),(R u1 Z38 1)⟩,⟨Z975,Z4542,Z7567,Z975⟩,⟨(R Z1786 u36 36),Z5121,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2841 127),Z5849,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R Z7126 u118 118),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z4744 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,Z5285,Z2145,Z2145⟩,⟨Z3080,Z6166,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z551 79),(R Z4100 u76 76),(R (R Z7238 u82 82) u98 98),(R u79 Z551 79)⟩,⟨Z1369,Z4844,Z1369,Z1369⟩,⟨Z2302,(R Z5510 u90 90),Z2302,Z2302⟩,⟨(R u127 Z3254 127),(R Z6368 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4356,(R (R Z7451 u98 98) u118 118),(R u79 Z743 79)⟩,⟨Z1503,(R (R Z4964 u76 76) u124 124),Z1503,Z1503⟩,⟨Z2541,(R (R Z5668 u36 36) u100 100),Z2541,Z2541⟩,⟨Z3465,(R Z6595 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R Z7042 u82 82),(R u65 Z117 65)⟩,⟨Z991,(R (R Z4580 u36 36) u100 100),(R Z7641 u118 118),Z991⟩,⟨Z1897,Z5175,Z1897,Z1897⟩,⟨(R u104 Z2891 104),(R Z5962 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u104 (R u70 Z383 70) 104),Z3886,Z7166,(R u104 (R u70 Z383 70) 104)⟩,⟨Z1202,Z4763,Z1202,Z1202⟩,⟨Z2178,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2178,Z2178⟩,⟨(R u63 Z3136 63),(R Z6200 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,Z4142,(R (R Z7267 u82 82) u101 101),Z618⟩,⟨Z1398,(R (R Z4863 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2360,(R (R Z5540 u90 90) u124 124),Z2360,Z2360⟩,⟨(R u63 Z3270 63),Z6431,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4395 u90 90),(R Z7500 u88 88),(R u15 Z762 15)⟩,⟨Z1519,(R Z4999 u76 76),Z1519,Z1519⟩,⟨(R u49 Z2607 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3530,Z6670,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z173,Z3761,(R Z7072 u98 98),Z173⟩,⟨(R Z1070 u86 86),Z4664,(R Z7696 u98 98),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5222 u90 90),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2956 113),Z6008,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4002,(R Z7191 u82 82),(R u65 Z449 65)⟩,⟨Z1287,Z4783,Z1287,Z1287⟩,⟨Z2224,Z5450,Z2224,Z2224⟩,⟨Z3194,Z6246,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R Z4198 u90 90),(R Z7309 u88 88),(R u79 Z660 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z4895,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5567 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z6478 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4424,(R Z7521 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5044 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3569,Z6735,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z6776,(R u65 Z23 65)⟩,⟨Z960,Z4502,(R (R Z7555 u88 88) u118 118),Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5095,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u22 Z2766 22),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3831,Z7102,(R u102 (R u70 Z288 70) 102)⟩,⟨Z1141,Z4726,(R Z7762 u98 98),Z1141⟩,⟨Z2133,Z5261,Z2133,Z2133⟩,⟨Z3018,(R Z6131 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4062 u76 76),(R Z7216 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1308,(R Z4823 u90 90),Z1308,Z1308⟩,⟨Z2261,Z5495,Z2261,Z2261⟩,⟨(R u63 Z3238 63),(R Z6343 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4318,(R (R Z7407 u88 88) u110 110),(R u15 Z726 15)⟩,⟨Z1483,(R (R Z4935 u76 76) u124 124),Z1483,Z1483⟩,⟨(R u113 Z2527 113),(R (R Z5613 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,(R Z6552 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,Z6824,(R u1 Z45 1)⟩,⟨Z979,(R (R Z4560 u36 36) u100 100),(R Z7586 u118 118),Z979⟩,⟨Z1791,(R (R Z5138 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u127 Z2850 127),(R Z5855 u124 124),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R Z7132 u98 98),(R u79 Z344 79)⟩,⟨(R u22 Z1186 22),(R Z4748 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2149,Z5297,Z2149,Z2149⟩,⟨Z3091,(R (R Z6178 u82 82) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R Z562 u76 76),(R Z4110 u76 76),(R (R Z7244 u82 82) u110 110),(R Z562 u76 76)⟩,⟨Z1376,Z4848,Z1376,Z1376⟩,⟨Z2318,(R Z5517 u90 90),Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R Z6383 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4370 u90 90),(R Z7485 u110 110),(R u79 Z747 79)⟩,⟨Z1507,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1507,Z1507⟩,⟨(R u49 Z2545 49),Z5690,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R Z6612 u101 101),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,(R Z7047 u82 82),(R u65 Z128 65)⟩,⟨Z1016,(R (R Z4587 u36 36) u100 100),(R (R Z7650 u98 98) u118 118),Z1016⟩,⟨(R Z2002 u40 40),(R Z5190 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),Z5968,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3978,(R Z7172 u118 118),(R u104 Z397 104)⟩,⟨Z1242,Z4767,Z1242,Z1242⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z5426 u90 90),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u127 Z3151 127),(R Z6212 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4152 u36 36) u100 100),(R (R Z7283 u82 82) u110 110),(R u15 Z630 15)⟩,⟨Z1404,(R (R Z4867 u36 36) u100 100),Z1404,Z1404⟩,⟨(R Z2369 u38 38),(R (R (R Z5545 u36 36) u90 90) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3274 63),Z6439,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4404 u90 90),(R (R Z7504 u88 88) u101 101),(R u15 Z766 15)⟩,⟨Z1536,(R Z5008 u76 76),Z1536,Z1536⟩,⟨(R u113 Z2623 113),(R Z5736 u124 124),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3539,(R Z6683 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3765,(R Z7082 u88 88),(R Z190 u100 100)⟩,⟨Z1075,Z4678,Z7718,Z1075⟩,⟨Z2084,(R Z5228 u90 90),Z2084,Z2084⟩,⟨Z2969,Z6019,Z2969,Z2969⟩⟩,⟨⟨Z459,(R (R Z4010 u36 36) u100 100),(R Z7199 u82 82),Z459⟩,⟨Z1292,Z4802,Z1292,Z1292⟩,⟨Z2231,Z5460,Z2231,Z2231⟩,⟨Z3199,Z6272,Z3199,Z3199⟩⟩,⟨⟨Z684,Z4210,(R (R Z7316 u88 88) u110 110),Z684⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z4899 u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R Z2476 u40 40),(R Z5577 u90 90),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3352,Z6490,Z3352,Z3352⟩⟩,⟨⟨(R u22 Z875 22),Z4440,(R (R (R Z7527 u88 88) u98 98) u110 110),(R u22 Z875 22)⟩,⟨Z1606,(R (R Z5052 u76 76) u124 124),Z1606,Z1606⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z5770 u36 36) u100 100),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3578,(R Z6749 u82 82),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R (R Z6754 u82 82) u98 98),(R u1 Z4 1)⟩,⟨Z922,Z4458,(R Z7534 u88 88),Z922⟩,⟨Z1629,(R Z5059 u90 90),Z1629,Z1629⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z5775 u36 36) u100 100),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R (R Z7087 u88 88) u101 101),(R u1 Z213 1)⟩,⟨(R u22 Z1083 22),Z4698,Z7726,(R u22 Z1083 22)⟩,⟨Z2109,(R Z5234 u90 90),Z2109,Z2109⟩,⟨Z2984,(R Z6103 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z475,Z4026,(R (R Z7204 u82 82) u88 88),Z475⟩,⟨Z1297,Z4810,Z1297,Z1297⟩,⟨Z2241,(R (R Z5469 u36 36) u100 100),Z2241,Z2241⟩,⟨Z3216,(R Z6287 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R Z695 u6 6),Z4236,Z7340,(R Z695 u6 6)⟩,⟨Z1466,(R Z4906 u76 76),Z1466,Z1466⟩,⟨(R u104 Z2498 104),(R Z5585 u90 90),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3395,Z6515,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z6791 u118 118),(R u65 Z28 65)⟩,⟨Z967,(R (R Z4513 u36 36) u100 100),(R Z7560 u88 88),Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5101,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),Z5820,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3849,(R Z7114 u110 110),(R u15 Z309 15)⟩,⟨Z1167,(R Z4736 u76 76),Z7790,Z1167⟩,⟨Z2138,(R (R Z5270 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u63 Z3037 63),(R Z6154 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4076 u76 76),(R Z7227 u82 82),(R u15 Z513 15)⟩,⟨Z1341,Z4833,Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5501 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u63 Z3247 63),(R Z6354 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4340,(R Z7421 u118 118),(R u15 Z732 15)⟩,⟨Z1495,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z5640,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R (R Z6562 u98 98) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3699,(R Z6876 u118 118),(R u1 Z89 1)⟩,⟨Z984,(R (R Z4568 u36 36) u100 100),Z7604,Z984⟩,⟨(R Z1814 u100 100),(R (R Z5150 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2866,Z5867,Z2866,Z2866⟩⟩,⟨⟨Z370,Z3879,(R Z7147 u101 101),Z370⟩,⟨(R u22 Z1194 22),(R Z4754 u90 90),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2154,Z5307,Z2154,Z2154⟩,⟨Z3096,(R Z6187 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z581,Z4122,(R (R Z7252 u82 82) u98 98),Z581⟩,⟨Z1390,Z4855,Z1390,Z1390⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z5525 u90 90),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u127 Z3263 127),(R (R Z6394 u88 88) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4380 u90 90),(R (R Z7491 u88 88) u98 98),(R u79 Z754 79)⟩,⟨Z1512,(R Z4980 u76 76),Z1512,Z1512⟩,⟨(R u49 Z2550 49),(R Z5705 u124 124),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3500,Z6655,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z146,Z3742,(R Z7052 u82 82),Z146⟩,⟨(R Z1021 u88 88),Z4634,Z7679,(R Z1021 u88 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5215,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2940 113),Z5979,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3992,(R Z7183 u82 82),(R u1 Z426 1)⟩,⟨Z1261,(R (R Z4774 u36 36) u100 100),Z1261,Z1261⟩,⟨Z2211,(R (R Z5433 u36 36) u100 100),Z2211,Z2211⟩,⟨(R u127 Z3163 127),(R Z6224 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4178,(R (R Z7290 u82 82) u118 118),(R u79 Z646 79)⟩,⟨Z1409,Z4886,Z1409,Z1409⟩,⟨Z2401,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2401,Z2401⟩,⟨(R u127 Z3299 127),(R Z6455 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4409 u90 90),(R (R Z7510 u88 88) u118 118),(R u79 Z788 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2635 113),(R Z5750 u124 124),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z6695 u110 110) u118 118),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R Z6762 u82 82) u118 118),(R u1 Z9 1)⟩,⟨Z940,Z4466,(R (R Z7541 u88 88) u101 101),Z940⟩,⟨Z1645,Z5066,Z1645,Z1645⟩,⟨(R u49 Z2707 49),(R (R Z5779 u36 36) u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R Z7092 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1091 22),Z4712,(R Z7732 u118 118),(R u22 Z1091 22)⟩,⟨Z2115,(R (R Z5248 u36 36) u100 100),Z2115,Z2115⟩,⟨Z3008,(R Z6114 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z483,Z4036,(R (R Z7209 u82 82) u88 88),Z483⟩,⟨Z1301,(R Z4814 u90 90),Z1301,Z1301⟩,⟨Z2246,Z5481,Z2246,Z2246⟩,⟨(R (R Z3227 u110 110) u118 118),Z6298,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z703,Z4244,Z7391,Z703⟩,⟨Z1470,(R Z4917 u76 76),Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R (R Z5598 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,Z6532,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R (R Z6796 u88 88) u98 98),(R u65 Z32 65)⟩,⟨Z972,Z4522,(R (R Z7564 u88 88) u118 118),Z972⟩,⟨(R Z1736 u36 36),(R Z5111 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2834 127),Z5832,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3860,Z7122,(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z4740 u76 76),(R Z7839 u110 110),(R Z1176 u88 88)⟩,⟨Z2142,(R (R Z5274 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z6162 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4092 u76 76),(R Z7235 u82 82),(R u15 Z524 15)⟩,⟨Z1363,Z4837,Z1363,Z1363⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5506 u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3251 127),(R (R Z6364 u88 88) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4348,(R Z7432 u118 118),(R u15 Z739 15)⟩,⟨Z1500,(R Z4961 u76 76),Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R Z5650 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,Z6583,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R (R Z7039 u82 82) u88 88),(R u1 Z104 1)⟩,⟨Z988,(R (R Z4577 u36 36) u100 100),(R Z7629 u110 110),Z988⟩,⟨(R Z1892 u38 38),(R (R Z5154 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2880 u40 40),(R Z5915 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z378 u40 40),Z3883,(R Z7163 u110 110),(R Z378 u40 40)⟩,⟨(R u22 Z1198 22),(R (R Z4758 u36 36) u100 100),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2165,(R Z5418 u90 90),Z2165,Z2165⟩,⟨(R u63 Z3126 63),(R (R Z6195 u82 82) u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z589,(R Z4134 u90 90),(R (R Z7256 u82 82) u98 98),Z589⟩,⟨Z1395,(R (R Z4860 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2354,(R Z5535 u90 90),Z2354,Z2354⟩,⟨(R u63 Z3267 63),(R Z6410 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4390 u90 90),(R (R Z7497 u88 88) u110 110),(R u15 Z759 15)⟩,⟨Z1516,(R (R Z4989 u76 76) u124 124),Z1516,Z1516⟩,⟨Z2594,(R (R Z5711 u36 36) u100 100),Z2594,Z2594⟩,⟨Z3510,(R Z6660 u110 110),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3758,(R Z7068 u88 88),(R Z165 u36 36)⟩,⟨Z1063,Z4652,(R Z7685 u118 118),Z1063⟩,⟨(R u104 Z2065 104),Z5219,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2952 113),(R Z5992 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3996 u90 90),(R (R Z7188 u82 82) u88 88),(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),Z4780,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2218,Z5440,Z2218,Z2218⟩,⟨Z3175,(R Z6230 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4188,Z7296,(R u79 Z657 79)⟩,⟨Z1413,Z4891,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z6472,Z3318,Z3318⟩⟩,⟨⟨Z811,(R Z4418 u90 90),(R (R Z7518 u88 88) u110 110),Z811⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,(R (R Z5763 u36 36) u100 100),Z2658,Z2658⟩,⟨Z3563,(R Z6704 u118 118),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z6769 u98 98),(R u65 Z20 65)⟩,⟨Z950,Z4488,(R Z7552 u88 88),Z950⟩,⟨(R Z1656 u88 88),Z5089,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2750 u101 101) u118 118),(R (R Z5783 u36 36) u100 100),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3828,Z7096,(R u102 (R u70 Z282 70) 102)⟩,⟨(R u22 (R Z1102 u6 6) 22),Z4720,(R (R Z7755 u98 98) u110 110),(R u22 (R Z1102 u6 6) 22)⟩,⟨Z2128,Z5255,Z2128,Z2128⟩,⟨(R (R Z3015 u90 90) u124 124),Z6119,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z503,Z4046,(R (R (R Z7213 u82 82) u88 88) u118 118),Z503⟩,⟨Z1305,(R Z4819 u90 90),Z1305,Z1305⟩,⟨Z2254,Z5491,Z2254,Z2254⟩,⟨(R u63 Z3233 63),Z6315,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4314 u90 90),(R (R Z7401 u88 88) u98 98),(R u70 Z711 70)⟩,⟨Z1480,(R Z4926 u76 76),Z1480,Z1480⟩,⟨(R u49 Z2524 49),Z5605,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,(R Z6547 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R (R Z6804 u88 88) u118 118),(R u1 Z39 1)⟩,⟨Z976,(R Z4548 u124 124),(R Z7574 u110 110),Z976⟩,⟨(R Z1787 u36 36),Z5124,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2846 127),(R Z5850 u124 124),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,Z7127,(R u79 Z340 79)⟩,⟨(R u22 Z1183 22),(R Z4745 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2146,Z5293,Z2146,Z2146⟩,⟨Z3085,(R Z6171 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z555 79),(R Z4104 u76 76),(R Z7239 u82 82),(R u79 Z555 79)⟩,⟨Z1370,Z4845,Z1370,Z1370⟩,⟨Z2303,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2303,Z2303⟩,⟨(R u127 Z3255 127),(R (R Z6371 u88 88) u101 101),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4360,(R Z7459 u118 118),(R u79 Z744 79)⟩,⟨Z1504,(R Z4965 u76 76),Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R (R Z5669 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R Z6596 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R (R Z7043 u82 82) u98 98),(R u65 Z118 65)⟩,⟨Z1004,(R (R (R Z4584 u36 36) u100 100) u124 124),(R Z7646 u98 98),Z1004⟩,⟨Z1977,Z5180,Z1977,Z1977⟩,⟨(R u104 Z2902 104),(R Z5963 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u70 Z390 70),Z3959,(R Z7169 u110 110),(R u70 Z390 70)⟩,⟨Z1207,Z4764,Z1207,Z1207⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z5423 u90 90),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u63 Z3137 63),(R (R Z6203 u82 82) u101 101),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4144,(R Z7278 u82 82),(R u15 Z619 15)⟩,⟨Z1400,(R (R Z4864 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2361,(R Z5541 u90 90),Z2361,Z2361⟩,⟨(R u63 Z3271 63),Z6432,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4396 u90 90),(R Z7501 u88 88),(R u15 Z763 15)⟩,⟨(R u22 Z1520 22),(R (R Z5000 u76 76) u124 124),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2610 49),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3531,(R Z6675 u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z179,Z3762,(R Z7074 u101 101),Z179⟩,⟨(R Z1071 u86 86),(R Z4668 u124 124),(R Z7703 u118 118),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5223 u90 90),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2958 113),Z6011,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4004,(R (R Z7192 u82 82) u98 98),(R u65 Z450 65)⟩,⟨Z1289,(R Z4799 u90 90),Z1289,Z1289⟩,⟨Z2225,Z5451,Z2225,Z2225⟩,⟨Z3195,(R Z6255 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z669,(R Z4200 u90 90),(R (R Z7310 u88 88) u98 98),Z669⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z4896 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5568 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R Z6479 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4428,(R (R Z7522 u88 88) u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5048 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),(R (R Z5767 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3572,(R Z6746 u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z6777 u118 118),(R u65 Z24 65)⟩,⟨Z961,Z4504,(R Z7556 u88 88),Z961⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5097,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u22 Z2768 22),(R (R Z5787 u36 36) u100 100),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3832,(R Z7105 u118 118),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1150,(R Z4730 u124 124),(R (R Z7765 u98 98) u110 110),Z1150⟩,⟨Z2134,Z5263,Z2134,Z2134⟩,⟨(R u63 Z3019 63),Z6135,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4064 u76 76),(R (R Z7217 u82 82) u98 98),(R (R Z509 u76 76) u90 90)⟩,⟨Z1310,(R Z4825 u90 90),Z1310,Z1310⟩,⟨(R Z2263 u36 36),Z5496,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3239 63),Z6346,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4320,(R Z7408 u88 88),(R u15 Z727 15)⟩,⟨Z1490,(R (R Z4952 u76 76) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R (R Z5614 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3445,(R (R Z6554 u98 98) u110 110),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3684,Z6826,(R u70 (R u65 Z62 65) 70)⟩,⟨Z980,(R (R Z4561 u36 36) u100 100),Z7587,Z980⟩,⟨Z1808,Z5144,Z1808,Z1808⟩,⟨(R u127 Z2852 127),Z5857,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R (R Z7133 u98 98) u110 110),(R u79 Z346 79)⟩,⟨Z1190,(R (R Z4749 u76 76) u124 124),Z1190,Z1190⟩,⟨Z2150,Z5300,Z2150,Z2150⟩,⟨Z3092,(R (R Z6180 u82 82) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z567,(R Z4112 u76 76),(R Z7245 u82 82),Z567⟩,⟨Z1381,(R (R Z4849 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2340,(R Z5518 u90 90),Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R Z6384 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4372 u90 90),(R Z7486 u118 118),(R u79 Z748 79)⟩,⟨(R u22 Z1508 22),(R (R Z4972 u76 76) u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2546 49),(R Z5696 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R (R Z6615 u101 101) u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,(R Z7048 u82 82),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4588 u36 36) u100 100),(R Z7651 u98 98),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2009 104),Z5191,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),Z5970,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z3980,(R (R Z7174 u82 82) u88 88),Z406⟩,⟨Z1248,Z4769,Z1248,Z1248⟩,⟨(R (R Z2188 u98 98) u110 110),(R Z5427 u90 90),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u127 Z3152 127),(R Z6215 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4164,(R Z7284 u82 82),(R u15 Z632 15)⟩,⟨Z1405,Z4879,Z1405,Z1405⟩,⟨(R Z2370 u38 38),(R (R (R Z5546 u36 36) u90 90) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3292 127),(R Z6442 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4405 u90 90),(R Z7506 u88 88),(R u15 Z767 15)⟩,⟨Z1542,(R Z5009 u76 76),Z1542,Z1542⟩,⟨(R u113 Z2624 113),Z5740,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,(R Z6684 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3767,(R Z7083 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1077 22),Z4680,(R Z7721 u118 118),(R u22 Z1077 22)⟩,⟨Z2104,(R Z5229 u90 90),Z2104,Z2104⟩,⟨Z2976,(R Z6022 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z460,(R (R Z4012 u36 36) u100 100),(R (R Z7200 u82 82) u118 118),Z460⟩,⟨Z1293,(R (R Z4803 u36 36) u100 100),Z1293,Z1293⟩,⟨Z2236,Z5461,Z2236,Z2236⟩,⟨Z3200,Z6275,Z3200,Z3200⟩⟩,⟨⟨Z690,(R (R Z4214 u36 36) u100 100),(R Z7317 u88 88),Z690⟩,⟨Z1447,Z4900,Z1447,Z1447⟩,⟨Z2477,(R Z5578 u90 90),Z2477,Z2477⟩,⟨Z3357,Z6492,Z3357,Z3357⟩⟩,⟨⟨(R u22 Z881 22),Z4444,(R (R Z7528 u88 88) u98 98),(R u22 Z881 22)⟩,⟨Z1617,(R Z5053 u76 76),Z1617,Z1617⟩,⟨(R Z2695 u124 124),(R (R Z5771 u36 36) u100 100),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3579,(R (R Z6750 u82 82) u88 88),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z6759 u82 82),(R u1 Z5 1)⟩,⟨Z934,Z4460,(R (R Z7535 u88 88) u110 110),Z934⟩,⟨Z1630,Z5061,Z1630,Z1630⟩,⟨Z2700,(R (R Z5776 u36 36) u100 100),Z2700,Z2700⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3793,(R Z7089 u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u22 Z1085 22),(R Z4704 u124 124),(R (R Z7728 u110 110) u118 118),(R u22 Z1085 22)⟩,⟨Z2110,(R (R Z5237 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2989,(R Z6104 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z478,Z4030,(R (R (R Z7205 u82 82) u88 88) u98 98),Z478⟩,⟨Z1298,(R Z4811 u124 124),Z1298,Z1298⟩,⟨Z2242,(R (R Z5470 u36 36) u100 100),Z2242,Z2242⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6288 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R Z696 u6 6),Z4238,(R Z7351 u118 118),(R Z696 u6 6)⟩,⟨Z1467,(R Z4908 u76 76),Z1467,Z1467⟩,⟨(R Z2503 u110 110),Z5587,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3397,(R Z6519 u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z6793 u88 88),(R u65 Z29 65)⟩,⟨Z969,(R (R Z4514 u36 36) u100 100),(R (R Z7561 u88 88) u110 110),Z969⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5104 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z5823,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R Z7116 u118 118),(R u15 Z315 15)⟩,⟨Z1168,(R (R Z4737 u76 76) u90 90),(R Z7807 u101 101),Z1168⟩,⟨Z2139,(R (R Z5271 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u127 Z3056 127),(R Z6155 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4080 u76 76),(R (R Z7228 u82 82) u98 98),(R u15 Z517 15)⟩,⟨Z1343,Z4834,Z1343,Z1343⟩,⟨(R (R Z2291 u76 76) u124 124),Z5503,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u127 Z3248 127),(R Z6359 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4341,Z7423,(R u15 Z734 15)⟩,⟨Z1496,(R Z4958 u76 76),Z1496,Z1496⟩,⟨(R u113 Z2533 113),(R Z5645 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R (R Z6563 u98 98) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3701,(R Z6881 u118 118),(R u1 Z90 1)⟩,⟨Z985,(R (R Z4572 u36 36) u100 100),Z7624,Z985⟩,⟨(R Z1815 u100 100),(R (R Z5151 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2870,(R Z5869 u124 124),Z2870,Z2870⟩⟩,⟨⟨(R Z374 u6 6),Z3880,Z7158,(R Z374 u6 6)⟩,⟨(R u22 Z1195 22),Z4755,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2155,(R Z5308 u124 124),Z2155,Z2155⟩,⟨Z3097,(R Z6188 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z585,Z4124,(R (R (R Z7253 u82 82) u98 98) u110 110),Z585⟩,⟨Z1392,Z4856,Z1392,Z1392⟩,⟨Z2349,(R Z5528 u90 90),Z2349,Z2349⟩,⟨Z3264,(R (R Z6395 u88 88) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4382 u36 36) u90 90) u100 100),(R (R Z7493 u88 88) u101 101),(R u79 Z755 79)⟩,⟨Z1513,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1513,Z1513⟩,⟨(R u49 Z2551 49),Z5706,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,Z6656,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3745,(R Z7054 u88 88),Z158⟩,⟨(R (R Z1022 u82 82) u88 88),Z4636,(R Z7680 u118 118),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5216,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2943 113),Z5980,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3993 u90 90),(R (R Z7184 u82 82) u110 110),(R u65 Z434 65)⟩,⟨Z1273,Z4777,Z1273,Z1273⟩,⟨Z2212,Z5436,Z2212,Z2212⟩,⟨(R u127 Z3164 127),(R (R Z6226 u82 82) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4182 u124 124),(R Z7291 u82 82),(R u79 Z647 79)⟩,⟨Z1410,(R Z4887 u124 124),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5559 u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3300 127),(R Z6456 u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4410 u90 90),(R Z7511 u88 88),(R u79 Z792 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5016 u36 36) u76 76) u100 100),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2636 113),Z5751,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,(R Z6698 u110 110),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z6763 u82 82),(R u1 Z12 1)⟩,⟨Z941,Z4470,(R (R Z7543 u88 88) u101 101),Z941⟩,⟨(R Z1653 u88 88),Z5069,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2719 49),(R (R Z5780 u36 36) u100 100),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R (R Z7093 u88 88) u118 118),(R u65 Z237 65)⟩,⟨(R u22 Z1094 22),(R Z4714 u124 124),(R Z7736 u98 98),(R u22 Z1094 22)⟩,⟨Z2116,Z5251,Z2116,Z2116⟩,⟨(R Z3012 u124 124),(R Z6115 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z484,Z4038,(R (R Z7210 u82 82) u88 88),Z484⟩,⟨Z1302,(R Z4815 u90 90),Z1302,Z1302⟩,⟨Z2248,Z5484,Z2248,Z2248⟩,⟨(R (R Z3228 u110 110) u118 118),Z6302,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4246 u124 124),(R Z7398 u88 88),(R u70 Z705 70)⟩,⟨Z1471,(R Z4918 u76 76),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z5602,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R Z6535 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z6801 u88 88),(R u65 Z34 65)⟩,⟨Z973,Z4528,(R Z7565 u88 88),Z973⟩,⟨(R Z1737 u38 38),(R Z5112 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2837 127),(R Z5835 u124 124),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3861,Z7123,(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R Z7844 u110 110) u118 118),(R Z1177 u88 88)⟩,⟨Z2143,(R (R (R Z5275 u36 36) u100 100) u124 124),Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R Z6163 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4096 u76 76),(R (R Z7236 u82 82) u118 118),(R u15 Z531 15)⟩,⟨Z1364,(R (R Z4839 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2295,Z5507,Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z6365 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4352,(R Z7442 u118 118),(R u15 Z741 15)⟩,⟨Z1501,(R Z4962 u76 76),Z1501,Z1501⟩,⟨(R u113 Z2538 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R Z6587 u110 110),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R Z7040 u82 82),(R u65 Z115 65)⟩,⟨Z989,(R (R Z4578 u36 36) u100 100),(R Z7632 u118 118),Z989⟩,⟨(R Z1893 u38 38),(R (R (R Z5155 u36 36) u100 100) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2883 u40 40),Z5934,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R Z379 u6 6) u40 40),Z3884,Z7164,(R (R Z379 u6 6) u40 40)⟩,⟨Z1199,Z4760,Z1199,Z1199⟩,⟨Z2166,(R Z5419 u90 90),Z2166,Z2166⟩,⟨(R u63 Z3127 63),(R (R Z6196 u82 82) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z590,(R Z4136 u90 90),(R (R Z7263 u82 82) u118 118),Z590⟩,⟨Z1396,(R (R Z4861 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2355,(R Z5538 u90 90),Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z6411 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4392 u90 90),(R Z7498 u88 88),(R u15 Z760 15)⟩,⟨(R u22 Z1517 22),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2597 49),(R (R Z5712 u36 36) u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3514,Z6663,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3759,Z7070,(R Z166 u36 36)⟩,⟨Z1064,Z4656,(R Z7692 u98 98),Z1064⟩,⟨(R u104 Z2066 104),(R Z5220 u124 124),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2953 113),(R Z5999 u101 101),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3998,(R Z7189 u82 82),(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),Z4781,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2219,(R Z5441 u124 124),Z2219,Z2219⟩,⟨Z3177,(R Z6240 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4194,(R Z7305 u118 118),(R u79 Z658 79)⟩,⟨Z1414,(R Z4892 u124 124),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5565 u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,Z6475,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4420 u90 90),(R Z7519 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R (R Z5764 u36 36) u100 100),Z2665,Z2665⟩,⟨Z3564,(R Z6731 u82 82),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z6774,(R u65 Z21 65)⟩,⟨Z951,Z4498,(R (R Z7553 u88 88) u110 110),Z951⟩,⟨(R Z1657 u88 88),Z5090,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u22 Z2757 22),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u70 Z284 70),Z3829,(R Z7097 u98 98),(R u70 Z284 70)⟩,⟨Z1129,(R Z4722 u124 124),(R Z7758 u98 98),Z1129⟩,⟨Z2130,(R Z5256 u124 124),Z2130,Z2130⟩,⟨(R Z3016 u90 90),Z6122,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4048,(R (R Z7214 u82 82) u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1306,(R Z4821 u90 90),Z1306,Z1306⟩,⟨Z2255,(R Z5492 u124 124),Z2255,Z2255⟩,⟨(R u63 Z3235 63),(R Z6334 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4315 u90 90),(R Z7402 u88 88),(R u70 Z714 70)⟩,⟨Z1481,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1481,Z1481⟩,⟨(R u113 Z2525 113),(R Z5606 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,(R Z6548 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z6805 u88 88),(R u1 Z43 1)⟩,⟨Z977,Z4550,Z7577,Z977⟩,⟨(R Z1788 u36 36),(R (R Z5128 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2847 127),Z5851,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R (R Z7129 u98 98) u101 101),(R u79 Z341 79)⟩,⟨(R u22 Z1184 22),(R Z4746 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2147,Z5295,Z2147,Z2147⟩,⟨Z3086,(R Z6172 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R Z4106 u76 76),(R (R Z7240 u82 82) u101 101),(R u79 Z556 79)⟩,⟨Z1371,Z4846,Z1371,Z1371⟩,⟨Z2304,(R Z5514 u90 90),Z2304,Z2304⟩,⟨(R u127 Z3256 127),(R Z6379 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4362 u124 124),(R Z7479 u110 110),(R u79 Z745 79)⟩,⟨(R u22 Z1505 22),(R (R Z4966 u76 76) u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2543 49),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R Z6607 u101 101),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R Z7044 u82 82),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4585 u36 36) u100 100),(R Z7647 u98 98),Z1005⟩,⟨Z1989,Z5184,Z1989,Z1989⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z5964 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R Z3974 u76 76),(R Z7170 u118 118),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1235,Z4765,Z1235,Z1235⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z5424 u90 90),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u63 Z3139 63),(R Z6210 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4146,(R (R Z7279 u82 82) u110 110),(R u15 Z621 15)⟩,⟨Z1401,(R (R Z4865 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2364,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z6434 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4400 u90 90),(R (R Z7502 u88 88) u98 98),(R u15 Z764 15)⟩,⟨Z1529,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1529,Z1529⟩,⟨(R u113 Z2621 113),(R (R Z5716 u36 36) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,(R Z6676 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3763,Z7077,(R Z188 u76 76)⟩,⟨(R Z1072 u86 86),Z4672,(R Z7707 u101 101),(R Z1072 u86 86)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5224 u90 90),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2961,Z6012,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),Z4006,(R Z7193 u82 82),(R u65 Z452 65)⟩,⟨Z1290,Z4800,Z1290,Z1290⟩,⟨Z2229,(R Z5452 u124 124),Z2229,Z2229⟩,⟨Z3196,(R Z6256 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z671,Z4206,(R Z7311 u88 88),Z671⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z4897,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2454,(R Z5569 u90 90),Z2454,Z2454⟩,⟨Z3328,(R Z6480 u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4430 u36 36) u100 100),(R (R Z7525 u88 88) u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5049 u76 76) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2680,(R (R Z5768 u36 36) u100 100),Z2680,Z2680⟩,⟨Z3574,Z6747,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z6779 u88 88),(R u65 Z25 65)⟩,⟨Z964,(R Z4506 u124 124),(R (R Z7557 u88 88) u110 110),Z964⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5098,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2774 u38 38),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3842,Z7106,(R (R u70 Z294 70) u86 86)⟩,⟨Z1153,(R Z4732 u124 124),(R (R Z7766 u98 98) u118 118),Z1153⟩,⟨Z2135,Z5264,Z2135,Z2135⟩,⟨(R u63 Z3023 63),(R Z6139 u101 101),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4066 u76 76) u90 90),(R Z7218 u82 82),(R Z510 u90 90)⟩,⟨Z1311,Z4827,Z1311,Z1311⟩,⟨(R Z2264 u36 36),(R Z5497 u124 124),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3241 63),(R Z6349 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4322,(R (R Z7409 u88 88) u118 118),(R u15 Z728 15)⟩,⟨Z1492,(R Z4953 u76 76),Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R (R Z6555 u98 98) u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R Z6827 u118 118),(R u65 Z63 65)⟩,⟨Z981,(R (R Z4562 u36 36) u100 100),(R Z7591 u98 98),Z981⟩,⟨Z1809,Z5145,Z1809,Z1809⟩,⟨Z2855,(R Z5860 u124 124),Z2855,Z2855⟩⟩,⟨⟨Z349,Z3875,(R (R Z7135 u98 98) u118 118),Z349⟩,⟨Z1191,(R Z4750 u76 76),Z1191,Z1191⟩,⟨Z2151,Z5304,Z2151,Z2151⟩,⟨Z3093,(R Z6183 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z576,(R (R Z4114 u76 76) u124 124),(R (R Z7246 u82 82) u118 118),Z576⟩,⟨Z1382,Z4852,Z1382,Z1382⟩,⟨(R (R Z2342 u101 101) u110 110),(R (R Z5519 u90 90) u124 124),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u127 Z3260 127),(R (R Z6386 u88 88) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4374 u90 90),(R Z7488 u118 118),(R u79 Z749 79)⟩,⟨(R u22 Z1509 22),(R (R Z4975 u76 76) u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2547 49),(R Z5700 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,(R Z6619 u101 101),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R (R Z7049 u82 82) u110 110),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4624,(R Z7662 u101 101),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 Z2010 104),(R Z5208 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2926 49),(R Z5974 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3982,(R Z7176 u82 82),(R u1 Z411 1)⟩,⟨Z1254,(R Z4770 u90 90),Z1254,Z1254⟩,⟨Z2189,(R Z5428 u90 90),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6216 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,(R (R Z7285 u82 82) u118 118),(R u15 Z634 15)⟩,⟨Z1406,(R Z4881 u124 124),Z1406,Z1406⟩,⟨Z2371,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2371,Z2371⟩,⟨(R u127 Z3293 127),Z6448,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4406 u90 90),(R Z7507 u88 88),(R u15 Z768 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5010 u76 76) u124 124),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2632 113),Z5744,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,Z6688,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3769,(R Z7084 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1078 22),(R Z4688 u124 124),Z7722,(R u22 Z1078 22)⟩,⟨Z2105,(R Z5230 u90 90),Z2105,Z2105⟩,⟨Z2977,(R Z6023 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z471,Z4018,(R Z7201 u82 82),Z471⟩,⟨Z1294,Z4806,Z1294,Z1294⟩,⟨Z2237,(R Z5462 u124 124),Z2237,Z2237⟩,⟨Z3201,Z6276,Z3201,Z3201⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4216 u36 36) u100 100),(R (R Z7318 u88 88) u118 118),(R Z692 u6 6)⟩,⟨Z1452,(R Z4901 u124 124),Z1452,Z1452⟩,⟨(R Z2478 u40 40),(R Z5580 u90 90),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3359,(R Z6495 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u22 Z882 22),Z4452,(R (R (R Z7529 u88 88) u98 98) u118 118),(R u22 Z882 22)⟩,⟨Z1621,(R (R Z5054 u76 76) u124 124),Z1621,Z1621⟩,⟨(R Z2696 u100 100),(R (R (R Z5772 u36 36) u100 100) u124 124),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3589,(R Z6751 u82 82),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R (R Z6760 u82 82) u110 110),(R u1 Z6 1)⟩,⟨Z935,(R Z4462 u124 124),(R (R Z7537 u88 88) u118 118),Z935⟩,⟨Z1631,Z5062,Z1631,Z1631⟩,⟨(R u49 Z2705 49),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3794,(R Z7090 u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u22 Z1087 22),Z4706,(R Z7729 u110 110),(R u22 Z1087 22)⟩,⟨Z2112,Z5241,Z2112,Z2112⟩,⟨Z2990,Z6107,Z2990,Z2990⟩⟩,⟨⟨Z481,Z4032,(R (R Z7206 u82 82) u88 88),Z481⟩,⟨Z1299,Z4812,Z1299,Z1299⟩,⟨Z2243,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2243,Z2243⟩,⟨(R Z3225 u118 118),Z6292,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z697 u6 6),Z4240,(R Z7357 u98 98),(R Z697 u6 6)⟩,⟨Z1468,(R Z4910 u76 76),Z1468,Z1468⟩,⟨(R u49 Z2509 49),Z5591,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,(R Z6526 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R Z6794 u88 88),(R u65 Z30 65)⟩,⟨Z970,(R (R Z4515 u36 36) u100 100),(R (R (R Z7562 u88 88) u110 110) u118 118),Z970⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5105 u36 36) u90 90) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z5824,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3858,Z7117,(R u15 Z318 15)⟩,⟨Z1171,(R Z4738 u76 76),(R Z7833 u110 110),Z1171⟩,⟨Z2140,(R (R Z5272 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u127 Z3057 127),Z6158,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7233 u82 82),(R u15 Z518 15)⟩,⟨Z1355,Z4835,Z1355,Z1355⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5504 u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3249 127),(R (R Z6362 u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4343,(R Z7424 u98 98),(R u15 Z735 15)⟩,⟨Z1497,(R Z4959 u76 76),Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z5647,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z6566 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,Z6882,(R u1 Z91 1)⟩,⟨Z986,(R (R Z4574 u36 36) u100 100),(R Z7625 u118 118),Z986⟩,⟨Z1817,(R (R Z5152 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2872,Z5870,Z2872,Z2872⟩⟩,⟨⟨(R (R Z376 u6 6) u40 40),Z3881,(R Z7159 u110 110),(R (R Z376 u6 6) u40 40)⟩,⟨(R u22 Z1196 22),Z4756,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2156,(R Z5310 u124 124),Z2156,Z2156⟩,⟨Z3124,(R Z6190 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z586,Z4130,(R (R Z7254 u82 82) u98 98),Z586⟩,⟨Z1393,(R Z4857 u124 124),Z1393,Z1393⟩,⟨Z2351,(R Z5529 u90 90),Z2351,Z2351⟩,⟨(R u63 Z3265 63),(R Z6398 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4383 u36 36) u90 90) u100 100),(R Z7495 u88 88),(R u79 Z757 79)⟩,⟨(R u22 Z1514 22),(R Z4986 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2569 113),(R (R Z5709 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3506,(R Z6658 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z162,Z3746,Z7057,Z162⟩,⟨Z1023,Z4640,(R (R Z7683 u110 110) u118 118),Z1023⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5217,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2946 113),Z5983,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3994 u90 90),(R Z7185 u82 82),(R u65 Z437 65)⟩,⟨Z1274,Z4778,Z1274,Z1274⟩,⟨Z2214,Z5438,Z2214,Z2214⟩,⟨(R u127 Z3165 127),(R (R Z6227 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4184 u124 124),(R (R Z7292 u82 82) u118 118),(R u79 Z648 79)⟩,⟨Z1411,Z4888,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5561 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3316 u124 124),(R Z6463 u101 101),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4411 u90 90),(R (R Z7512 u88 88) u98 98),(R u79 Z794 79)⟩,⟨Z1553,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1553,Z1553⟩,⟨Z2647,(R (R Z5761 u36 36) u100 100),Z2647,Z2647⟩,⟨Z3559,(R Z6700 u110 110),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z6765 u88 88),(R u1 Z18 1)⟩,⟨Z948,(R (R Z4474 u36 36) u100 100),(R (R (R Z7544 u88 88) u101 101) u118 118),Z948⟩,⟨(R Z1654 u88 88),Z5070,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2739 113),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3823,(R Z7094 u88 88),(R u70 Z275 70)⟩,⟨(R u22 (R Z1100 u6 6) 22),(R Z4716 u124 124),(R (R Z7743 u98 98) u101 101),(R u22 (R Z1100 u6 6) 22)⟩,⟨Z2121,Z5253,Z2121,Z2121⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6116 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z485,(R Z4042 u124 124),(R (R (R Z7211 u82 82) u88 88) u110 110),Z485⟩,⟨Z1303,(R (R (R Z4816 u36 36) u90 90) u100 100),Z1303,Z1303⟩,⟨Z2249,(R Z5486 u124 124),Z2249,Z2249⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6310 u98 98),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u70 Z708 70),Z4250,(R Z7399 u88 88),(R u70 Z708 70)⟩,⟨Z1478,(R Z4922 u76 76),Z1478,Z1478⟩,⟨(R u49 Z2515 49),Z5603,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R (R Z6539 u98 98) u101 101),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R (R Z6802 u88 88) u110 110),(R u1 Z37 1)⟩,⟨Z974,Z4534,(R (R Z7566 u88 88) u118 118),Z974⟩,⟨Z1765,(R (R Z5117 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u127 Z2840 127),Z5846,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3862,(R Z7124 u110 110),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z4743 u76 76),(R Z7845 u110 110),(R Z1179 u88 88)⟩,⟨Z2144,(R (R Z5276 u36 36) u100 100),Z2144,Z2144⟩,⟨(R Z3068 u124 124),(R Z6164 u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4098 u76 76),(R Z7237 u82 82),(R u79 Z550 79)⟩,⟨Z1366,Z4842,Z1366,Z1366⟩,⟨Z2300,(R Z5508 u124 124),Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z6367 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4354,Z7443,(R u79 Z742 79)⟩,⟨(R u22 Z1502 22),(R Z4963 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2540 113),Z5660,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,Z6591,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R Z7041 u82 82),(R u65 Z116 65)⟩,⟨Z990,(R (R Z4579 u36 36) u100 100),(R Z7639 u110 110),Z990⟩,⟨(R Z1896 u38 38),(R (R Z5156 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2884 u40 40),Z5959,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u70 Z380 70),Z3885,(R Z7165 u118 118),(R u70 Z380 70)⟩,⟨Z1201,Z4761,Z1201,Z1201⟩,⟨Z2172,(R Z5420 u90 90),Z2172,Z2172⟩,⟨(R u63 Z3128 63),(R Z6199 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z591,Z4140,(R Z7264 u82 82),Z591⟩,⟨Z1397,(R (R Z4862 u36 36) u100 100),Z1397,Z1397⟩,⟨Z2358,(R Z5539 u90 90),Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z6412 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4393 u90 90),(R (R Z7499 u88 88) u118 118),(R u15 Z761 15)⟩,⟨(R u22 Z1518 22),(R Z4997 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2598 49),(R (R Z5713 u36 36) u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3528,(R Z6667 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3760,Z7071,(R Z167 u36 36)⟩,⟨Z1069,Z4660,(R (R Z7695 u98 98) u118 118),Z1069⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5221,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2955 113),Z6007,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4000,(R Z7190 u82 82),(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),(R Z4782 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2223,Z5442,Z2223,Z2223⟩,⟨Z3185,Z6244,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z659 79),Z4196,(R Z7308 u88 88),(R u79 Z659 79)⟩,⟨Z1425,Z4894,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5566 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,Z6476,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4422,(R (R Z7520 u88 88) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5040 u76 76) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R (R Z5765 u36 36) u100 100),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3566,(R Z6734 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z6775 u110 110),(R u65 Z22 65)⟩,⟨Z952,Z4500,(R Z7554 u88 88),Z952⟩,⟨Z1659,(R (R Z5092 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u22 Z2762 22),(R (R Z5785 u36 36) u100 100),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3830,Z7098,(R u102 (R u70 Z286 70) 102)⟩,⟨Z1130,(R Z4724 u124 124),(R (R Z7759 u98 98) u110 110),Z1130⟩,⟨Z2131,(R (R Z5258 u36 36) u100 100),Z2131,Z2131⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6130 u98 98),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4052 u76 76),(R Z7215 u82 82),(R Z507 u76 76)⟩,⟨Z1307,(R Z4822 u90 90),Z1307,Z1307⟩,⟨Z2258,Z5493,Z2258,Z2258⟩,⟨(R u63 Z3237 63),Z6338,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4316 u90 90),(R Z7406 u88 88),(R Z720 u110 110)⟩,⟨Z1482,(R Z4934 u76 76),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R (R Z5609 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3436,(R Z6551 u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z6817,(R u1 Z44 1)⟩,⟨Z978,(R (R Z4558 u36 36) u100 100),Z7583,Z978⟩,⟨(R Z1789 u36 36),Z5135,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2849 127),Z5853,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R Z7131 u98 98),(R u79 Z343 79)⟩,⟨(R u22 Z1185 22),(R Z4747 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2148,(R Z5296 u124 124),Z2148,Z2148⟩,⟨Z3087,(R Z6174 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z557 79),(R Z4108 u76 76),(R Z7243 u82 82),(R u79 Z557 79)⟩,⟨Z1375,(R Z4847 u124 124),Z1375,Z1375⟩,⟨Z2313,(R Z5516 u90 90),Z2313,Z2313⟩,⟨(R u127 Z3257 127),(R Z6380 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4364 u124 124),(R Z7481 u118 118),(R u79 Z746 79)⟩,⟨Z1506,(R (R Z4968 u76 76) u90 90),Z1506,Z1506⟩,⟨(R u49 Z2544 49),(R (R Z5671 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R Z6611 u101 101),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R (R Z7045 u82 82) u101 101),(R u65 Z127 65)⟩,⟨Z1006,(R (R Z4586 u36 36) u100 100),(R (R Z7648 u98 98) u110 110),Z1006⟩,⟨(R Z2001 u40 40),Z5187,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,Z5967,Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R Z3976 u76 76),Z7171,(R u104 (R u70 Z394 70) 104)⟩,⟨Z1236,(R Z4766 u124 124),Z1236,Z1236⟩,⟨(R Z2186 u98 98),(R Z5425 u90 90),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u63 Z3140 63),(R Z6211 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4150 u36 36) u100 100),(R (R Z7281 u82 82) u118 118),(R u15 Z622 15)⟩,⟨Z1403,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1403,Z1403⟩,⟨Z2367,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2367,Z2367⟩,⟨(R u63 Z3273 63),(R Z6435 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4402 u90 90),(R Z7503 u88 88),(R u15 Z765 15)⟩,⟨Z1530,(R Z5007 u76 76),Z1530,Z1530⟩,⟨(R u113 Z2622 113),Z5735,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3538,Z6679,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3764,(R Z7080 u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1074 u86 86),Z4676,(R (R Z7710 u101 101) u118 118),(R Z1074 u86 86)⟩,⟨Z2083,(R (R (R Z5225 u36 36) u90 90) u100 100),Z2083,Z2083⟩,⟨Z2965,(R Z6015 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4008,(R Z7197 u82 82),Z455⟩,⟨Z1291,Z4801,Z1291,Z1291⟩,⟨Z2230,(R (R Z5454 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3197,(R Z6263 u101 101),Z3197,Z3197⟩⟩,⟨⟨Z678,Z4208,(R Z7315 u88 88),Z678⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z4898,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2475 u40 40),(R Z5571 u90 90),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3351,Z6483,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4432 u36 36) u100 100),(R (R Z7526 u88 88) u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5051 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2686,(R (R Z5769 u36 36) u100 100),Z2686,Z2686⟩,⟨Z3575,(R Z6748 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z6782,(R u65 Z26 65)⟩,⟨Z965,(R Z4508 u124 124),(R Z7558 u88 88),Z965⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5099,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,Z5818,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3847,Z7107,Z300⟩,⟨Z1154,(R Z4733 u76 76),(R (R Z7768 u98 98) u118 118),Z1154⟩,⟨Z2136,Z5265,Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z6146,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4068 u76 76) u90 90),(R Z7222 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1312,(R (R Z4828 u36 36) u100 100),Z1312,Z1312⟩,⟨(R Z2266 u36 36),Z5499,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u63 Z3243 63),(R Z6350 u88 88),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4330 u36 36) u100 100),(R Z7410 u88 88),(R u15 Z730 15)⟩,⟨Z1493,(R Z4954 u76 76),Z1493,Z1493⟩,⟨(R u113 Z2530 113),(R (R Z5616 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R (R Z6556 u98 98) u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3688,(R Z6837 u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨Z982,(R (R Z4564 u36 36) u100 100),(R Z7592 u98 98),Z982⟩,⟨(R Z1812 u100 100),Z5147,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2859,(R Z5862 u124 124),Z2859,Z2859⟩⟩,⟨⟨Z353,Z3876,(R Z7136 u98 98),Z353⟩,⟨Z1192,Z4751,Z1192,Z1192⟩,⟨Z2152,(R Z5305 u124 124),Z2152,Z2152⟩,⟨Z3094,(R Z6184 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z579,(R (R Z4116 u76 76) u124 124),(R Z7247 u82 82),Z579⟩,⟨Z1388,Z4853,Z1388,Z1388⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z5520 u90 90),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R u127 Z3261 127),(R Z6390 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4376 u90 90),(R Z7489 u88 88),(R u79 Z750 79)⟩,⟨Z1510,(R (R Z4976 u76 76) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z5702,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R (R Z6622 u101 101) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R Z7050 u82 82),Z139⟩,⟨(R (R Z1019 u82 82) u88 88),Z4628,Z7673,(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 Z2013 104),Z5211,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2930 49),(R Z5975 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3984,(R Z7177 u82 82),(R u1 Z414 1)⟩,⟨Z1259,Z4772,Z1259,Z1259⟩,⟨Z2191,(R Z5430 u90 90),Z2191,Z2191⟩,⟨(R u127 Z3154 127),(R (R Z6219 u82 82) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z643,Z4172,(R Z7286 u82 82),Z643⟩,⟨Z1407,Z4884,Z1407,Z1407⟩,⟨(R Z2373 u38 38),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3294 127),Z6450,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4407 u90 90),(R (R Z7508 u88 88) u110 110),(R u79 Z786 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2633 113),Z5747,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3550,(R Z6690 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3771,(R (R Z7085 u88 88) u98 98),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1080 22),Z4694,(R Z7723 u110 110),(R u22 Z1080 22)⟩,⟨Z2107,(R Z5231 u90 90),Z2107,Z2107⟩,⟨Z2978,(R Z6024 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z472,Z4022,(R (R Z7202 u82 82) u88 88),Z472⟩,⟨Z1295,Z4808,Z1295,Z1295⟩,⟨Z2238,(R (R Z5465 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3203,(R Z6280 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R Z693 u6 6),Z4228,(R Z7319 u88 88),(R Z693 u6 6)⟩,⟨Z1464,Z4902,Z1464,Z1464⟩,⟨(R Z2479 u40 40),(R Z5581 u90 90),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3393,(R Z6496 u98 98),Z3393,Z3393⟩⟩,⟨⟨Z888,Z4454,(R (R Z7530 u88 88) u98 98),Z888⟩,⟨Z1627,(R Z5055 u76 76),Z1627,Z1627⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z5773 u36 36) u100 100),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3591,(R Z6752 u82 82),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33343 ok33343)
