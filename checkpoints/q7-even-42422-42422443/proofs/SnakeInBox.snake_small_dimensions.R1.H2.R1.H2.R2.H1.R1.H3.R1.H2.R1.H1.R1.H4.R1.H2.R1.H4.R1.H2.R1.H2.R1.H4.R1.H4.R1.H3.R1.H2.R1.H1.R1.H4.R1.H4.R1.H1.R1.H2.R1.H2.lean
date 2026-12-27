import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s18359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155503644696) (lf 57349) (lf 57349)) (node (lf 62126769446929) (lf 1004423672578670604) (lf 62126769446929) (lf 62126769446929)) (node (lf 7986815079) (lf 990907372917112868) (lf 7986815079) (lf 7986815079)) (lf 3359063)) (node (node (lf 86321394720907) (lf 1008908582387449914) (lf 86321394720907) (lf 86321394720907)) (node (lf 1728707) (lf 105014769909802) (lf 1728707) (lf 1728707)) (lf 13577380161132323242088) (lf 107213659176976)) (node (node (lf 3959644171) (lf 16912449580) (lf 3959644171) (lf 3959644171)) (node (lf 64327672045637) (lf 76968229961736) (lf 64327672045637) (lf 64327672045637)) (lf 139105067180253) (lf 878307492667850806)) (node (node (lf 352291) (lf 116562057658446) (lf 352291) (lf 352291)) (node (lf 139103322218715) (lf 1062926485121695756) (lf 139103322218715) (lf 139103322218715)) (lf 3522841) (lf 954842291477250064))) (node (node (node (lf 1597587) (lf 783712100156801052) (lf 1597587) (lf 1597587)) (node (lf 16711606441) (lf 14965833748) (lf 16711606441) (lf 16711606441)) (node (lf 8255266891) (lf 4563812400) (lf 8255266891) (lf 8255266891)) (lf 3490145)) (node (node (lf 9731956871) (lf 16912810108) (lf 9731956871) (lf 9731956871)) (node (lf 12175328519691862294538) (lf 122610311200818) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727597867123) (lf 10939990040)) (node (node (lf 10478164982626875768844) (lf 9150449847353957941294) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15101255893) (lf 93461709930504) (lf 15101255893) (lf 15101255893)) (lf 2056415) (lf 14228414548)) (node (node (lf 8486285992611741450374) (lf 138553498501216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 778331) (lf 93466273333268) (lf 778331) (lf 778331)) (lf 3211559) (lf 7822239221555506102288))) (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (node (lf 12953542813) (lf 12818743316) (lf 12953542813) (lf 12953542813)) (node (lf 13429734148749317144620) (lf 129750157590578) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3441009)) (node (node (lf 1812111379) (lf 819750793317302316) (lf 1812111379) (lf 1812111379)) (node (lf 1695889) (lf 12818645060) (lf 1695889) (lf 1695889)) (lf 16577781943) (lf 11274649635)) (node (node (lf 1319067) (lf 9150449851752004452406) (lf 1319067) (lf 1319067)) (node (lf 67626072694859) (lf 1062970465587003400) (lf 67626072694859) (lf 67626072694859)) (lf 8657969217) (lf 1135024766928781398)) (node (node (lf 26941055131661) (lf 12818571332) (lf 26941055131661) (lf 26941055131661)) (node (lf 2105569) (lf 120954064437268) (lf 2105569) (lf 2105569)) (lf 3391803) (lf 9150539902853831098384))) (node (node (node (lf 5033385995) (lf 136350717116460) (lf 5033385995) (lf 5033385995)) (node (lf 1564859) (lf 120959097602084) (lf 1564859) (lf 1564859)) (node (lf 7449960495) (lf 990902976481296458) (lf 7449960495) (lf 7449960495)) (lf 3187075)) (node (node (lf 5838659603) (lf 1116994970222805036) (lf 5838659603) (lf 5838659603)) (node (lf 120410819158163) (lf 14966227014) (lf 120410819158163) (lf 120410819158163)) (lf 16980599027) (lf 107214597963820)) (node (node (lf 4362346525) (lf 138551351017536) (lf 4362346525) (lf 4362346525)) (node (lf 9224371956933029609626) (lf 8707610877302113878028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529) (lf 783718703803252752)) (node (node (lf 131403384971407) (lf 122609103093768) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925283) (lf 111055640854564) (lf 1925283) (lf 1925283)) (lf 3293509) (lf 10200907800)))) (node (node (node (node (lf 1138821) (lf 8855446045267516456984) (lf 1138821) (lf 1138821)) (node (lf 65424633258007) (lf 105012756643852) (lf 65424633258007) (lf 65424633258007)) (node (lf 16040911015) (lf 7785480228) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 79174300680324) (lf 954868685393788992) (lf 79174300680324) (lf 79174300680324)) (node (lf 11953940565910645915652) (lf 12818366512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140753663541484) (lf 864780748316999696)) (node (node (lf 12550643867) (lf 1080980466318344236) (lf 12550643867) (lf 12550643867)) (node (lf 14832804051) (lf 3221389320) (lf 14832804051) (lf 14832804051)) (lf 16980484317) (lf 1008913531129298998)) (node (node (lf 1315106069726666786) (lf 119860995244116) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 139103053766813) (lf 990868890815528972) (lf 139103053766813) (lf 139103053766813)) (lf 3522845) (lf 1116971880478507024))) (node (node (node (lf 1409359877) (lf 7084369465202851627036) (lf 1409359877) (lf 1409359877)) (node (lf 1384601) (lf 111057050353684) (lf 1384601) (lf 1384601)) (node (lf 15906726091) (lf 120952453627952) (lf 15906726091) (lf 15906726091)) (lf 3309923)) (node (node (lf 11745222791) (lf 1135020367070330958) (lf 11745222791) (lf 11745222791)) (node (lf 1053962173196812426) (lf 12818743346) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13724918087124272316500) (lf 107212853051420)) (node (node (lf 121506840682637) (lf 8265069182209072152622) (lf 121506840682637) (lf 121506840682637)) (node (lf 1761433) (lf 111055640854536) (lf 1761433) (lf 1761433)) (lf 1958111) (lf 14631067738)) (node (node (lf 1400875) (lf 8265105228598277226574) (lf 1400875) (lf 1400875)) (node (lf 1827035) (lf 115454224236564) (lf 1827035) (lf 1827035)) (lf 3359023) (lf 7600923328666862616592))) (node (node (node (lf 4764917767) (lf 7896134290838605381660) (lf 4764917767) (lf 4764917767)) (node (lf 16980074653) (lf 12818186276) (lf 16980074653) (lf 16980074653)) (node (lf 139104396091627) (lf 115456506216516) (lf 139104396091627) (lf 139104396091627)) (lf 3539313)) (node (node (lf 5570453523) (lf 954858784151683116) (lf 5570453523) (lf 5570453523)) (node (lf 16175079569) (lf 129749620613188) (lf 16175079569) (lf 16175079569)) (lf 66528440393833) (lf 107214867333178)) (node (node (lf 1826977) (lf 8855446061760190873654) (lf 1826977) (lf 1826977)) (node (lf 104576584825608357357895706) (lf 76969035333644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249018049) (lf 756688309945827344)) (node (node (lf 59926403964941) (lf 6375505928) (lf 59926403964941) (lf 59926403964941)) (node (lf 942187) (lf 1062940778772611108) (lf 942187) (lf 942187)) (lf 3350935) (lf 9150666003643397701648))) (node (node (node (lf 11476770955) (lf 927837192024866862) (lf 11476770955) (lf 11476770955)) (node (lf 1441222253865320496) (lf 129755190755364) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 16175194347) (lf 1062964968565866578) (lf 16175194347) (lf 16175194347)) (lf 3416479)) (node (node (lf 14429642899) (lf 963875879145439276) (lf 14429642899) (lf 14429642899)) (node (lf 8929206034056162730178) (lf 122610311299164) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846315707) (lf 1335340)) (node (node (lf 6509830169) (lf 8265096213702441074752) (lf 6509830169) (lf 6509830169)) (node (lf 68725987057755) (lf 8707628891700623392780) (lf 68725987057755) (lf 68725987057755)) (lf 3293453) (lf 11275468816)) (node (node (lf 1071961176664260750) (lf 129755190755336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7315726437) (lf 7785021476) (lf 7315726437) (lf 7315726437)) (lf 3227975) (lf 95667712540696)))) (node (node (node (node (lf 1138823) (lf 837761900137103388) (lf 1138823) (lf 1138823)) (node (lf 16577388711) (lf 105014769303572) (lf 16577388711) (lf 16577388711)) (node (lf 13282196226605860044900) (lf 91266444820518) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178845)) (node (node (lf 1171471) (lf 1080969474960392256) (lf 1171471) (lf 1171471)) (node (lf 12027736546106338197510) (lf 12818645040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7852679219) (lf 13087408144)) (node (node (lf 8043618171440365453450) (lf 1117024657037197356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12618104422856248672326) (lf 129749619998728) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 115457138689183988937637950) (lf 1008913531397734458)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (node (lf 1135030266232520916) (lf 93461307228180) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3522847) (lf 7822203192758487072784))) (node (node (node (lf 2483134469) (lf 8265006121918684200988) (lf 2483134469) (lf 2483134469)) (node (lf 1531963) (lf 122609640030228) (lf 1531963) (lf 1531963)) (node (lf 16846250187) (lf 120952453644336) (lf 16846250187) (lf 16846250187)) (lf 3228009)) (node (node (lf 26939175854089) (lf 1135023665605214292) (lf 26939175854089) (lf 26939175854089)) (node (lf 43435743043599) (lf 111055641018431) (lf 43435743043599) (lf 43435743043599)) (lf 8121147447) (lf 864776894657355804)) (node (node (lf 270363) (lf 8855446057362144362542) (lf 270363) (lf 270363)) (node (lf 16711852185) (lf 129749620228104) (lf 16711852185) (lf 16711852185)) (lf 8658067577) (lf 16107462768)) (node (node (lf 129205167055019) (lf 8855446078252865290324) (lf 129205167055019) (lf 129205167055019)) (node (lf 70925010313249) (lf 115454224400404) (lf 70925010313249) (lf 70925010313249)) (lf 3309875) (lf 8855301925681393827856))) (node (node (node (lf 13745036271621) (lf 100066832859180) (lf 13745036271621) (lf 13745036271621)) (node (lf 2072733) (lf 14965833764) (lf 2072733) (lf 2072733)) (node (lf 131957302051044) (lf 129749620686916) (lf 131957302051044) (lf 131957302051044)) (lf 3342709)) (node (node (lf 15944596496403) (lf 1135002771930857516) (lf 15944596496403) (lf 15944596496403)) (node (lf 63228026216531) (lf 111057050353734) (lf 63228026216531) (lf 63228026216531)) (lf 1693423836756623464) (lf 117659019796566)) (node (node (lf 1826971) (lf 8855446063959214129210) (lf 1826971) (lf 1826971)) (node (lf 121510733439131) (lf 765688905285795852) (lf 121510733439131) (lf 121510733439131)) (lf 3162371) (lf 7822104113566684741648)) (node (node (lf 59926403915789) (lf 105014769303560) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925349) (lf 93463186325540) (lf 1925349) (lf 1925349)) (lf 3473729) (lf 8264843990133075312664))) (node (node (node (lf 11476885643) (lf 1135002774884286510) (lf 11476885643) (lf 11476885643)) (node (lf 1581217) (lf 105014501081126) (lf 1581217) (lf 1581217)) (lf 16040943791) (lf 3383707)) (node (node (lf 1253401) (lf 1116998268757737516) (lf 1253401) (lf 1253401)) (node (lf 8929206034056095482002) (lf 122610311397468) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 136352529055788)) (node (node (lf 10805813393) (lf 8265105220901695832128) (lf 10805813393) (lf 10805813393)) (node (lf 68725718605853) (lf 76970511958028) (lf 68725718605853) (lf 68725718605853)) (lf 3522833) (lf 1080956279210246160)) (node (node (lf 26941189365777) (lf 122604941901836) (lf 26941189365777) (lf 26941189365777)) (node (lf 7852630117) (lf 115454224400420) (lf 7852630117) (lf 7852630117)) (lf 3162443) (lf 105563317338136)))) (node (node (node (node (lf 1204363) (lf 963862689703706652) (lf 1204363) (lf 1204363)) (node (lf 1499305) (lf 12818202644) (lf 1499305) (lf 1499305)) (node (lf 7449976939) (lf 93463186391082) (lf 7449976939) (lf 7449976939)) (lf 3375457)) (node (node (lf 5301723147) (lf 14631108698) (lf 5301723147) (lf 5301723147)) (node (lf 50033081278475) (lf 12818350130) (lf 50033081278475) (lf 50033081278475)) (lf 7718199347) (lf 89620398571544)) (node (node (lf 51129505521677) (lf 8264979110216524578862) (lf 51129505521677) (lf 51129505521677)) (node (lf 16577650899) (lf 120952453365768) (lf 16577650899) (lf 16577650899)) (lf 2105567) (lf 1080969474624847936)) (node (node (lf 96218610196615) (lf 131956025983066) (lf 96218610196615) (lf 96218610196615)) (node (lf 1135028616763703452) (lf 120952453365780) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3260709) (lf 9150368766067990708240))) (node (node (node (lf 4630814725) (lf 113260167282716) (lf 4630814725) (lf 4630814725)) (node (lf 12550758555) (lf 12818645012) (lf 12550758555) (lf 12550758555)) (node (lf 1941613) (lf 120953259130928) (lf 1941613) (lf 1941613)) (lf 3342701)) (node (node (lf 9731956877) (lf 1117015864165466208) (lf 9731956877) (lf 9731956877)) (node (lf 13893197967) (lf 122609640030276) (lf 13893197967) (lf 13893197967)) (lf 16712130791) (lf 927848736091652124)) (node (node (lf 516123) (lf 7896071254737473241142) (lf 516123) (lf 516123)) (node (lf 1117015867253227672) (lf 129749620391944) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8658034801) (lf 16913031292)) (node (node (lf 1053937981793255562) (lf 9150666047623862812768) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12987084341976450695200) (lf 129749620408340) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3424567) (lf 131951059927056))) (node (node (node (lf 2885787659) (lf 113260972589100) (lf 2885787659) (lf 2885787659)) (node (lf 516155) (lf 122609103093796) (lf 516155) (lf 516155)) (node (lf 1957999) (lf 1062970465587003462) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 10182981044251920580612) (lf 1008906378532012076) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102158438020455122562727954) (lf 6980100166) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615723) (lf 138551552704636)) (node (node (lf 8191210140627507527822) (lf 119859653066816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 138003407855771) (lf 990868890009763852) (lf 138003407855771) (lf 138003407855771)) (lf 3285391) (lf 702640709660016656)) (node (node (lf 91277957943850287122169870) (lf 6375899144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1925351) (lf 93466273333284) (lf 1925351) (lf 1925351)) (lf 3178821) (lf 1008898685709058072))) (node (node (node (lf 24740957921293) (lf 864793394311331898) (lf 24740957921293) (lf 24740957921293)) (node (lf 581699) (lf 105014769532970) (lf 581699) (lf 581699)) (lf 1974385) (lf 107212047671312)) (node (node (lf 1319065) (lf 14630469676) (lf 1319065) (lf 1319065)) (node (lf 51132995624981) (lf 12818743400) (lf 51132995624981) (lf 51132995624981)) (lf 14020102025499227619436) (lf 11678277678)) (node (node (lf 15100813457) (lf 9150593972437638709312) (lf 15100813457) (lf 15100813457)) (node (lf 68725718556701) (lf 1062926485121531916) (lf 68725718556701) (lf 68725718556701)) (lf 3326229) (lf 819734300642869264)) (node (node (lf 62125695688721) (lf 105012756250636) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852564517) (lf 7785185316) (lf 7852564517) (lf 7852564517)) (lf 3490127) (lf 113259898847256))))) (node (node (node (node (node (lf 90117) (lf 131951596797976) (lf 90117) (lf 90117)) (node (lf 63225878470707) (lf 76972794044428) (lf 63225878470707) (lf 63225878470707)) (node (lf 7047274567) (lf 120953259130916) (lf 7047274567) (lf 7047274567)) (lf 3424599)) (node (node (lf 86321394720901) (lf 1080966176425508922) (lf 86321394720901) (lf 86321394720901)) (node (lf 1459221260487139394) (lf 12818202672) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 13577380161132323242032) (lf 783715955024183312)) (node (node (lf 6107389979) (lf 954876376337989676) (lf 6107389979) (lf 6107389979)) (node (lf 51132995510293) (lf 76969035268104) (lf 51132995510293) (lf 51132995510293)) (lf 16980599021) (lf 12215148598)) (node (node (lf 417827) (lf 119860592590926) (lf 417827) (lf 417827)) (node (lf 123709890977949) (lf 76973599129612) (lf 123709890977949) (lf 123709890977949)) (lf 3195163) (lf 963849490866208784))) (node (node (node (lf 7158066364012550996100) (lf 864776894657429532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581225) (lf 6375915540) (lf 1581225) (lf 1581225)) (node (lf 7181262891) (lf 4698177584) (lf 7181262891) (lf 7181262891)) (lf 3514795)) (node (node (lf 11745239183) (lf 954876381975183438) (lf 11745239183) (lf 11745239183)) (node (lf 1053962173398212802) (lf 12818645042) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 68727597867109) (lf 13087473688)) (node (node (lf 10537361549) (lf 123156980039726) (lf 10537361549) (lf 10537361549)) (node (lf 1761493) (lf 3355836424) (lf 1761493) (lf 1761493)) (lf 2056383) (lf 14228676692)) (node (node (lf 8486322021408760414342) (lf 136355548954736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 778327) (lf 4563795988) (lf 778327) (lf 778327)) (lf 3309863) (lf 8264961079325340647440))) (node (node (node (lf 4764803079) (lf 131951865233436) (lf 4764803079) (lf 4764803079)) (node (lf 16980123835) (lf 14966226964) (lf 16980123835) (lf 16980123835)) (node (lf 13429788193594314407980) (lf 129749620408388) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3457393)) (node (node (lf 3422724115) (lf 864786790262095916) (lf 3422724115) (lf 3422724115)) (node (lf 1974497) (lf 6980100164) (lf 1974497) (lf 1974497)) (lf 16577650871) (lf 11274838060)) (node (node (lf 1319063) (lf 9298023804341949300790) (lf 1319063) (lf 1319063)) (node (lf 50033349713947) (lf 120954064437256) (lf 50033349713947) (lf 50033349713947)) (lf 8657838145) (lf 1008926176385433690)) (node (node (lf 59926672416811) (lf 14965850175) (lf 59926672416811) (lf 59926672416811)) (node (lf 843877) (lf 129749620686868) (lf 843877) (lf 843877)) (lf 3440955) (lf 8855401004873196158992))) (node (node (node (lf 5033517067) (lf 138549740404780) (lf 5033517067) (lf 5033517067)) (node (lf 1564855) (lf 122610311200804) (lf 1564855) (lf 1564855)) (node (lf 7449927727) (lf 1062960570519355466) (lf 7449927727) (lf 7449927727)) (lf 3219847)) (node (node (lf 5838921751) (lf 12885426220) (lf 5838921751) (lf 5838921751)) (node (lf 133604958691475) (lf 122609103339594) (lf 133604958691475) (lf 133604958691475)) (lf 16980599019) (lf 107214866432044)) (node (node (lf 6509830173) (lf 8265069192104676802624) (lf 6509830173) (lf 6509830173)) (node (lf 9224371956382669815962) (lf 765688905688498188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449) (lf 819747500822282256)) (node (node (lf 131403384938639) (lf 122609640030216) (lf 131403384938639) (lf 131403384938639)) (node (lf 1990819) (lf 120952453464100) (lf 1990819) (lf 1990819)) (lf 3342661) (lf 954846689523761176)))) (node (node (node (node (lf 1204357) (lf 92369446076444) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578646) (lf 12818087956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577781927) (lf 129750157590564) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 85771571798154) (lf 963875884648546368) (lf 85771571798154) (lf 85771571798154)) (node (lf 47834057990151) (lf 14965850160) (lf 47834057990151) (lf 47834057990151)) (lf 1990771) (lf 864770297789153296)) (node (node (lf 14698127515) (lf 1117009263874179116) (lf 14698127515) (lf 14698127515)) (node (lf 14765695186) (lf 4563566600) (lf 14765695186) (lf 14765695186)) (lf 1153060609606910172) (lf 1135014320695902262)) (node (node (lf 10773348923200854310916) (lf 123159530176596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 139103322218709) (lf 990868891620835340) (lf 139103322218709) (lf 139103322218709)) (lf 3359007) (lf 1134986279256424464))) (node (node (node (lf 2483101701) (lf 102265050841116) (lf 2483101701) (lf 2483101701)) (node (lf 2039977) (lf 122609103093780) (lf 2039977) (lf 2039977)) (node (lf 15906726059) (lf 6979878960) (lf 15906726059) (lf 15906726059)) (lf 3342691)) (node (node (lf 13892968591) (lf 1008922876038611028) (lf 13892968591) (lf 13892968591)) (node (lf 8634058124478159274122) (lf 12818366532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13724936101522781798484) (lf 878297595318222876)) (node (node (lf 14832378013) (lf 8265096203806836424750) (lf 14832378013) (lf 14832378013)) (node (lf 1843413) (lf 115454224236552) (lf 1843413) (lf 1843413)) (lf 1958079) (lf 14631329882)) (node (node (lf 32438747504683) (lf 8265123242996786741326) (lf 32438747504683) (lf 32438747504683)) (node (lf 1827031) (lf 120952453464084) (lf 1827031) (lf 1827031)) (lf 3408175) (lf 7822284257551779889168))) (node (node (node (lf 4765048839) (lf 8855446047466539712540) (lf 4765048839) (lf 4765048839)) (node (lf 1581213) (lf 12818202660) (lf 1581213) (lf 1581213)) (node (lf 139104396091621) (lf 120953259130948) (lf 139104396091621) (lf 139104396091621)) (lf 3178869)) (node (node (lf 14161207443) (lf 1008901980485435436) (lf 14161207443) (lf 14161207443)) (node (lf 131956429406352) (lf 129757338239044) (lf 131956429406352) (lf 131956429406352)) (lf 70926621122665) (lf 107215269986368)) (node (node (lf 1269911) (lf 105565599039546) (lf 1269911) (lf 1269911)) (node (lf 104576584825607806998102042) (lf 990868890009632780) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17248952545) (lf 684626311150501904)) (node (node (lf 26941055082509) (lf 14965440520) (lf 26941055082509) (lf 26941055082509)) (node (lf 876579) (lf 93461709930532) (lf 876579) (lf 876579)) (lf 3375425) (lf 756690509505986584))) (node (node (node (lf 13624254603) (lf 954858789789138990) (lf 13624254603) (lf 13624254603)) (node (lf 1441222253865320480) (lf 12818743332) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175194343) (lf 1062970465587101788) (lf 16175194343) (lf 16175194343)) (lf 3441021)) (node (node (lf 14429642887) (lf 981890277923356716) (lf 14429642887) (lf 14429642887)) (node (lf 8043744303020015894674) (lf 1062972122370768988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846250171) (lf 1597484)) (node (node (lf 4362346513) (lf 8855392024062220468288) (lf 4362346513) (lf 4362346513)) (node (lf 53332555816989) (lf 765688910251900940) (lf 53332555816989) (lf 53332555816989)) (lf 3326221) (lf 927833891879370768)) (node (node (lf 1071961176664227982) (lf 14966226952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852597349) (lf 4698030116) (lf 7852597349) (lf 7852597349)) (lf 3260743) (lf 8855256894083166552088)))) (node (node (node (node (lf 1204359) (lf 864783497901375516) (lf 1204359) (lf 1204359)) (node (lf 135801968320663) (lf 122606955347988) (lf 135801968320663) (lf 135801968320663)) (node (lf 1621357445551800420) (lf 93463052156970) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3244381)) (node (node (lf 1140973575) (lf 1135012670488936512) (lf 1140973575) (lf 1140973575)) (node (lf 12027736550504384708614) (lf 129757338239024) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7986896979) (lf 1080953530431176720)) (node (node (lf 1286173) (lf 7822239238048180518958) (lf 1286173) (lf 1286173)) (node (lf 12617996332616565440534) (lf 7784792072) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2105595) (lf 1135014320964337722)) (node (node (lf 10847144907794593103878) (lf 119861129461846) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1008927827197329564) (lf 3221520404) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3178789) (lf 8043564121643404345360))) (node (node (node (lf 4630618117) (lf 8855301932278463594524) (lf 4630618117) (lf 4630618117)) (node (lf 67623924949019) (lf 120959097602068) (lf 67623924949019) (lf 67623924949019)) (node (lf 16846250155) (lf 111057654333488) (lf 16846250155) (lf 16846250155)) (lf 3309929)) (node (node (lf 26939175837705) (lf 1080981569588297814) (lf 26939175837705) (lf 26939175837705)) (node (lf 61028197556239) (lf 111063492804676) (lf 61028197556239) (lf 61028197556239)) (lf 7986798647) (lf 864776894858919964)) (node (node (lf 270359) (lf 9298167915131978907694) (lf 270359) (lf 270359)) (node (lf 2040033) (lf 7785021448) (lf 2040033) (lf 2040033)) (lf 8658067569) (lf 16107724912)) (node (node (lf 129204361715851) (lf 9150666041026793046100) (lf 129204361715851) (lf 129204361715851)) (node (lf 1585337444088922204) (lf 120952453627924) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3326259) (lf 9150449830861283524624))) (node (node (node (lf 9739988966106397196292) (lf 102265856147500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 138551351525532) (lf 12818366500) (lf 138551351525532) (lf 138551351525532)) (node (lf 138554573168874) (lf 7785480260) (lf 138554573168874) (lf 138554573168874)) (lf 3252619)) (node (node (lf 15944596496389) (lf 864791188308672556) (lf 15944596496389) (lf 15944596496389)) (node (lf 50033618214931) (lf 115455096930374) (lf 50033618214931) (lf 50033618214931)) (lf 2040055) (lf 119858043052122)) (node (node (lf 1237135) (lf 113262583201856) (lf 1237135) (lf 1237135)) (node (lf 138003542139083) (lf 76969035464716) (lf 138003542139083) (lf 138003542139083)) (lf 3187075) (lf 8264825971336519286800)) (node (node (lf 1433647) (lf 6375735304) (lf 1433647) (lf 1433647)) (node (lf 1990885) (lf 990885382684229668) (lf 1990885) (lf 1990885)) (lf 3506497) (lf 92369177640984))) (node (node (node (lf 13624500363) (lf 1008906383364194358) (lf 13624500363) (lf 13624500363)) (node (lf 2105537) (lf 105014501474342) (lf 2105537) (lf 2105537)) (lf 16040911023) (lf 3408255)) (node (node (lf 1261025489527685140) (lf 1135012667535654956) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1744981) (lf 129755190755432) (lf 1744981) (lf 1744981)) (lf 68727732084845) (lf 138549404860460)) (node (node (lf 15100813469) (lf 9150548936441364922432) (lf 15100813469) (lf 15100813469)) (node (lf 68725987057749) (lf 909804095509233676) (lf 68725987057749) (lf 68725987057749)) (lf 3178773) (lf 1116985076229275664)) (node (node (lf 62125695688749) (lf 122604942032908) (lf 62125695688749) (lf 62125695688749)) (node (lf 7315693637) (lf 120952453627940) (lf 7315693637) (lf 7315693637)) (lf 3244363) (lf 8265006119719660945432)))) (node (node (node (node (lf 1335435) (lf 1008898685977493532) (lf 1335435) (lf 1335435)) (node (lf 1499289) (lf 14965686292) (lf 1499289) (lf 1499289)) (node (lf 7315742795) (lf 93463186538538) (lf 7315742795) (lf 7315742795)) (lf 3408225)) (node (node (lf 5301723143) (lf 15033761888) (lf 5301723143) (lf 5301723143)) (node (lf 58829979607051) (lf 14965833778) (lf 58829979607051) (lf 58829979607051)) (lf 16577880275) (lf 107212584615960)) (node (node (lf 51129237020685) (lf 105564793733166) (lf 51129237020685) (lf 51129237020685)) (node (lf 14430134423) (lf 129749620129800) (lf 14430134423) (lf 14430134423)) (lf 2105535) (lf 1080971125838446656)) (node (node (lf 127005338443943) (lf 138553095848026) (lf 127005338443943) (lf 127005338443943)) (node (lf 1135030266232471708) (lf 129749620129812) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3309861) (lf 9297942718657935556624))) (node (node (node (lf 1147013) (lf 116558702215196) (lf 1147013) (lf 1147013)) (node (lf 16845856939) (lf 14966128660) (lf 16845856939) (lf 16845856939)) (node (lf 68727060930605) (lf 120954064437296) (lf 68727060930605) (lf 68727060930605)) (lf 3211631)) (node (node (lf 10805715085) (lf 1135030262674980960) (lf 10805715085) (lf 10805715085)) (node (lf 1071978770998050958) (lf 120959097602116) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577880279) (lf 954870333855924252)) (node (node (lf 188431) (lf 8043645207327418089526) (lf 188431) (lf 188431)) (node (lf 1794139) (lf 7785185288) (lf 1794139) (lf 1794139)) (lf 8658034785) (lf 1008922877850550356)) (node (node (lf 1053944578863022218) (lf 9298240000213807661152) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1585337444088922144) (lf 990907372917112852) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3506487) (lf 136349106503696))) (node (node (node (lf 5033271307) (lf 116559507521580) (lf 5033271307) (lf 5033271307)) (node (lf 516151) (lf 115461539381284) (lf 516151) (lf 516151)) (node (lf 7584211023) (lf 120954064437318) (lf 7584211023) (lf 7584211023)) (lf 3449251)) (node (node (lf 10182981046450943836164) (lf 1080963973643681836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 120410953392339) (lf 14966128710) (lf 120410953392339) (lf 120410953392339)) (lf 8389615707) (lf 95668450738220)) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (node (lf 9224371956933029675210) (lf 76972793561100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293443) (lf 6420169578360718196752)) (node (node (lf 91277957943850287122137102) (lf 14965833736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1990887) (lf 3355836452) (lf 1990887) (lf 1990887)) (lf 3195205) (lf 1080956279747117080))) (node (node (node (lf 9887580933094851559428) (lf 12483625018) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 614467) (lf 1004423674591936554) (lf 614467) (lf 614467)) (lf 62129856946281) (lf 107212852977692)) (node (node (lf 1269787) (lf 15033172012) (lf 1269787) (lf 1269787)) (node (lf 64327135158341) (lf 14966227048) (lf 64327135158341) (lf 64327135158341)) (lf 14020102025499227619420) (lf 13087653934)) (node (node (lf 8265006124671490523280) (lf 9298167925027583557696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12839492374438441861204) (lf 76973598965772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3375385) (lf 864770297587662864)) (node (node (lf 35737416605713) (lf 76972189843468) (lf 35737416605713) (lf 35737416605713)) (node (lf 6778560549) (lf 120952453644324) (lf 6778560549) (lf 6778560549)) (lf 3539279) (lf 116558433779736))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136349643374616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920813158002606098) (lf 122604942589964) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047274535) (lf 1062970465587003428) (lf 7047274535) (lf 7047274535)) (lf 3490135)) (node (node (lf 702640716170477700) (lf 12886278208) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1459221259480481796) (lf 12818350128) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175194349) (lf 878297594512916496)) (node (node (lf 85232590957988797898440714) (lf 1117005965339246636) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 64327672045589) (lf 1062926485121237000) (lf 64327672045589) (lf 64327672045589)) (lf 17249050861) (lf 13087719478)) (node (node (lf 1368227) (lf 123159127523406) (lf 1368227) (lf 1368227)) (node (lf 139103053766869) (lf 8117513225325939146764) (lf 139103053766869) (lf 139103053766869)) (lf 3391773) (lf 1008885487811002384))) (node (node (node (lf 1089541) (lf 10469343260) (lf 1089541) (lf 1089541)) (node (lf 1581209) (lf 14965850132) (lf 1581209) (lf 1581209)) (node (lf 16040960235) (lf 111055641018416) (lf 16040960235) (lf 16040960235)) (lf 3539297)) (node (node (lf 13892722831) (lf 1008919577503727694) (lf 13892722831) (lf 13892722831)) (node (lf 981897982089117834) (lf 14966128690) (lf 981897982089117834) (lf 981897982089117834)) (lf 68727597867093) (lf 92369916755996)) (node (node (lf 14832345243) (lf 131953073193006) (lf 14832345243) (lf 14832345243)) (node (lf 1843415) (lf 4563795976) (lf 1843415) (lf 1843415)) (lf 2023663) (lf 14362632278)) (node (node (lf 8486322024707295297670) (lf 138554572243056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 778319) (lf 4698013716) (lf 778319) (lf 778319)) (lf 3162411) (lf 8855256889685120040976))) (node (node (node (lf 2617368583) (lf 136349911810076) (lf 2617368583) (lf 2617368583)) (node (lf 1532061) (lf 105014500835364) (lf 1532061) (lf 1532061)) (node (lf 13429788191944845590572) (lf 990907372917112900) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3482023)) (node (node (lf 5570207763) (lf 11677319212) (lf 5570207763) (lf 5570207763)) (node (lf 1843345) (lf 14966128708) (lf 1843345) (lf 1843345)) (lf 9150697582724241866934) (lf 95668787241006)) (node (node (lf 1319055) (lf 116560447045686) (lf 1319055) (lf 1319055)) (node (lf 67626072629275) (lf 129750157590536) (lf 67626072629275) (lf 67626072629275)) (lf 17249050865) (lf 1135026965952036954)) (node (node (lf 24741897609229) (lf 14966128703) (lf 24741897609229) (lf 24741897609229)) (node (lf 876645) (lf 7785480212) (lf 876645) (lf 876645)) (lf 3506491) (lf 8855446040869469945872))) (node (node (node (lf 9597722763) (lf 864786797241565230) (lf 9597722763) (lf 9597722763)) (node (lf 1564847) (lf 12818645028) (lf 1564847) (lf 1564847)) (node (lf 7449731119) (lf 990907374527807570) (lf 7449731119) (lf 7449731119)) (lf 3375485)) (node (node (lf 10268893319) (lf 927847081589604396) (lf 10268893319) (lf 10268893319)) (node (lf 133605361377491) (lf 115455701016658) (lf 133605361377491) (lf 133605361377491)) (lf 16980599003) (lf 105564055535660)) (node (node (lf 2214797329) (lf 8855365002464456196160) (lf 2214797329) (lf 2214797329)) (node (lf 1810525) (lf 765688907030675468) (lf 1810525) (lf 1810525)) (lf 3326217) (lf 837761899331797008)) (node (node (lf 855780147877691534) (lf 12818645000) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929278100447367282850) (lf 6979715108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439) (lf 1008889885857513496)))) (node (node (node (node (lf 1335429) (lf 783718704608559132) (lf 1335429) (lf 1335429)) (node (lf 11437512784544503480342) (lf 14965571604) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66528037642343) (lf 91264028901414) (lf 66528037642343) (lf 66528037642343)) (lf 3490139)) (node (node (lf 85771370446980) (lf 981890283158061120) (lf 85771370446980) (lf 85771370446980)) (node (lf 12027736550504854511682) (lf 111063492804656) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8255348851) (lf 878307490117713936)) (node (node (lf 14698111123) (lf 1080987063388209196) (lf 14698111123) (lf 14698111123)) (node (lf 1761367) (lf 115454224007176) (lf 1761367) (lf 1761367)) (lf 1007735) (lf 12483584058)) (node (node (lf 1315106069256880132) (lf 131955623329876) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123709890928797) (lf 1062926485121990668) (lf 123709890928797) (lf 123709890928797)) (lf 3440927) (lf 7084333429808762830864))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (node (lf 16711688361) (lf 115461539381268) (lf 16711688361) (lf 16711688361)) (node (lf 16040943819) (lf 129749620391984) (lf 16040943819) (lf 16040943819)) (lf 3178857)) (node (node (lf 1187857) (lf 1080980470076670036) (lf 1187857) (lf 1187857)) (node (lf 1695823) (lf 6375915588) (lf 1695823) (lf 1695823)) (lf 13724936103172250566740) (lf 878301993364799516)) (node (node (lf 14832345229) (lf 8043744282121173909550) (lf 14832345229) (lf 14832345229)) (node (lf 2040021) (lf 120952453464072) (lf 2040021) (lf 2040021)) (lf 9445859000902036996286) (lf 15033172003)) (node (node (lf 90068884478223274941366282) (lf 8855446074954330406990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 129749620228116) (lf 1827023) (lf 1827023)) (lf 3162419) (lf 7896071233846752313360))) (node (node (node (lf 11208351879) (lf 9150593952646429409308) (lf 11208351879) (lf 11208351879)) (node (lf 2072769) (lf 14965686308) (lf 2072769) (lf 2072769)) (node (lf 1135039063399416036) (lf 1062970465587003460) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277173)) (node (node (lf 14161240211) (lf 1080959575597105196) (lf 14161240211) (lf 14161240211)) (node (lf 1728595) (lf 12818743364) (lf 1728595) (lf 1728595)) (lf 13872528070710259515496) (lf 1597608)) (node (node (lf 1269903) (lf 123157785346106) (lf 1269903) (lf 1269903)) (node (lf 121510733439179) (lf 1062926485121302540) (lf 121510733439179) (lf 121510733439179)) (lf 17248952513) (lf 7084234350616960499728)) (node (node (lf 59926672416805) (lf 12818087944) (lf 59926672416805) (lf 59926672416805)) (node (lf 106994141370981130044981282) (lf 93461844148260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193) (lf 7084252369413516525592))) (node (node (node (lf 11476787339) (lf 1080959579355742254) (lf 11476787339) (lf 11476787339)) (node (lf 11806492703664705503264) (lf 14966226980) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16175194319) (lf 1062970466124005468) (lf 16175194319) (lf 16175194319)) (lf 3539325)) (node (node (lf 14429905047) (lf 1008911876090232876) (lf 14429905047) (lf 14429905047)) (node (lf 8929188018558074372242) (lf 120954064437311) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846119099) (lf 123158389325868)) (node (node (lf 6509830161) (lf 9150539929242110165056) (lf 6509830161) (lf 6509830161)) (node (lf 68725718605909) (lf 76969169780748) (lf 68725718605909) (lf 68725718605909)) (lf 3457297) (lf 954855489643642896)) (node (node (lf 8781505959233624260750) (lf 105012755857420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7047258181) (lf 6979731492) (lf 7047258181) (lf 7047258181)) (lf 3293511) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 11275567132) (lf 1335431) (lf 1335431)) (node (lf 1107989974220062870) (lf 12818186260) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1621361843598311524) (lf 93465468076074) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3277149)) (node (node (lf 3154255887) (lf 13825802318) (lf 3154255887) (lf 3154255887)) (node (lf 1663051) (lf 12818743344) (lf 1663051) (lf 1663051)) (lf 7986896947) (lf 1080971122617221136)) (node (node (lf 51129237069845) (lf 8264961095818015064110) (lf 51129237069845) (lf 51129237069845)) (node (lf 12618104422856248672278) (lf 3221520392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105591) (lf 12886237248)) (node (node (lf 10847144912192639614982) (lf 123159664394326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9298167940976811344028) (lf 4563697684) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3195173) (lf 8264925050528321617936))) (node (node (node (lf 2483200005) (lf 9150449837458353291292) (lf 2483200005) (lf 2483200005)) (node (lf 11585104751532957909018) (lf 120952655151124) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772246187) (lf 990907372917112880) (lf 15772246187) (lf 15772246187)) (lf 3178861)) (node (node (lf 10035244966473436872716) (lf 1135026964140097626) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12322920488879339945998) (lf 122609103093828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7986667575) (lf 10940022812)) (node (node (lf 221207) (lf 105565330604086) (lf 221207) (lf 221207)) (node (lf 1843353) (lf 115454224400392) (lf 1843353) (lf 1843353)) (lf 8658067553) (lf 16644333688)) (node (node (lf 837765199679471754) (lf 8265123247394833252438) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1585320401457348640) (lf 6979878932) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3359031) (lf 116557896908816))) (node (node (node (lf 1188959098322862084) (lf 105564391079980) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1564735) (lf 14965850148) (lf 1564735) (lf 1564735)) (node (lf 138554371817700) (lf 129750157590596) (lf 138554371817700) (lf 138554371817700)) (lf 3375481)) (node (node (lf 46731190542357) (lf 12214255660) (lf 46731190542357) (lf 46731190542357)) (node (lf 102158438020456222141603906) (lf 120952655151174) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2056315) (lf 131954482937968)) (node (node (lf 1564815) (lf 116561118134336) (lf 1564815) (lf 1564815)) (node (lf 138003542139035) (lf 76970377641996) (lf 138003542139035) (lf 138003542139035)) (lf 3195139) (lf 8855121781696298680336)) (node (node (lf 26941189349415) (lf 14965669896) (lf 26941189349415) (lf 26941189349415)) (node (lf 1876163) (lf 93465468026916) (lf 1876163) (lf 1876163)) (lf 3522881) (lf 783718704340123672))) (node (node (node (lf 1155085) (lf 1080963977402253366) (lf 1155085) (lf 1155085)) (node (lf 1597507) (lf 105014769352746) (lf 1597507) (lf 1597507)) (lf 16040714415) (lf 3441023)) (node (node (lf 1261025489527685128) (lf 13825065004) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 51132995625029) (lf 129749620686943) (lf 51132995625029) (lf 51132995625029)) (lf 70926889558125) (lf 878301994572759086)) (node (node (lf 10805780625) (lf 9298122889031309770816) (lf 10805780625) (lf 10805780625)) (node (lf 53332555767837) (lf 990868890009862156) (lf 53332555767837) (lf 53332555767837)) (lf 3277077) (lf 1134999474738790416)) (node (node (lf 35737416622097) (lf 105012756086796) (lf 35737416622097) (lf 35737416622097)) (node (lf 7315693605) (lf 6979878948) (lf 7315693605) (lf 7315693605)) (lf 3359055) (lf 8855301930079440338968)))) (node (node (node (node (lf 1597579) (lf 1080956280015552540) (lf 1597579) (lf 1597579)) (node (lf 2039991) (lf 12818350100) (lf 2039991) (lf 2039991)) (node (lf 7315742763) (lf 1062942977796112426) (lf 7315742763) (lf 7315742763)) (lf 3440993)) (node (node (lf 5301985295) (lf 16107503728) (lf 5301985295) (lf 5301985295)) (node (lf 12175328519692063694914) (lf 12818366514) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16846315731) (lf 878307490654584856)) (node (node (lf 10478164982626875818004) (lf 7822284274044454305838) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16577650839) (lf 7784923144) (lf 16577650839) (lf 16577650839)) (lf 2056439) (lf 13825761358)) (node (node (lf 6715398561535624495238) (lf 131956428636256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1826911) (lf 7784923156) (lf 1826911) (lf 1826911)) (lf 3326245) (lf 7084369458605781860368))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (node (lf 1126004372998013082) (lf 129749620613140) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13429788193594314408036) (lf 129749620686896) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3285391)) (node (node (lf 87970662170764) (lf 1117024660258488432) (lf 87970662170764) (lf 87970662170764)) (node (lf 1843407) (lf 120952655151172) (lf 1843407) (lf 1843407)) (lf 16577880247) (lf 963877533110681628)) (node (node (lf 516119) (lf 8265006136212335362102) (lf 516119) (lf 516119)) (node (lf 51133398278219) (lf 990907372917112840) (lf 51133398278219) (lf 51133398278219)) (lf 8658034753) (lf 981902379597906006)) (node (node (lf 8633913991695749628042) (lf 14965792788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843421) (lf 115456506216468) (lf 1843421) (lf 1843421)) (lf 3522871) (lf 8265096187314162008080))) (node (node (node (lf 2885804043) (lf 123156577386540) (lf 2885804043) (lf 2885804043)) (node (lf 516143) (lf 115455096930340) (lf 516143) (lf 516143)) (node (lf 7584210991) (lf 129750157590598) (lf 7584210991) (lf 7584210991)) (lf 3506553)) (node (node (lf 3691192343) (lf 1116992771199516716) (lf 3691192343) (lf 3691192343)) (node (lf 133605092925651) (lf 129755190755398) (lf 133605092925651) (lf 133605092925651)) (lf 8389615675) (lf 107214061027372)) (node (node (lf 2214830105) (lf 131954281152576) (lf 2214830105) (lf 2214830105)) (node (lf 8191345281055680184474) (lf 1062926485121433612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326211) (lf 85771570872336)) (node (node (lf 96218744414351) (lf 12818366472) (lf 96218744414351) (lf 96218744414351)) (node (lf 1990891) (lf 4563796004) (lf 1990891) (lf 1990891)) (lf 3227973) (lf 783709901133545496))) (node (node (node (lf 9887652990688889487364) (lf 954865386858905658) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 680003) (lf 105014769811498) (lf 680003) (lf 680003)) (lf 62129856913457) (lf 1597475)) (node (node (lf 3959660571) (lf 16107044908) (lf 3959660571) (lf 3959660571)) (node (lf 46734814781461) (lf 129755190820972) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025499227553884) (lf 1008901984982138926)) (node (node (lf 303139) (lf 9150666030031676768320) (lf 303139) (lf 303139)) (node (lf 12839366271999406669852) (lf 76970512121868) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3424537) (lf 9664036880)) (node (node (lf 62126769446957) (lf 122604942295052) (lf 62126769446957) (lf 62126769446957)) (node (lf 1933541) (lf 129749620408356) (lf 1933541) (lf 1933541)) (lf 3162451) (lf 117657945423896))))) (node (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (node (lf 11289920815357025861650) (lf 1062972117002059788) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6912794663) (lf 129749620686884) (lf 6912794663) (lf 6912794663)) (lf 3539287)) (node (node (lf 702640716170477700) (lf 927847087629516864) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11953940565910645915652) (lf 6375899184) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17248952557) (lf 864770297587589136)) (node (node (lf 10537361555) (lf 1008922871206674476) (lf 10537361555) (lf 10537361555)) (node (lf 64327135043605) (lf 2416082952) (lf 64327135043605) (lf 64327135043605)) (lf 17249050845) (lf 963877534855512118)) (node (node (lf 1400995) (lf 117661971955796) (lf 1400995) (lf 1400995)) (node (lf 121510733455517) (lf 945832895347048460) (lf 121510733455517) (lf 121510733455517)) (lf 3490077) (lf 1080943082922672144))) (node (node (node (lf 872488965) (lf 1116978477548273692) (lf 872488965) (lf 872488965)) (node (lf 2040001) (lf 111063492804628) (lf 2040001) (lf 2040001)) (node (lf 16846266603) (lf 115454224400432) (lf 16846266603) (lf 16846266603)) (lf 3162467)) (node (node (lf 11745222795) (lf 1080977171541786702) (lf 11745222795) (lf 11745222795)) (node (lf 1053955576127045770) (lf 129755190755378) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 112434676557187077582389332) (lf 107213659275292)) (node (node (lf 10805813389) (lf 136351119769646) (lf 10805813389) (lf 10805813389)) (node (lf 2040023) (lf 4698013704) (lf 2040023) (lf 2040023)) (lf 2023615) (lf 14362894422)) (node (node (lf 1384614) (lf 9150539936938691559502) (lf 1384614) (lf 1384614)) (node (lf 1843423) (lf 111055640854548) (lf 1843423) (lf 1843423)) (lf 3195179) (lf 105562780467216))) (node (node (node (lf 4764852231) (lf 138548935098396) (lf 4764852231) (lf 4764852231)) (node (lf 2072763) (lf 105014769303588) (lf 2072763) (lf 2072763)) (node (lf 13429788193594314358828) (lf 115455700910148) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3506545)) (node (node (lf 3422773267) (lf 927837185984806956) (lf 3422773267) (lf 3422773267)) (node (lf 1974417) (lf 129755190755396) (lf 1974417) (lf 1974417)) (lf 2039929) (lf 102265857007674)) (node (node (lf 1564833) (lf 131953610063926) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357961242) (lf 76968230027276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249018097) (lf 5756068777307456864272)) (node (node (lf 59926403964965) (lf 122604941836296) (lf 59926403964965) (lf 59926403964965)) (node (lf 876647) (lf 91262686642212) (lf 876647) (lf 876647)) (lf 3522875) (lf 9150593946049359642640))) (node (node (node (lf 10403029131) (lf 11678318638) (lf 10403029131) (lf 10403029131)) (node (lf 1441187619047604256) (lf 14966128676) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 110620845065368920025317422) (lf 115456506396754) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3391869)) (node (node (lf 12282159251) (lf 954868679756480556) (lf 12282159251) (lf 12282159251)) (node (lf 120410953375891) (lf 122609640210514) (lf 120410953375891) (lf 120410953375891)) (lf 16980598971) (lf 107215269134380)) (node (node (lf 4362346521) (lf 8043735284817523802176) (lf 4362346521) (lf 4362346521)) (node (lf 53332555817045) (lf 765688909446594572) (lf 53332555817045) (lf 53332555817045)) (lf 3178765) (lf 864783497096069136)) (node (node (lf 1071961176664260774) (lf 6980100104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1876069) (lf 129749620228132) (lf 1876069) (lf 1876069)) (lf 3211591) (lf 1080947480969183256)))) (node (node (node (node (lf 1597573) (lf 819747501627588636) (lf 1597573) (lf 1597573)) (node (lf 12282290327) (lf 105014500835348) (lf 12282290327) (lf 12282290327)) (node (lf 66528037642341) (lf 91264163119142) (lf 66528037642341) (lf 66528037642341)) (lf 3539291)) (node (node (lf 85771571798148) (lf 1008911880922333248) (lf 85771571798148) (lf 85771571798148)) (node (lf 12027664488512300269574) (lf 122610311200816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7852679251) (lf 10939924496)) (node (node (lf 14698373275) (lf 1117015860944044076) (lf 14698373275) (lf 14698373275)) (node (lf 47834326425623) (lf 120952453234696) (lf 47834326425623) (lf 47834326425623)) (lf 1007727) (lf 13087752250)) (node (node (lf 10773348923200854310916) (lf 136353669906516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 139103053717661) (lf 1062926485658894348) (lf 139103053717661) (lf 139103053717661)) (lf 3490079) (lf 95667175669776))) (node (node (node (lf 1409392645) (lf 7822284264148849655836) (lf 1409392645) (lf 1409392645)) (node (lf 1116998272919339160) (lf 115455096930324) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 16040943787) (lf 7785185328) (lf 16040943787) (lf 16040943787)) (lf 3211625)) (node (node (lf 9346855575561) (lf 1117009267095699540) (lf 9346855575561) (lf 9346855575561)) (node (lf 61028197556295) (lf 14965850180) (lf 61028197556295) (lf 61028197556295)) (lf 8121147479) (lf 878304192388087836)) (node (node (lf 990879889489084556) (lf 8265105211006091182126) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1745049) (lf 6979715080) (lf 1745049) (lf 1745049)) (lf 2105473) (lf 15033983072)) (node (node (lf 102816082649227) (lf 8265123246295321624660) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843297) (lf 7785021460) (lf 1843297) (lf 1843297)) (lf 3195187) (lf 8265006115321614434320))) (node (node (node (lf 11208417415) (lf 95668786282540) (lf 11208417415) (lf 11208417415)) (node (lf 16980123805) (lf 12818350116) (lf 16980123805) (lf 16980123805)) (node (lf 1135039063399416036) (lf 120954064437316) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309941)) (node (node (lf 115459056910483) (lf 1116988373152940076) (lf 115459056910483) (lf 115459056910483)) (node (lf 50033618231379) (lf 14966227012) (lf 50033618231379) (lf 50033618231379)) (lf 1693423836756623476) (lf 116559508168788)) (node (node (lf 1564827) (lf 8265123232001670463546) (lf 1564827) (lf 1564827)) (node (lf 138003542139091) (lf 747674506507878412) (lf 138003542139091) (lf 138003542139091)) (lf 9482761497348356702400) (lf 83572547584016)) (node (node (lf 59926672416781) (lf 14965571592) (lf 59926672416781) (lf 59926672416781)) (node (lf 1892581) (lf 93463052107812) (lf 1892581) (lf 1892581)) (lf 3440961) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 1116988376374771758) (lf 13624270987) (lf 13624270987)) (node (lf 11806492703664705503264) (lf 105014500933670) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16175194287) (lf 129750157590632) (lf 16175194287) (lf 16175194287)) (lf 3359103)) (node (node (lf 7896026202252887867526) (lf 1080969471201902636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8929206032956583854226) (lf 120959097798748) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9298289549712696230074) (lf 136350381572140)) (node (node (lf 6510092321) (lf 9298113881832055013440) (lf 6510092321) (lf 6510092321)) (node (lf 51133398294557) (lf 76970377740300) (lf 51133398294557) (lf 51133398294557)) (lf 3490065) (lf 1008898685172187152)) (node (node (lf 35737416622125) (lf 76972189450252) (lf 35737416622125) (lf 35737416622125)) (node (lf 7047258149) (lf 4698177572) (lf 7047258149) (lf 7047258149)) (lf 3342663) (lf 8264979098121896673304)))) (node (node (node (node (lf 1597575) (lf 954855490448949276) (lf 1597575) (lf 1597575)) (node (lf 1581239) (lf 14965669908) (lf 1581239) (lf 1581239)) (node (lf 1925227) (lf 1062942977795948586) (lf 1925227) (lf 1925227)) (lf 3318163)) (node (node (lf 5301739535) (lf 14228455508) (lf 5301739535) (lf 5301739535)) (node (lf 58829979639883) (lf 7785406512) (lf 58829979639883) (lf 58829979639883)) (lf 8255332403) (lf 92369916723224)) (node (node (lf 51129505521685) (lf 7822257252446690033710) (lf 51129505521685) (lf 51129505521685)) (node (lf 12618104422856248573974) (lf 4563697672) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2105583) (lf 13087801408)) (node (node (lf 100617059377319) (lf 123159932829786) (lf 100617059377319) (lf 100617059377319)) (node (lf 1135030266232520860) (lf 115454224138260) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227941) (lf 8855220860888101011472))) (node (node (node (lf 4630683653) (lf 9298023790048298139676) (lf 4630683653) (lf 4630683653)) (node (lf 11585104751532957843482) (lf 122610311200788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224444023324234301610) (lf 115456506216496) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244397)) (node (node (lf 10035244966473436872712) (lf 1080987067146436704) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12322920488879339913230) (lf 115461539381316) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130803) (lf 13087506460)) (node (node (lf 221199) (lf 7822284278442500816950) (lf 221199) (lf 221199)) (node (lf 2039961) (lf 120952453627912) (lf 2039961) (lf 2039961)) (lf 8658067521) (lf 16644595832)) (node (node (lf 1053944579064422562) (lf 8855446081551400173658) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12987084341976450695200) (lf 7785185300) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408183) (lf 123154966773776))) (node (node (node (lf 1188963496369373188) (lf 1376300) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 532543) (lf 111063492804644) (lf 532543) (lf 532543)) (node (lf 138554573168868) (lf 990907372917112902) (lf 138554573168868) (lf 138554573168868)) (lf 3408249)) (node (node (lf 83418980732527781374738436) (lf 954863182198259756) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102158438002440724053245970) (lf 12818645062) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389615731) (lf 138549740724348)) (node (node (lf 1826959) (lf 117660629778496) (lf 1826959) (lf 1826959)) (node (lf 138003407855819) (lf 76970511859724) (lf 138003407855819) (lf 138003407855819)) (lf 3219847) (lf 756690508969115664)) (node (node (lf 61026049777679) (lf 12818350088) (lf 61026049777679) (lf 61026049777679)) (node (lf 1876131) (lf 1062942977795899428) (lf 1876131) (lf 1876131)) (lf 3547567) (lf 864783497632940056))) (node (node (node (lf 15944059559947) (lf 1135007172930797622) (lf 15944059559947) (lf 15944059559947)) (node (lf 565315) (lf 105014769516586) (lf 565315) (lf 565315)) (lf 8855513644349823500462) (lf 3506559)) (node (node (lf 1253527) (lf 14227767340) (lf 1253527) (lf 1253527)) (node (lf 64327672045651) (lf 129757338239080) (lf 64327672045651) (lf 64327672045651)) (lf 68727329366109) (lf 878304193596047406)) (node (node (lf 12953329809) (lf 8855446067257749012544) (lf 12953329809) (lf 12953329809)) (node (lf 68725987057693) (lf 76972793659404) (lf 68725987057693) (lf 68725987057693)) (lf 3293461) (lf 783705503087034384)) (node (node (lf 62126769446959) (lf 122604942131212) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852564549) (lf 129749620391972) (lf 7852564549) (lf 7852564549)) (lf 3457359) (lf 9298023787849274884120)))) (node (node (node (node (lf 1335443) (lf 1134999475544096796) (lf 1335443) (lf 1335443)) (node (lf 12953510057) (lf 6375899156) (lf 12953510057) (lf 12953510057)) (node (lf 7449960523) (lf 93466273562666) (lf 7449960523) (lf 7449960523)) (lf 3473761)) (node (node (lf 9731956875) (lf 16644374648) (lf 9731956875) (lf 9731956875)) (node (lf 12175256455500754599946) (lf 14965850162) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 137455464243410) (lf 10200834072)) (node (node (lf 10478164982626875817996) (lf 8855301942174068244526) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1108007568553951382) (lf 91262686642184) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056431) (lf 13826023502)) (node (node (lf 8486322024707362447522) (lf 136354475212896) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 794719) (lf 1062942977795899412) (lf 794719) (lf 794719)) (lf 3162407) (lf 100065222246416))) (node (node (node (lf 1006706695) (lf 119857237147676) (lf 1006706695) (lf 1006706695)) (node (lf 1581243) (lf 129757338238996) (lf 1581243) (lf 1581243)) (node (lf 110016824881924623630630956) (lf 129750157590576) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375473)) (node (node (lf 1204243) (lf 1135039058768003184) (lf 1204243) (lf 1204243)) (node (lf 1974479) (lf 122610311200836) (lf 1974479) (lf 1974479)) (lf 16577781975) (lf 1008913529384468508)) (node (node (lf 86441664369572614215221262) (lf 8855301946572114755638) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 67626206978123) (lf 115456506216456) (lf 67626206978123) (lf 67626206978123)) (lf 8657969249) (lf 1008923977362178134)) (node (node (lf 26941055131685) (lf 12818571300) (lf 26941055131685) (lf 26941055131685)) (node (lf 17248821469) (lf 120953259130900) (lf 17248821469) (lf 17248821469)) (lf 3359035) (lf 8855391997673941401616))) (node (node (node (lf 5033287691) (lf 131952670539820) (lf 5033287691) (lf 5033287691)) (node (lf 1581247) (lf 122609640030244) (lf 1581247) (lf 1581247)) (node (lf 7449960527) (lf 990902975675990090) (lf 7449960527) (lf 7449960527)) (lf 3539321)) (node (node (lf 5838675991) (lf 864793387331960876) (lf 5838675991) (lf 5838675991)) (node (lf 133605361361107) (lf 129749620613190) (lf 133605361361107) (lf 133605361361107)) (lf 8255135803) (lf 100066497314860)) (node (node (lf 2214830097) (lf 136352327729216) (lf 2214830097) (lf 2214830097)) (node (lf 9224371956933029675162) (lf 76973598867468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761) (lf 92368640770064)) (node (node (lf 131403384971431) (lf 14965850120) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925315) (lf 4698013732) (lf 1925315) (lf 1925315)) (lf 3260741) (lf 864774695634173976))) (node (node (node (lf 9887652997285959254020) (lf 981886984623177786) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1663171) (lf 122606955855914) (lf 1663171) (lf 1663171)) (lf 62129722695729) (lf 878287698908119056)) (node (node (lf 6107144219) (lf 16643981356) (lf 6107144219) (lf 6107144219)) (node (lf 64327135158293) (lf 76967156219912) (lf 64327135158293) (lf 64327135158293)) (lf 14020102025498824900700) (lf 1008913530592428078)) (node (node (lf 319523) (lf 9298276011418640646208) (lf 319523) (lf 319523)) (node (lf 105181121531399715726983196) (lf 990868890010025996) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3490073) (lf 927820693310373904)) (node (node (lf 62125695672337) (lf 76972189859852) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449944167) (lf 7785201700) (lf 7449944167) (lf 7449944167)) (lf 3277139) (lf 119856968712216))))))
set_option maxRecDepth 524288 in
private def p18359 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9e42f34623806a323230bc17d1959183601b8cae83b309740ec41ad830206b2146c27905190a4e13c8292841b096c106419582fe06520c9c17f032506360be818c831305f40c442078306081a2ebc25718e109ae12b826a84d3095c134426784ae099a142c27705090a0e13b828285af09f416b428f84f20a3a148c27905210b5613e82d486930e841a442b5874a0ad22c5c5d70b1517562eb85d48b8f175c2e345bd8bae16f22c0c5d70b0115c62eb8570827f188c09f45878c46161a2fcc6230bf11726311860c8adf188c2b7457f8c4615fa002c5c9000916762e4859c8ad717242b545658b9215922d9c5c90b65156e30b855a8ad3185c2b4463d8c8a190a2fbc6450bed180e32d86028c7719a433345c18cd217022c8c6710b211576338855c8c1319c430446018ce218022fac6710be916fe33885be8b6b19c42da462b8c7a193230ac63d0c29184e32986128be7194c2f944678cc6119a1e6c6610799154633085508bfb19842fe45118ce61442314c6770a21189e33a85108b2319bc28844678c76119a1e6c6270799163e31583cc8b1b18a41e6413f8b1e04fa2c5c591027d160e2c6813e8abb162c09f41058b060412002c55d0009156e2ad80048aab155400245518aa2001211ac259046908de12c823686970e841a5434787420d1a188c3a306210c561d1831486270e8c189431787460c5a15bc3a5056d0a7e13d829e854309ec150429d84f60a7216cc27d05b134561cf83b687670e7c1d943b5873e0ed267ac16f19e92c061d48b00877305b41dc4cb78a8609ba035c27f00d50aa613f82a8992309dc648418f87ea063a655c27f196d321613c8caa98ff09946424389871231fa0f3c26503cd07b613281ec85770eb415d41b5830e06d20dcc187037106de0c381b686b70ea41ad42ab84fe0aaa152c27f05490a8e13f82a2842b098c10a42e985020ba211ec2610479068e0c281a2833f06140cf41a5830a06920ddc18703750bc614082f085d70a04175419d830a067218fc3ab063d06f60c381bc854f09fc15342ef85020bba1b1c3a906c50d7e1d4835e86bb0ea41ae436187520d8266ec28119b933660c38cd89a2703cc688c61d0afb196c2be41e9833a068c20481e89a1f0d440ac4d0d806e0a1a685c0db1a1333341434d078b76181631186048b73196c2dc4d05809a0562681c46f091134062548cff850e33f62f0864e99f7030c6714cf98aee193a67bc44908960f92054c0a9014e008a143c277050d33d61cf8543076d33ce1ba8c0099e30584677c0fd023933b617f8c44988f0c1c17f8c4699c314ec1ba8ce702c6189408e85898bae1622600c16f19c12fce08184df059e0d1a5f8cc0117e22e5417c8bf287770e7c1dd4ceb88d611a41f24ce98c3a196632d865899cf0e7c0b18375076d33960b08ce11155313e5e08c4f05fa3192671c277006e03646668286986f30bc5d782fd186d33861cf8543076e32d41364cdf87560e9c19c4cdd87520eac1744cdb88161024296420583060812600cc01172e0bd45cc4c0186060bf460042ed85020bb2317c6330ac7185c2b145a98c5e16a20edc09503b5336621a8073037507ae13281ea99af0fb420a4cd588e611c41f24cd387da0a1a4d2c999134a0da44ce4cd18a6613ea667c03305130fcc14445e18c2e17822bbc6170aed33362f185798b9215e2665c3d107a613ba664c45d0876120a663c53704d50ee61cf853f0771331613b83f30509330e1fa841d030201640c781ad198316942c9406380c606b22d6c6610b5932fe47d843b134132f665d83f907ea315265dcbf707e22fe2105c25b0415014e016828500a615862b085da84df095c1374cb9805a0a12035c06b0549041e1d580e90046041c0ac45858b96138e33885a889c3186c047c6690b09022e27184e107c900260458009011d06860c281a0996f01ac15342a980d60aa265ac5d30c43188c310426f82de09ba659c3a904c213b42964cb1814605dc05e4caf860e030c06d4cad87de0632655c40700960a4a654c055194f16542b0c6630ac132960be85930319328e2a2850a994318dc2cb4c9f89ee111264ec5530bb1326e2848452993313dc18284aa831f05f401881d1031d325e20d8440992b1114649c5dd0c6f194c31b45598ab2193425545f18be219842ec4c9187ee00dc1838288991f0bfc06280da991b0fe40c74c8b82c604fc1db858b0ce21862644c0db190f16642bac63d0ae919762bf86230cb9321623781ea960b096c06e84b1041a13442da86710ca92c06272835e8c5b18b40e681cb160918b658081cf1635111e13f862c8887111c1e284428c5b10d403982a68b3f18b42cf4c8384ca07a22f6c6170bd918be338863e8bcb19842f845538aa61792316c6610c59169633085a48bff15642ff45e788060a422abc5570c5d16be2ab85e68b43168433185ae990317c433086348b4f198c2d041e584ca07922b6c5a10cc6169a22bc6610b3d03ae322856c81d303a4075802288a7115c1e8845298ff1394085835e98fb16fc338866484db095c1364c7b96d22d8c0e88c1696d307340e581bf16d12f2e5a98be703922f2a63ccc0b17d2073c5af4c7783a207345bd418b82fa062a63ac72b059e1c9a639c04d009e056257fcc7315fe009c0158b4695ff31cc583803115fd31ce014802f006a2c02638c16f04d5) (ReplayFast.packedGroup 6 0x11fc5414495892a2b04318ca6500722bcc54881cd14e5125624a863113ae27a44ee89d1086f00e44e0843715192ace2ec828493a3374c01c89d1038e29ca53ac03904ee27040c18dcd0b1d277614a84371b75270620189dc886f148c130852b04c609944e083d9086e069400881b49383098413281cd038e06dc53a46318a56146c132825f14a629a42018489149211fc20986310c6e270452b841b12ba24940f784409383374c523841d0386110224ac4951556294c01c8dcf0509125612a89c1149e26fc534858d092a295a2c6c02d0806010c13c818308360a142ec85e30bb6154c1e685651b91125601689bf0806010c13c818304aa374c523841d156618cc2c68413082a126424b84950a7211ec3148605050a17642f185530aca0a4c6c780569567178432149c18806010c13c81830a4614ac0aa8255029e00ac6e889c1158e185c6e585930b36165453b85530ac6155c6e9829300aa104c15d8ab3061a02b423c841b079a0b2c245849906560ef455b836105d1374e1308265086a01cc0de4a8d83161654546855708fe104a6e8c0390c86373e2f18dcd8b3a185a6e5c4030086060c20e81c70316164c2cd85950aa60f342b18dc98aae179c1498499092e125402b8413082a116c6c785390c0a18a26e3c02b0c2d36a62cb86370881198e6d486629a930fbc6a48616994f329c02b4c878186321a6e2c4990799370e2ad859a9b830f64522c01103490aa621482a8941f29145074dbf80720fec68bcd17050d36f61fd8dba8c73110431c859d03110a36201828c9b7700e4539c18b14e3166c2f08284948b29145388a729b6f0d341544a6f806a3312522ca45006a29cc1fc818d14e629bc52283f91b6e00d46dcc59b0b3215dc31580db095613c4089826104be094a537c49114dd36de0618a6e9b6b09841328dae94e30c1c5384db384c209946a14d4f9a9e01fa6d8c3bd0735341e683820c9b5f01a40da4c8781b2321c30b4dad8806010c1494dab806a0364643818c99af100c66b4da98c5616626d3c491095135be22e8d6e9b4b096426e85909b4716d42e54da18a8205ac1008d3c8ce300e414186710315367e0c3818503cd367626e84fc9a9b02746a64d9b895e037c18b4d6d82da025c6b683ba9b33037c29d81691b2f03cc2be861d0775359e29a8d669a5b34b4136423581fa137411a4d5582da3552106c4b501c608326c6c1ab1a8935ee12f80a3196236340f2824b044635ea6cac377023d363e06f84af062936360518cb100d2363c1118d8c9b2717042884d8d849608fc10b8d8c9b2305a42de4d319a6216ea2dec3bb1b1616f43124d8f847e34626c6c1bb07b2068c003808c9a43058c07f836b1a4119ce07e8163191613743394d8b81ba12c41064d899b1207440e78be49b132ddc0e68b5a971b301c61e81cb171932fe65f899c9ab7136c6ad44ff887613fa6c3c0ed063d361626d8cc29b0705a407a4d81895e133a066c0dd1a21032e06680cb02b135fe44188bf1a8a2072693c0ff1a4d35f60e78c049a2314ec0b48d109af7085c0f48d79800e00440464d3b835634ea0ecc58503b1065602081949ac711d46b14d7783ca054c10a4d75886606ea6b9ccc9015611d466c82ba9ae3136c27e4d6f83f2120a6b6c2b50bef17dc30f4d6b86e605a46b34d6983fe21826b3cd15197332e427d4cc38a6a330a6b2c28104fe0d726b1c0ab03d53586299815f087615c603c85709abf162c2fd45ab8b8216aa6aec57d0b0516262c484fa9ab703fc1a34cc9815633226acc5570bb5355e2c385d29aab025c05a4d53812e15c2300c6010c320eea040c081020f020c0834d5180fe11146a7c56b0c7112ee25d852c9a9b119415a4d4b88ca07626a4c4150aae16526a3c53704d9351607e84dd046d350e21581b69a230eec68880f48cdb15043364d418322069a68cc1e503d611c40dd4d17831a19c62ce85e28c6b09ac68c80f4826f0ddc09b44b389da0d8a1dcc0d501e504de0b181ff00f20ee468b861f026e03ac05a42db86c60d8416d839a88c7137407e825906ee14d40b1839f0c32186c2df808f0c7608dc11a811d023e13f427d867100b2107424880c3088218d42d285ad079a06b410284b308c6164269fc175017934f61368d2d016919b669a8649090516262c4866c9a77040c693c4df046d346e0858360994332842224d1782c6349a333cd1b090518fe26e866708ba06ac31f84e30b7e345c0ec4d39821e13b41b04d3781aa047269ac1611a5d34a66948d338ba634c631083ba9a5f15041364d2d8ade174a695c0a3190534a62a1826c9a4f0ee4270811e9a4b028c6694d2381fa047a690c11f1a3f138468a4d1d89ca0d82324c5d50c91346e68083ba9a3315fc2e94d17826e08da680c6210c8d334e2378c82999311d464145ff8bfe177a663c4db068d330e68a84fd197318ec30d4caf8bc21632656c5910c31327e09f86288ae302d424185710c9132661fb8d00991b2f741fb8be8991714d4638c3771a292fce17d8ba28cef2ddc61e81c9182919d623781e68ce708dc2e386248ce313ec1f884fc8cdf0fdc6524669873e322a0f4c18503d1014e13b8052876f14ec1db46678a663322331c3f1193119861f88c9e8cb70e845f94653805a334a0edc25d03b5193612b8cc6851309dc144464583a2330a321c2771971018e21180628bcf)) (q (ReplayFast.packedGroup 6 0x10e402d80330556073c1278a3b14b628164c58c0112a916a61d383a9025a0e4a2acc5590bbd0bae1e785a8817f035c1d583a9140a2b9c1758cdd154a28ec05f848b15f628645748305158a0fdc6714a19874e0ea450c839107262b14278811307ee12ac67c860c940b2bdc5028a4715d129a619e82f51311035e19780d694330c1c5624a0584de2b8c57d8ac50602148450c426f84de2814573466183921982502c3ab07520eb415282a300320f7417849c19382178a137c3a9075a09bc0358a0484df09bc51d42ab89e22bdc0898d5084f30ea41d68073086a0aaa137c26f14a62bda137c279158a00bc062827d05fa09bc667427995f6046c574811305fe29a413c8ac494d30e9c1d480d989e20e5a06bc3a914d20e9c06c84f1072e044c1c882f3061228ec5628ae715f600dc1fb80c51a12035a06cca7d01b228ea53eca6914f30e9c1d4839304a20e4204dc12d1409026604c809b0aa129d632c84d081b30bcc57d8ac507560ea401b83f71922178c2ef85790c56036425580bf018a122c1788ae694d733e42554a6995d229a41288a6b07521ffc1b587ce94d70e9c4004a6995d20e9c534880106d2201a534c3a90ffd09e61d483ad00d60a8c2238a53140a105c53f8af703922b6c13c83f3192a333a530c09d1a9509be66680d683b3150c137809d08ca076252dc30715f510de2f18565086e176c2ab85e30aca17642a984030b4e010c209805508b607fc0b28d5294a70ea41d68a4b88520a8a523c3a7075214241c84497892e13741034a41873e0dcc25283b719d2133a519cd59082528b60258192944f32240c74a19859a0d9450c4a1d89ca0d6a50cc35b067a2622508c3ef0315282621482a693db016c03e49e98722042c1cd49dd82160d8a4e6c4050082064a2d3c40300860a420cac405032915562d38554938315e406c44c38986361a2cbc0190119080e2ff828682ff27740bf8202893314f413589e9099d080e10182f313ba2a6450e80c3159a124424c42038b2e080c50e491780320222489c3f90922063410285ad0b25080e4ee820313f2244c5668db514ee0c1455d812d060a2aec130826504be094c2848ac7038e208406a87dd0452213a489c05713f236d44e6420393f2270454c89f91226030c1308265122e080c24c8acc938336d453b89c100ad126601a83f90931244e6da8a7700ae098c13289c11225165e4ee817f82fe27b46df8307141105fe6df817f14320c1c554443f994206320bfcdbf142205fc51c830715f105fe02b8405087e165c5198a4107f600e413b805702fe124417d818d145a164c1e68417084636dc51345978602290221fc303060e10fc0968aee887f0fec01c818d0b2e18dc12f826104a613c4577850915fa071c20e843f08fe2a52508cdb514220c1c54044999b720632064c0c90931283e1fd8039031519c61fd86708933126416c4a0b899e09b44f4c5d50cbd16ce10385b30b1d279629e826c93bb293c52589dd04c2097c5058a6b018600dc24889e90c9e15dc06d811313ca094a4f4c3f7006e098412f84ab09e2094c0898d0a93cb29ac24883f7006e13c4022ccff095500160bf805d008a00124eec9dd1415274622b8192939b29dc4e0c1d51509198620e8660923f07c40fd891e923b100c2094561805a0a1c2b080548bd715642f5463181fa33822d4c3d908a9095601685650bc60a120c4c1b71b8206d202bc05703120fbc1f68a4e83132b041fd8a6480af283c12a863103122b0456b803913ca010c0c6859b0ac6015c02a826304ca097c6d98a7d152206fc2d4822b123a23c446188d303f22c14477853b058623b248ec26304ca07d446788c10a7a2c122d4c26504be113642781f510a910561ec844c8313283c31882551382247420a81891b6629dc0df8a84882b2aac20185950aae104c2ca85571556100c20a859b0ac6164c2a98aab080610e4132825f0996275c015804300aa0a4422d85a9150a07fc10088c293832b34507891d94e218c232ec3cf07b21142319c65d01e516a60fc8d6f0b52076a318ca4f0c62154c2ec8a468c63293c53289c10c66294c201826504be282c01b89e90bc615943188a610606104c4e68a490086015410081f9123918c63188a6a937f11e420946319416293c3188a651382294c2018307139a010c149830d137e08a452d49bf937e03c44e84a5b877a0ce252bc429195518ce31985e1148f190c4e649e9806e0a1c4eec30714d5270652989c11399274667180c314952706201804305e609dc32985d90aa60a4415685db0aae178c2b2802d00aa104c056847906560b2a4dfc26304be08ba318ca5314ca098c13284c7045627340ce819f005a004400983d907b6292c31882f3050e29ac2ef84910c5612a2318c26104ca06f452381830086100c13b86430bb2154c1488293055a0c3415382ed14ae296c2118dc48b1b0c1c67d4495807216340c644378086015a12ac25515562b045278ac70806275c01589d10319095624a89c1092218c412a8a531ba22b744ee8a75086e10746e98a7884ab18c412a8a691ba227a22c6c5950aae335a12ac631092229c44e6802d137e100c0c1827704aa163452b8dd3148e10741e685d9198927064e08aa294e300e4538818c892b12544e08af893a316542ab841308fe2a124e0ca99153a292c55380390c2e100c2ca85570826) (ReplayFast.packedGroup 6 0x290642a81f7109d28fe0b78a328847108c51dc1530179171e67a8cb50b8d28ce2a18d330b8d18be3178054946323c44f6c2010f111dde3bb81f903ee1dea3bbc8c304021dda2b4c56913d9108e1e883cf0a56050405e8423014611da50dca1b0ef928ae25884d0944f18742588a7484ab00b412a4a2583f6224250dc20111c528663af820110a9095612a8054942f33a41dd4a1381460792240c61f0c7a1202466c1f5119928460ef847693ef01a404441418282053405e49f1805a060602089cd030201524efc4910186081a4e1ca33050926a61e883cf135126fe0b880bc937b030c10249ab8b22195426749a983be068400881b881370bfc04d463987ea18e24c9c031144d244e0b58d3c895305ac25448498a6229023ffc3691b0912561f684948e8f36245c644ff8a6613fa396c1631b291a7e29a8d6a883f058c20f4661806a0632329c3ed1a19188e0198286876f0e7c1db456583921592305c02b142118060b08d468bdf058c64545d784ee194a2e3c5430bad0e261d483888b0b088c129456b87da190a2b2c059083a06b2105c4b1041501960348065190504a600c800b017604a4043435f82160d7a265c5250a3e127c67544a983ea099c2c281da894f05c4050815888fb0c041838bbe8553030c1544445880a064a072ccdb034603946824423875a02940ac442182ce03ca20fc36b1a2910460b0816b02ce1d1a1e5c2cf06de2eea1d8c09708b60ada1cac06903750df628b851f0a150d0e0b1811e86830584691433f8a763602102c49104090cf629d81690c02363a188c3ab07520dac4c9430f875620f2154c0351912063214bc53b1a41018e0be86231982018a149ca5515c22a7c0638293060e2aba149c9df1b8e1664315802b0526244c2ca85570b2616b424883ef1386017c1ce84a90956321c26584c91b16125c2dc8a8b0c4e11f4209429381862a7a148c251001109e64df82ca80bf182c20180c700be0c1c570405f818e00dc13c805e84fb00dc14385d90b5a030c1028d8b19c509e61e18d168303115c2af411987ba0f4c22a40e18aca17ba063ca43009227c40708a3f000a28341f78a210072031c1e98d1705e60bec66e8a30818f283401c8a43018e0fbc14283a9055228ac13d83ef02fa28642ec85db079a155c2118a1307de286421589bf08a10386506800514420fbc01c82850bc616740c581cd142d031e2488a1a80ff11fc4fb40498092294c0248279000a28fc1f48a191426060420e80c700fe0bcc1848a311486288413e80e080ff09e450983e9144200cc03f40c7809209e45098a3f146e290c0638a2080ff0a1420e81c900b200cc03f40e1891e32bc66740c784ee0c043308c93199d01fe1d383a90bc617742b5863700fe111408984f1072901ee21581ba80bf100c52a4049809228ac5128a21006600141f682850bba18dc2f1856b00b60e9c1d483ad00be0e4c1c88a47022613c451f807b0836171c21e405f944200cc00283ed050a176c2ab85df0c56178c2b5805b14320d941d383a9075a0bcc1848a431462123c02f8411094e11e427882cb072e02b4089807a80bf288401983ed050a178c2b585d90aa6016c13d8a19137a0e9c1ce84cb1396010c2d3829305620c3c19787ff13560d0c1a0872d0d3e19a402f4049800a28ac5128a43146e288418083eb00660a1c2ec85e500b601d40a48151025e01241508421083e0f2c1e4829f1432154c13d82b101c2031c14980431395031e18083eb00660a1c2ec828b018e1542070ca43146e288418083a9059a0c2c4c440c781c20c041f58033050e177c30a862b137a0e7450d80c7023212bc2544119862a181c301858b0c4e04641d8837c8093286418083eb00660a1c2ef862b0bb2154c13d89bd073a0cf419f8a1b030612446d384c909960f3420f82970c5218144248311062a01241484849874e0eac1d689a906d6212250cc403144927166af82b4936b0cbc40049ab85a60a2c2a847ff874e0ea44cb8d990ffd182e2018aae8b8f02b423c82ca8b07072c54743498bca2aca08ac3a707520dbc08a426f9a02120a08ac375132d03261f78031031502be19e80c880d70ea41d6806a8137123c5358c8e800b2b1457d826f000a00e4533400595f60fdc14385df0c560014247809b0951017e0b48d150c3a18642be86090aba03d41a4805f015e01ea04dc09b15f6001451d82cd01e2131c66f811506150d1e67484d0822b0e9c24783f7050e177c31585e30af20ea464780d98956035e08980d8800b035c57d83f7050e177c31585d90b5a178c04d89c5073a2a9451d84910af20fdc13b860d018612ac254815d01fe125c103820506e20d1c06e860b0c1e16e42e3858b1b1600146a240d795f60fdc14385df0c56178c2bc85d90b5a09dc04d89c501ae2b9c5528183092228645748a3b0c1a030c254815d022a08142c183770955160e1d383ab073a0ea41d689b51356038c6c780990c06160a50ccafb0bbe18ac2f1857907ee2864278830907522a941d383951476044c3064a1995f62a944e0c491095517c606f81690a6a344c68a40d795f60fdc14385d90bfa123c16c80c5147502fe2f882888137026c57480bf158a2a9451d80370606030c4e082888137035c04d42ab80821542137c3071475026e1d383a90726026c1d483a707260e441b280bf158a0fcc1378ae30836))) (q (q (ReplayFast.packedGroup 6 0x286a36fc6df0dc23352579c51f0a4a0b7424f4ab7956e23ea465c4b511952ade53e8aa9947e238a552c4b50c392a76115885694a7365c020861d0052196402a84d115ee157a028c0dd019a36440288a2a8de3137407e8c9e8d37035455246998d321a6c1f246ef8dde1bc41f244b5896a038c28f85250c06294a53fc16901aa344c6734317830e0614509428b82d21d7c30e86030afa12bc06f83171a2203cc145802900a92956172839294a70c54521c2cd093d28c6126886293631e240fa88ce8eff1dfc3c2486f89ba129427d477390de07c43b9496386ea2092475c06d037122e6431887103de224a440c36302960c7a439c25d114a22e41d285310496085c11f881b10e623ac440469f8d3e0b1c04048eb813a05745ae47618ec21e9a46ccb691551232e2e7826a8d3f020423788cb0d3e1df43b0c1ef0f1d1a7e3b088cb0f4d14360b48849094a143434f48cb8ec2020423788cb11a307ec0f8891a91971d84040846f118f238c0fa88c490cb23940fa88c68fbb23440fa88f28fab1f740fa87de8eff23b40fa88ca8c6718cc2674767896236923b0c2230efd1d7e29d83ba889b11343af876103de1d9a226c44d03f607c4432409b81aa129404d421581da08523bfc08108de215c3b481f110cd155643881f10ee9101e3e981f30fa90ec63e981ff0e91060652a8d18809705a429f87ad0ed61ddc02581ff0ec603740668d9100a306046cb404b82d214fc1dd86190bea0e7c3af86c10d8621446b680970762096c06e80cd1b221574203804b1b2e014406080610aa90206040877f07f921665ec81c116bd1dae3b581ff10b11fae3b781ff10b91eb65798a4281c3010c6d680e100a91e960e08b548eff093422945ed8bda101a3bcc2cf06291dde0b484808bf31e5c3bb4081810222742fc81fd0102215a32ac0dd041517e604088848b7728fc42e41e386c20d6c08682ec810308ac64581a7032e17e404081e30b6a064457085bb03f6195455383350ea91956645847503c60b2a2ddc08112b916d63d281fb127d078e11580811916069c0cb82c5034e064411481e30afe28fc4048aa7137115fe4be87f512ee123629d8d9083c724fc3f58a5b129102061158c8b08ea069c2fc8081032e0644165833503fa07fc3ce8afb09621d346c585bb0b6a181432a853903fe07f4192832b077a133c3d68afd1b1e0bec17f82f71765020611582290101026e5d081bf173902061fe8c8b08ea069c0cb81e3033217e40fe819108a624d44af81fd0fe214e427882c503fe07f43bf8423010205a40ae8251106102062588d8b0b6a195429c84cf0b7615fc30285b901ba096c1f3852b08b216f407980f512c600a41d28627091a1de408980810136363c4b8477981ba362c2dd857f01ea03cc01484b10b6a195429c84cf0c0a20c43bc80d5064612ac4b8864f062e0a2c55b477f82b616f44ad463181aa18c23bcc53901ba362c2dd857f0b7a03cc41880d512d117e654e822b1916069c0cb88d90ef211d40c88a310a7217e416589b111d517e646c8a310a72322c1fe81a7032e1de423a877f03221dec16584530bf223ae19a8a528bf3025c258825b074a147c22c816501ba362c2dd85b90bf204fc31382b501f60d1414a88eb121f0e041b048d9953a0b1464581a7032e08ac46c420d9a620832040c3d707aa020246ccbd7034e0644114890f0a8229fc0b388d8921f28fc4874a7f947e1f9246cca3f14fe23625ebc1a7032232540788bd6992b23b43ef81690fbe23b446988f10a7e16f2645cc870f0f1e5c3bb8787119b23344774c8988063522643c3d1079e0b0423b462f8c5e2472240c53f09020eea5ebc2290fbd2efe07e8d5d01e52ade2b1805493a327442c94a4184021df23bfc8e504021dfa516c1fd0f4d101e2038a2c8ef3234c100877890bf2adc520885e976b03f412388de823b04d408e4b8d89ba364a5aec0fd09ba2a8a270c66509f104861bb85ef09c204825a8c3070ce12c163ab81ff101507e63b881f910bd28665128a1910bd2bf60fe81ff0f552bee0fe81ff0f652bde22b84448c6b14f431a4af38ee607fc45e4aef83fe1db23cbc79703fa07fc0f9878c95d322740fe888495cf013c0d14aab83fa10ec4494aa995522aaa31ac1670c692b8e4ae81ef12492b863e481fb12f92b765fb81cf16a91dc63b881ff03e61d82512ca2503fa07fc3b34adb83fa07cc48d4ad7931a10ec4c84acd88762582562c3770b8d2ade55b81fd03e6219255dc10f04792ade44881ef10d9083e027820e956727c45fb4aaf88762282555cbd703822d7252ac0a714a9167e12580088827167c2094aa9839e070c5a84aa78a7a26c60b38a7e92cb28fc4d8491f896221222fbc1fb12ee25944be816d012e14ec15b85f707751dc63b881f110d91e5e48f87b103de1e5a512ca250ee106060148180954b03fc670447d976a11f45e24aa38962037464f4a9f8a7605a41dd4a9d91de08ac10c82291222236e46d87e7153314f40b3826b0b9e16e46a08d8a909f136c2c8456d8ada064a2f6c5a30bda3212107c20f034507e63af81f9109d2a36033812301190d0e07e83429517010c2b04a8391c62a060fb88c494ff362c6d1826a94fb088c42b4a7580522c5a325c0990c9529ae11c81ba94cf09ac53a85ce94b7059c5194a5580d20792529c7df04021d2a521cd690f11) (ReplayFast.packedGroup 6 0x1d946d2843b0cca36741bc832b03f1012e23780cd0096157c51f87f480970334237855f0096296c4be404b856e0864066804b08de074c056894702d21d7c30e86590a76014215bc0cd041711bc44e40cd80c207f42af80cd12bd03460e681bf173d033603080cd03fa157c3f840cd8096074c056806103fa12042af853f089e0334128820b01a220a2105c1690ebe187432c853f00a1034609a80d1126d04d653f8135056d03462648af31271033603081fd015a122c0e9851f08b20344206896102d21d7c30e85b90c3214fc0fe839f087614343ff8777081e096c25880dd019a16f410585911b2e273406185a1092d103e49b893b06bf0e1c1af440d82d21d7c30e86590b72186429f839f10521acc358883704b612c406e8a2b041616446d28d97081a103c06184d90b6503460b4875f0c3a14fc0fe80d11286037425a8a7f12ea2bcc4b740d182d207f422c843b0a1a1ffc2f680d1019917b628f8525126e24ec16f849e890301840fe804b090235ec10c87d68903113c2af821900c207f40b4875f0c3618ec30c84810bda204a264c51f0a4a290c19e44818a7e01840fe839f08b2091443c825111262aac6d284dd0902132427c45ed80c2149410c81fd0a3e127c166833d11160c8c17288890d3622322afcd7b00950ade06a8ce0809711bc030804b056e157c1118ae08abf0adc340844f08de018434485b50c660ebc237847503a611640fd816d0afe1d7c30e8b690bed0ade0258061056e088c57d42b78a7e01840ff81fd0d02113c23a81d308b21a243a6879d0d0e1ea4345816901ba03343af85bd1b2e010430e8619005216e425a85f500aa082c2f682b70abe030c04c46898446012a340c219009518ce51f87b08097113c237846b0c66012c3ed847508de229c3dc853b08de074c22c82330d022a9443a46818a7608cc04b88750c3236442fa8ab680970184237846b0a7611d40e9845903fe0ec43b1816900961d7c23f8a268c6711bc10b8a18889f1a0434f844f0c660c5c39b8cd48d03113c31982190d3e0c5c66a80ad08de074c0308d7b0d0228fc38d46818a7607f434e870102d21d7c25880dd019a294c6c843478ebe12bc1a3463388de018434f863319aa088c2d84633844617e62fc869303f61c622fcc1fd03fe1a222d8c5b10e3607ec34a45b183fa07fc346444f88de018434f844f062e33546bd86d503fa1b2a227c69f08de01842d8846f1432018434f800d030e006c125824d010a113c46c45b199aa1a040ff86d48b5f061c0c28d768af72c1440e446b8f5a22f2164c8bf03fe1dd20fccaef1159018654e8060820b089c226406180c20cbc082833500c10416082886104520182082c061020a08a442e41058d3e1b84030810503f223dc164846b043608a4370816f10a212c44248251117111ae34f86e10592258c2e342c984360e7c22c82c9048a11ac12888f288d712942d742c98dca11ac23486e707ca086c469853b1046339c30e84b5065223a2119c16d077507e61128060820b018437082250452217a030c7e100c20cac370823303f22444030857b059204122bdc24b03f208cc488890b0dc2233c2368905013a0e9412e882702ba035410b823f11ba16c4470423380c215ec16482328af715ec37088c70ef916be29888c311be234c12e84dd096226aa2bdc24b00c20cac03085af046618cc164823308da1b8436e85f901aa20842bd853d0db504760ae811d04d51b6e06a815d04d6173c2be80f301ba23522bdc15d11862394469825d013a0e9406e80f30af62ed42ae45f98bf21d62319c6e10b5e018411986330bf20b243ac46338dc216bc03082330592057422682190db614c436e80d5094a18cc1a288d28dbb239c46481f50f011b6e3ee878a8c6703540b383790c9a04762e785d30afa161c08e45af8b5e0cac03045af849a088c10b85ae8b6303745df45af9016216c431815d01aa14c42528851068b03742588632846707e447e406180c207e416388fc80c31b842d8810500c21f543a54105936223c2030c6e10b621dfc0308a5b0ef5018637085b10efe14ec0b4839f03f21a7c22c88cd08da219404b8d6d0ebe187430c857d0b7219642fa82b710421b6c12e81f50dca1b9c4698a8319d6037425880cd096a082c5158a3101e615742c88dad0186018411983450b5e041236dc1690ebe187429d86dd0db623046758d9116d312d42f64a838dca1b9c4698ceb096a2bcc4744a3191ce101c46948218dc2086422645f9904607d441045b1974216c4111885c8b63092c3f08223101608fc0fc8a310a7605a41bb8d150d82214c3618462880f037453f41f996d21b840fc8223044a101a0fcc6e11506089c0fc44d782d221220fcc1f916d103460b4839f0962037412d853906ee345430e86190afa16e46d2859101e6082c6c584d701a200a4103804100aa158c2d841f98bf20b140fc45f9849617e45d0c22310c117e62fc84590a720934111823f10ba202c431839f02d20ddc68a861910a212c46d28852889f1094227411d823a03ca5cecda509ba199427d4b698dc22a0a2fcc6e10bf2087c541460b805632a43054b5f919207dc4734b5d884a11422fcc479042e217a0fcc6e108f207e411185f895ef296c4774ab78bda0ada53ec531094a133a370c46f0dc223f250dc00f003a02321afc2df06bd1b8655b82c514fa)) (q (ReplayFast.packedGroup 6 0x182170c1d11795028611580a0823b0b8421640a184a208341be83bd041a0df41b2821900a2088c12381a7068602846bc80bd02b604742e883850c62256a08ec3650682191c2aa8385023a174a25ac36b1311047e60084b50c82058469a8d57023d18c6128824712be1fc44aa882d0c62252a2e8c24704a210b44ad895f12ba14e468a86190b7e238c48d882d129625640d58d26823b300432088011316035408e43418aaa172c2df8c010ba1047e1a0811f01fe253a2e8c8fb132e253469d89228b57257c4ae853912b60ecc30c84e311c6246c4a9857f129512d64db8951121a24c42e885ab1a7510b625a842c8c8f30044cf46419802210231ec00d003602322e8c93112a226b4486857f835629822aac2e113ca1a02264cbbb05f62eca241c51f0a4a127a106c22904a208321dac5550671083633382c5084a11bc111843908b21144040822b0432069c0c883b509b20d9418582cd0646120c4d184c90419120e342857f0fe214e424186410c0616e46c78d8b1271136622c84d90ba225e44be84b5080d174622c8681180217444dc863d0a81136626c857f0a72120c32086470b7218841d987f31b1624f22bfc57f127d1366170853d180209b42e785d10b7218f42a088091b1625221dac459076a268c4af84c9947e19b442643b58d0a1fc41da85390906190432385b90c42362c414893d02c61d7a1dac4d9076a1322342c2e1147e099c2e8863d0a82132440445418a82120a333c4850ccd1a0e5f98ba88aab15541c94667884a321c22844078a7e199a1dac93f1066101c4b5426f84de0ed22a1c16f0a8634a22c3c53d0962282a08ec53d023a161a340c2e1196e34bc4dc45878c42161c68a87ef19e21f42334c94d0356248a170c4b502ce05843e8410d821a0b82319c9dd072104d625781348c4f14ec50b833e8bf30e1428545f7894a0dcc6b345ed86f234da2dec53118e116d61c18d1a8b67025c04a89288b6305b43af45a18a7635046c843478a760d1a2afc31b1a1d155628f8525110109ae29e826a8a1b0dac4ac42e185c20d8a26cc53b0a7a25da265c53d14cd0b861b082e1073512d60b784b4899325dc5538948896b058c0b487cc8287050c51d43bb879e0eea216c7f302ba20c2106c97d12f225cc41a89410a7e058c10643bb87a211da1a1c52b0a3e14a428b8342841710b415341ef872e0c2a028c061077607f4028820b00c20eec0f7805110cd113e21781b887770144025822511090ee605e80a310bd0d7e03881588687336c0d2412182c6048204dc4af17390146114804b80a2026c44e809b00c2012c0f780510446257216fc247036d027618484ca80970144025892501370b1c04d8061013a07c43a7429786ee36341af85c5039e161c1a1409d80961fa404dc2970096027404d806105be07c43dd435f9b1a31f46ce42df80960a5c04e809b0096249a04ec2df00c21e5c04e869f0a3e0ee4342878d0d061e6c675835f0f2a0b0c3cb435f958a14342e3875b0f220da41af879287730eec030429780960184126829707720eee0fd891a87730a5c025878e852f0184126829685bf018414bc1ef03e21e9a04ec09d0f3207ec490409d83e207bc3d9409b813a012c030809b03e2085c19582230aaa1d8c3b6824b07721d5a04dc24b0446012c04e8061101a08fc1d8887101360cac435409d849a113c22c809d052e11b4111887311750a5e04e8051044622da04ec44f04ba014434f8459073e05a429d809d04960a5c11f82170446203c40f86a50d4e2044258891f19d61374313881715e612d440c42978496088c40e4135995a0eea04ec53b02d20184227825d00a21a7c22c8217044608fc09a84c908da0a5c36c86d7115221dc4588ceb0996027406e82df092e22d214bc53b06ee345430c861b0b7e18ec6c6829710fa1b1c364887f19d60b7c26544c98a760e7c12e88bf10ea220c2588b8d1b19125e1b580ff0cd10a5e1bb853b052e073c6b8444f849a113a240cb9103862e6a227c04b089e0144025869f08b212042368217047e088c24b86fd0dfe24cc4948915123233ac2658531074a096c25883b909ba0b34495862715e6180c6c7892e892f04d4438853b02ba11641bb8d150c3a1864301860910d613243628496899314ec1cf86f70ece1bd224bcceb09962bcc16682df1b1e356c4964481844621b2227c24b04462032207c3771a3e1cb209ac53b02690146207806103e6012c028440f80960184111821e876310bc0db421f83e6219a028c1fd1235012e030846f009601441d8821f0fea20240fd82c50ea90ec61d882c5043e012c237899c8763087c028804b08de018457083b100c211bc50c869f0bf216c466a840f03f6059c29e83250f86086446585b4881f11bc4ae43b192ee07ec3e2421f80c2012c02881fd043e0b144ad421f80c207fc0fe87a700a335ec028846f043e088c3ed421f80a2088c1d8405188de01446bd822308d501461258d7b049a0144025846f00c2087c10b832b0446207416481f9128e0ee629883b8843f11bc23a8459116e212c4d689bb0f8a087c0ae83a50a62025c4a4825b0962037411f86f112a110360e681cb16990ee60ae80d5094a0d12028cd7b00a10ade0ae83b880a3088c02840cd81122362028c53900c207fc025846f08ea11643b587eb074a085c3b1824d049608fc25882c9160a) (q (ReplayFast.packedGroup 6 0x8cc65a84208bdb0e04580458986f216242f645e989ca0d8a259c10f09650b561fb82d486930e7c4c54003874a0e84001429f80660d2432940038bd2154c2f985d9053e000c1424653874a0e8432945ff86020dee1d0839f06f50b5617d82870bfe0e841d1848f05a90dee27b837a853b0e941d0841b05390a361d283a30519194e02d829e851f010c14742a188360a82324c859039606fc5b5400b8016245a323c00d00360222320cc73034918fe11d8d748c2711bc63f861303cd18f600880a7034631fa24dc49d093614b2318c301060e2e62317ca09088e029c6414613814e06ea2b8cc7d046d139e29884dd1a8a31f427d44b989ce08f225bc15f0ae109b60b581fb04d911f625c84b707c902de0b58d2d016d10861008d2e85ff037c257853d04da173c2be86030cb210846c782ff099d08ce29f823286a30d44623847c83db06140f645bb86da0b3c63245ab8b7616ac10081fb121116ee2dd87aa8ba31f240fd89108b771efc0fe87808b57239c57e896a86a30d44629455f91e22bec4be455588b6020216fc2df185230ec1838baa882b0f3c20a454186da12946274529985230d417e8baa886310c415144ad8a3e144c244448386ca0eda211c04308fe0fa4317440986060bf45c241f383e618fa025c8d900950606217818083430fec0d043e789ca243a1e8c3a51389012e5e5804b18f607145bc43bb92d220bc1b58966876b184c2ee437d87f629c21a8cc6705fa2f121a0c2fb060e2e5a193c3f7006e0c1c67f84ac85cb17443418c3685bf0b7c5d7830117450b7e1828303185d0006163800084df028c05e41c78a7e09ba0c0c409142103b61f7804309b1012e5e581c718f50006162800106fa0d940c082e505be00041be836501da012c1a0824d04190b9600080ed009602b40e98d7b05ca077c10680610c5a07340e7855e85cb03b400083411af6012c1064181858a00041be818105be00041be836501da012c126885f16f2108c5f381c5182d06061b2800101da012c05681d31af606040ef820d00c218b417283b5180e2acc5e441819af6028c00080ed0096116405e815b02ea0d4446c8180841b2214600889a8103020469740c98b762152040c6490a81000605682c1058a2d741f380810776074c06484c7064e0cb410e852907a21a4c000820d090514a61e983e7079e03b402580ad0a56147c294820f034605040088013094e2824176836315fe0e4c32086310ba21552064c2c50191157e5aa8b5b13e22d3a1a8c25106a2047444e84070cda223a211c85518022172064cb5d01da012c056842302ea2d7404083e715fe032417986890aab142432340c996ba2bfc0408339061a15545818b33162a2c945978b09164e0c1c32985d90bc6154c2ce8c8501922c7c0e289a9164115565ae808107ce142433343518f96206c40e8169080d060642a8a3310b903b616380ed049a012c128824700a2217c10e847301460d440c0451787ee3022076c2c701d910b61fc8c3e876b157c2aa83f907de31ba1a8cd79034506861f983ed180d047e1f783f507f63142076c0ed00961a6412885170a3e142c50d863d1af206841b2824d0b2e02b42958529023e131c1968333066e0c9c1c980b901761a3434983b501de05641a88a8d004a10b4241cb2719122c52216c68d041a1a0426c85d11725085661f83071759047e05680ed0d32094428b851f0a16286c31e8d7903421a3416280bb017214ac294811f01e20cbc07b839302b20d4410a8b23162a2c2434580c31b550856346820d00a61a5208fc2c50582012c076869904a2145c28f850b143618f46bc81a106ca093412380750a4a08bc10a83b5070a0c24241811f0b550686025851f0a4a10240d081a308e211d466a8cab0436127c184821d058a10b234cc0ed16b91a565ee855f18191a4e5978be50abe3042346cc8d07f20fec617468b8d162c2c58682fb16251a2e345830705fa2cfa345cb3b05fe2cd2340c81719ca2222076c3fd04a203b21e8c3d1165e2c545928495164d0f4626c8bc717ca27c45ee40ed990e0b14056859701da1a041e884751956142417983d307ce147c18582f106c22a3401286470d132c5468b8b248c8f191c343cbdf15162f72340cd7907a2012c1e783b50346284c1238394876b086c10e833881db35e40258c87058a02ec1e8847501460f9c1e780ad0a5614a41868329064e0c8c1da8247072a284c0d180ed02b22a3401286808d0b28fc4c546818cce2cb45998b09060a225a333c64717ca03845ef4647831a13642cd80430bc2308c5d28c3106060a1a320cb2d164a2ca45348b2a8ba3174461b4631974e2eac5d18a691751174617f8307184d165e005859680cf019c046448389060ff466a4215842a08ba2afc04109b10b7e21782de8aab01042aa444f83be113a2aac3f509b300ac654818c85cb2d840e58bc885c300dc1838c98841b010c0208c0e814300d4585406387ea0632025c2c7045208ac12882c500960284051831708ea11c4111820d06fa0d941fe82e506120e1415182470906335400e8a1b1a3206ec0c8819709b2012c239847103a6018c17086df0dde1bb42d0869880c72d4c5a48b7b16e62d8c0e3806285cb028c18b847508e2149419c8393076a050c18f828105ca33521dac393067214ac29480bb1956157c1da442d867229541da434191b2) (ReplayFast.packedGroup 6 0xaf438f4207808e1c8a0f7c5390502190c3148193895e12c43508726827b1cac39786a7008e171c080c3670e4503d6258870481e709fc140836313d20d6a023c73706461c9c197804681a709fc15d4047808e1b22060c53b083d011e060804703261caa023c04701820a04185838b0e5d011e06080df095e13c417982810a7605a402380ad020203d41858365076e187430186591b1e366c26784d105a2010c1f581ad0956193c2b1828a808f04f4060816901be0e8c140830b06ca0edc02386190cfe034c079855d012e025435c83cf0d5503ce08182470d5d034e12b825d07aa1aaa023c16905020c2c1b283b70c3a180c6c782d305a214ec06f8047092e095c12c825d07aa15a411f86f6808f05a4140830b06ca0edc30e86031b3613c42208679008e05a406f82f304ea03cc313834701a60fac0d6864b095506b61f585eb0bcd064e1c2869a827b03041c78281061503ce140816901e615f4185861d0905030619780c082730a0425784b10d450306060832b0e5d030639c80c106ee14d40b18d150c3216fc13f828102722b141ea86fb0e5612cc3878d8d0dd504e608983af05020cec0f740c18042005c00e800f07c21cdc06081018afa187454f40c18e720bcc14080c1098604041858365070e04e4257872682730a04261867d0a6a05a468a861d0cb2133c25184a109a2180c13a8139027a360c07981931b1e1c9a0c9c02907fe031464785730aa617f41e682d708be169c6cd413d81be1c9a09cc53502d2345430e865909a2133c30c86090c0618841cf8139040e064c07a813d01be06b2103c1690a6a345430c839f01e617c409e81ad909e1cf209ccd8f0e7a136c66381390c51064e01484a10c3a180c310827504fe031464785730aea154c2fe85df035a0b5c2eb84db1b3618a402185a715620a642a8410182d214d41798275050219ec34e86bd01be360c079802906160d9468a861d0c32180c32c85f51b36363c08084cf09a2100c02180c50946323c2b985530bfa0f342a885e7035a0a6c04c845f056903060b4853505020c2c1b28d150c3a196406086450e0903060b48535073e09d414085b90182040438280dd096219545158d8b01e6133c0c180c307d610140208029191e0c2c2b9836508ae16b41e68d15088a081c30c84611b49040624984a1099d03062dc860302d2363c06080f301ba1b52060c1690a6a0e7c179828100520c2c1b28d150c3218940c980c101b615cc2d681010d8e040c36a82078962195410384ce820309d413f828109660e1c357867b0d5a04041558d8a832718241b2802905e609fc1408cc70d8e12cc1c386af0d3a1ab46d284d10caa160c6c581d707fe030c01f819301b615dc2d146c786461cf219fc53b0502133c19f84b10d8d1b5619187068d3b0a0425784b10d391b2e26d84fa8be7116c2f942bb814a0aea220c097012a1102364c021002e007400783e08b6f18ec2db462387f6188a101c1510a5902be01c83fb040602ba207c535081d190e22e845b08831bec1e7871e83930fcc0e484411926190a363c70b09861d022f4c27f050217a2362c3810d350f561ea8d7b0ad3008400b801d001e15a2359c24b0e2d1ac610881a28d4f093438b46a38e12130c39f46a189861c121d9c53b07650f56348871704960f5438b469d8d5a130c35e469b84fe0a0450e469589ba1a021efc45b080d0f5634a869b07aa0f7c12684548d371ccc34cc54d1a051a5634a824d0e711a561e786eb0e3e1adc0ff809708b635821edc3db06f20ddc39d43db8d760dcc35f438397162d0c0598c3a82170e0c08543cf88ea09fc05582ba8217042c6b241f7879e0f6c0fb45d18ba21dba349c37910811a2624d82ee8d07140c175468186ee058c6614667886608ec0de4653869e13ba212c425084e14b2322c0dd1b0517460fd888e88e3091c229420b884a10ac69541a19ac6082c0d041b3836611c469541a1888e079a08fc11f034232ea2afc55f0ba22bec4f6428580660a12086c10d072d07ae21581ea840f1244103443187da10144e141eb80f606dc03681ea8787028c0f542b988560e52152c027078501be03782b905490d4e1a984308c73320415044bb875612ea2f9c2010101160e12d80dd0b1511ce04b8da086bf028c5098c8302b211cc57341b5836a01b41af45698e2e1c5401143e18d461a8401142cf859e363a17fc16705fd0f5e1f083d708a9145e0c3804b0dd109861f6851683db061c0f641f799d612220eac3f51b52063a018c18f006215a42cd418b84c22a140c58ac703aa36d44fc85830be607dc13281b7039e105c31c8a4e8be72a140c58ac70be611fc56045f384be2a140c58ac703aa36d44fc81cf0a56146c24488ee8b072a140c58ac703aa36d44fc81cf04ca23120eac18b150a29dc0ea8ac7149e19140bf418b950a36cc53b818b037e293a0c5ca8500ae275c0208db303aa29dc527802b031605fa0eac05703aa29da2b6c16702d61d4a1e2c83b13220ddc4c542318462298a1e1c0b3084508c655f83fb007229cc1188a7b037e2a3a118c2310b062802118caf1146e0f141e18069154217cc2d68207046215b22f9c03507f232922b6c07b15d6073454743c581862a821e1c491154106b624782d8831701640c583c5078615b40d6418b831617cc2c983c70b4a06b22f9c9d1031510862a684888467))))) (q (q (q (ReplayFast.packedGroup 6 0x45e1b281510292080c097814b075201fc1b5899908b623e406381170466148428c850b087207b4126895880ff0d940a88149040604bc11980c702960e9c47d899d1082116c08b807f087209340f6895a80ff031c1b281510292080c09783a71082046c4ce8a0700fe0012119c3a70752081e10389a1132e0dc4420420784c2211c1b4883e8407080c1d48365074e08cc4d28207197e268447d899706e22104125895b03fa2a4a103c3a707520d941018233134a0ea410383a904c209d41b4883f049609b44ac4275908e092c4b0826d83fa150a130c36b06ee266a119c5210a32142a103c8f906d22402101c45304a2061c1b283ab0752165c17881f7861601161d4804503e307c41ba84b483e320fc1b3883a830f0f741e9845082970e9c1d483ad130626141b58838808301040218292822b124454d4045874e21041d381151315006e188830e802f0fec01c82fb0089003634781f704a21ad437481f7048e1c3403c820303ee094400d800d010a052c00a8187002d052e00a81f103ea052c372420389e207de1eb86470a2d07be0b680b483db07f404041e580f207ec489407380e610d40dc41db82da17da0d5c1cd1b79003e00781f6820f003c08341a1801e11f204ec00f0139064e0078cf68117003c04540e9801e03a2011c00f004505ce00783e4829f053c63c4165839607345c0414f839607345c7414b849a1bca09ec14f040504e60b1840e815f0bd4057413189ca17e2080c16f046503d61fd826081e705bc2b6406980d218fa054c00f03a6005405440e384b62a8a069c0390cdd030629a8296816f05742de409b87e610f2046c4e303b5007e6e18dc6802b1be40c2818714261be400f8015059606140c38674810f14dc136405382d617ca00fc0ab08ea07b200ac6f9003e005400d8185030e003418b8d9f1ac619d40f2852508b2147c048814d0b5e08f402980870b6a0cd4199871d0e1a1a3c39887030e520f8439a83a504b2137c08181650a722a8a043c18500360682029c6f9030a006c0d086f91b3e06140c381e5029a147c02986f9062e367c0c28d63030e079404885250b5e0cac0a6851f06ca061c11e871d0d6a1c343478703074a03f40af8087064a1c92043c187047a1c3412c872107c6007c18680e305da162c1b1860f0cb61ca2029c3e3003e06141b0832b066a0c9417781a70da61b3c36886970d4a03541e540478a7a02da010c173071a04ba00ec3f7050d003e007822b0d99005e0d58b62801f003c06086b6801f02343878047001e03c4089801702d21cdc29d80f504fe0a042598723072603541ba8bbb17660ce417d84c3068a1c1200bc0f50e5d003e07a80d3011a011c0108017003a003c13f82810e1e1cbc09e83e10966040419480f300a61a4406086b70726021c5c280790135014e02980c1811a1c3c12480d280a7005c0078021003a0f84056873706521c9c25780f3008e03d4397813d020214ec140827f011a1c3c25986b70726030462b8c45167a187402180530cb20fdc1f684cc81eb0c9407a80f3808e03cc39140f581a6023438780f504921ada07ac3bd008e1c8c09e836f0042005c00e800f05020cd41f080d51775034e39c80d3040e0db409e40d383de081c39b84a501ea052c069813102720abc29883a5050213ec33281930b21052e1de8aec82730ef462d40f5840e1cdc252853101ea023413f82810e2204e4259874309b613ec335865914f903d60a580f503df136c09e40f58e6e052c1038373076614ec07a8cb8829703d439b8207050209fc046871309661d141b383b30c3a196419f40f58e6e03d41034131840e1cdc07a82750e5e1ce4098813d811a09fc140870f09661caa098c737040e0dcc1d9861b0c7614ec36540f381e631d2085c4b109ad03d6252873881e7023413f828109661c3a069c27f077a318204dc08d048e1b8a046c73701a6011c140809b011a042c391872b094a03cc2618727077a16ea079c0470e46034c04d808d0e6e042c395870509620db42988a7d0cae18ec437408d811a1ada04dc0f3011a1cdc06986bf008e1aec25283db0a62137404d85f709f604c42b8409b811a1cdc06986bf008e1aec04d83d50d5606ac35440f3808e1cdc06987230e5e1acc04dc4dd02de17da046c113008e023439b828101360e64069872b0a821c8a069c08d0e71026e046809b09ba1ce204dc0f304fe0a04069809b0a3a0ef41ad40d384fe0a0428983bf06b5026e079808d04b21cdc023827f050204f46b2836306ca147c0a580d30e721c8c38f8531094a0e9427384fb035218ec69586fb08ca026c28884c301e9052e07e8047011a1cdc0108017003a003c39c87230d2214c4252815f0b120cd41f0413d8226011c0468737003a003c09e808702961ce4391869106f212941c1414b8502052c18f814f07520d941aa852d08b2026e0468737008e1ce439187270a6212941d1809a827b0b14079c08d008e03cc26a8047011a1cdc397872302c617dc39c408d827a0a041c4801d001e02340f7813d028217a20f7c1ef050204f41c4867f0d8a1afc0b687370a761a6c1b28d150c4a175429d824d0ad209b435441ef827a1b1439b82070e5e1a4429d8ce70c4a1754126856904da1baa09ec72b09be04f412c8737008e1c8c16183a10042005c00e800f0e6607bc19a83250c0a0f84167872684eb) (ReplayFast.packedGroup 6 0x92402a4065881a2d1c0e78b9a80ab02ac1fe8065029e2bfc115811f014602f40bc8d3f137e050c0a0862d0e8e34ac0d38199032e066c0c880ad03a600541328069036606bc0b98253091613c404581fd05e612ac32786510ac617842ce8055050e371c0218bee80d300ec0e980150c7e008c06783fd15fe18b40e9801504ca07f4179832305c613140b9801b082e14bc2a784f100d236fc0b24069823e0a240e7820317ed01960558229045634ac034806500ea069c0cc81970322028c05681d3002a099416281070046009404180bb03fa0bcc19180ef002e08e41298395022213c420b81310a5e0a240e68dbf18a22ce40768c428513047c14d826105220a2415542918bbe17743158637095610f4248847f17d9098608f8c0717fa2c6c1308bf683fb047c19c830d05220e6c283801b063207f43458297855e13640e68043052e0ac41838c42855f0a6c345834117ee2fbc2118bf485230abc0e6829705620a4c14842b198de2d140708c5c852f2f0c58880e1177102be14b80ae855f0a4414d863117ee0aae5f78bf508462c5a14dcc0b163a2ffc2118c0883fb07f414cc93712da1fec2468968852f0a4c06c40af98d231546318c41015e31b2149c307060a3132083c0650146074c00a8265017601042cb8107025a0c2c19c429183fa2552145c1eb03cd0a0613281dd04da01ec00b827f803203ba13dcbd503822d6a0c7c30516fd02ae11180aa81d3074c00a8265037603a40c7426d847201c403d418f8472005a055c26d031e08ac01d805104f605340a980ab0152033c165832b064a061c229862f07ce0ba213dc26d045208ac02881a70332065c0cd8265190609ec1e08325030e114c2628503003509ee22985030a0a091c128801b00f605ec00c8071002e0c74077427584a2114a136c18f014602f40bc8c9b137e32c40a0820b015a069c0cb819b04ca0b0422884530d3e140c2828d2b0c5e006c1b08453030e326c1158247098a01ec00c830d06460c6413681fd04660eec0e58dbf16fd07f60fe896484db2bfc1a880d917e21a2c07081cb08122df20c7c26d031e09d213cc5030a0a006a136c69f04da09d6148845284db0194695847100f50306441886d103a22dc06088be827303f409c4231846207ec0ff895c80cf019c0a04261886e175a12ac40b0d61093e4688760849308ac028424397222f6406d8bcc84670bbc5f8895484270c74205821301de0cdc2624231945a1ee2101c25500862ff20fbc0ef002d06d62018158831f082c228417d95b62b8a0acc3ed1385052600f81a4827b2fa463b8c3e822b2d646be8be2820707340e18bd281ff0fe433040f186b204f2073c0e7019d0396027804d002d036e183860d199a007206cc0d901b62ef41808bb081b70bd417b8bb681b313245e04005800a109206bc0050d11032e00281b4818f00141af40c5800a126a035c0050c81017e00280e4809300142534041800a032a00fc00519b5006e002852c802f0564002c017003627cc4e78005141a009c10180f101ad006e1be80c7009200ac0be8017003608c41d483ad00be292c4fe8ab504f6016c0358309157203140028041003d01ae00b814900bf006c11883a70752017c179830913fa2b2c5678cbd1572063c08a80c50b32264c31580d880bf006c53c82308093276c0248017138e01ac31185e30b3a283c0e589d48093005c02489c6802f017c00d823101b60c244f189eb091e276c4e78017003608c41d383a909e204b41cb40db803616a4118406b860e27aa02fc06b000a010402f83a7075608cc08180c701ae05f41f78dc703ee164c2cd859d0bfa036c19c84c71a91036e13d801b04620bcc1848acf1572045406282d90b1e0a6c2ad40d7803608c41d383a914a20fb412182f30612175c5368a5f0bc6177c07f80c50af218ac25580d701b5090e00d8231074e0eac1d483390722131c278832714d908ce002804101e2040c0638203194e371a101ca5114da04d4526406b80d6278455a8a59000a07de1fd804109b202b41fd83a7075a017c6e385950aae09e20abc5571239052600d8a47046104d61fb858c822f07446de4103820600dc01689ca8207288401489da81ff12445264045865a0cbc117401b874e0ea400d813511f6265c0a482cd008a091c128824d01fe2534420895b074e040c4cf83a70456226a081c161074e0ea44cb84df04b20eb44c283ab132a0e74257853d04d6174c2e585c90b7e16441a58d3b046e0acc49181a903ca34943db4045826a0e9c0228149059a0ea44cb82331342092c122895b129a040c4da8257074e0ea44cb84db075a26141d58995073a037c0b3864d0b9e174c30185c9027e0c4c158834a808b01141288116829305241b2825103ed05261b2830b022d03fe07f8103108209244a64135826a0ea4119824d147e14344164135826a088c1d48251147e052209ac3a9026a093c0a8ca3f1109052e17581a2829325641b48960826b22841b48898822f0e9c1d4807f80fe265c4d0836d131501fe03f837306ce266a03fc99106d2262200dc3650a42055c28c814902a2080c097814b046601fc08b88251086116c285843900361f3c0b4840703fe02f43ae401b8a4208cc28c83650296116c29f850b08720ea441f801b008a0e7413081ed105a090c415825909be0cc409a884484c308cc0b7824d1059)) (q (ReplayFast.packedGroup 6 0x13c0d24007800e00440dc80cc80a3002c041802500420144210824e8043008400580830112093422640218016020c044810500410156008827e8043022402880250016020c22682eb0ee611e4125823f042e00240cf8aff03d62284053864900aa0fac252801d1b7e176c2ab891d00410226111808880ab01540df81cb16c902ae11d81b6814f09ec0df81cb16cd02260058083049d02160a381550179020e1638025804a002c04182230ee1020e012824d01060094162808504960222045c0e503390226005821f0181021611f80248107088c012406982e204ba027c19100ae084411080510035012605d80b9002d00960be800b8016085c06240158156006a005c025044a009400a800b019e09940518a1302ea013c69f40258092089c012404d84ca079c641804d0111019e02681a2804b002c00a804900a2079c641804d049a068c0338415004a2362033c14b08410096024824b002a014464180a70016012403381e7009a068c1268415011611ac03480850af6009406a81f90656002c1648531002a041c0e180ae80cf09940518a1302ee32c4027c1e9018e001c0918066809301240058a2505860342024c015001609940518d2b142607a428f8007009e020c0748049024626fa074c00104a5020e11e810900cd00560628225018a040c65880150352002c08685491a060934164824b01d20ccc04140e9865a15ec03481f901aa08fc090807901d104360d4805108420934125846b0592041c19581f9094a053a083c06901060b242bd80b70c3216fc11f8d451afe07fc3b241038206167c06241039af60312077c25307360e5c18484b2818b002c06782c700162ba2034c74903fe1f6a00ac42b0016031412385050a06093403d8011002a03bc50c401583a60054132846f089601a430940ef848e01ec0088503049a141421581d3002a099400081eb0036007c0d180ab08962ba2062c1a90016114c062823f04960b0c450889b102a19cc43d40e98eae19cc3b240d18ba222140fd8a5b0e910316062800b019f22140fd8768818b0b1c2294089803e068a041c76f03fe22da034c01b003e02ac0d1400b8446002a02ac7a5179d00865ab81c117a1002e03480550016340c2a2802119a6094c089852f014e349446c812d011623640448025010602bc0e681c304862f3a057c8d900ea09840df8dbf1839020e0418305060631540e68bf88107040c1498c6c80870c0c06c402381b20c1c627400b80aa008433a819b19a6054c0a68d2508de074c00a8265001615140c9825100120314067803b0151002e02a82c30456074c00a802119a601a412982290cea01340538153028a0534005812f0076008c067830906720b9c1c8400b80aa11bc161822b0042334c0348253022608a433a819703360644053814d1a4a3324132812d14ae121c0218089001607ec012808306c2006c057832301a20c2a057c33901ae0a641868bf10d1603641a881bf07de06342c985531b5a307c60d80db1831020e21c84d5084e1154665835d059a020c14c832302b5020e4ad816d02ad01a602a802119a6053425c80550042334c0a680691a06144c11e4069845201541618439004219d40cb819119a601340538153029a34940e98015048a08ac08e8009007608f401184d5019e044416681fb02b60c8c0bd4065897612fc0b94043821a1ebc3ce87b3091a1d32010c06900aa008407482510452088c0d381dd0332065c13282c7023e0bcc0898323015e1d1c0328aff0c5a053c0218082815f041c093800b03ed01a602a80211a06152c28980e9048a0944114822b0446069c0ee8265058e047c08980690e8e019457f862d029e020c18380438086036c6df8bea80d30ce41868cd913ee04b40838127072a002c0128361002e0f7418d806903f608cc0e680af12a901a603487b4804303a412282b904da069c0ee8223045608a4128842b00f600640778021137e06640cb819106460a04095830b059a04440fd815b82b625c449e89790fe6341c6c7415b92be1fc4246833d127103be02a846f058610e40d38199032e0994243845507a626fc0d3819101de005c097821306ca006c26a815b022207ec4bd893d12f21fcc29884fd0b6e362a0adc5c70f4e05b40ab8cc312dd03be19c815b025605ec26a801b063203ba0bdc1a7032204440fd895512b6055e0bd87f702ae25fa0bdc3731985055e0ed848d128504463d3810d947e073a077c0ef0f6a07ec4aa40ef97e203640e58111031e2e0a074c2290456088c0d381dd0332065c0cd805503a600541328157021a340c28a85130a9615140bd8585036206bc11c801701d203bc1fe817281df127c02082dd01dd03a6681854b02f60774681854b00120ce401d80e8821b0154161826d04ca069c0ee82290446055c0bd8017036607f40cc819700aa11bc191828101de091c020830b057e18bc08641cf8ea61f1c54c87a2836706cc01d8157045208ac11181a703ba0154161817b039d07f6281823b0b09073e1368265002e10ac237833901d20c7424381af0036140c12941b382ae00220b2c0c50615055e1638054826313ac0b9411185fa0c1c5c341078472048c12940d1818a1312055c4c1097a05ca02ac22300a9010e02185d70ac2176c0ff815681170344240405580aa08c2041c16515b901566bd805480d31a2c08f829680ab) (ReplayFast.packedGroup 6 0x16ac0308023063209e2022c0130452088c036800504560944123821906560474284830b059a0c8c281850500ca069c0c88057003e10e40c382cb098a35cc022801a80db00142294065800e157c0368065040223b4474833d0fbd01b6003855f11b623ba002c01304560012032c7830f121d2c19e8784800b004c002844b08920034114806d034e064402b848505860ce4032827880db004c0028545034e064402b84850a12140c00f816502a90016243800480cf0394614405f833a2c92002c005035e004c03382190452017c0d381050322015c17582bf090a01c40d78339072201b4659801b03a60b94081405f800a004c1148219035e001c02f406d8a3a01b2038c62f08522914153405583fa1f8a002c01300ce0afc0d7832f0646121408c82eb0432131403880d1034e064402b800500360c2c06a80f505e601540898017802e2f745d182a91841005e6df801717d10156004825300aa34e411d80cd040e03966df8be281a3086406881a681ab0d5c15140d18322031600380a98fc201ee47f88d5091a23ea02ac00901a20152038c2eb023208642628485034e064402b800500360d4c0778387048a13ba036c1bf1b61019e1118013802601b4113806714320cb4199850903f101b62298067890a004c263822700ce13c403682650316113454a8327142901b600684490896068413c40678026089c10e82c30a8e131c19684d300ce09940c5844d15222a2424a8a4880cf0bac242801b00da18f431f8cd300ce079a036c48500361134086889680bf1f8447d890111aa23fc08588f6807703141cb40138026002413a82c3007604c2026c8e7147e241a01dc59f0025005603c82028027005401d8a1900260cd41978c9b0201004e00a803b1432004c21c8c9b04a20b7c02682bd0656054c0ec404d943202ba022c45903290056009800d0a8a0b0c2428449089600ec2848503002a08bc02280f904a2091c026844d05be0352026c265009a0a2c136805e80770934009c01308a5005e6df816d1725004e16182bf090e1214098801705d608fc1258217007601b431e828b00f6068c00981e280db10e46a181730382001c06681c300da07fa02ac20700e1005e02a82eb0076039c132862f01de0914092812b0516083c07280a9002d039e1b2844d041902a60d182550152006c0e980e680ab09c412f82eb023210e411f824b042e08941cd82f30646131400d8005025e01540e7828a80ab01540b98007038607fc06640b3800a0752038c1f7043e02cc0ee406d839a0b7c1c181f1060e072202ac1bd00e201b402a421f8f6e1d3c3dd848d0f3d047e3e0811f0ea1051e00381468063074401841d3884e074a0f0c42f03c107260e48b7e8427238c52088fc82a7228c40b876d115a22bc04b845b0a72054a101cb6f03ff36fc5a941d98b56242448188e708b60762029c96d13661f0402989a683fb241c46b848d121507860f088ea839f03940d140658a2a019207ac1cf01ea2fe41f58bf481e30c6c18c80f082030b7c08041fb84e6153a0fcc2df008507c60f88baa823f1e8424687bc816702cc08f41f7966e19c458c411f96b2047c5bf41f1961e02cc5a541ef92aa1fec553894483d700b401b8b0681c32c645fd80e11805078e0548c8283bb2f8c6de8c2883b711743144195832a150c040899c83ab075400d419592ba246c0ca895a83b31044040410785d20bb408381e283ab007c23b41d38a02127432941cf81ea0fe41f78c52839b20541bc88a08203262c4c6895502021ed2032c51d0a4a149c03241cb8f6e01e4420411182221a4c4d041c981662cda0d6c48f0359071642e854310a9070e40a80790ed107063b787570eea1a543b241bf86460c64319409583de355404a886881ab205c44488ab01aa30020dbc897113622146798814836720ec03c87b4835f0b0c229419f88b60f42078c0f1002d06766df8b1483332cc458a81d11605065e566895c832b11742034127955e2272091c2c710be01841e140d9824e048c00b40439112150c4554023804603641828042823f001c33840f181e2047a0c9c0611a56217a0b8c171006e00cc5a4418f84f2105200ac263002906361be8c2c82fb006c1e1866682f701cc025417390162174431869510a505c65b7802f174505b606d8bda82b7000413c414f800e215a09ec14f0279055e003867681b700dc06d415588961124163800d02e5007e0c8801e82a7001c25b4151883a07220a6c1d103a9018600380608297257c4b084a512a9051e5ee8c2d03a22dba0a2c00717262eb40e88b4880870be40218c488263054444d412f86aa0e5a090c1690fe101c603881bc8047313c0118ced01b104461d78110823f010406b4111878a0dcc1ba884680cb019400d410d85be0b941a78390821323ec2a188e2803f015c00f405580aa005a083c0191411041616f810392aa150c4c540e983e2265c4c5836f108103561ba889681a313b412940cf81be18d2066c00716de2f740e28c12818f10142098194818b003c12940c1910a226c44a81d910cd02be44d8543110902ae0c88057034a1a0c0a440a787da0fa4616408987ea10b2041c1730976059419c405180e229aa027c0790271009611e84e90261008621980aa801f13b455d400b8a8a1222003c0510016020c01285470042003400784890a3e11a40038105034e))) (q (q (ReplayFast.packedGroup 6 0x17403982d500de017403982d5077a000c0368031145d01b61838c9100e201b42ec400380ba01cc16a83bd07ee000c1838c9106921764184806d8aa601b2001c9c91452000c02f406f877a001402e8a2315a62b7c183807100de2b42039c02d006e2722033c03313f627bc019803700ba0c1c4ff8067140501c61d0839f06120d344d7406f817e0a72035c325130d00ce002803315922ab456189d9054a2a1a019c06f00d60174019800500e22b7c0338307147901c61fb829f006633142ec85df0aa618541468ad100e217fc56a407187420e7c1a683bd132d01be019800515b22bd44f38cc5193a017a035c06b00b901b61468ae480d700cc16a8ae514ba2b4c146855301a500161d2839f000a000416282c1114901a600d8a8680cf007464e828c80cb0c041838a3480c3003c002405f874a0e8c147405d80362a5a02dc0070876071a02ac3f5087d00fe31c8442806300fc0184001807e000200bc03f002d0146195883a8037016c003805f11fe019402e88d500c2053c02887e10446238c02a801b154d01960a7822b0586001c0a780650322017411480a880cb069c0a7405f8456053a02ec219029d016e114814e80af057c0b087f100861e9a02ac0070425014e126890080a3053c1118051000e238a028c05103ea001c04f877c80a3001c4624049836623da022c25d03b500fe022818b00a201244fa8a490072185c2cd85e1007d011602485230a36149c12f8053010a0112029c52b0a3600ee163803a80a32a44003818b147229945a88af8807f0fb4142403d87e21244014803d19220b8427a84f30bb200fc2ed4041801a0b2a018c309006100fe06d813502ba16b44ef80fd137a12440618183060e00dc13b8051046e10741e6803f00820ffc071403f807e01742a840518962096c06e80c3030600dc13b85c30b8a17042dc8659027e144413e8a2b01320ffc23d841903ae119a020c5830cbe28aa01ec0650039003e163800e80770014244400f801e114a018cdb7069a0f7403782ef02520102012cc9700b6353a00fc043058e00943eb400f8a1200c400f80ad029e003a018c0750a1202b41268247057205fc0008051001d0096448888f110e05a41ef4023866a1f3a010c3b5050d007e0428000801b0b1c006401b83220f0a00cc01912b6059c400401982de048200bc143017a028c0654015824e215a009c2151859004616f8016801f0b7c07a801a8003003c16381a70002114c28285030022084416080b28023003c00082c7034e00840088015028219740358177030e114c64d8069058a08ac0ad84c50582282468e8323063203a4011807100250056000800f058e114c00f81a680270b7c5024001801e0b1c2298505030e004c0a080a3137e069c0cd81910416086464d82c5008608ac123815b000213146958cd90376347400c832301d2035c00a800700cd004e00782c70026114a010c343034a102c0c7401f8a0a08641288d790155004e1238001057234aa007c223058a004c02b822b001e02ec05c8043058e02b4160801b05e60b7c1728339025a029401d800101e1006e029805f0d0e36fc0768c22802b0c2c00a40138086069c0c882c5043208ac062400f834e0864115800f033609bc0bc82c1014626fc0a08191030a010c16383fd01ea004c129854f007600940d881df0476020a009c4f10036001c09e8145028e0c1c1418cfd0025006e02180a8801f0b140d3822b04322bfc0a082c7015a02dc12282470a9e003c025817b0042052400f80110372113c1ee801b098a001c16d8397040e045403681d116e9003e02a82c70a9e05040c880ad0582003c01080730302052400f801b007a00440dc83dd098a0c3416d8397040e00c403680e10c1611fc596400f8086003c103807b011502de0c4804b0212027e163800711c62a0447e408b8fbe171c3f24071800e01c202ac043058e1f9c57b890c8087010c02a804980ea05fa021c337008602e402480f701b1019e29480668087012419482c504520cbc0ba82c7137e05040518069014a086c112808b013e217c021409f813e06e40f083d907ba13140be40a58a0e07ea04ecc29189611fc626408980b60a82028c2c703250126112822900aa02e407b8075066a35e40bf8049013a022410d81e903460f64028409d866a08a41978007036d022609181c480ab0cd41148175017a029405180890352089402a80c081130b1c1148175065e089402a8043838a010c0258c9b05bd01c65af890880db2d046028c5901da31aa032c3f70ab1015e0448be707d22f92018cb89180631ac0188c5e80ab0b1c1dc404d8f4e30043db400d865e0014161832d00aa03d41fe82bf08f20bcc006806500ae01b400380170226002401d8aff028a019c08d804c80db069c0c88219015100ee07784470075015e00282c3065a015a032c4ad0a8a142c04e848880af04c402ac479044609342a6824b047e340c21080090762012c3e9880b10ba218436086c310c6214c23180b680a72f946df8c2a809b2dc45bb81b516dd0116030878704ca006a00ac02300a9004e6df8bdb13822fa2002c04500da004c1148005045608641118015030e0af4284850308720c9408381a7004606440f78052802b00140098229045601b412880450432088c0048509067203d40d3819100ae019416f8017009a005408f40658a12) (ReplayFast.packedGroup 6 0x18dc00e8dc700c211e45f08b5317ce022426d809a8007000401b82c300090006000801b05860184111817b02110006030801b003e0b0c23c800109e20944126800b0046002422c854312460084001800d072600e419d84a902e201cc0098431006201dc01f8c248007013402c400188f2006c1618001001a0092000c00d08f2006c161804d0002000c68d807e80030d94030801b003e029c114822b08f20afc00d82c3003e088c01c8009008e006401585430002267c491898513ca00bc23285cb018e0232012c39b00de000a00fc011003e01843a3401f803600a408982bf00c211e461e8b77165e30ac01383f302a2009400f4029804600a400d806108f230f45bb8c33083605345f2402985860afc14a8447005223d447d803d1a9a231401b8aa8807b006c2fd85f50baa186465b85ef00a60022014c06102ad007e60a844718650026022800904a2008c02d895700ca037c00f86070b020cac15b8038803f017c4af805b12ae01940228009095e363c166801f0bda2564028803c803f011401e80fb00b6255c032805f12be363c166802912ba037c022800904a2008c02b84af003e01444ac8381021e28744a58295057a09644a98097033d019603d804480530b0c0224009808a0b0c03280090046017c02d895f12c214c44ab84af00d6258412288e31296065c26e802909c101ae022895d08b60af44a94065808a017c195814a8013017c03080650296044c00f88e30012065c03c8b8e80cb0cac022405f8666011202dc325008b22144ad8229008a08ac4af82190b4224d202cc0611945013e0308d02809b0184256404980360252017c02f0b0d00de03086988057052c600899f094a268200ac05f005600da008c01b001204b408980108003000400a404180020102023c0010099010e00081c2806300040e5402f800203ca016c0010ed1008600087b6803f00043d3401780020b2a004c0010011002e030800a802b006c4cf87b70b66011a007c3070061000e61c8c29165a00b461881b5185100060008003049a010a001c00f0006008400a801f002d005600a82c71139008600a88a080072404001801b003e20942f786250baa180411f88e28007005400f8825058e23f429f885304a605dc001401584460052001c5ef0c3618ec04786190b7e18841bb8163015a096434a86730272137407e8cef046a01d402c8cd1005e030c05e807d0122159c01085a50b5a159410282090005005e02d8022801f00540bb8d7b047e006c0248017058a0b1c0078cbf182e0b143344049858a23ea00fc2510496005600f82c70002005200fc2c10092001c000801e80930b1400080c880870b14098401f858a010c163889d003e150c3ec88a502ce155201bc037172900f619580398072225c342822312a900e619982c5009e23dc043803d066a09344aa804509e226344c7853900461ed402481e5007201aa01ec03d010a255201ec04f0046021c4c6803d0036020c336404f810e263400d824b12aa013c032825102ce00f40418080809f092c0274087810e092c4aa82c30d09021e16387b50036008c024815f010a255413385d30ade02d404b82bf1301021611188968107116c15e898080f70cd40224065866a01ea01ecad711ed00e60af8093012e019425780cf0b9e174c01e84cb0162180c01c81ad1b3501ce5a48b7b060e2dba01cc6050ade0c5409d8133016900ae01c802a80af057402b406582ce09aa008c68d0021013e00d8102808b006c02787f1008a150c400404f8fc201144008065100e013c40180730e9e04dc125802280e735ec041802300ca201c02788030fc201cc3f4408380ca201c02788030fc20114400805b82c60ddc21d805b0a1e1a02022c33300f6008c027880300ca201c2998805008a0de425283250ffa360432b863b09fe1f8203dc07b04961fc2039c1f300e501ee027880300ca201c29987e108760b143a7816b010e173431d8333065620143fd84a509f2143c0f6407384821fb2032c073058a1f84126804f00e60944011874f00f20af4032407390020934039404f80f60b1c3a782c310020934125823f0fc2201c011804f0fd901ee161880100e728fc3f8407180361534057406f82220f12036c0070afd01a65f48c3f185e045c5bd40678b4e30aa032c7f110061d3c23987f880bf00e40f54037806e00d453a405d8cc603fa00bcdaf002d014606f8778808b0cac3fd4023902a088c4168023147e2102011c223105a008c022805d107a006c17f805080bb0c9442088150036150c111882c808b0174022884480bb017451f882c80bb21041998844808b08b440a403d82d61262015c02b014100ce00381988007000c0224031800600f2014c0031b490086001855c803b000c2c8400580360422001c05d0006001400e8abd060a287a00ec0050006019402e400580060014018802d00ce0172002c01d000600cc002805d07420e7c4fd8ac9157a13dc010861106fe044c00440218aa600c402f8aac803b00c40148003143e01740348065005a01740108ad500be327400e402187ee0082034c005147900a601882c70006001402e802915922af41828001150e2b0c1d1839f08fe22dc4568321116500a6014805d00ca019e1fb8005050e17642a9805f15be01741fb82870bbe18541bd8ad48063006c4e9402180420dea001c06900ce)) (q (ReplayFast.packedGroup 3 0x6c001400b89ee00d402e83c900a9001e0308011028a00cc00380030016051c007813c8017001c5ed81d116d900265998b0919222c92000c00111f9001600083bd002e308c1568066800706345f340018586000c2a3803b08da0004020803910ae006c008806100d2051c18381448007000400d885700060b0c44d40038002227c01683af0a8616c403880090c32187c02782bf09c603ac4338049112a01b4021824110f5000600882bf0036000401b82c300c2000c223804b0211000e00080370586011412b801b15fe013c297801f00c211e40018147006615ac0ac82690bb2178c2ee83c708020ffc2e585e50b3a) (q (ReplayFast.packedGroup 2 0x45ed400780022c52002cbe90003018400680110002001400a80630b3617845374005822e06ac5a440018002006c6154001802a018c2cd85e10002006c0044001802a018c2cd85e10ad60184000801b00d1000600a80630026001c2c985530016000400d80048003001c030809d0001004e00d8ba2801b) (ReplayFast.packedGroup 0 0x18400d8003000200140058009001e001a000c00117b9002e0008b928013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18359 : (runProg 6 (evenMask 217) (s18359,get4 s18359 0) p18359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h86 h88 h90 h92 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5025 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1202,Z6088,Z1202,Z1202⟩,⟨(R u49 Z2596 49),(R Z7279 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3716⟩,⟨⟨Z275,(R Z5254 u20 20),Z275,Z275⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6346 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2880 u40 40),(R Z3984 u20 20)⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2153,(R (R Z6714 u68 68) u82 82),Z2153,Z2153⟩,Z3211,Z4428⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5789 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2377,(R Z6999 u98 98),Z2377,Z2377⟩,Z3439,(R Z4792 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5073 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1429 92),(R (R Z6132 u74 74) u98 98),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2717 49),(R (R (R Z7491 u88 88) u89 89) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3762⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5284 u20 20) u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1896 u38 38),(R Z6436 u89 89),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2966,(R (R Z4086 u38 38) u102 102)⟩,⟨⟨(R Z697 u30 30),Z5462,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u108 Z2269 108),(R (R Z6779 u68 68) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3255 127),(R (R Z4594 u38 38) u102 102)⟩,⟨⟨Z966,(R (R Z5813 u38 38) u102 102),Z966,Z966⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7081 u74 74) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3500,Z4831⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5161 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1529 94),(R (R Z6166 u74 74) u122 122),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2776 u38 38),(R (R Z7632 u89 89) u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3828⟩,⟨⟨(R u1 Z411 1),(R Z5314 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6558 u98 98) u116 116),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R u127 Z3062 127),(R (R Z4189 u20 20) u86 86)⟩,⟨⟨(R u79 Z742 79),Z5606,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2312,(R Z6879 u68 68),Z2312,Z2312⟩,(R u63 Z3273 63),Z4692⟩,⟨⟨Z1079,(R Z5915 u98 98),Z1079,Z1079⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z7169 u74 74) u122 122),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3591,Z4887⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5206 u20 20) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2821 63),(R Z7814 u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3866⟩,⟨⟨(R u15 Z525 15),(R Z5361 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z2116,(R (R Z6600 u99 99) u122 122),Z2116,Z2116⟩,(R u127 Z3151 127),(R Z4264 u86 86)⟩,⟨⟨(R u15 Z761 15),(R (R Z5724 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2345,Z6930,Z2345,Z2345⟩,Z3352,(R Z4769 u20 20)⟩,⟨⟨Z1171,(R Z6000 u68 68),Z1171,Z1171⟩,⟨(R u113 Z2536 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3639,(R (R (R Z4943 u38 38) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5051,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1357,(R Z6098 u122 122),Z1357,Z1357⟩,⟨(R u113 Z2633 113),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3733⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5261 u20 20),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1737 u38 38),(R (R Z6366 u88 88) u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2907 u88 88) u116 116),Z4006⟩,⟨⟨(R u79 Z647 79),(R Z5400 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u108 Z2163 108),(R (R (R Z6734 u68 68) u74 74) u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u94 Z3223 94),Z4456⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z5797 u38 38) u102 102),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2384,(R Z7031 u116 116),Z2384,Z2384⟩,Z3458,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R Z6139 u74 74),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2732 113),(R (R Z7527 u88 88) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3773⟩,⟨⟨(R u79 Z343 79),(R Z5291 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1922 u102 102),(R (R Z6446 u89 89) u122 122),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2989 u26 26),(R Z4128 u86 86)⟩,⟨⟨Z712,Z5484,Z712,Z712⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6798 u68 68) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3260 127),(R (R Z4602 u38 38) u102 102)⟩,⟨⟨Z1023,Z5824,Z1023,Z1023⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7089 u74 74) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3536,Z4851⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5166,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 Z1536 94),(R (R Z6178 u82 82) u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2781,(R (R Z7758 u98 98) u122 122),Z2781,Z2781⟩,Z3832⟩,⟨⟨(R u1 Z426 1),(R Z5320 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u104 Z2076 104),(R Z6563 u98 98),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3073,(R Z4208 u20 20)⟩,⟨⟨(R u79 Z746 79),Z5647,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2319,(R (R Z6887 u74 74) u88 88),Z2319,Z2319⟩,(R u127 Z3297 127),(R Z4734 u20 20)⟩,⟨⟨Z1086,(R (R Z5959 u68 68) u74 74),Z1086,Z1086⟩,⟨(R u49 Z2518 49),(R Z7186 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613,Z4901⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5214 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z6226 u82 82),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R u127 Z2834 127),(R Z7842 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3875⟩,⟨⟨(R u79 Z551 79),(R Z5367 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2130,(R Z6692 u116 116),Z2130,Z2130⟩,(R u127 Z3163 127),(R (R (R Z4278 u38 38) u86 86) u102 102)⟩,⟨⟨(R u15 Z765 15),Z5734,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2351,Z6944,Z2351,Z2351⟩,Z3378,(R (R (R Z4775 u20 20) u38 38) u102 102)⟩,⟨⟨(R Z1179 u88 88),(R Z6022 u68 68),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2542 49),(R (R (R Z7214 u82 82) u88 88) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3645,(R (R Z4957 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5061 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1376 92),(R Z6110 u74 74),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2668 u36 36),(R (R Z7317 u88 88) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3742⟩,⟨⟨Z300,(R Z5265 u20 20),Z300,Z300⟩,⟨(R Z1788 u36 36),(R (R Z6390 u88 88) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2921 49),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨Z669,(R Z5415 u86 86),Z669,Z669⟩,⟨(R Z2210 u44 44),(R (R Z6746 u68 68) u74 74),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3247 63),Z4500⟩,⟨⟨Z917,(R (R Z5801 u38 38) u102 102),Z917,Z917⟩,⟨(R Z2395 u102 102),(R (R Z7038 u74 74) u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3467,Z4806⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5144,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1447,(R Z6148 u74 74),Z1447,Z1447⟩,⟨(R u113 Z2743 113),(R (R Z7535 u88 88) u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3795⟩,⟨⟨Z359,(R Z5297 u20 20),Z359,Z359⟩,⟨Z1990,(R Z6537 u98 98),Z1990,Z1990⟩,(R u63 Z3025 63),Z4145⟩,⟨⟨(R u15 Z726 15),Z5503,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 Z2284 108),(R (R Z6804 u68 68) u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u63 Z3265 63),(R (R Z4610 u38 38) u102 102)⟩,⟨⟨Z1064,Z5847,Z1064,Z1064⟩,⟨Z2470,(R (R Z7131 u74 74) u98 98),Z2470,Z2470⟩,Z3560,Z4856⟩⟩,⟨⟨⟨Z152,(R (R Z5195 u20 20) u86 86),Z152,Z152⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z6196 u82 82) u98 98),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7766 u98 98) u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3849⟩,⟨⟨Z460,(R Z5326 u86 86),Z460,Z460⟩,⟨Z2095,(R Z6571 u99 99),Z2095,Z2095⟩,(R (R Z3096 u28 28) u44 44),(R Z4230 u20 20)⟩,⟨⟨(R u79 Z750 79),Z5702,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2328,(R Z6902 u82 82),Z2328,Z2328⟩,Z3317,Z4744⟩,⟨⟨Z1095,(R Z5970 u68 68),Z1095,Z1095⟩,⟨(R u113 Z2526 113),(R (R Z7193 u82 82) u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3617,Z4917⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5221 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 (R u92 Z1644 92) 94),(R Z6254 u98 98),(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,(R u127 Z2847 127),Z3881⟩,⟨⟨Z565,(R Z5371 u86 86),Z565,Z565⟩,⟨Z2135,(R Z6700 u122 122),Z2135,Z2135⟩,Z3177,(R Z4308 u86 86)⟩,⟨⟨(R u79 Z786 79),Z5739,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2358,(R (R Z6950 u88 88) u99 99),Z2358,Z2358⟩,Z3399,(R Z4781 u20 20)⟩,⟨⟨Z1185,(R Z6032 u74 74),Z1185,Z1185⟩,⟨(R u49 Z2546 49),(R (R Z7251 u82 82) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3661,(R (R Z5003 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5067 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z6118 u74 74) u89 89),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2701 49),(R (R Z7414 u89 89) u99 99),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3758⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5280 u20 20) u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1886,(R (R Z6410 u89 89) u98 98),Z1886,Z1886⟩,(R u49 Z2932 49),(R Z4058 u86 86)⟩,⟨⟨Z686,Z5450,Z686,Z686⟩,⟨(R u108 Z2218 108),(R (R Z6760 u68 68) u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3251 127),Z4542⟩,⟨⟨Z949,(R (R Z5808 u38 38) u102 102),Z949,Z949⟩,⟨(R Z2399 u102 102),(R (R Z7049 u74 74) u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3493,Z4811⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5157 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1481 94),(R (R Z6158 u74 74) u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2753,(R (R Z7561 u88 88) u116 116),Z2753,Z2753⟩,Z3817⟩,⟨⟨(R u104 Z383 104),(R Z5308 u20 20),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u104 Z2007 104),(R Z6548 u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u127 Z3049 127),Z4160⟩,⟨⟨(R u15 Z733 15),Z5602,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u108 Z2291 108),(R (R Z6846 u68 68) u98 98),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u63 Z3269 63),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨(R Z1072 u86 86),Z5869,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2478 u40 40),(R (R Z7143 u74 74) u99 99),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3575,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5200 u20 20) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2806,(R Z7792 u99 99),Z2806,Z2806⟩,Z3860⟩,⟨⟨(R Z483 u26 26),(R Z5348 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2108,(R (R Z6591 u99 99) u116 116),Z2108,Z2108⟩,(R u63 Z3126 63),(R Z4252 u20 20)⟩,⟨⟨(R u79 Z757 79),(R (R Z5720 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2340,(R Z6913 u82 82),Z2340,Z2340⟩,Z3324,(R Z4752 u86 86)⟩,⟨⟨Z1153,(R (R Z5991 u68 68) u98 98),Z1153,Z1153⟩,⟨(R u113 Z2530 113),(R (R Z7201 u82 82) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3632,(R Z4933 u20 20)⟩⟩,⟨⟨⟨Z261,(R Z5247 u20 20),Z261,Z261⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6314 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2859,Z3894⟩,⟨⟨(R u108 (R u92 Z610 92) 108),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨Z2143,(R (R Z6706 u116 116) u122 122),Z2143,Z2143⟩,(R Z3199 u30 30),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R u79 Z793 79),Z5748,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2367,(R Z6957 u88 88),Z2367,Z2367⟩,Z3420,(R Z4786 u86 86)⟩,⟨⟨Z1192,(R Z6062 u98 98),Z1192,Z1192⟩,⟨(R u49 Z2550 49),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3686,(R (R Z5021 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5026 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1248,(R Z6091 u116 116),Z1248,Z1248⟩,⟨(R u49 Z2597 49),(R (R Z7287 u82 82) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3719⟩,⟨⟨Z284,(R Z5255 u20 20),Z284,Z284⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6350 u88 88) u89 89),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2883 u40 40),Z3990⟩,⟨⟨(R u15 Z634 15),(R Z5390 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2154,(R (R Z6717 u68 68) u88 88),Z2154,Z2154⟩,(R u94 Z3212 94),(R (R Z4434 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5791 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2378,(R (R Z7000 u98 98) u122 122),Z2378,Z2378⟩,Z3443,(R Z4793 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5077 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z6135 u74 74) u99 99),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2719 49),(R (R (R Z7522 u88 88) u98 98) u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3763⟩,⟨⟨(R u79 Z334 79),(R Z5285 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1918 u102 102),(R (R Z6438 u89 89) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2976,(R (R Z4088 u38 38) u102 102)⟩,⟨⟨(R u94 Z705 94),(R (R Z5477 u38 38) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R (R Z6793 u68 68) u88 88) u89 89),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u127 Z3256 127),(R (R Z4596 u38 38) u102 102)⟩,⟨⟨Z967,(R (R Z5814 u38 38) u102 102),Z967,Z967⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7085 u74 74) u88 88) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3505,Z4834⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5162 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1530 94),(R (R Z6168 u74 74) u122 122),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2777 u38 38),(R (R Z7739 u98 98) u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3829⟩,⟨⟨(R u1 Z414 1),(R Z5316 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z6559 u98 98) u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u127 Z3063 127),(R (R Z4191 u20 20) u86 86)⟩,⟨⟨(R u79 Z743 79),Z5607,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2313,(R (R Z6880 u68 68) u122 122),Z2313,Z2313⟩,(R u63 Z3274 63),Z4696⟩,⟨⟨Z1080,(R Z5918 u99 99),Z1080,Z1080⟩,⟨(R u49 Z2509 49),(R (R Z7170 u74 74) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3593,Z4891⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5207 u20 20) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2824 63),(R Z7817 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3868⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2119,(R Z6620 u116 116),Z2119,Z2119⟩,(R u127 Z3152 127),(R Z4268 u86 86)⟩,⟨⟨(R u15 Z762 15),Z5728,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2347,(R Z6932 u88 88),Z2347,Z2347⟩,Z3357,(R Z4771 u20 20)⟩,⟨⟨Z1174,(R Z6008 u68 68),Z1174,Z1174⟩,⟨(R u113 Z2538 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3641,(R Z4945 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5057 u20 20) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1364 u28 28),(R (R Z6102 u74 74) u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2635 113),(R (R Z7292 u82 82) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3737⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5262 u20 20),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1783,(R (R Z6368 u88 88) u99 99),Z1783,Z1783⟩,Z2912,Z4007⟩,⟨⟨(R u79 Z648 79),(R Z5401 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R (R Z6738 u68 68) u74 74) u98 98),(R (R (R Z2187 u74 74) u98 98) u122 122),(R (R (R Z2187 u74 74) u98 98) u122 122)⟩,(R Z3224 u122 122),Z4468⟩,⟨⟨(R Z887 u20 20),(R (R Z5798 u38 38) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2386,(R Z7033 u122 122),Z2386,Z2386⟩,Z3460,(R Z4798 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5129 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z6140 u74 74),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2733 113),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3774⟩,⟨⟨(R u79 Z346 79),(R Z5294 u20 20),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1923,(R (R Z6534 u98 98) u99 99),Z1923,Z1923⟩,(R Z2990 u26 26),Z4132⟩,⟨⟨(R u94 Z713 94),Z5490,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z6800 u68 68) u88 88),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u127 Z3261 127),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨Z1025,Z5828,Z1025,Z1025⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7091 u74 74) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3538,Z4852⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5187,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z6182 u82 82) u89 89),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨Z2790,(R (R Z7763 u98 98) u116 116),Z2790,Z2790⟩,Z3842⟩,⟨⟨(R u65 Z447 65),(R Z5323 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6564 u98 98),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z3082,(R Z4212 u20 20)⟩,⟨⟨(R u79 Z747 79),(R (R Z5654 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2321,(R Z6897 u74 74),Z2321,Z2321⟩,(R u127 Z3298 127),(R Z4735 u86 86)⟩,⟨⟨Z1088,(R (R Z5960 u68 68) u74 74),Z1088,Z1088⟩,⟨(R u49 Z2520 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3614,(R Z4904 u20 20)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5215 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z6230 u82 82) u122 122),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u127 Z2837 127),(R Z7849 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3876⟩,⟨⟨(R u79 Z556 79),(R Z5368 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2131,Z6696,Z2131,Z2131⟩,(R u127 Z3165 127),(R (R (R Z4280 u38 38) u86 86) u102 102)⟩,⟨⟨(R u15 Z766 15),Z5735,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2352,(R Z6945 u122 122),Z2352,Z2352⟩,Z3380,(R Z4776 u20 20)⟩,⟨⟨(R Z1180 u88 88),(R (R Z6028 u68 68) u122 122),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2543 49),(R (R (R Z7218 u82 82) u89 89) u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3647,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5062 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1387,(R Z6112 u74 74),Z1387,Z1387⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7401 u88 88) u98 98),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3745⟩,⟨⟨(R u15 Z305 15),(R Z5267 u20 20),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1789 u36 36),(R Z6396 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u49 Z2926 49),Z4038⟩,⟨⟨Z671,Z5436,Z671,Z671⟩,⟨(R Z2211 u44 44),(R (R (R Z6747 u68 68) u74 74) u122 122),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3248 127),Z4512⟩,⟨⟨(R Z940 u20 20),(R (R Z5802 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2396 u102 102),(R (R (R Z7039 u74 74) u82 82) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3488,Z4808⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5145,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1466,(R Z6154 u74 74),Z1466,Z1466⟩,⟨(R u113 Z2744 113),(R (R Z7543 u88 88) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3799⟩,⟨⟨Z365,(R Z5300 u20 20),Z365,Z365⟩,⟨Z1993,(R Z6538 u98 98),Z1993,Z1993⟩,(R u63 Z3036 63),Z4147⟩,⟨⟨(R u15 Z727 15),Z5505,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R (R Z6805 u68 68) u88 88) u122 122),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u63 Z3266 63),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨Z1065,Z5850,Z1065,Z1065⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7133 u74 74) u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3561,Z4857⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5196 u20 20) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z6198 u82 82) u99 99),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R (R Z7767 u98 98) u116 116) u122 122),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3854⟩,⟨⟨Z470,(R Z5341 u86 86),Z470,Z470⟩,⟨Z2096,(R Z6579 u99 99),Z2096,Z2096⟩,(R u108 (R u92 Z3107 92) 108),(R Z4234 u20 20)⟩,⟨⟨(R u79 Z751 79),(R (R Z5717 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2329,(R (R Z6903 u82 82) u88 88),Z2329,Z2329⟩,Z3318,Z4747⟩,⟨⟨Z1129,(R (R Z5975 u68 68) u88 88),Z1129,Z1129⟩,⟨(R u113 Z2527 113),(R Z7198 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3618,(R (R Z4921 u20 20) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5243 u20 20),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u92 Z1645 92) 94),(R Z6290 u122 122),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,(R u127 Z2850 127),Z3882⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5372 u86 86),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z2136,(R Z6702 u116 116),Z2136,Z2136⟩,Z3182,(R Z4310 u86 86)⟩,⟨⟨(R u79 Z788 79),Z5741,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2360,(R Z6951 u88 88),Z2360,Z2360⟩,Z3412,(R Z4782 u20 20)⟩,⟨⟨Z1186,(R Z6036 u82 82),Z1186,Z1186⟩,⟨(R u49 Z2547 49),(R (R Z7253 u82 82) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3665,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5069 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z6120 u74 74) u89 89),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2706 49),(R (R Z7444 u98 98) u99 99),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3759⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5281 u20 20) u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1891,(R (R Z6412 u89 89) u98 98),Z1891,Z1891⟩,(R u113 Z2952 113),(R Z4060 u86 86)⟩,⟨⟨Z689,(R (R Z5455 u38 38) u102 102),Z689,Z689⟩,⟨(R u108 Z2219 108),(R (R Z6762 u68 68) u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3252 127),Z4544⟩,⟨⟨Z950,(R (R Z5810 u38 38) u102 102),Z950,Z950⟩,⟨(R Z2400 u102 102),(R (R Z7051 u74 74) u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3495,Z4812⟩⟩,⟨⟨⟨(R (R (R (R Z87 u68 68) u74 74) u82 82) u98 98),(R (R Z5158 u38 38) u102 102),(R (R (R (R Z87 u68 68) u74 74) u82 82) u98 98),(R (R (R (R Z87 u68 68) u74 74) u82 82) u98 98)⟩,⟨(R u94 Z1482 94),(R (R Z6160 u74 74) u116 116),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2768,(R (R Z7563 u88 88) u122 122),Z2768,Z2768⟩,Z3820⟩,⟨⟨(R u104 Z394 104),(R Z5309 u20 20),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z2029 u99 99),(R Z6554 u98 98),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u127 Z3056 127),Z4164⟩,⟨⟨(R u15 Z735 15),Z5603,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2295,(R (R (R Z6847 u68 68) u98 98) u122 122),Z2295,Z2295⟩,(R u63 Z3270 63),Z4660⟩,⟨⟨(R Z1074 u86 86),Z5870,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7159 u74 74),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3578,(R (R Z4874 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5201 u20 20) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2814 63),(R (R Z7793 u99 99) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3861⟩,⟨⟨(R Z484 u26 26),(R Z5349 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2110,(R (R Z6592 u99 99) u116 116),Z2110,Z2110⟩,(R u63 Z3127 63),(R Z4254 u86 86)⟩,⟨⟨Z758,(R (R Z5721 u38 38) u102 102),Z758,Z758⟩,⟨Z2342,(R (R Z6914 u82 82) u116 116),Z2342,Z2342⟩,Z3325,Z4753⟩,⟨⟨Z1154,(R (R Z5992 u68 68) u98 98),Z1154,Z1154⟩,⟨(R u113 Z2531 113),(R (R (R Z7202 u82 82) u88 88) u89 89),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3633,(R Z4934 u20 20)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5249 u20 20) u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6336,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2860,Z3902⟩,⟨⟨Z618,(R (R (R Z5386 u38 38) u86 86) u102 102),Z618,Z618⟩,⟨Z2144,(R (R Z6708 u116 116) u122 122),Z2144,Z2144⟩,(R Z3200 u30 30),(R (R Z4336 u38 38) u102 102)⟩,⟨⟨Z810,Z5749,Z810,Z810⟩,⟨(R Z2369 u38 38),(R (R Z6958 u88 88) u122 122),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3432,(R Z4788 u86 86)⟩,⟨⟨Z1196,(R Z6063 u98 98),Z1196,Z1196⟩,⟨(R u49 Z2551 49),(R (R Z7261 u82 82) u99 99),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3688,(R (R Z5022 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5027 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1259 u26 26),(R Z6092 u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2598 49),(R Z7288 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3722⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5259 u20 20) u38 38) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6362 u88 88) u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u104 Z2888 104),Z3992⟩,⟨⟨Z643,(R Z5395 u86 86),Z643,Z643⟩,⟨Z2155,(R Z6729 u68 68),Z2155,Z2155⟩,(R u94 Z3218 94),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5792 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2380,Z7023,Z2380,Z2380⟩,Z3452,(R Z4795 u86 86)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5079 u38 38) u86 86) u102 102),Z35,Z35⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z6136 u74 74) u99 99),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2727 113),(R (R Z7523 u88 88) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3764⟩,⟨⟨(R u79 Z335 79),(R Z5288 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1919 u102 102),(R (R Z6440 u89 89) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2977,(R Z4122 u20 20)⟩,⟨⟨(R u94 Z707 94),(R (R Z5478 u38 38) u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u127 Z3257 127),(R (R Z4598 u38 38) u102 102)⟩,⟨⟨Z969,(R (R Z5815 u38 38) u102 102),Z969,Z969⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7086 u74 74) u88 88) u99 99),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3517,Z4835⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5163 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z6170 u82 82),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R Z2778 u38 38),(R Z7755 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3830⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z6560 u98 98) u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3068,(R Z4194 u20 20)⟩,⟨⟨(R u79 Z744 79),(R (R Z5618 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2315,(R (R Z6883 u68 68) u122 122),Z2315,Z2315⟩,(R u127 Z3292 127),Z4708⟩,⟨⟨Z1082,(R Z5942 u116 116),Z1082,Z1082⟩,⟨(R u49 Z2510 49),(R (R (R Z7171 u74 74) u116 116) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3595,Z4898⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5211 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6222 u82 82) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2826 63),(R Z7839 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3873⟩,⟨⟨(R u79 Z543 79),(R Z5365 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z2121,(R Z6663 u116 116),Z2121,Z2121⟩,(R u127 Z3153 127),(R Z4270 u86 86)⟩,⟨⟨(R u15 Z763 15),Z5729,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2348,(R Z6936 u98 98),Z2348,Z2348⟩,Z3359,(R Z4772 u20 20)⟩,⟨⟨(R Z1176 u88 88),(R (R Z6018 u68 68) u116 116),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2540 113),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3642,(R Z4948 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5058 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1366 u28 28),(R (R Z6104 u74 74) u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2652,(R (R Z7310 u88 88) u98 98),Z2652,Z2652⟩,Z3739⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5263 u20 20),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1786 u36 36),(R Z6370 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u49 Z2917 49),Z4008⟩,⟨⟨(R u79 Z657 79),(R Z5412 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2189,(R (R Z6742 u68 68) u74 74),Z2189,Z2189⟩,(R u63 Z3237 63),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5799 u38 38) u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2387,(R Z7034 u116 116),Z2387,Z2387⟩,Z3463,Z4802⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5139 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1438 92),(R Z6146 u74 74),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2738 113),(R (R Z7529 u88 88) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3793⟩,⟨⟨Z353,(R Z5295 u20 20),Z353,Z353⟩,⟨Z1977,(R (R Z6535 u98 98) u99 99),Z1977,Z1977⟩,(R Z2991 u26 26),Z4140⟩,⟨⟨(R u94 Z717 94),Z5494,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6802 u68 68) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u127 Z3263 127),(R (R Z4605 u38 38) u102 102)⟩,⟨⟨Z1046,Z5832,Z1046,Z1046⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7093 u74 74) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3553,Z4853⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z6184 u82 82) u89 89),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R Z2800 u102 102),(R Z7764 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3847⟩,⟨⟨(R u65 Z450 65),(R Z5324 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2083,(R (R Z6566 u98 98) u122 122),Z2083,Z2083⟩,(R Z3092 u44 44),(R (R (R Z4220 u20 20) u38 38) u102 102)⟩,⟨⟨(R u79 Z748 79),(R (R Z5676 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2326,(R Z6899 u74 74),Z2326,Z2326⟩,(R u127 Z3299 127),Z4740⟩,⟨⟨Z1089,(R (R Z5962 u68 68) u82 82),Z1089,Z1089⟩,⟨(R u49 Z2524 49),(R (R Z7189 u82 82) u89 89),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615,Z4910⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5219 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1630 u30 30),(R (R Z6232 u82 82) u122 122),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u127 Z2840 127),(R Z7851 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3879⟩,⟨⟨(R u79 Z557 79),(R Z5369 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2133,(R Z6697 u122 122),Z2133,Z2133⟩,(R u127 Z3166 127),(R Z4300 u86 86)⟩,⟨⟨(R u15 Z767 15),Z5736,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2354,(R (R Z6946 u88 88) u89 89),Z2354,Z2354⟩,Z3395,(R Z4777 u20 20)⟩,⟨⟨Z1181,(R Z6030 u74 74),Z1181,Z1181⟩,⟨(R u49 Z2544 49),(R (R (R Z7224 u82 82) u89 89) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3649,(R (R Z4993 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5064 u20 20) u38 38) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1393 u89 89),(R (R Z6114 u74 74) u88 88),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7408 u88 88) u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3746⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5277 u20 20) u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1871,(R (R Z6398 u88 88) u122 122),Z1871,Z1871⟩,(R u49 Z2927 49),Z4040⟩,⟨⟨Z678,Z5439,Z678,Z678⟩,⟨(R Z2212 u44 44),(R (R (R Z6750 u68 68) u82 82) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3249 127),(R (R Z4518 u38 38) u102 102)⟩,⟨⟨(R Z941 u20 20),(R (R Z5803 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2397,(R (R (R Z7043 u74 74) u82 82) u98 98),Z2397,Z2397⟩,Z3489,Z4809⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5146,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1470 u30 30),(R Z6155 u74 74),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2745 113),(R Z7553 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3810⟩,⟨⟨(R Z377 u40 40),(R Z5306 u20 20),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z2001 u40 40),(R Z6540 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3037 63),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u15 Z731 15),(R (R Z5599 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z6842 u68 68) u98 98),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u63 Z3267 63),(R (R Z4614 u38 38) u102 102)⟩,⟨⟨(R Z1070 u86 86),Z5853,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z7134 u74 74) u98 98) u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3572,(R (R Z4869 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5197 u20 20) u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1553,(R (R Z6200 u82 82) u99 99),Z1553,Z1553⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7768 u98 98) u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3858⟩,⟨⟨Z472,(R (R (R Z5343 u38 38) u86 86) u102 102),Z472,Z472⟩,⟨Z2104,(R Z6587 u99 99),Z2104,Z2104⟩,Z3124,(R Z4244 u20 20)⟩,⟨⟨(R u79 Z754 79),(R (R Z5718 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2331,(R (R Z6907 u82 82) u98 98),Z2331,Z2331⟩,Z3319,Z4748⟩,⟨⟨Z1130,(R (R Z5976 u68 68) u88 88),Z1130,Z1130⟩,⟨(R u113 Z2528 113),(R (R Z7199 u82 82) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3619,(R Z4922 u20 20)⟩⟩,⟨⟨⟨Z247,(R Z5244 u20 20),Z247,Z247⟩,⟨Z1659,(R Z6294 u88 88),Z1659,Z1659⟩,(R u127 Z2852 127),Z3883⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R (R Z5382 u38 38) u86 86) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z2141,(R Z6703 u116 116),Z2141,Z2141⟩,Z3188,Z4320⟩,⟨⟨(R u79 Z789 79),Z5742,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2361,(R Z6955 u88 88),Z2361,Z2361⟩,Z3417,(R Z4783 u20 20)⟩,⟨⟨Z1190,(R Z6046 u88 88),Z1190,Z1190⟩,⟨(R u49 Z2548 49),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3680,Z5009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5070 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z6130 u74 74) u98 98),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2707 49),(R Z7451 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3760⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5282 u20 20) u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1892 u38 38),(R (R Z6414 u89 89) u99 99),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u113 Z2955 113),Z4080⟩,⟨⟨(R Z694 u30 30),Z5457,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 Z2225 108),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3253 127),(R (R Z4590 u38 38) u102 102)⟩,⟨⟨Z964,(R (R Z5811 u38 38) u102 102),Z964,Z964⟩,⟨Z2401,(R (R (R Z7052 u74 74) u82 82) u122 122),Z2401,Z2401⟩,Z3496,Z4827⟩⟩,⟨⟨⟨Z88,(R (R Z5159 u38 38) u102 102),Z88,Z88⟩,⟨(R Z1499 u89 89),(R Z6163 u74 74),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2774 u38 38),(R (R Z7564 u88 88) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3823⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z5310 u20 20),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6555 u98 98),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u127 Z3057 127),Z4168⟩,⟨⟨(R u15 Z736 15),Z5604,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2300,(R Z6870 u68 68),Z2300,Z2300⟩,(R u63 Z3271 63),Z4676⟩,⟨⟨Z1075,(R Z5882 u74 74),Z1075,Z1075⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z7162 u74 74) u122 122),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3579,Z4885⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5204 u20 20) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2815 63),(R (R Z7796 u99 99) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3863⟩,⟨⟨(R u15 Z518 15),(R Z5350 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2112,(R Z6594 u99 99),Z2112,Z2112⟩,(R u63 Z3128 63),(R Z4256 u86 86)⟩,⟨⟨(R u15 Z759 15),(R (R Z5722 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2343,(R Z6915 u82 82),Z2343,Z2343⟩,Z3327,(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z1167,(R (R Z5994 u68 68) u99 99),Z1167,Z1167⟩,⟨(R u113 Z2534 113),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3635,(R Z4937 u86 86)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5251 u20 20),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6338 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2866,(R (R Z3938 u38 38) u102 102)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2145,(R Z6710 u122 122),Z2145,Z2145⟩,(R Z3201 u30 30),Z4354⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5750,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2370 u38 38),(R (R Z6992 u98 98) u99 99),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3434,(R (R (R Z4790 u38 38) u86 86) u102 102)⟩,⟨⟨Z1197,(R Z6064 u98 98),Z1197,Z1197⟩,⟨(R (R (R (R Z2593 u82 82) u98 98) u116 116) u122 122),(R (R Z7263 u82 82) u99 99),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u122 122),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u122 122)⟩,Z3697,(R (R Z5023 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5028 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1260 u26 26),Z6096,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2610 49),(R (R Z7290 u82 82) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3724⟩,⟨⟨(R Z295 u102 102),(R Z5260 u20 20),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1736 u36 36),(R (R Z6363 u88 88) u98 98),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u104 Z2899 104),Z4005⟩,⟨⟨(R u79 Z645 79),(R Z5399 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2156,(R (R (R Z6731 u68 68) u74 74) u82 82),Z2156,Z2156⟩,(R u94 Z3219 94),Z4448⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5796 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2381,(R Z7026 u122 122),Z2381,Z2381⟩,Z3456,(R Z4796 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5086 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z6138 u74 74),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2731 113),(R (R Z7525 u88 88) u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3765⟩,⟨⟨(R u79 Z340 79),(R Z5289 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1920 u102 102),(R Z6442 u89 89),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2986,(R Z4124 u20 20)⟩,⟨⟨(R u94 Z711 94),(R (R Z5479 u38 38) u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R (R Z6797 u68 68) u88 88) u99 99),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3259 127),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5821,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7087 u74 74) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3519,(R (R Z4850 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5164 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z6174 u82 82),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2779 u38 38),(R (R Z7756 u98 98) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3831⟩,⟨⟨(R u1 Z423 1),(R Z5319 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6562 u98 98),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3071,(R Z4206 u20 20)⟩,⟨⟨(R u79 Z745 79),(R (R Z5622 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2318,(R (R Z6884 u74 74) u82 82),Z2318,Z2318⟩,(R u127 Z3295 127),Z4733⟩,⟨⟨Z1083,(R Z5956 u68 68),Z1083,Z1083⟩,⟨(R u49 Z2514 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3596,Z4899⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z6224 u82 82) u116 116),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2829,(R (R Z7841 u116 116) u122 122),Z2829,Z2829⟩,Z3874⟩,⟨⟨(R u79 Z550 79),(R Z5366 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2122,(R Z6664 u116 116),Z2122,Z2122⟩,(R u127 Z3154 127),(R Z4272 u86 86)⟩,⟨⟨(R u15 Z764 15),Z5733,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2349,(R Z6943 u116 116),Z2349,Z2349⟩,Z3372,(R Z4773 u20 20)⟩,⟨⟨(R Z1177 u88 88),(R (R Z6019 u68 68) u116 116),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2541,(R (R Z7213 u82 82) u88 88),Z2541,Z2541⟩,Z3644,(R Z4949 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5060 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1375 92),(R Z6106 u74 74),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2658,(R (R Z7311 u88 88) u99 99),Z2658,Z2658⟩,Z3741⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5264 u20 20),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1787 u36 36),(R Z6388 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2920 49),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u79 Z660 79),(R Z5413 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2204,(R (R Z6744 u68 68) u74 74),Z2204,Z2204⟩,(R u63 Z3238 63),(R (R Z4480 u38 38) u102 102)⟩,⟨⟨(R Z889 u26 26),(R (R Z5800 u38 38) u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2393,(R Z7036 u122 122),Z2393,Z2393⟩,Z3465,(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5141,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1445 92),(R Z6147 u74 74),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2739 113),(R (R (R Z7530 u88 88) u98 98) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3794⟩,⟨⟨Z354,(R Z5296 u20 20),Z354,Z354⟩,⟨Z1989,(R (R Z6536 u98 98) u99 99),Z1989,Z1989⟩,(R u63 Z3024 63),Z4144⟩,⟨⟨(R Z719 u74 74),Z5495,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3264,(R (R Z4608 u38 38) u102 102)⟩,⟨⟨Z1063,Z5843,Z1063,Z1063⟩,⟨Z2454,(R (R (R Z7094 u74 74) u88 88) u122 122),Z2454,Z2454⟩,Z3555,Z4855⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5193 u20 20) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1542 94),(R (R Z6194 u82 82) u98 98),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2801 u86 86),(R (R Z7765 u98 98) u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3848⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5325 u86 86),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z2084,(R (R Z6568 u98 98) u122 122),Z2084,Z2084⟩,(R (R Z3094 u28 28) u44 44),(R Z4226 u20 20)⟩,⟨⟨(R u79 Z749 79),Z5698,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2327,(R Z6901 u82 82),Z2327,Z2327⟩,Z3316,(R (R Z4742 u38 38) u102 102)⟩,⟨⟨Z1092,(R (R Z5964 u68 68) u82 82),Z1092,Z1092⟩,⟨(R u113 Z2525 113),(R (R Z7192 u82 82) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3616,(R (R Z4912 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5220 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1631 u28 28),(R Z6242 u89 89),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u127 Z2841 127),(R (R Z7852 u116 116) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3880⟩,⟨⟨Z562,(R Z5370 u86 86),Z562,Z562⟩,⟨Z2134,(R Z6698 u122 122),Z2134,Z2134⟩,Z3175,(R Z4306 u86 86)⟩,⟨⟨(R u15 Z768 15),Z5737,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2355,(R (R Z6949 u88 88) u98 98),Z2355,Z2355⟩,Z3397,(R Z4780 u20 20)⟩,⟨⟨Z1184,(R Z6031 u74 74),Z1184,Z1184⟩,⟨(R u49 Z2545 49),(R (R (R Z7248 u82 82) u98 98) u99 99),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3651,Z4998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5066 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z6116 u74 74) u88 88),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2700,(R Z7409 u88 88),Z2700,Z2700⟩,Z3756⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5278 u20 20) u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1885,(R (R Z6399 u88 88) u122 122),Z1885,Z1885⟩,(R u49 Z2930 49),(R Z4054 u20 20)⟩,⟨⟨Z684,Z5447,Z684,Z684⟩,⟨(R Z2214 u44 44),(R (R (R Z6754 u68 68) u82 82) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3250 127),(R (R Z4520 u38 38) u102 102)⟩,⟨⟨Z948,(R (R Z5807 u38 38) u102 102),Z948,Z948⟩,⟨(R Z2398 u102 102),(R (R Z7047 u74 74) u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3491,Z4810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5147,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1471 u30 30),(R Z6156 u74 74),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2750,(R (R Z7556 u88 88) u122 122),Z2750,Z2750⟩,Z3813⟩,⟨⟨(R Z378 u40 40),(R Z5307 u20 20),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z2002 u40 40),(R Z6546 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3045 127),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u15 Z732 15),Z5601,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6844 u68 68) u98 98),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u63 Z3268 63),(R (R Z4616 u38 38) u102 102)⟩,⟨⟨(R Z1071 u86 86),Z5863,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2477 u44 44),(R (R (R Z7136 u74 74) u98 98) u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3574,(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R (R Z5199 u20 20) u38 38) u86 86) u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7783 u99 99),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3859⟩,⟨⟨Z481,(R Z5345 u86 86),Z481,Z481⟩,⟨Z2107,(R (R Z6590 u99 99) u116 116),Z2107,Z2107⟩,(R u63 Z3125 63),(R Z4250 u20 20)⟩,⟨⟨(R u79 Z755 79),(R (R Z5719 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2338,(R (R Z6908 u82 82) u99 99),Z2338,Z2338⟩,Z3320,(R Z4751 u20 20)⟩,⟨⟨Z1148,(R (R Z5990 u68 68) u98 98),Z1148,Z1148⟩,⟨(R u113 Z2529 113),(R Z7200 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3620,(R Z4926 u20 20)⟩⟩,⟨⟨⟨Z249,(R Z5246 u20 20),Z249,Z249⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6310 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2855,Z3885⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R (R (R Z5383 u38 38) u86 86) u102 102),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨Z2142,(R Z6704 u116 116),Z2142,Z2142⟩,Z3194,Z4324⟩,⟨⟨(R u79 Z792 79),Z5747,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2364,(R (R Z6956 u88 88) u116 116),Z2364,Z2364⟩,Z3418,(R Z4784 u86 86)⟩,⟨⟨Z1191,(R Z6048 u88 88),Z1191,Z1191⟩,⟨(R u49 Z2549 49),(R (R Z7255 u82 82) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3684,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5072 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1425 92),(R (R Z6131 u74 74) u98 98),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2712 49),(R (R Z7460 u99 99) u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3761⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5283 u20 20) u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1893 u38 38),(R (R Z6416 u89 89) u99 99),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z2961 u89 89) u122 122),(R (R Z4085 u38 38) u102 102)⟩,⟨⟨(R Z695 u30 30),Z5461,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z2241 u99 99),(R (R Z6765 u68 68) u88 88),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u127 Z3254 127),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨Z965,(R (R Z5812 u38 38) u102 102),Z965,Z965⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7080 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3498,(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5160 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z6164 u74 74),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2775,(R (R Z7566 u88 88) u122 122),Z2775,Z2775⟩,Z3826⟩,⟨⟨Z406,(R Z5311 u20 20),Z406,Z406⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6556 u98 98),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u127 Z3061 127),Z4176⟩,⟨⟨(R u15 Z741 15),Z5605,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2303,(R (R Z6873 u68 68) u122 122),Z2303,Z2303⟩,(R u63 Z3272 63),Z4680⟩,⟨⟨Z1077,(R Z5887 u82 82),Z1077,Z1077⟩,⟨(R u108 Z2492 108),(R (R Z7167 u74 74) u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3589,Z4886⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5205 u20 20) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2820 63),(R Z7812 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3864⟩,⟨⟨(R u15 Z519 15),(R Z5352 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2115,(R Z6595 u99 99),Z2115,Z2115⟩,(R u63 Z3140 63),(R Z4262 u86 86)⟩,⟨⟨(R u15 Z760 15),(R (R Z5723 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2344,(R (R Z6916 u82 82) u122 122),Z2344,Z2344⟩,Z3351,(R (R Z4768 u20 20) u86 86)⟩,⟨⟨Z1168,(R (R Z5996 u68 68) u99 99),Z1168,Z1168⟩,⟨(R u113 Z2535 113),(R (R (R Z7206 u82 82) u88 88) u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3637,(R Z4941 u86 86)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5253 u20 20),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6340 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2872,Z3980⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2146,(R (R Z6713 u68 68) u74 74),Z2146,Z2146⟩,(R Z3203 u30 30),Z4356⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5752,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2371,(R Z6997 u98 98),Z2371,Z2371⟩,Z3437,(R Z4791 u86 86)⟩,⟨⟨Z1198,(R Z6067 u99 99),Z1198,Z1198⟩,⟨(R u49 Z2595 49),(R (R (R Z7264 u82 82) u99 99) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3703,(R (R Z5024 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18359 ok18359)
