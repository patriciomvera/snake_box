import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s42311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153058410315284664) (lf 8560054943508725055508) (lf 57349)) (node (lf 12550627475) (lf 900803493189935128) (lf 120953527566424) (lf 12550627475)) (node (lf 68723570860061) (lf 918829986595848232) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855819) (lf 1004403883919212594) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 79791760605864921497911300) (lf 17249050873) (lf 801732000385220646) (lf 79791760605864921497911300)) (node (lf 270353) (lf 7527055287578597376016) (lf 270353) (lf 270353)) (node (lf 127008023060679) (lf 918836583665713196) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 127558314983528) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154255887) (lf 3375405) (lf 93465736839210) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 900803493190008856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 9298059835337991585850) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 828737105475076104) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537345173) (lf 3490139) (lf 945857084065988664) (lf 10537345173)) (node (lf 93696104730989123407757334) (lf 837755296490520604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309248211) (lf 1004406080123928584) (lf 16309248211) (lf 16309248211)) (node (lf 16846315699) (lf 6936777489418304241676) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1138823) (lf 16846250171) (lf 828743701202665492) (lf 1138823)) (node (lf 85837127537679366701088780) (lf 927853678659469347) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 1080963973643681832) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 101160975851576) (lf 8389369885) (lf 8389369885))) (node (node (lf 900803498022609028) (lf 3449251) (lf 882796793678037030) (lf 900803498022609028)) (node (lf 1368103) (lf 8043681215233716191248) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1080977167783411756) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 630578721870413832) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 3473719) (lf 8117414167024857743410) (lf 9346855575561)) (node (lf 32439284441139) (lf 6862999526919656341528) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793849485) (lf 9298086864632337252424) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016824881924623630434348) (lf 8560172030501967134728) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5838921751) (lf 3506535) (lf 8560181066288524214332) (lf 5838921751)) (node (lf 66524279136309) (lf 1080949679992438812) (lf 66524279136309) (lf 66524279136309)) (node (lf 134155184259220) (lf 1004411577950584844) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980582645) (lf 828739304498331660) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1155205) (lf 139105067245789) (lf 8117450179329202356244) (lf 1155205)) (node (lf 121508719730837) (lf 7379382255796850196496) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 927853678659469352) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 1004411581708681284) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3277077) (lf 7305739408983605051434) (lf 11476885643)) (node (lf 31338833174537) (lf 9150666003643397701648) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 9150512897748741242926) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 6789149491433807593480) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3422724115) (lf 3227973) (lf 8560235103986494619698) (lf 3422724115)) (node (lf 1089973376620322962) (lf 9150422813661565763608) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1071978770998051014) (lf 8043744298613848326220) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 9003001974662858768392) (lf 16040943823) (lf 16040943823))) (node (node (lf 48929945346057) (lf 3408241) (lf 1098981670956924988) (lf 48929945346057)) (node (lf 12416622745) (lf 7896107269240841109532) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 1004411578487455764) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 882782500026875916) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13355786375) (lf 2105591) (lf 1098959680724205588) (lf 13355786375)) (node (lf 1319067) (lf 918813493921382416) (lf 1319067) (lf 1319067)) (node (lf 15369609413) (lf 1117024657037197352) (lf 15369609413) (lf 15369609413)) (node (lf 876611) (lf 1004423676739420234) (lf 876611) (lf 876611))) (node (node (lf 81000834017453136196747268) (lf 3359007) (lf 7305793452179133595690) (lf 81000834017453136196747268)) (node (lf 102266259726474) (lf 783709901133512728) (lf 102266259726474) (lf 102266259726474)) (node (lf 129206509478091) (lf 9150666023434607001652) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465828) (lf 6936777487219280986120) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 846777892263657528) (lf 7748434236364146507923)) (node (lf 12148170901) (lf 8043708241229526974488) (lf 12148170901) (lf 12148170901)) (node (lf 630801) (lf 9150666042126304673878) (lf 630801) (lf 630801)) (node (lf 140753663541480) (lf 6789149493632830849036) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 101715631349897) (lf 3219847) (lf 1044942872938086468) (lf 101715631349897)) (node (lf 103916399648923) (lf 9150666010240467468316) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900403601495359512) (lf 1004418176765280294) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528306077753) (lf 6272640663966070390804) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 548869) (lf 2056315) (lf 6936777493816350752788) (lf 548869)) (node (lf 14698373275) (lf 918820090991370268) (lf 134148204101720) (lf 14698373275)) (node (lf 68723570745373) (lf 1135002771930857512) (lf 68723570745373) (lf 68723570745373)) (node (lf 8191345281055680184474) (lf 1004418177570586674) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 84122371432583) (lf 2105593) (lf 828753596807315494) (lf 84122371432583)) (node (lf 10805780625) (lf 7379508356586416799760) (lf 10805780625) (lf 10805780625)) (node (lf 7896134315035445444742) (lf 963880277192015916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908965) (lf 6124949611188743929864) (lf 1908965) (lf 1908965))) (node (node (lf 5301985295) (lf 3359023) (lf 9003056036550084984874) (lf 5301985295)) (node (lf 16040452267) (lf 1080947480969183256) (lf 16040452267) (lf 16040452267)) (node (lf 6241755205) (lf 9298140900131284402234) (lf 6241755205) (lf 6241755205)) (node (lf 62129722712109) (lf 7453331357280361742344) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 99516339626117) (lf 3375457) (lf 1098979471933505592) (lf 99516339626117)) (node (lf 135802102669479) (lf 981870486713860124) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832787653) (lf 122604674023432) (lf 14832787653) (lf 14832787653)) (node (lf 68727329415221) (lf 801717705391882252) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1089541) (lf 68727732084845) (lf 9002839851673342902292) (lf 1089541)) (node (lf 85837127663781805736230924) (lf 1135019269370642508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 918836583665713192) (lf 516151) (lf 516151)) (node (lf 16980353243) (lf 122607895412792) (lf 16980353243) (lf 16980353243))) (node (node (lf 2885787659) (lf 3293449) (lf 1098969576328855590) (lf 2885787659)) (node (lf 56628540203047) (lf 7600977371862391160848) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 1080983764853276716) (lf 7047028805) (lf 7047028805)) (node (lf 15638257863) (lf 6567707497755597504520) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035172900632860393480) (lf 3359035) (lf 7305793456577180106802) (lf 10035172900632860393480)) (node (lf 92487031319406406334308386) (lf 7896017195049270280216) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 112713499443340) (lf 9298122893429356281928) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211051) (lf 8560181037701221892104) (lf 7584211051) (lf 7584211051))) (node (node (lf 12282175639) (lf 3260777) (lf 9002920938456868274236) (lf 12282175639)) (node (lf 31339638497305) (lf 9150368772665060474908) (lf 31339638497305) (lf 31339638497305)) (node (lf 1761367) (lf 990868890009985036) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 7748479264659274694668) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1613957) (lf 1153060609606975708) (lf 891794097328144404) (lf 1613957)) (node (lf 8117414157133615939732) (lf 8043465042451602014224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 1117004865827602472) (lf 1728707) (lf 1728707)) (node (lf 1056861) (lf 1004423676336767044) (lf 1056861) (lf 1056861))) (node (node (lf 1155085) (lf 3375385) (lf 8560118005998136262698) (lf 1155085)) (node (lf 1333122668064743462) (lf 6420169582758764707864) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1044945627757707400) (lf 7896107282434980642868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205487820872) (lf 747672312182259720) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3422773267) (lf 3162439) (lf 1098976173398622258) (lf 3422773267)) (node (lf 33538661834773) (lf 7896107267041817853976) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092016033906830) (lf 8855419052257054507084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 6124985642184786214924) (lf 16040714415) (lf 16040714415))) (node (node (lf 48929945329673) (lf 3178869) (lf 891820485607211076) (lf 48929945329673)) (node (lf 1116994424628740248) (lf 9298059818845317169180) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1108007568553951382) (lf 990873288056496148) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 8560199054298754662412) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13355901063) (lf 2056431) (lf 1044916484659019796) (lf 13355901063)) (node (lf 1269911) (lf 1116971880478474256) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 918829986595848236) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 122609640079442) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3522847) (lf 8117450191423830261802) (lf 112710479093899)) (node (lf 1053944579064422538) (lf 900803493189976088) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634058124478226456770) (lf 7896107283534492270646) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621449416) (lf 801715506368626696) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 29139004497941) (lf 3277139) (lf 882806687940509752) (lf 29139004497941)) (node (lf 103916265447573) (lf 8855401009271242670104) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716463577138528272) (lf 9298276037806919712880) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7852679251) (lf 8560036924712169029644) (lf 7852679251) (lf 7852679251))) (node (node (lf 828746454143238280) (lf 3441021) (lf 1044943972181147718) (lf 828746454143238280)) (node (lf 102816351084699) (lf 98959536521256) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398278171) (lf 122606687453222) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950943320) (lf 7231871355800711905300) (lf 113643749955258445950943320) (lf 113643749955258445950943320))))) (node (node (node (node (lf 286731) (lf 8255135803) (lf 801722103438393364) (lf 286731)) (node (lf 33537051025429) (lf 131948911886371) (lf 1099005860212736104) (lf 33537051025429)) (node (lf 12685107381) (lf 918833285130780712) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 1044957721042681906) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499205) (lf 3195139) (lf 7305757421183091310630) (lf 110510650499205)) (node (lf 352291) (lf 8043591143241168617488) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 1135017065582231596) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 6936606350433440595976) (lf 1892455) (lf 1892455))) (node (node (lf 13892722831) (lf 3162419) (lf 828760193877082162) (lf 13892722831)) (node (lf 131403384971407) (lf 6715398552731947221016) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241755149) (lf 7896125307828606435400) (lf 6241755149) (lf 6241755149)) (node (lf 68727060930637) (lf 8560136001704948105224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 1098979471933669432) (lf 6641530511650192507012)) (node (lf 828762948696850582) (lf 783712100156801052) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14161584277) (lf 1004384090159480844) (lf 14161584277) (lf 14161584277)) (node (lf 112434676557187077582389300) (lf 6936804511016068513804) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1409392645) (lf 68727329366077) (lf 846758099712180244) (lf 1409392645)) (node (lf 121506572230797) (lf 1117024657037197347) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 1135009369000722472) (lf 2105533) (lf 2105533)) (node (lf 139103053766813) (lf 1004418178241675324) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 5033385995) (lf 3244301) (lf 6936777505910978658346) (lf 5033385995)) (node (lf 100617059360903) (lf 9150503874056812068880) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 1135043453861691436) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 7453151213295266594824) (lf 16577781959) (lf 16577781959))) (node (node (lf 88520417976457) (lf 3506491) (lf 8560172053591711318066) (lf 88520417976457)) (node (lf 100617462112403) (lf 7379517368183718068248) (lf 100617462112403) (lf 100617462112403)) (node (lf 5302214727) (lf 9150666034429723279432) (lf 5302214727) (lf 5302214727)) (node (lf 7449960495) (lf 909801898767892488) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282159239) (lf 3195245) (lf 1044938474623008828) (lf 12282159239)) (node (lf 11511308765289750364200) (lf 7379517370382741323804) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 65426915254343) (lf 1099000914021089292) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547829) (lf 846753703007846412) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764803079) (lf 1139548161054572732) (lf 909808495837659156) (lf 4764803079)) (node (lf 270363) (lf 702640709660016656) (lf 270363) (lf 270363)) (node (lf 97926681079912863791333380) (lf 1117005965339246632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1004413780866187334) (lf 876645) (lf 876645))) (node (node (lf 24740957921293) (lf 3490073) (lf 7305757423382114566186) (lf 24740957921293)) (node (lf 32438613270539) (lf 7526974227183351070744) (lf 32438613270539) (lf 32438613270539)) (node (lf 50033081294923) (lf 8043699249423435006004) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205353373736) (lf 7231889363602151653384) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403094675) (lf 3293511) (lf 1044932977333436466) (lf 10403094675)) (node (lf 64325524332597) (lf 9298059816646293913624) (lf 64325524332597) (lf 64325524332597)) (node (lf 647241) (lf 9298239989218691383372) (lf 647241) (lf 647241)) (node (lf 7584211053) (lf 6936642381429482881036) (lf 7584211053) (lf 7584211053))) (node (node (lf 84628054144109948558278664) (lf 3309941) (lf 909834884116725828) (lf 84628054144109948558278664)) (node (lf 32439015923739) (lf 8855355975473992138780) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901719) (lf 1099000914557960212) (lf 8120901719) (lf 8120901719)) (node (lf 16577650871) (lf 990868890010189836) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 40133852209159) (lf 1958111) (lf 6936741474914936373286) (lf 40133852209159)) (node (lf 1826967) (lf 918813493921415184) (lf 1826967) (lf 1826967)) (node (lf 56630687883271) (lf 900818886352863276) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990887) (lf 1099000918718709842) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3309863) (lf 7453376411968333201450) (lf 112710479093893)) (node (lf 59927477723149) (lf 981868287690604568) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634058124478159274122) (lf 8855355989767643299894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 9002812823478508863496) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182836929063844724740) (lf 3408215) (lf 891813887195267128) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 9150566928849641881624) (lf 134702591025301) (lf 134702591025301)) (node (lf 63228026183699) (lf 14965997631) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 6936741460621285212172) (lf 7718199347) (lf 7718199347))) (node (node (lf 3959660571) (lf 3383707) (lf 8560235117180634153034) (lf 3959660571)) (node (lf 1126003273486385306) (lf 112155286667304) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12765561280206010400794) (lf 1004406082405629994) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 113643749955257345633878072) (lf 6567806583544469602324) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 1106053) (lf 16980598971) (lf 6936804515414115024916) (lf 1106053)) (node (lf 51129237020685) (lf 918833285130780707) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 837769590141796392) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605901) (lf 1004410481391730744) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 9002857875967457067046) (lf 7379382255801213173892)) (node (lf 1867956) (lf 7379517363785671557136) (lf 1867956) (lf 1867956)) (node (lf 40136939708425) (lf 1080976068271767596) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 7748263089678137262088) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706439) (lf 3326259) (lf 7231970451485188653106) (lf 13892706439)) (node (lf 16174669969) (lf 7895990173451506008088) (lf 16174669969) (lf 16174669969)) (node (lf 59928551661581) (lf 7896134315027861192776) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 7453367386077380771848) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5838675991) (lf 3195235) (lf 8117450201319434911804) (lf 5838675991)) (node (lf 1107986125593821334) (lf 918820090991181852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16443482261) (lf 1004403881369075724) (lf 16443482261) (lf 16443482261)) (node (lf 13724936103172250566708) (lf 7748461250260765179916) (lf 13724936103172250566708) (lf 13724936103172250566708)))) (node (node (node (lf 10000343173) (lf 114852675792889672658419772) (lf 9002857866071852417044) (lf 10000343173)) (node (lf 103914654638221) (lf 684626311150501904) (lf 103914654638221) (lf 103914654638221)) (node (lf 140750106329248) (lf 981894675969933352) (lf 140750106329248) (lf 140750106329248)) (node (lf 139103053652125) (lf 1044957721713770556) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 11476770955) (lf 3457297) (lf 801734199408476202) (lf 11476770955)) (node (lf 126456052433063) (lf 9150512881256066826256) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333745161) (lf 8855337970971087274030) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 8559955857719852957704) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 720655664502898824) (lf 3350935) (lf 9002902918560800620594) (lf 720655664502898824)) (node (lf 837769598330101906) (lf 9150404799263056248856) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 61028197556295) (lf 8043708269816829296716) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 1044909887320686600) (lf 16175194347) (lf 16175194347))) (node (node (lf 1253401) (lf 3342701) (lf 990895279363031100) (lf 1253401)) (node (lf 136901614297269) (lf 9150422815860589019164) (lf 136901614297269) (lf 136901614297269)) (node (lf 12618104419557713788998) (lf 1004403881905946644) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147447) (lf 7748515293456293724172) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4765048839) (lf 1007735) (lf 9002956945263654748180) (lf 4765048839)) (node (lf 221199) (lf 9150287701274697891856) (lf 221199) (lf 221199)) (node (lf 125907840344261) (lf 1135024762163740712) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 1044957722384859206) (lf 942183) (lf 942183))) (node (node (lf 80999653353768227677749252) (lf 3440925) (lf 8117414162626811232298) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8855139800492854706200) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829174300683) (lf 8855364995867386429492) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803301) (lf 8117333079141820743688) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161207443) (lf 3260747) (lf 7305757431078695960632) (lf 14161207443)) (node (lf 12416622771) (lf 8855355973274968883224) (lf 12416622771) (lf 12416622771)) (node (lf 7583948817) (lf 9150566958536455831630) (lf 7583948817) (lf 7583948817)) (node (lf 8657969261) (lf 8559955859918876213260) (lf 8657969261) (lf 8657969261))) (node (node (lf 101715094462613) (lf 3449251) (lf 1098986069003272260) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 8855364982673246896156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 1004406082137194534) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 8560280119092047478796) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 40134926016521) (lf 1056893) (lf 765703203366191142) (lf 40134926016521)) (node (lf 2214830097) (lf 1080943082922672144) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 927841584031383596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 134155384815704) (lf 7315726437) (lf 7315726437))) (node (node (lf 918820095354028164) (lf 3162411) (lf 8560199070791429079082) (lf 918820095354028164)) (node (lf 1351139265865949196) (lf 783709901133545496) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 7315497035) (lf 9150566945342316298294) (lf 7315497035) (lf 7315497035)) (node (lf 16040943819) (lf 7453313342881852227592) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876947) (lf 3277145) (lf 8560199078488010473528) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 9298275989428408090648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12470512453668770955282) (lf 1004393985495842824) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662515) (lf 8560054939110678544396) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537361555) (lf 3539327) (lf 8560280153176907939914) (lf 10537361555)) (node (lf 33539064504349) (lf 136347495268392) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003542139091) (lf 1004423674591936554) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 7453250299084138692628) (lf 136905641238713) (lf 136905641238713)))))) (node (node (node (node (node (lf 90117) (lf 1121531563521933496) (lf 765693307761541140) (lf 90117)) (node (lf 14698111123) (lf 1116999920173121560) (lf 1098999263142838360) (lf 14698111123)) (node (lf 33538661785629) (lf 927837185984806952) (lf 33538661785629) (lf 33538661785629)) (node (lf 120410684874907) (lf 1004406082942500914) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 79791760605869319544422404) (lf 17249050865) (lf 9002812839971183280166) (lf 79791760605869319544422404)) (node (lf 10805813401) (lf 7600842263873569800208) (lf 10805813401) (lf 10805813401)) (node (lf 118210990497927) (lf 1080966172666970156) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 1099005867393450088) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301723147) (lf 3391789) (lf 1098971775352111146) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 918817891967926296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625469003) (lf 9150503897146556252218) (lf 59929625469003) (lf 59929625469003)) (node (lf 1126030764498567338) (lf 9002839845076273135624) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 99516071190661) (lf 3539291) (lf 990893079266000952) (lf 99516071190661)) (node (lf 93696104730988573316399126) (lf 900805692213231644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569875) (lf 1004410478170505224) (lf 14698569875) (lf 14698569875)) (node (lf 16309182643) (lf 7231925394598193938444) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1204359) (lf 16846119099) (lf 8117396136133673811988) (lf 1204359)) (node (lf 85837127663781805736280084) (lf 963882476215304227) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905971869) (lf 1116992771199516712) (lf 139100905971869) (lf 139100905971869)) (node (lf 68725718491165) (lf 122607895248952) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 1138699) (lf 3178761) (lf 9002893904764476096550) (lf 1138699)) (node (lf 30239724216359) (lf 8855337954478412857360) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 1117005965339246636) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118569510) (lf 9002641686692668473352) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1140973577) (lf 3506487) (lf 8560136024794692288562) (lf 1140973577)) (node (lf 30240126951443) (lf 7379508360984463310872) (lf 30240126951443) (lf 30240126951443)) (node (lf 121509793800333) (lf 8043744296414825070664) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824868412175078228012) (lf 882780301003620360) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 84023517546404981246148614) (lf 3178857) (lf 891816087560699964) (lf 84023517546404981246148614)) (node (lf 31339772715033) (lf 1116978477548273692) (lf 31339772715033) (lf 31339772715033)) (node (lf 134154513055892) (lf 1004413776973873164) (lf 134154513055892) (lf 134154513055892)) (node (lf 139104933028021) (lf 9002839847275296391180) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 13221601413) (lf 141304224719069) (lf 8560172037099036901396) (lf 13221601413)) (node (lf 121508719730829) (lf 7526956208386795044880) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 963882476215304232) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 1004413780731969604) (lf 761945) (lf 761945))) (node (node (lf 13624369291) (lf 3293461) (lf 7453313361573549899818) (lf 13624369291)) (node (lf 57728185999399) (lf 9298275985030361579536) (lf 57728185999399) (lf 57728185999399)) (node (lf 127556839325892) (lf 9150666020136072118318) (lf 127556839325892) (lf 127556839325892)) (node (lf 66528037642281) (lf 6936723444023752441864) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5570207763) (lf 3260741) (lf 945853785531105330) (lf 5570207763)) (node (lf 1482805) (lf 9297996766251510611992) (lf 1482805) (lf 1482805)) (node (lf 999912930287337614) (lf 8855401037858544992332) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 1044909887589253128) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143619751945) (lf 3457393) (lf 7453376426261984362564) (lf 18143619751945)) (node (lf 16711622837) (lf 8043681221830785957916) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 1004413777510744084) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 9002893890470824935436) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11208351879) (lf 2105583) (lf 8560280123490093989908) (lf 11208351879)) (node (lf 1319063) (lf 927820693310341136) (lf 1319063) (lf 1319063)) (node (lf 13758931077) (lf 1135039055815114792) (lf 13758931077) (lf 13758931077)) (node (lf 942115) (lf 1044957722653294666) (lf 942115) (lf 942115))) (node (node (lf 81000834017453136398098436) (lf 3408159) (lf 7453367404769078444074) (lf 81000834017453136398098436)) (node (lf 128655344124075) (lf 810731499300388888) (lf 128655344124075) (lf 128655344124075)) (node (lf 113813212455051) (lf 9298239976024551850036) (lf 113813212455051) (lf 113813212455051)) (node (lf 1080992019110461640) (lf 7231925392399170682888) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1220629) (lf 3162451) (lf 9002857885863061717048) (lf 1220629)) (node (lf 16443154611) (lf 8855364980474223640600) (lf 16443154611) (lf 16443154611)) (node (lf 925769) (lf 9298239994716249522262) (lf 925769) (lf 925769)) (node (lf 1990771) (lf 6936723446222775697420) (lf 1990771) (lf 1990771))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 9003056050843736145988) (lf 6789122479188201341064)) (node (lf 138001394393267) (lf 9298239962830412316700) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 122606687289382) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 6567788569145960087572) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 90119) (lf 8389615707) (lf 7231925398996240449556) (lf 90119)) (node (lf 8043618171440365453450) (lf 4496654376) (lf 1044956067077619804) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 819754091852234792) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9224371956933029675162) (lf 122607492595762) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 110510650499207) (lf 2105585) (lf 8560118003799113007142) (lf 110510650499207)) (node (lf 1319065) (lf 7527082309176361648144) (lf 1319065) (lf 1319065)) (node (lf 8486430125394151096454) (lf 981894675969933356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 6272523563778688778248) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 3408175) (lf 1098971775352274986) (lf 9731956875)) (node (lf 11745419407) (lf 1116976278525018136) (lf 11745419407) (lf 11745419407)) (node (lf 7315497029) (lf 9150666026733141884986) (lf 7315497029) (lf 7315497029)) (node (lf 68726792478797) (lf 7748479262460251439112) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10537312389) (lf 3408225) (lf 990893080339775544) (lf 10537312389)) (node (lf 100617327796375) (lf 1080949679992406044) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443482323) (lf 1004423672310235144) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867109) (lf 8560090967907697573900) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 872488965) (lf 70926889558125) (lf 7231970434992514236436) (lf 872488965)) (node (lf 86322065875085) (lf 1080977167783411747) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 927843783054671912) (lf 516143) (lf 516143)) (node (lf 14832853149) (lf 1099000916973879352) (lf 14832853149) (lf 14832853149))) (node (node (lf 5033271307) (lf 3326217) (lf 1044926380263669798) (lf 5033271307)) (node (lf 56628540137479) (lf 7896125277042280857616) (lf 56628540137479) (lf 56628540137479)) (node (lf 4899512329) (lf 1135026961187029036) (lf 4899512329) (lf 4899512329)) (node (lf 15638257831) (lf 6789068426640514777096) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724190736521) (lf 3391803) (lf 7453367409167124955186) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 8855247886883911794712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990904631520952460) (lf 8855419050058031251528) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211047) (lf 891787500258377736) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429659287) (lf 3309929) (lf 945859281747066940) (lf 14429659287)) (node (lf 66524279119913) (lf 7379508363183486566428) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106587207) (lf 1004423672578670604) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 846753701665669132) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1105927) (lf 1153060609606975676) (lf 9002902902068126203924) (lf 1105927)) (node (lf 8117414157133615939724) (lf 8855121781696298680336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1135019264605519912) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 1044957722250641476) (lf 1056857) (lf 1056857))) (node (node (lf 15944059559947) (lf 3408153) (lf 828755797172748330) (lf 15944059559947)) (node (lf 1333122668064743432) (lf 6641530511643681980440) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 127556839325832) (lf 8855337974269622157364) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807456308923179341512744) (lf 6567806576947399835656) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5570256915) (lf 3211591) (lf 8560280139982768406578) (lf 5570256915)) (node (lf 64325524299827) (lf 8043681219631762702360) (lf 64325524299827) (lf 64325524299827)) (node (lf 5302231113) (lf 9150566957436944203852) (lf 5302231113) (lf 5302231113)) (node (lf 8855513644349823500462) (lf 6272559594774731063308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 48932092846101) (lf 3195253) (lf 9002902928456405270596) (lf 48932092846101)) (node (lf 1531963) (lf 7600977378459460927516) (lf 1531963) (lf 1531963)) (node (lf 1108007568553853078) (lf 1004423673115541524) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 909804097791148044) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13356032135) (lf 2056415) (lf 9003056024455457079316) (lf 13356032135)) (node (lf 1269903) (lf 810727101253910544) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 927837185984806956) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990885) (lf 1004423677276291154) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720901) (lf 3162407) (lf 8560172049193664806954) (lf 86321394720901)) (node (lf 33538124898317) (lf 918817891967893528) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043708269824413548682) (lf 8855337975369133785142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 8117369107938839773192) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 3293523) (lf 8560172056890246201400) (lf 83417800140907063963435012)) (node (lf 134702859493557) (lf 9150548914451132366872) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 122606687084582) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 747674511205515276) (lf 7852679219) (lf 7852679219))) (node (node (lf 828750302635278472) (lf 3506557) (lf 1044943972449714246) (lf 828750302635278472)) (node (lf 846779546229620890) (lf 100059182366760) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 67626206978123) (lf 1099000915765919782) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950812216) (lf 747678907909849108) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 548875) (lf 16980599027) (lf 8560090972305744085012) (lf 548875)) (node (lf 18143888187405) (lf 131948912074796) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 927840484519739432) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 122607492759602) (lf 6241869901) (lf 6241869901))) (node (node (lf 110511187370117) (lf 3219847) (lf 846767995316830246) (lf 110511187370117)) (node (lf 417827) (lf 8855247882485865283600) (lf 417827) (lf 417827)) (node (lf 4899528773) (lf 927853678659469356) (lf 4899528773) (lf 4899528773)) (node (lf 7449944167) (lf 7231754255613330292744) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222795) (lf 3227955) (lf 8560118010396182773810) (lf 11745222795)) (node (lf 1071952929991475342) (lf 6862972505321892069400) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7315496973) (lf 8855355999663247949896) (lf 7315496973) (lf 7315496973)) (node (lf 68727060930605) (lf 846751503984590856) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 3514795) (lf 7305793462074738245692) (lf 1237015)) (node (lf 1107986675685277862) (lf 819740897712635932) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16443400341) (lf 1004393985764278284) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250681396) (lf 7231952416195958210572) (lf 13724936103172250681396) (lf 13724936103172250681396)))) (node (node (node (lf 4630618117) (lf 68727329235005) (lf 8117414150532183326740) (lf 4630618117)) (node (lf 121508719730843) (lf 1135043453861691459) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515681) (lf 918844280247222312) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 122608163684412) (lf 16980353229) (lf 16980353229))) (node (node (lf 5033517067) (lf 3260685) (lf 7231925411090868355114) (lf 5033517067)) (node (lf 127005875364007) (lf 7896134284241535614992) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 9150404811357684154414) (lf 7047159881) (lf 7047159881)) (node (lf 16577781927) (lf 7748299118475156291592) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940489) (lf 3522875) (lf 882803390747803698) (lf 9731940489)) (node (lf 133602945179827) (lf 7527091320773662916632) (lf 133602945179827) (lf 133602945179827)) (node (lf 7449731147) (lf 9298239987019668127816) (lf 7449731147) (lf 7449731147)) (node (lf 7449927727) (lf 9002920909869565952008) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642887) (lf 3244397) (lf 103361341489212) (lf 14429642887)) (node (lf 11511308765289616048152) (lf 7527091322972686172188) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106488855) (lf 1004393986301149204) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618513076) (lf 9002857861673805905932) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 2617368583) (lf 1153060609204125884) (lf 9002920916466635718676) (lf 2617368583)) (node (lf 270351) (lf 6641530507245635469328) (lf 270351) (lf 270351)) (node (lf 11953940559313576148996) (lf 1135020364117164072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942181) (lf 1004418178912763974) (lf 942181) (lf 942181))) (node (node (lf 42333143965709) (lf 3326235) (lf 7453331375972059414570) (lf 42333143965709)) (node (lf 58827831877675) (lf 7600761203478323494936) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 8855355988668131672116) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803303) (lf 7305676339897124077576) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013707411) (lf 3162443) (lf 9003056040948131495986) (lf 12013707411)) (node (lf 64325255864341) (lf 7600977376260437671960) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583948873) (lf 9298276018015710412876) (lf 7583948873) (lf 7583948873)) (node (lf 7584211049) (lf 7231790286609372577804) (lf 7584211049) (lf 7584211049))) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 9002920942854914785348) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 9150503880653881835548) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 1004396186532397094) (lf 5973401625) (lf 5973401625)) (node (lf 9150697582724241866934) (lf 1044912086343942156) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 22541666164741) (lf 1153058960071049438) (lf 7453250308979743342630) (lf 22541666164741)) (node (lf 1826959) (lf 927820693310373904) (lf 1826959) (lf 1826959)) (node (lf 98531217821735768226848834) (lf 1080962874132037676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 122610311200856) (lf 1990891) (lf 1990891))) (node (node (lf 702640716170477700) (lf 3326247) (lf 8560181056392919564330) (lf 702640716170477700)) (node (lf 1351112876580225036) (lf 1080947480969150488) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1679437) (lf 9150503894947532996662) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 6936804508817045258248) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182836931262867980292) (lf 3424599) (lf 8560181064089500958776) (lf 10182836931262867980292)) (node (lf 12685058197) (lf 9298140881439586730008) (lf 12685058197) (lf 12685058197)) (node (lf 12470512453668972421186) (lf 127558314950719) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577896691) (lf 7231889365801174908940) (lf 16577896691) (lf 16577896691))) (node (node (lf 6107144219) (lf 3408255) (lf 1044946171204403274) (lf 6107144219)) (node (lf 1126002723126591642) (lf 113254932512808) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765696388745191374874) (lf 1004410480452206634) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905775554793) (lf 6789167512429386874900) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1138821) (lf 16846315739) (lf 7231952420594004721684) (lf 1138821)) (node (lf 51131384569877) (lf 963880277192015907) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 900819985864507432) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718605853) (lf 1004411580903374904) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 900799099506311300) (lf 3293443) (lf 7453367402570055188518) (lf 900799099506311300)) (node (lf 1867908) (lf 7527091316375616405520) (lf 1867908) (lf 1867908)) (node (lf 5973286983) (lf 1117004865827602476) (lf 5973286983) (lf 5973286983)) (node (lf 7449927751) (lf 630578720528236552) (lf 7449927751) (lf 7449927751))) (node (node (lf 13892968591) (lf 3375413) (lf 7305757427780161077298) (lf 13892968591)) (node (lf 1974417) (lf 8855220865286147522584) (lf 1974417) (lf 1974417)) (node (lf 59929625468941) (lf 8043708267617806041160) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630988) (lf 7748515291257270468616) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5838659603) (lf 3260771) (lf 8560172059089269456956) (lf 5838659603)) (node (lf 1515577) (lf 927827290380140572) (lf 1515577) (lf 1515577)) (node (lf 16443285653) (lf 1004406080392364044) (lf 16443285653) (lf 16443285653)) (node (lf 16712114419) (lf 828739303156154380) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1122437) (lf 114852675792889672658288700) (lf 7453367392674450538516) (lf 1122437)) (node (lf 121506840682637) (lf 6641512492847125954576) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 1080973869248479272) (lf 565315) (lf 565315)) (node (lf 1135028616763637916) (lf 103361341284412) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 13624254603) (lf 3178773) (lf 9002812842170206535722) (lf 13624254603)) (node (lf 126455515504774) (lf 8043744265628499492880) (lf 126455515504774) (lf 126455515504774)) (node (lf 128106595147973) (lf 9150485876150976970798) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454243881) (lf 666607518889443336) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1204243) (lf 3547567) (lf 909824988512075826) (lf 1204243)) (node (lf 1089973376620331187) (lf 9297978751853001097240) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 43435743043599) (lf 8855365009061525962828) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 74774039166984) (lf 16175194343) (lf 16175194343))) (node (node (lf 13745439023113) (lf 3211631) (lf 9003002003250161090620) (lf 13745439023113)) (node (lf 12416639129) (lf 9297996768450533867548) (lf 12416639129) (lf 12416639129)) (node (lf 12617969311018801217558) (lf 846758098034458644) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 7986896983) (lf 882782498684698636) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 9597689991) (lf 1007727) (lf 990873288056700948) (lf 9597689991)) (node (lf 188431) (lf 79167790317584) (lf 188431) (lf 188431)) (node (lf 112713432342661) (lf 1080983764853276712) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 122608834936902) (lf 843843) (lf 843843))) (node (node (lf 81000833945388945089052676) (lf 3473693) (lf 8560136020396645777450) (lf 81000833945388945089052676)) (node (lf 102816082649227) (lf 9150287705672744402968) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291179273090748661770) (lf 8043744285419708792884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 8560054936911655288840) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013756563) (lf 3342667) (lf 7453331383668640809016) (lf 12013756563)) (node (lf 134702591025331) (lf 9150503878454858579992) (lf 134702591025331) (lf 134702591025331)) (node (lf 630857) (lf 9150666037728258162766) (lf 630857) (lf 630857)) (node (lf 13577380161132323242088) (lf 666609717912698892) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 101715094462601) (lf 3506553) (lf 8560280149878373056580) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 9150512887853136592924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 1004410480183771174) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295481) (lf 1044912086612508684) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 40134926082057) (lf 8658034801) (lf 6936777503711955402790) (lf 40134926082057)) (node (lf 270365) (lf 1116971880478507024) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 1080963973643681836) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852597349) (lf 1044957723861254236) (lf 7852597349) (lf 7852597349))) (node (node (lf 918820095555379332) (lf 3244331) (lf 909820590465564714) (lf 918820095555379332)) (node (lf 1433647) (lf 810731499300421656) (lf 1433647) (lf 1433647)) (node (lf 5167996941) (lf 9150666024534118629430) (lf 5167996941) (lf 5167996941)) (node (lf 16040943787) (lf 828737104132898824) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 3359067) (lf 909828287046959160) (lf 99516339626131)) (node (lf 1499191) (lf 85764860084252) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 1004400582565707784) (lf 14698602707) (lf 14698602707)) (node (lf 16577880275) (lf 765688909715030028) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361547) (lf 79169333854224) (lf 1044946171472969802) (lf 10537361547)) (node (lf 68723570860085) (lf 138546786959400) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733439131) (lf 1044957720505810986) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956185273) (lf 7748398204264028389396) (lf 141303956185273) (lf 141303956185273)))))) (node (node (node (node (node (lf 155653) (lf 1153058410315186360) (lf 9002776801278559600660) (lf 155653)) (node (lf 12550627467) (lf 85764591607836) (lf 127550597431384) (lf 12550627467)) (node (lf 68723570810925) (lf 1080959575597105192) (lf 68723570810925) (lf 68723570810925)) (node (lf 138003407790235) (lf 1004410480989077554) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 79791760605869320014209030) (lf 2105597) (lf 6936804525309719674918) (lf 79791760605869320014209030)) (node (lf 10805813393) (lf 6715425569931664982032) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 918844280247222316) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 134155384815724) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154239495) (lf 3457325) (lf 990885383758381098) (lf 3154239495)) (node (lf 11745452199) (lf 927825091356885016) (lf 11745452199) (lf 11745452199)) (node (lf 51132458688525) (lf 9150512904345811009594) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930667) (lf 7231970428395444469768) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268876933) (lf 3244381) (lf 1044936275599753272) (lf 10268876933)) (node (lf 101717107957927) (lf 918820090991149084) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309182611) (lf 1004411577682149384) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 7305712370893166362636) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 9298289549712696230074) (lf 8560117993903508357140) (lf 1204363)) (node (lf 85837127663781805736280076) (lf 1117004865827602467) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 1135007169977434152) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 12839492372788972978204) (lf 1004423675531460664) (lf 12839492372788972978204) (lf 12839492372788972978204))) (node (node (lf 1006739467) (lf 3211529) (lf 1044926379995103270) (lf 1006739467)) (node (lf 30239321546759) (lf 9150485859658302554128) (lf 30239321546759) (lf 30239321546759)) (node (lf 57729259986953) (lf 1080981565829988396) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 6124985639985762959368) (lf 16040927463) (lf 16040927463))) (node (node (lf 18143082815497) (lf 3522871) (lf 846774593728774194) (lf 18143082815497)) (node (lf 63225878454323) (lf 7527082313574408159256) (lf 63225878454323) (lf 63225878454323)) (node (lf 120960038027460) (lf 8855401035659521736776) (lf 120960038027460) (lf 120960038027460)) (node (lf 110016824881924623227781164) (lf 9002893888271801679880) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10268893331) (lf 3211625) (lf 9002902924058358759484) (lf 10268893331)) (node (lf 66524279136297) (lf 1134992876326191132) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098999269451923604) (lf 1004418175020449804) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114405) (lf 7231970430594467725324) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1220741) (lf 141304224522429) (lf 882786898073387028) (lf 1220741)) (node (lf 6936696433977169445004) (lf 7600743184681767469072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 981896874993221672) (lf 1630403) (lf 1630403)) (node (lf 8657805401) (lf 1004418178778546244) (lf 8657805401) (lf 8657805401))) (node (node (lf 13624500363) (lf 3326229) (lf 828755795830571050) (lf 13624500363)) (node (lf 57727112241161) (lf 702645107438092312) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514207752328) (lf 7379517383576880857140) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129453998121) (lf 7231871349203642138632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3422740499) (lf 3293509) (lf 1044932977064869938) (lf 3422740499)) (node (lf 31339638579221) (lf 7527172385566955733016) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978770998050958) (lf 9150548943038434689100) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 9003056017858387312648) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233365) (lf 3482023) (lf 891820484265033796) (lf 48930482233365)) (node (lf 136901614280857) (lf 8855337961075482624028) (lf 136901614280857) (lf 136901614280857)) (node (lf 1108007568553951430) (lf 1004418175557320724) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130775) (lf 8560181039900245147660) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13355835527) (lf 2105567) (lf 990873289130475540) (lf 13355835527)) (node (lf 1319055) (lf 963849490866176016) (lf 1319055) (lf 1319055)) (node (lf 8412634141899923931268) (lf 1135043453861691432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 122609103372362) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720907) (lf 3440927) (lf 7748515309948968140842) (lf 86321394720907)) (node (lf 128654538793098) (lf 819738698689347608) (lf 128654538793098) (lf 128654538793098)) (node (lf 120410282221707) (lf 9150422830154240180278) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117020816129425608) (lf 7305712368694143107080) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 15944596496403) (lf 3195219) (lf 7305793459875714990136) (lf 15944596496403)) (node (lf 134702322573461) (lf 9150512885654113337368) (lf 134702322573461) (lf 134702322573461)) (node (lf 598033) (lf 9298239996915272777818) (lf 598033) (lf 598033)) (node (lf 7986913395) (lf 7231871351402665394188) (lf 7986913395) (lf 7986913395))) (node (node (lf 720660063086346376) (lf 3391869) (lf 1098986069003436100) (lf 720660063086346376)) (node (lf 103916399583387) (lf 9298275991627431346204) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278219) (lf 1004423674323501094) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621024345) (lf 6789149498030877360148) (lf 70926621024345) (lf 70926621024345))))) (node (node (node (node (lf 155655) (lf 8389615675) (lf 7305712375291212873748) (lf 155655)) (node (lf 1286173) (lf 131948911853603) (lf 9003056064037875679324) (lf 1286173)) (node (lf 95509714816837451367415836) (lf 837768490630152232) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9224371956933029609626) (lf 1004423675128807474) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 110511187370119) (lf 3162371) (lf 828753598149492774) (lf 110511187370119)) (node (lf 1319057) (lf 7600869285471334072336) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 1080973869248479276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007269) (lf 6567671468958578475016) (lf 2007269) (lf 2007269))) (node (node (lf 9731956871) (lf 3457327) (lf 6936804531906789441586) (lf 9731956871)) (node (lf 16040452263) (lf 1134990677302935576) (lf 16040452263) (lf 16040452263)) (node (lf 5167947789) (lf 9298276008120105762874) (lf 5167947789) (lf 5167947789)) (node (lf 68726792478765) (lf 846751502642413576) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12147990677) (lf 3440993) (lf 1044936275868319800) (lf 12147990677)) (node (lf 135801968418983) (lf 1116978477548240924) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832787605) (lf 1044957718224109576) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867061) (lf 801717706734059532) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1409359877) (lf 70926889558077) (lf 7305757411287486660628) (lf 1409359877)) (node (lf 103914386186389) (lf 1117010363385823267) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548473) (lf 1080966172666970152) (lf 1548473) (lf 1548473)) (node (lf 139103053766861) (lf 1004410481660166204) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 2885804043) (lf 3178765) (lf 1098969576329019430) (lf 2885804043)) (node (lf 88859811084653856798556166) (lf 8043699229632225706000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 1117024657037197356) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 6936642379230459625480) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956877) (lf 3440955) (lf 882803389405626418) (lf 9731956877)) (node (lf 92487031319405306755432466) (lf 9297969744653746339864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120960037978252) (lf 9150566955237920948296) (lf 120960037978252) (lf 120960037978252)) (node (lf 7584211023) (lf 909801897425715208) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159251) (lf 3342697) (lf 8560235109484052758588) (lf 12282159251)) (node (lf 66524279119897) (lf 7527082315773431414812) (lf 66524279119897) (lf 66524279119897)) (node (lf 65426915254355) (lf 1044957718492545036) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664461493) (lf 8117414146134136815628) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1006706695) (lf 9445872513900345000124) (lf 8117477200926966628372) (lf 1006706695)) (node (lf 8117414155484147122316) (lf 9150269686876188377104) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940561512800755778) (lf 981897974504865832) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1585337443753328672) (lf 122608700719172) (lf 1585337443753328672) (lf 1585337443753328672))) (node (node (lf 24740152582155) (lf 3424537) (lf 9002839863767970807850) (lf 24740152582155)) (node (lf 1400875) (lf 6862891440528599253016) (lf 1400875) (lf 1400875)) (node (lf 127556839309448) (lf 9150485879449511854132) (lf 127556839309448) (lf 127556839309448)) (node (lf 108807751456828358694338600) (lf 6789167505832317108232) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5570453523) (lf 3227975) (lf 990889781804892210) (lf 5570453523)) (node (lf 64324987412501) (lf 8855337958876459368472) (lf 64324987412501) (lf 64324987412501)) (node (lf 647245) (lf 9298140910026889052236) (lf 647245) (lf 647245)) (node (lf 1974385) (lf 6567707499954620760076) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846089) (lf 3228021) (lf 909834882774548548) (lf 48932092846089)) (node (lf 33539064487979) (lf 7896125283639350624284) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798001593970114710) (lf 1044957719029415956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 9002920912068589207564) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7305658333200028598407) (lf 2023663) (lf 1098959680724369428) (lf 7305658333200028598407)) (node (lf 1826971) (lf 819734300642869264) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 1080959575597105196) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 1044957723190165586) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787525) (lf 3211559) (lf 882798992701292586) (lf 112709673787525)) (node (lf 59927477723179) (lf 927825091356852248) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634004080183119200394) (lf 9150485880549023481910) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 8560090965708674318344) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182728842672787832836) (lf 3342675) (lf 882806689282687032) (lf 10182728842672787832836)) (node (lf 12416622741) (lf 9298122867041077215256) (lf 12416622741) (lf 12416622741)) (node (lf 63228026216531) (lf 122608700391487) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 6567806579146423091212) (lf 7986896979) (lf 7986896979))) (node (node (lf 828750302635262088) (lf 3539325) (lf 9003056051943247773766) (lf 828750302635262088)) (node (lf 1126003273486450858) (lf 102258474057768) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 51133398212635) (lf 828755794152849450) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643491687329514818043960) (lf 747678909252026388) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 286739) (lf 16980599019) (lf 801722104780570644) (lf 286739)) (node (lf 33537319477269) (lf 138546786959395) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091067) (lf 1080962874132037672) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1099000916571226162) (lf 8389369947) (lf 8389369947))) (node (node (lf 110511187435657) (lf 3252619) (lf 8560136018197622521894) (lf 110511187435657)) (node (lf 15369412741) (lf 9150395787665754980368) (lf 15369412741) (lf 15369412741)) (node (lf 48933166964805) (lf 963882476215304236) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 7305541231908302716936) (lf 7986815079) (lf 7986815079))) (node (node (lf 13892706443) (lf 3277107) (lf 828760195219259442) (lf 13892706443)) (node (lf 1433745) (lf 7379481339386699038744) (lf 1433745) (lf 1433745)) (node (lf 59929625468997) (lf 9150503904843137646664) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 9002857859474782650376) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1677910023) (lf 3539297) (lf 7453367414664683094076) (lf 1677910023)) (node (lf 1107986675685277846) (lf 837755296490553372) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16443482309) (lf 1004396184787566604) (lf 16443482309) (lf 16443482309)) (node (lf 13724918087124272316468) (lf 7305739392490930634764) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 4630683653) (lf 68726792364093) (lf 8560136008302017871892) (lf 4630683653)) (node (lf 88521223348365) (lf 5756068777307456864272) (lf 88521223348365) (lf 88521223348365)) (node (lf 2105529) (lf 927851479636181032) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 1004423675799896124) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597722763) (lf 3293453) (lf 7453286339975785627690) (lf 9597722763)) (node (lf 127005338427527) (lf 8043708236831480463376) (lf 127005338427527) (lf 127005338427527)) (node (lf 5973286921) (lf 7527172397661583638574) (lf 5973286921) (lf 5973286921)) (node (lf 15503777959) (lf 666607517547266056) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805715085) (lf 3178813) (lf 9002893911361545863218) (lf 10805715085)) (node (lf 102816485367955) (lf 7600878297068635340824) (lf 102816485367955) (lf 102816485367955)) (node (lf 7449731143) (lf 9298276015816687157320) (lf 7449731143) (lf 7449731143)) (node (lf 7449731119) (lf 945830695786921992) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429905047) (lf 3260781) (lf 1098981670956761148) (lf 14429905047)) (node (lf 12416639157) (lf 9150404801462079504412) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 1004396185324437524) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 7305793435686459179020) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 1056891) (lf 8560235087493820203028) (lf 4764852231)) (node (lf 516129) (lf 7379400270195359711248) (lf 516129) (lf 516129)) (node (lf 11953940561512599404548) (lf 1080981565829988392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 827459) (lf 122608834773062) (lf 827459) (lf 827459))) (node (node (lf 42334217707533) (lf 3375389) (lf 7748479281151949111338) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 7895909108658213191704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 9298077846437966217268) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404873) (lf 7453250292487068925960) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161191059) (lf 3195211) (lf 1098976173398786098) (lf 14161191059)) (node (lf 64325524299797) (lf 7896125281440327368728) (lf 64325524299797) (lf 64325524299797)) (node (lf 925775) (lf 8855401038958056620110) (lf 925775) (lf 925775)) (node (lf 70926084186217) (lf 7453151215494289850380) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 84628054252200188107210760) (lf 3375481) (lf 1044942872669519940) (lf 84628054252200188107210760)) (node (lf 94902964506261946789871642) (lf 9298077833243826683932) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 48934106505241) (lf 1004400584578973734) (lf 48934106505241) (lf 48934106505241)) (node (lf 2039929) (lf 76973062422540) (lf 2039929) (lf 2039929)))) (node (node (node (lf 22541666230281) (lf 8658067577) (lf 765703202024013862) (lf 22541666230281)) (node (lf 999887088542466190) (lf 963849490866208784) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98530627489893313900199942) (lf 900819985864507436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1089999768121016514) (lf 127558314950744) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 918813498284261508) (lf 3375401) (lf 891806191956049962) (lf 918813498284261508)) (node (lf 1351139265865949226) (lf 1116976278524985368) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 5167996997) (lf 9150512902146787754038) (lf 5167996997) (lf 5167996997)) (node (lf 7449960491) (lf 7231952413996934955016) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182836931263069331460) (lf 3490135) (lf 891813888537444408) (lf 10182836931263069331460)) (node (lf 16443220149) (lf 9150666008041444212760) (lf 16443220149) (lf 16443220149)) (node (lf 12470404365078690807826) (lf 1004379691844468744) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846332147) (lf 7453250294686092181516) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107389979) (lf 3441023) (lf 111057922883658) (lf 6107389979)) (node (lf 1548349) (lf 117653515894824) (lf 1548349) (lf 1548349)) (node (lf 12765696388745191309338) (lf 1004418177033715754) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905775456441) (lf 6936741465019331723284) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1204357) (lf 16846315707) (lf 7305739396888977145876) (lf 1204357)) (node (lf 51131384569869) (lf 1080973869248479267) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685058205) (lf 918834384642424872) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1004413779926663224) (lf 8389369933) (lf 8389369933))) (node (node (lf 900803497552822404) (lf 3326211) (lf 882796792335859750) (lf 900803497552822404)) (node (lf 15302295684) (lf 7527172381168909221904) (lf 15302295684) (lf 15302295684)) (node (lf 7047028807) (lf 1135019264605519916) (lf 7047028807) (lf 7047028807)) (node (lf 7449927719) (lf 8117197971152999383048) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600842263877932630150) (lf 3359031) (lf 7748479285549995622450) (lf 7600842263877932630150)) (node (lf 16107552912) (lf 9150368770466037219352) (lf 16107552912) (lf 16107552912)) (node (lf 121509793849541) (lf 8855365006862502707272) (lf 121509793849541) (lf 121509793849541)) (node (lf 110016824881924623630630956) (lf 882780299661443080) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3691175943) (lf 3309923) (lf 882808888305942588) (lf 3691175943)) (node (lf 31339772813353) (lf 963856087935975452) (lf 31339772813353) (lf 31339772813353)) (node (lf 134155184259268) (lf 882782497342480396) (lf 134155184259268) (lf 134155184259268)) (node (lf 136905641320629) (lf 8117396131735627300876) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 13221568645) (lf 114852675792889672121417788) (lf 7748515297854340235284) (lf 13221568645)) (node (lf 103914386137229) (lf 6715299469142098378768) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 1117002666804314152) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 122608163848252) (lf 1827035) (lf 1827035))) (node (node (lf 11476787339) (lf 3195157) (lf 6936804527508742930474) (lf 11476787339)) (node (lf 126456052375686) (lf 8855401004873196158992) (lf 126456052375686) (lf 126456052375686)) (node (lf 110514274869385) (lf 7600977388355065577518) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500754985) (lf 9002677715489687502856) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 3178821) (lf 9002920932959310135346) (lf 1543675923)) (node (lf 1089971177462849682) (lf 7527109335172172431384) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 61028197556239) (lf 9150512914241415659596) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194319) (lf 1098953083654438920) (lf 16175194319) (lf 16175194319))) (node (node (lf 48929945346069) (lf 3285391) (lf 1044938474891575356) (lf 48929945346069)) (node (lf 16711622839) (lf 7527172387765978988572) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419557713788950) (lf 1004406080929234964) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798647) (lf 8117450174931155845132) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10134560903) (lf 14093889000144529899582) (lf 1044916484390453268) (lf 10134560903)) (node (lf 516111) (lf 810727101253877776) (lf 516111) (lf 516111)) (node (lf 15369576645) (lf 1117012562409111592) (lf 15369576645) (lf 15369576645)) (node (lf 843811) (lf 1099000917913403462) (lf 843811) (lf 843811))) (node (node (lf 81000834017446539126980612) (lf 3490077) (lf 846770195682263082) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 9297861658262689251352) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233316286277107722) (lf 8855401024664405458996) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136904835899593) (lf 765686710691774472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161240211) (lf 3211601) (lf 846777890921480248) (lf 14161240211)) (node (lf 12685058227) (lf 9298077831044803428376) (lf 12685058227) (lf 12685058227)) (node (lf 7583932489) (lf 9298276019115222040654) (lf 7583932489) (lf 7583932489)) (node (lf 16175194345) (lf 9002677717688710758412) (lf 16175194345) (lf 16175194345))) (node (node (lf 88520954912905) (lf 3539321) (lf 990899677409542212) (lf 88520954912905)) (node (lf 94905178124557991190806554) (lf 8043744272225569259548) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901657) (lf 1004411579695415334) (lf 8120901657) (lf 8120901657)) (node (lf 70926621122665) (lf 9003056020057410568204) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 79790579942186610048679940) (lf 1056889) (lf 7231925408891845099558) (lf 79790579942186610048679940)) (node (lf 2214797329) (lf 1134986279256424464) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 1116992771199516716) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258181) (lf 122610311331932) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3309867) (lf 9002920928561263624234) (lf 1171471)) (node (lf 61026049777679) (lf 819738698689380376) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458688581) (lf 9298276005921082507318) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 8117396129536604045320) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537312403) (lf 3391835) (lf 945857082723811384) (lf 10537312403)) (node (lf 31339772796967) (lf 783712100156768284) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 1004403881100640264) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 9002776796880513089548) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550643867) (lf 900799095143424016) (lf 9003056054142271029322) (lf 12550643867)) (node (lf 33539064438813) (lf 810743593928343592) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003542139083) (lf 122606955888682) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315284712) (lf 765693306419363860) (lf 1153058410315284712) (lf 1153058410315284712)))))) (node (node (node (node (node (lf 286725) (lf 1153058410180968632) (lf 6789203541226405904404) (lf 286725)) (node (lf 14698111115) (lf 918820090991108124) (lf 1099005860212703320) (lf 14698111115)) (node (lf 68723570810909) (lf 1116988373152940072) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956933029675210) (lf 1004411580500721714) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 79791760605869320014209028) (lf 17249018097) (lf 7231952430489609371686) (lf 79791760605869320014209028)) (node (lf 1319069) (lf 6862999522521609830416) (lf 1319069) (lf 1319069)) (node (lf 8486466157489772093634) (lf 927851479636181036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301723143) (lf 3506477) (lf 1044928579286925354) (lf 5301723143)) (node (lf 11745452175) (lf 963853888912719896) (lf 11745452175) (lf 11745452175)) (node (lf 59928551710733) (lf 9150566947541339553850) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 7305757404690416893960) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12147957909) (lf 3318163) (lf 101162318233656) (lf 12147957909)) (node (lf 101717107859607) (lf 927827290380107804) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206034056095482002) (lf 1004418174752014344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 7748434228663000907788) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 873778601320824964) (lf 2072701) (lf 828743702544842772) (lf 873778601320824964)) (node (lf 85837127663780156267462668) (lf 1135019264605519907) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 900822184887795752) (lf 516155) (lf 516155)) (node (lf 14832853197) (lf 1044957721445335096) (lf 14832853197) (lf 14832853197))) (node (node (lf 1812045835) (lf 3260681) (lf 91266713583654) (lf 1812045835)) (node (lf 56628540153895) (lf 9298059812248247402512) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 1117010363385823276) (lf 5973286981) (lf 5973286981)) (node (lf 16577798375) (lf 6272559592575707807752) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957193) (lf 3326265) (lf 9002857882564526833714) (lf 1140957193)) (node (lf 92484965266054652776169490) (lf 7600869289869380583448) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 990904631520952460) (lf 9150548940839411433544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 891787498916200456) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3228009) (lf 8560199080687033729084) (lf 10268893319)) (node (lf 66524279136281) (lf 7527055294175667142684) (lf 66524279136281) (lf 66524279136281)) (node (lf 134155184144532) (lf 122604942458892) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905641205941) (lf 7305757406889440149516) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13221666949) (lf 139104664395965) (lf 9002893894868871446548) (lf 13221666949)) (node (lf 8117288054694580748428) (lf 7895891089861657165840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 1080976068271767592) (lf 1663171) (lf 1663171)) (node (lf 6241853473) (lf 122608700555332) (lf 6241853473) (lf 6241853473))) (node (node (lf 7453250302387237781643) (lf 3326231) (lf 8117396148228301717546) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 702645107706527768) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044945627757707400) (lf 8855256909476329340980) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500509225) (lf 747672310840082440) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5570224147) (lf 3342661) (lf 97863783350322) (lf 5570224147)) (node (lf 64325255864371) (lf 7600959361861928157208) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071978770998018190) (lf 9298122895628379537484) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 1098953083654602760) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759285257) (lf 3506545) (lf 8560181070686570725444) (lf 31337759285257)) (node (lf 16711622809) (lf 9150485866255372320796) (lf 16711622809) (lf 16711622809)) (node (lf 999917328870719638) (lf 122605479329812) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130743) (lf 909804096448970764) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11208417415) (lf 2056439) (lf 9003001981259928535060) (lf 11208417415)) (node (lf 1826977) (lf 1080943082922639376) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 900815587817930796) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1099000918181838922) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 3490079) (lf 882798991359115306) (lf 112709673787531)) (node (lf 128655344099466) (lf 837753097467265048) (lf 128655344099466) (lf 128655344099466)) (node (lf 129206375243915) (lf 7527172402059630149686) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117024664621465800) (lf 7748434226463977652232) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 15944596496389) (lf 3227987) (lf 7453367412465659838520) (lf 15944596496389)) (node (lf 12685090997) (lf 9298086838244058185752) (lf 12685090997) (lf 12685090997)) (node (lf 925713) (lf 9298276025712291807322) (lf 925713) (lf 925713)) (node (lf 8255348851) (lf 747674509863337996) (lf 8255348851) (lf 8255348851))) (node (node (lf 828750302635278484) (lf 3416479) (lf 8560199086184591867974) (lf 828750302635278484)) (node (lf 138001394393259) (lf 95660598984744) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978131) (lf 1044957720237375526) (lf 67626206978131) (lf 67626206978131)) (node (lf 66527500640313) (lf 6936723450620822208532) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 155659) (lf 8255332443) (lf 7453286327881157722132) (lf 155659)) (node (lf 15944730714125) (lf 131948912074792) (lf 1098999263142969436) (lf 15944730714125)) (node (lf 11658900734476825231388) (lf 900818886352863272) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 9224371956382669815962) (lf 1044932977064665138) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 84122371432581) (lf 3187075) (lf 7231970444888118886438) (lf 84122371432581)) (node (lf 319523) (lf 7896017190651223769104) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 1117002666804314156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876165) (lf 6789032397843495747592) (lf 1876165) (lf 1876165))) (node (node (lf 11745239183) (lf 3522863) (lf 7231952437086679138354) (lf 11745239183)) (node (lf 96218744414351) (lf 6641611576436974796824) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315628109) (lf 7600977402648716738632) (lf 7315628109) (lf 7315628109)) (node (lf 59930564993069) (lf 8117414143935113560072) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12147925125) (lf 3473761) (lf 9003056044246666379320) (lf 12147925125)) (node (lf 135801968320663) (lf 1134992876326158364) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443400389) (lf 1099000913752653832) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250681444) (lf 9002812825677532119052) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 4630585349) (lf 68727329366109) (lf 7453331363877431509012) (lf 4630585349)) (node (lf 103914386186381) (lf 1117012567442522202) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548449) (lf 1116994970222805032) (lf 1548449) (lf 1548449)) (node (lf 121510733389981) (lf 1004413780195098684) (lf 121510733389981) (lf 121510733389981))) (node (node (lf 5033287691) (lf 3195149) (lf 6789203553321033809962) (lf 5033287691)) (node (lf 88859811120682653817520134) (lf 8855355968876922372112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 1135039055815114796) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 7231790284410349322248) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956873) (lf 3473723) (lf 8117450195821876772914) (lf 9731956873)) (node (lf 102816619602099) (lf 6863008534118911098904) (lf 102816619602099) (lf 102816619602099)) (node (lf 1695823) (lf 9298140907827865796680) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 8560199052099731406856) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642899) (lf 3178861) (lf 990895278289256508) (lf 14429642899)) (node (lf 66524279021593) (lf 8855247889082935050268) (lf 66524279021593) (lf 66524279021593)) (node (lf 48934106587159) (lf 122604942622732) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549813) (lf 8560136003903971360780) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2617319431) (lf 1153060609606779068) (lf 8560199058696801173524) (lf 2617319431)) (node (lf 8117414157133615890572) (lf 9297843639466133225488) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953832472922519257092) (lf 1080977167783411752) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843877) (lf 1099000917779185732) (lf 843877) (lf 843877))) (node (node (lf 24740957888523) (lf 3473689) (lf 7231970447087142141994) (lf 24740957888523)) (node (lf 32438747504683) (lf 7379400274593406222360) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 9298059832039456702516) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 6936741458422261956616) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10134659219) (lf 3260743) (lf 9003001997752602951730) (lf 10134659219)) (node (lf 33538930286613) (lf 9150485864056349065240) (lf 33538930286613) (lf 33538930286613)) (node (lf 7583948877) (lf 9150666036628746534988) (lf 7583948877) (lf 7583948877)) (node (lf 62129856946281) (lf 6789068428839538032652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84626873552489231146975240) (lf 3277173) (lf 8560199085085080240196) (lf 84626873552489231146975240)) (node (lf 67624059232307) (lf 8043699236229295472668) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401673) (lf 122605479493652) (lf 5973401673) (lf 5973401673)) (node (lf 16577781943) (lf 8560235083095773691916) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1122313) (lf 2023647) (lf 6789167522324991524902) (lf 1122313)) (node (lf 1237135) (lf 900799095143497744) (lf 1237135) (lf 1237135)) (node (lf 56630151012359) (lf 819754091852234796) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925351) (lf 122609640243282) (lf 1925351) (lf 1925351))) (node (node (lf 112710479126669) (lf 3260711) (lf 9002893906963499352106) (lf 112710479126669)) (node (lf 59926403964941) (lf 963853888912687128) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058123378647646346) (lf 7600977392753112088630) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255283307) (lf 801715507710803976) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182836931263069331474) (lf 3359063) (lf 9002893914660080746552) (lf 10182836931263069331474)) (node (lf 16443187381) (lf 8855419023669752184856) (lf 16443187381) (lf 16443187381)) (node (lf 50033618214931) (lf 122609640030271) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 6789167508031340363788) (lf 8255332403) (lf 8255332403))) (node (node (lf 1269787) (lf 3359103) (lf 1098987168515063878) (lf 1269787)) (node (lf 1126003273486450842) (lf 109955994976296) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 50033349713947) (lf 1004403883382341674) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445145505848) (lf 9002758786880050085908) (lf 113643749955258445145505848) (lf 113643749955258445145505848))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980599003) (lf 9002812830075578630164) (lf 77978150488493595035746308)) (node (lf 33537050976269) (lf 138546787147820) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665309) (lf 1135006070465789992) (lf 103916399665309) (lf 103916399665309)) (node (lf 6241869853) (lf 1004406083345154104) (lf 6241869853) (lf 6241869853))) (node (node (lf 684626317392527492) (lf 3260675) (lf 846767996659007526) (lf 684626317392527492)) (node (lf 1474692) (lf 9297969740255699828752) (lf 1474692) (lf 1474692)) (node (lf 57729259987013) (lf 981896874993221676) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7453115184498247565320) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 3309875) (lf 9002839868166017318962) (lf 11745222791)) (node (lf 1974447) (lf 7527055291976643887128) (lf 1974447) (lf 1974447)) (node (lf 51132458639373) (lf 9298077857433082495048) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792429613) (lf 7305793433487435923464) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3691192343) (lf 3162467) (lf 882808886963765308) (lf 3691192343)) (node (lf 1107986675685179542) (lf 900805692213264412) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832672917) (lf 1004400582834143244) (lf 14832672917) (lf 14832672917)) (node (lf 13724936101522781798452) (lf 7453313345080875483148) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 9463472261) (lf 114852675792889672658419804) (lf 846758101054357524) (lf 9463472261)) (node (lf 103914654638229) (lf 684626310882066448) (lf 103914654638229) (lf 103914654638229)) (node (lf 2105505) (lf 963880277192015912) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 1044938474622804028) (lf 16980353181) (lf 16980353181))) (node (node (lf 10403029131) (lf 3326221) (lf 8560090984400371990570) (lf 10403029131)) (node (lf 100067236438150) (lf 8855364976076177129488) (lf 100067236438150) (lf 100067236438150)) (node (lf 7047028745) (lf 7896107279136445759534) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 8117233999950018412552) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 3326269) (lf 891810590002561074) (lf 10805715081)) (node (lf 133603213598867) (lf 8855256894083166552088) (lf 133603213598867) (lf 133603213598867)) (node (lf 5302181903) (lf 7896134317226884448332) (lf 5302181903) (lf 5302181903)) (node (lf 110620845065368920025317422) (lf 9002956938666584981512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7896026202252887867526) (lf 3309933) (lf 8560280145480326545468) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 7379535384781250838556) (lf 101717107974297) (lf 101717107974297)) (node (lf 47834326425623) (lf 1004400583371014164) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 7453367388276404027404) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4764917767) (lf 1056887) (lf 945837292856688660) (lf 4764917767)) (node (lf 221207) (lf 7526974222785304559632) (lf 221207) (lf 221207)) (node (lf 13758963909) (lf 1117010363385823272) (lf 13758963909) (lf 13758963909)) (node (lf 876647) (lf 1004423676470984774) (lf 876647) (lf 876647))) (node (node (lf 42334217805837) (lf 3391773) (lf 846770194340085802) (lf 42334217805837)) (node (lf 90068884532266470469812234) (lf 8043483061248158040088) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033081278475) (lf 7896134304032744914996) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835915977) (lf 765686709349597192) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 3244363) (lf 7231970454783723536440) (lf 12013723795)) (node (lf 11363716799950966136882) (lf 8043699234030272217112) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 647185) (lf 9150548944137946316878) (lf 647185) (lf 647185)) (node (lf 7584194665) (lf 666609716570521612) (lf 7584194665) (lf 7584194665))) (node (node (lf 84122774184073) (lf 3424633) (lf 107759388000324) (lf 84122774184073)) (node (lf 94905178124558541550665770) (lf 7896134290838605381660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882073) (lf 1004403883113906214) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440393833) (lf 1098955282677694476) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 40133852274697) (lf 8658067569) (lf 8560054953404329705510) (lf 40133852274697)) (node (lf 2214830105) (lf 981863889644126224) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 918834384642424876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 14966161496) (lf 1876069) (lf 1876069))) (node (node (lf 918820095555379338) (lf 3522857) (lf 909820589123387434) (lf 918820095555379338)) (node (lf 11068532865973856059404) (lf 1134990677302902808) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6241755211) (lf 8855401025763917086774) (lf 6241755211) (lf 6241755211)) (node (lf 7181262891) (lf 7305739390291907379208) (lf 7181262891) (lf 7181262891))) (node (node (lf 99516071190675) (lf 3211609) (lf 909828285704781880) (lf 99516071190675)) (node (lf 16443154581) (lf 9298239960631389061144) (lf 16443154581) (lf 16443154581)) (node (lf 12470512451469747699730) (lf 1004384089891045384) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662547) (lf 765688908372852748) (lf 16443662547) (lf 16443662547))) (node (node (lf 85232590957988797898440714) (lf 3506559) (lf 1098989367538155594) (lf 85232590957988797898440714)) (node (lf 33539064504365) (lf 131948911886376) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733439179) (lf 122606955724842) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 7231889370199221420052) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 1597573) (lf 16846250203) (lf 7453313349478921994260) (lf 1597573)) (node (lf 85835946946058649289785356) (lf 1080973869248479299) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091061) (lf 927841584031383592) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1004418177973239864) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803498022609030) (lf 3350935) (lf 8560172046994641551398) (lf 900803498022609030)) (node (lf 15302295684) (lf 7600959357463881646096) (lf 15302295684) (lf 15302295684)) (node (lf 4899528713) (lf 963883575726948396) (lf 4899528713) (lf 4899528713)) (node (lf 7986798663) (lf 8559919828922833928200) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187857) (lf 3424567) (lf 846774592386596914) (lf 1187857)) (node (lf 1466419) (lf 6715425574329711493144) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 9150512912042392404040) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 8117450172732132589576) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838659591) (lf 3342691) (lf 9002893916859104002108) (lf 5838659591)) (node (lf 31339772813337) (lf 981870486713892892) (lf 31339772813337) (lf 31339772813337)) (node (lf 120960373522580) (lf 1004410478438940684) (lf 120960373522580) (lf 120960373522580)) (node (lf 139104664576181) (lf 8560117989505461846028) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 114852675792886373586534460) (lf 882786896731209748) (lf 10000375941)) (node (lf 121506572181645) (lf 6862873421732043227152) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 1135017065582231592) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 1099000917242314812) (lf 1827031) (lf 1827031))) (node (node (lf 13624270987) (lf 3227925) (lf 7231952432688632627242) (lf 13624270987)) (node (lf 1035927981531652230) (lf 9150548910053085855760) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 9150503890549486485550) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738601) (lf 6272640657369000624136) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812111379) (lf 3195205) (lf 945853784188928050) (lf 1812111379)) (node (lf 1089973376486105234) (lf 8855274908481676066840) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 131405532717255) (lf 9298086866831360507980) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 990866692060708872) (lf 16175194287) (lf 16175194287))) (node (node (lf 31337759301641) (lf 3375473) (lf 9003056046445689634876) (lf 31337759301641)) (node (lf 136901614297241) (lf 7600959364060951412764) (lf 136901614297241) (lf 136901614297241)) (node (lf 12618104419557713690646) (lf 1004410478975811604) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986667575) (lf 8560172032700990390284) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208302727) (lf 2105595) (lf 81371108933652) (lf 11208302727)) (node (lf 10551816850932691550222) (lf 900799095143464976) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 13490495621) (lf 1135026961187029032) (lf 13490495621) (lf 13490495621)) (node (lf 942187) (lf 122609103208522) (lf 942187) (lf 942187))) (node (node (lf 81000834017453136398098442) (lf 3522845) (lf 9002857878166480322602) (lf 81000834017453136398098442)) (node (lf 129204361715851) (lf 83565836828696) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410416455883) (lf 8855419039062914973748) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 9002776794681489833992) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161436819) (lf 3244369) (lf 8560136028093227171896) (lf 14161436819)) (node (lf 134702859460787) (lf 7896134288639582126104) (lf 134702859460787) (lf 134702859460787)) (node (lf 925773) (lf 9150566962934502342742) (lf 925773) (lf 925773)) (node (lf 17248952553) (lf 6272640659568023879692) (lf 17248952553) (lf 17248952553))) (node (node (lf 101715094446217) (lf 3187075) (lf 9003002007648207601732) (lf 101715094446217)) (node (lf 103916399648939) (lf 9150548916650155622428) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426767385) (lf 1004413778718703654) (lf 66526426767385) (lf 66526426767385)) (node (lf 66528306077785) (lf 1098955282677858316) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 79791760533807327459983364) (lf 1056881) (lf 801731999043043366) (lf 79791760533807327459983364)) (node (lf 270361) (lf 6641611572038928285712) (lf 270361) (lf 270361)) (node (lf 113812943986823) (lf 900822184887795756) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852630117) (lf 1099000919389798492) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140973575) (lf 3326251) (lf 1044928579018358826) (lf 1140973575)) (node (lf 11142328850567594852390) (lf 837753097467297816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551710789) (lf 8855337977568157040698) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 8560117987306438590472) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516339658901) (lf 3440987) (lf 8560235107285029503032) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 810733698323644444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 846751500964691976) (lf 14430134419) (lf 14430134419)) (node (lf 16846315731) (lf 6789203536828359393292) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698127515) (lf 107212584615960) (lf 1098989367538319434) (lf 14698127515)) (node (lf 68723570860077) (lf 900815587817930792) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733373595) (lf 1099000916034355242) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302812360888) (lf 8117333085738890510356) (lf 9445854497302812360888) (lf 9445854497302812360888)))))))
set_option maxRecDepth 524288 in
private def p42311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac289812701b94a66932893c92930bc48ae412ba30e04ac33b868f22d24abc4a49177018a02ec8628f9b00660bbc94c444d88761132953c29105264314951911092931bc4095868f22d24abc34691890cee12a43ab92d50e3620c48ae8949111e4a9a4a4c68f22d210ec095801b0d1a462449e929312914a9e34691890cee1bc43ab812b0d1e45a495784a925aa1c6c418915d0876028c00d8953132e136c14b835d254e444296ac43b0cee26cc44a894108994b4e33292d1935e277c4cb52cf85f60aea966c43f0de21992965c7690ed645f40af9110918320bc3cb41dd8de21c7a098c037026603d2095c1310076461c34791690d1a19dc0958f9b0a3200cc46092c703ba0a5a963c43b08a907761a1868f22d2461c28c866d0076009c09d91890cee19a449e8941111e225448889b303ba0d7488882930ed60cb41e582e7218a4af637982ef0e3d07768c3918922ba07744188650a56f06e40b848c18eae461a095c1310cda00ec01391870d1e45a4346812b22ba142c0ee8757118125a614181e69183461c3469189106204cc460865083bb4574336803b004e461c3348e2305da431417282e7060e0a5c0ee833506f123063479169087600ec3469189136622544a09293052e025c0bb9020825704c4336803b004e04ec34791690876461c34691891c4604ac810803512d2083412191830a2a4a4c4a18899118205cc956c343052d25a601d92bc82574aec11e814f025603ca4a4d255204104c6098805d00b60064711868f22d200cc01a8f9b204204cc079822b046a09d2098c05d00b6006434691890cee19a4711868f22d2461c95b90c512923e6c17282e705f625a48ae813104ea07f409980a0826320c40309171092e017c844828f0d2e10f40258019026203d407984f3046a1144810893d1282250c1aa888f112a226495688eb1366273c38d82ad0d861e624b4c05d00b6006495d83e504e9252695b90c500be42243479169230e01848b88497051e1a5c21e804b0046006434691890cee19a428c8451127a223c488894908ee14bc4b482f105ce45741e592a322220a5c3b5834306e60cb40a0902092d319dc8c3851908a2250444a89b3051e1a348c4866d0cd24b1c32f86f122ee13c44b4915d10624b263ab865092d3250c44c91870cee0a5c1a1837312d14b1e33b8451127a223c4cb91870cca4b143b5883122224a8c8ae52b78d1e45a48c386f300c245c424b843d0d1a462433b92b722ba0bb4418850b258b114439192c392824ae64e989b2a56f017c844868f22d2461c379806122e2125c147843d0cee4ae495b8f9b0a3202a4228893d1282223c44a88f9116226cc16a80dd0e3e4b0617d811f257f1d3418e52b780ba016c00c8e23256d4af609980f2a57708e409880f2a573017402d80191c460bbc7cd92b7826603cc11c822f04e94ad63479168a56719a4172496992d24082958c8310f2d4a6e94d88f883bb19b401c8027029e077409b8096a55f13fc28c917701763e6a4b4c969139e4a2c3cb882f23054ab637891770cc2197c27985212526460c4a1882f255722644e78796a5530b5c47c888f127a1152953c52f254e1a348c452a7863e0a4c33b866d0cce1dac33286970d3245c4844806b091e0af4952c7d1036a0e52951c66b06ba0f7c19f52a185de461a94fc68923094a764a9929b93be24f294cc689230a1a3c8b484a9230e1bcc347916908761a248c28451128222544d992978eae1c7a94ac1dd03ae09d2949c683006a1152948c14302e54a3e3e881b50b914a3613d825f0c9a23844f88988a517178c2fb917d251311043b481430af14a1e4de88c08fef097c4be89e711c51fce3f987f710e54a160cc87b703aa1fbc941c8d11326276a940c429032e1ee41c0927f8fde24744f889d4a4fb205c305527b8d120a62050c0b901e5027e0508019013d49de22392768e4b0e1c390c0670579194639286510e4149e637885030e4549de38080c509d949d693a903906de406293ac37506ce40a2939c37506ba405a938c0b9060a0b920a8c191004a053c09a80f2829f05440a78274a4df24444ef89c8a4c3498447545458e921512429c6410e921522428c85110be214a914c069004d0d961b29228a4970024001924aa4db19042a248f385da496a44fc89f11e549ae4788951930e2542922d24511f149a64ef8952a4cf1a3414f5265911e2522931c00700021a64156524d800e00141a5924ca4c3277c4d1525f93be23e292ec94b12a9496e00380030de60b5292cc1ab04e9249e44f8926a4af1bcc37890e2a4ab0dcc14b5253913225a2928c69708ed493e44989a4a49b0f343b5832c922b226448a494b9126252a925c6f109b549261b68296a48f1a2414d524593be26ba476c9e111d9490e43d87eaa483277c475523f936622544e68796a47b244c47dc9d311f548ee34c86cc9173271445c5239835e06cc0135237836206b40135235834e06940135233902e07fc305523180d60af2917c63d09be151212ec25d04b220341ed883d245b24a44f889e2a4570344094430f861e0b82914c153244f1de419e522596b6174c6a2522383f607fc2775221a44245ec28c9166a443141c280916ca43f19ec3f0878ea43b125c25884ad1e4d486e259919aa433217c0fe83eea42f457c3ab9160a42b159c54e52138ac22a8a227c43b089d) (ReplayFast.packedGroup 6 0x1152954c5190d021bcc21d8291015200cc9544945930e2512989c68f2623012414e530f8d1a1eca461c98711854c363af875d10e54c2e0208296a6130ebc3ca530780820a7a982c43b0a2e0864949888f2607251c462c93911894c06024829aa5ff19bc3388824a4631ad491852fd90d2219c159839904de0c4a15ac869056a0c4a97dc885109d4be64f289e713814bde1bb92e2a5eb10ec285868108a14bce05492aea5e319fc4188722a5df1dac0a0817106564bb648888baa5d71114320863f091d4ba63fa87fb10e54b9e0e48170a4df1dac0a0879724de0cb2488c9df12214b961b692e3808a0a720f6c111027107a60f4826303d94b860af858686ff10a41bf52df805e114403f92dd8f1224fa96dc02f08a14b6603592d7861a0aea968c0bb09d54b3e0ff81fb09d54b3631f9239004e07e413a52cb8ace1554554490993e22422960c98b11af279c46b52b585164a9e0d581eaa5431774940425b8f72096a409c815102619d207dc6f90e9503de07b801b01f54a7e0f985f48a8b190408d8544a51702ec2774991932626428bec6891433010414d425b88520a8c397830304b60e024d9c1a905160eec0f549a5902207d41ec49539042252639c887291f318f4411887291d7011c23248a5853a0124450c0450b4d226636b87fc912b1e84426424f8f06057c19e424d849a098412748938cca4b44391488f869a05040b948078d42016423c478993c22292095c12b253d0b663789176833715ac2ce412b82563bec450819b22ee10fc34686b70cee1a3c8b49187096213fc228893d127e223c44988eb132e22944d2880705b21e2444a9089113225248b8869711f24b324a4c66d0cce01ac266848c91f319a4333829105264314888830505c60cbc15c48998d1e4624336866b0ed21dac965917d2222161c1b086270b4d22561478699058a013c156808125821b2a3c4c12b1df61a3c8b484b11142066c8bb843f0cee461c27f8451128222544d9893f1126229449e888f11f223ac37887890e364b143a6889921120a3c34c82c5009e0ab404082fb023e0c7244cd187052e0064020889912923e6a3c4c12b1df61a3c8b484b11142066c8bb843f0cee461c27f8451127e224c4d2893d111e265c35b868d10064624418915d12a6422450c802300d64a9c8b884c90d2e4b343c387891999286633b868d231204ac77d88a1033645dc8c3868f22d212c421f84ff08a224f44478997127e224c4d28953211220c48ae88f91131254e1478699058a4b343c386cc9133461c3788667052e0aec00e804105f60c149538f9b218a02ac95082d485b304ac77d868f22d212c4450819b22ee10fc33b918709fe114449e888f12c623e4378868d231219ac3338e230b52254c50c8899067e0cf41e581b50fa2172c1cb806b251620c48ae92a3218a02cc95392cf05b14a2e4a9866b0d1a46240958efb1142066c8bb843f0d1e45a42588677230e13fc228893d111e258c2d48a1911320cf40da87d1072e388c2e5806b0de2199c96282970576010418292719f364a8486248998d1a46240958efb1142066c8bb843f0d1e45a42588677230e13fc228893d111e258c2d489531432250c44c89cf128222544d988eb0de219b43348343052a0d748ae88310e364b143cb879905da0bc432c86630d8643147cd80b905ca49c401382fb2112012c1564a1982764b2c0af857722f9254e0958efb0d1e45a425888a1033645dc21f8677230e13fc228893d111e265c34691890cce444495282930ed64b3434b869922e248c4844480782563bec3479169096222840cd9177087e19dc8c384ff08a224fc44989a5127a223c4cb89530de21adc3468803231219b43338a190036008405184db0a5e4ad4418928b22ba0b148448807057a1a5c14b917106ba4a9424752b582563bec450819b22ee10fc8c3868f22d213fc37884b10cee11444a088951366460e3ab871a943304ac77d868f22d212c4450819b22ee10fc33b918709fe11444a08895136624fc44989a5127a223c4cb86f10d6e1a3440191890cda19ac3338e2325160b148449183100e1c6c3618a251a2a354c96684c90ed64b2c03592312222009c14a888505760e3419f830d103221ca403ca190d921c4c64d4803900e21844014a19906245743c3878d259a0a4c50c835d2221460e0958efb25160b14844868f22d212c4450819b22ee10fc33b918709fe11444a0889513661bc434691890cce1a5c35d91710e361c7c035882f10620aec8c1915d060a43149508f9b0082090c07c528ba30e04ac77d868f22d212c4450819b22ee13fc34786b7099a30ca450c02f2569066e0cd843b2569066e95a819b0d1a112c2d3819b230604ac77d84b125b2250c44c89cf0d1a462433b9187105e2284710c045052d22861a183610f2e1dac888457392de27c4464419b8d1a46240958efb09624b6449f889312ba229449e888f12c6112c35b8e2125ae178c2fb928b22fa1da42bc8573001a066c0a58627099a22842859186914318443158629177a345c13d88790c9a4a344c68123114201fc46681d2a5af4b5c0958efb0cda19a427784f109e6148429791871f36049c3ab8568a5b319dc22952d782563bec33b80bb1f3600ac3479169087612c4229918712822254458812b1df602ec7cd80c5218a4a8405192aea5ab20bc28d8722a55f)) (q (ReplayFast.packedGroup 6 0x1aac9a953d9a4a6250a9e1c80b0be533369e18ccca7af00ec02281e8a7ab26844ce53d38c9a20f49e8c9a113154f3e0778246a79b251447053cb91fe23929e4c045278f1a2414f53c5932e26229e1d31324f64f0614b803b09994d5602d805d04e94ca60ff80ef265204e4123810b021a062c0be8026a657226c470532983fe115c099808b0122091c293817d09ca009a98cc25f13354c1639e8546a5e700dc07992ef8042025a973c68327414b7e2c6928ea5b70a0c9d952d581d2009a962c73d0ec14aee23d85caa543202c94f528580760a5a940c87924e71884326526f92662652928c15f0f060cfa915c83b0cfe20f20a8c03f02a127e621d92c493ef0a4c93749f585264bba4f9c43b25bd096e1d2825a93e3175c94249ef805a4b9a4f3c3a72501230633f88c093cb19fc96a49e1874e4a824efc27924552766177932893a7146498c49cf805e4caa4a4c8151291115621d8454938b10ec96d49c3806a4c124dec2ef25e5264e21e9250930f00dc95d488f806a223a44cc7c311312256440889493030dcc939432785260c9a180c42b06010b5e14882d685ab0a4416a4473887a11ca23cc43d08f10e062148380855f0a3c15742ad851e0ab2181c42b0605136e21f84da870710a41c143d7884e0f5a17fc42b05fd0cb6149832c86530a4c19444518876114249dc035089d15de220857688eb10f423a4477887a11da2bac4410ae9234e49d88d2926724ec499492592762492487c93b121d23de49d88f684bf264c12f48dd9326237249cc993130123464c988d083ef24e40fb41a39272068a00bc939002d24de49c8936916f24e445b48ab927222aa48cc9391231226e4c3889a92c3261c4b048b5930e22d24b5c98712d526ee4e289c2921b27144864905938a24124b9c9d912e526864f389e492fb279c4be492b93ce24aa481c9e71205265e4f88996913b27c444e497b93e225ea4b7c9f112dd24a64f88928923b27c448e499f937a273a4bcc9bd12f126164e9898492bf274c4af495793a6255a458c9d311611cde4f0873692ef27844bb495d93c22572473c9df11cd22364ef888c92c7277c4b1485d93f221724cec9f310b9266e4fb885c933327d442e499793de217239bc9bb0e6d1a8e4d086a28ccb266c33248e993321992473c9970cc923964cf866491c32674332425f91ce097a469c8e904bd231e472825e913b238412f41f791a607da0d1c8c70345005e44e80169137226c00b4897912e005a448c891002d2236446801687bb109c1ee43d5884e0f521ecc42707b10f6e21383da89bb10fc26e4579888215e293ec63d24f94d1e4349354a63718fc98d531587824d1a15ac6f72629045e08b82b4a59f111c96752d1888e4b42970c78325c14a2e223928aa52710ec94949a5884e2692403c43d100d23ae22188eaa46718c491953bf808a49222a4c6410a91119622184648c0f18f430344f1888e13c2275c44709d513a622384e88a8719042a145418c8215022a3c6410a8d0c3e05e830e8b0f11242c3448d888a12322e6c63f0b99172e31f85ca8b9318fc2e4448f888a123a245c4450915121e22284868913111424444ed888e13b2277c44709dd171631f85c48b8f18fc2e353bd8e7a48ba307c63d0c1d182e31e860a8c1318f4304460d8c7a1832911c44724454e462229390a71f0efc9c752f78d1a4bda947c63f251d4eee34287b2a773050419592ed02e54ede0e993b5931a23364ec88cca76706040f252d98d6a4b629d8cf61275f4234177906e91c7238c12f53ad806a114a9d5c17327534c0c22953a7924625d64c98974923f276448f53a5856e0ae400c829d8cce0a729d1c03527431e549cfc453273b25144e8539b82824d929ccc307272f02f41725395918627429c9c6b30d561ffa9c8c06b0d6a123a336c1170226009a229c43b08a5007e00f866d05354e3e3e381a907294b2e2af92caa71b205c318884ca71706ac9b1538980764d4c9c3c66705354e16355924700320af29c1c1f10445237e49d88dea7030a240f1537f90320fb29bec6ab0dc94dee7f59093042e3d9a9bcc3050576008417053778e761ce433a537583520e429b9c98d13af27644eb53719e223a7c10b8eb8a6db4db49b8821b043a3a1a9b8ceb7042e3a729b7c6ab0dc14db67568e9104323c3a9b5c039012d4da656d8b4107fa2c2a7e6c4ff0a323f32980c68f26014d9e430886710914d9621d803502e24c0c22953638c7e1f3424085caa6c32d3c03a8aa4a6bf111c3808674a6bb00fc050535b84c209a40f153598076017c04b48ff927223fa9abc023012d4d56431884ea6a7017c15e53518d661abc439432b85260caa9a7c81907dd25264418948a69b221421c534b935622a64c388a8a693472c29891d2a68f0a2c9a2c41f08714d0e0fe824aa6831c0406282e6a67f21d43c6883aa67b1a341b1829ea67719f436653398e8e1d0c33a53378b56178299ac29101520b5a999ca9d177a03446425331a662475425291c4a5530bbc9545331896212648f4532f95b629340688b0aa65b4cb40e681c91e9d4cb67cd81c71ead4cae258867d08a54ca6379829101524bcc16b9327a4be22b2992cecd1fe607248625323808a0642990c86710be201298fcd490c2a354298ec87710754c6e0d585c8a63300cc22a531784c209a40f25315852202cc16b44558d02) (q (ReplayFast.packedGroup 6 0x1bdc26d557b8b5217449125579aade55de9ca89eeaadf19ec1a6956eaaeb11e42bb9573a4a6253aab8c61316e12afe55f85d3149955be3b5955caadb1ad403582beaad71b7c3fe55698cde008415f5567839a020aab2c5f72515558e030848caac302ac070555f887a1a5c473555d8fbe1e52aadc15f0f060d02aacc4c1007a1192487c90f10b9555e346829aaaab0b8c17095538cd2006c14d5551a72a05c2984c76b0282554419589171222230c4e4930902e155461d183a52a9f05c49ca8794aa9b1a3c983554b8ef20ceaaa4c0a901c1551e1e686f3266955162578452aa871f7c54a554181720b82a9fc05108f154f624b8697267554ee354848caa731dc40a68576aa6f072c0b85535933e1e52a99c01d053d54c63b58794a74f4e9c2df552f8076499aa96c3c52a57061c0f3550d8bae5432a1cc427101a265a54fd4390ace155454f54399546155c68e47818f0250e2a94c80d1079549e9298664aa4b06ac0f25523817e02d42945521809e00bc041951fa5ba113a914c27502b248a2a8ec2091046182aa8dc8810f4220029e8c87927a15466085810d004d545e0f8880d07b1545622b85a4aa271efc0d08380aa2310241679432aa1f1884112550d83321edc2de550b923e24b2a84c5551609541e1ff86152371506e57b871315e52656200941a924b24944ca5505a46e009c1988394aa073c040e49026a997532c2b185551a3d54062b1855117b153fe2aa8bc4a9fb17642ee85d10b8a2d22a7dc27b03e6185c9f2d3e50c9952de13d94b6a9f30e9c0cb87b9070153dea7b918d0fc64842a7bc7df0fce4642a74c9d503e2100440694c0a9cb5394a7454f5843608747ab4caba9e632ac30b8ba4a9e718543108b9ea9e3185469a54e58bb65392a77c1b50b9953b630a8adca9d709fc0ea54e9a9ce349c2ee8b48a9cf17442e98b4ea9cb17642e78b6aa9c71edc3f554e18bba48920acc15d02b209d2a6fd1f51faa14048eb4cb18e2a1c4465854dd961a1c4458454db8e2a2ddaa6cc57b0b89535ea6b861d0c422b42a6bcb5d0c3e2b72a6ac18d0489534e0fe841704892ae62b0854d157153460fe8274a89f046439e944ea99f07f41f854cd8c6a03c4231852c95872b0c2ab8d5ca7670a0c96a93b2a93f18d4a14949f004d532e69885511ab5532643f87131016185441e545f85ca1d04a2f4ac1a9922b042ab8d5aa993159c2aa8ab8a98f1d2408d8546a9170684a4554c581d2138c29354c386c24b8aa5ed4bd1a9d530649483daa82f2044a0b54bf8a9a15842ad8a9ea97b157c2b18d14a97352e4560855f156152ee0fe934ea97315842b38d4ea96f07c4408861707b651f411246e988ae18cca0546e78dce199c37454b58cd2006c278852aa96705e40c28026a96300dc07954af8af61722a56c04f055d52ae37f82e6a953095c1ed54a782d209dc1114923901620f2468c8d11245529649588caa947188430e8bd2a94306b41c8549f83f205f4123549d86422692a4dc32107b10ce60a98338a93306d42e554978356172a9e8c64d27a220eaa4ac37f2927249442e425d859e0972a48c33906424482a44d4890af6219c305548f8892111c304548d83fa092296ac63504d2069c0d293f528524b52a45c7bf06fd52262bd86090b92139491c548780460642a42c1a10f7e4c62a41c20304e95206306826b24d9341e406880b1a0d51fe4f68224a8fb2374498541b83e22034a0d8224a8f750741115479809e1a649955477807e03caa3ac3db0bea24e4498547384d61832a38d24f11d151be2bd928ea8db00cc228946b81ba51a645b8946a8cf493c49f546580724d540135463a6aa025aa30d3d10c99517e380926ca8bb15ac2d1545b88ae149aa2cc47f0a85515e46b8224a8ab06a40f354538d1a0a62a28c2970532006c959544f88fe151aa26c81505cd512e319852ca8931a2437252cd81d64b32a18c1f12861511e0fc81fb004d50c62009430a88b07fc125438b84ea0e2c189544383f205f4124544190c2219c427543f8e4650f645b89b8a71b4e342c98248a8771f2443954398efa21caa1bc73506014d0e1439342a86b00cc070542188025082a19c1f1286320341ed52598c7e4962a17c4570a4950b616783daa857115c26653bda77a137c08c81150c12160c01353f783fe4fdaa14c0f10316091aa13d24f1361509691b83968c1f15ec30754238f7e06842df5421901a07c4213862110f209ec4c4898b1252235c4d083db07b2088c112883d107648ac05486f30ed60504069871f135e497c48888e705aa0cac3de8733132d0cde40e8201066e0fcaa0fc97b11a9507646b88e2a83720f44f6c8df13d9506622b84c4a82f07d42fa54158c6a4fb2a09c4570a515046132826f03c9503e0d48396a81b1aaca04540b89be1492a04c05f0575501e39f8760a80b1aac15d540383320752a00c6b509194ffe1358138a7fb07cc30d93fb901617d29fcc93913d54fde26f860ca7eb0a0c0c08246a7e7137c2a24259937e2424494825906010976406883d04ba278c4848300a7e311ec2a153ef88f6151c43685caa7db115c29653eb8a8a0c729f4c03b053d4f9e3d58848a7cb4b0411253e383e208929f0c0bb01f14f7e446893ca7bb00ec9e34ce191ae232a12cc25907b533369aa809a952b333467085651529338618d856319c10c0e39a8302a7b7) (ReplayFast.packedGroup 6 0x165473a81e703ca16ac1b58e592cda577c049829c8b6b086473d820d02c615ac0838ab304e2099c2da8e7503ca16ac72c966d00c2024c25e92eb1c96199c28596750beb0d0c14f45b58f0a058c31e88270c7614742d14107820e39d22d6c5b70b6a14ec29c93188a7b00840794107acfa5924559863f0c82041c22185970b2a1624291851d08ae373474196771cda36b47408e632d0611042b785ab006202ac378867f1cb24e4424384891bce1a44025828f2655041eb3e96490c6a13cc0838611156635cc432886f1c962d8474196770ffa1a0c405967910f217442e78adb140611340f9827b1286267cb418795080e5a1473685a30b5e16b40b1822311aa25ec44e89970a7a17d2b42c63f0c7a4b842c68e11069a3732b41c63f0c7a15b43b58e6d25c238425b0ce4b2cfa59242798ab30b32162c6e68e6d0b5639645b7893b127a251c4a088b725722d825b7c63f0c821244257848900c236325b0ce4b006a59f427996490c7e18f43208b611cc61484aef8e811b5a19bc34084f1018a37ec17786f32b0e159c38f4b618c8218fc9c88de7051e392c21d8ab310e2219431e87612bbe3a0434886810de2239c2b68b610aaa2dbab32c63d2cf21344b3256798c8259e2083c1072cf95a0655e84ff1cc559f643888650ec259f4b3fc54d0aaa2d62b3ec6412cf72d4c2af8b62820f5924319864116ce21c443285550ec22dda081c103020e2232b3cc5d116c959de31e8ab310ca21bc73a87fd2cc959d631f863d006a1a0c9498947128623144cf81710f2e04ec0a187630b0e39b2b24d6491cf559ce3469306ace320bc740566f8c7e18f4b1d566d8c7e18f43208487091219bc01084f0acd7185c5ab566990d6219497b8848accf145c96356658ba22dc2b31c01b09e159860b8965fa72a1e5ab2bc26704da18f45b8861715b6108cb2b56598c7a596456b565d883a0922b2dc7af15af2b5c30b862116e55966133826d083a595e0c68248ac7b58f470856558b563962b29cabd1cc559461388267012a07aaa1bc109286d593e43588652c9b1ebc424564b80764cf2b23c035277e3732b22d30302d925de4bb893e956759145594abd8c7a19049688dad0a323a02559cab3157a18fc32085550abe34da55ec63f0c8235542a68d429567591c139863f04ce1904b258ab31aaa15442ab8d252c9a2af2559c2730c7e099c32085550ace158c68c8ab32c9b025409c564b89e618fc32096491cf6148c2908e811c96398c340964d0aaa159c2b18d1915660254b2584c6ac9b18fc3208d550aa2155c2988d25157a396404a964ba72236346f3804f13e559263218e74ac8f18fc3208b5f2c8a15545b4564590e221943b056438bb239d425b8d88ac8318fc31e87630ed23694b1fc1550b0d58f60a99322abbb1dac0a08453127a251c4a18911118a5772b1dc44925c158e61bd832aac6f0d9c14c56359b424e446c956338c7e190424884b1092e35d46d0963180c21222a9ec67d0c7e1904a9e8da12722364c34c86cd092212c424480611ae958be43c883eac5b208c10483f0ab6f1a04adb476f8ede203419655018bba18743f593730c9950060359400a9ff10649a754edaa0253fc5df4ad7a9da2b5ab15c887100958a60a0876b069a05c4976d2ed0659589ea3386caac4b12b433e87e705861b329ffc26127fd2afe2ee8abeac4719ecaae562187960b9ab0fc0590559587635595f4a92b1ee4a4a561b860a0aeaad5c0ab0a0a56aab0cc6a90915585e4348606ac2b25ac48b5613910e1ff4b08c86d0ec1583e2bb800d08f158369699296ac170d5410b9290ac131e3c38886c8ac0f1f7c3645605860a0b9433782baac071c0427752978a264a5ab00c513024e038aaffc0ab0a0e0372afed4930701560e37887572b0557ee1a18794abdb02ac37895ecabf31a5c252805108ed569634b84a52b4957de1aa95b1042e27444619290a66b1bcc1779334abeb0e1415e55f39032212aaf8c699295957be25b87570d9522464768890abdb141c26d55eb870a0cf2af4c8c502e1579e0e48f2eabcb219c43095e38f5a212aaf0c0c3018a0fc2a77c7d129dd577e243848f00c21332aeec99f2bb70cb444795d988021e5aaebc7ef13ae24b2aeac9d711b1574e0a687710af1574627f86f10e453426007832c9777342430b8bbaab9f267c4da55658a425592ae6c32d12322392ae5c9111269014e14780ad00a6005a44fc89f128d572632c832aab8f251494955c5841a03e2ae1c88d11755706335829eab7b071cade55bfa4820ab2adec4b126c956ee00e802501e956e6379871eab6f4b1c961871eab6b007401280f880fb013c0e3807cab671bcc3918401056956c63b492b0ab5f1f843ca55ad8de62792ad5c5e509b9156625b869700a21b2c040855908ed569602895a4ab531a5c3ab849d0d95569e040934b0d9556962988476ab471a3c50c55a18d2e1b2aacfc9b7116a561a92ed25d09b523f6aa388fd116a5522aced2dd08a5566e017845325ba02024a8c95111c1566649e8452ab2f4aac4a753cb8dee4f2c15a5595858e00bc4a3893f1156493c04183a72675564e4558082ab23006414d556985c655a4170558f923e231aac6c19929c6562e94181d2ab1301440e38082ab0f02a406e5585879a31fa174c701018a0ba2ac1c4f90e3d560637988e6aaff55eca708b54aafb)))) (q (q (ReplayFast.packedGroup 6 0x39d455989671c96001c432886f0ffa538429196889d07174c0034ab39d06259c7258dad156639d443788650ffa0c94b238e63000e538428e96898c8639eaa70c1b90c7e5382b23d6691cb2001cb238e7b0b1239b42d585310c7e1904b43c5dd1aad591e05596691cb210f401e8443000e06e431f863d0bca39b497085911c223734149834d028200c410c8173117622fc44688b10096036c08f8096956721944378e750ffa36346d68007037209cc31f82670272049c55f497f800e165c73a81c91b99259e73a8967006a37340198dad1d061a0c432886f16de1ff42268943133e591c71387e315660d44b43897e95671e5454a876b06c238424b3c44b12ce15ac559967782c6168ab38c5ef03ea398cb3a85211bf63a049548dacac7b09fca19c87d0c9a4ede9b987ee95672acc00385dd1ce92ace6e68e8312ce1da434192c71286267c49e8963000e1e3c3ca96711cf63a044188e39048239d4559813b2497174c2bb4ab38686001c0dc932292ff0d0c00381b9068e58f24b3c3251d061a0c9638943133e24f44888947000e35cc31f863d1cda11249708e110ed6014c6e6858d1cea39ec4b396710f1d259e2ee80068b6b0d0c97140538ed62314341843b069a223c0a087970f2a09dc0f9876f065a0cac30d85f30802065c4bf8983123e24cc46994f900a650ca192c00710ca18fc437863d1cea1ff42ee85d31abd0a762e98e74820f066413f85d310f24edc3264011875e27c2003c3251cc63a04378924b1c9613fc0038e7b002239b42f2829d020e3a0c3b48579001e001426e929d08a90a7627f86f112ce494c4ab894309ba000c22a4107820e05e697b8dcc820f492c72580071cf6004473683251cc6179474084ff0de200d40a18455127a251c9348963118a56ac2bc81711b5a1da41a181068023001c73d8e81064a398c9258e4b09fe18fc31e844925c238440088dcd006a050422a8947118a05b40b8821906860d346d68107ace63a0a008c63f0c7a041c0c381790b0e19ac9714007800e39b42c6829d1b99001e1928e63000e0044b44893d1d02492c72586810de210fc55996771b9a1664741876911ce1a442da5677800e003c0019689128e23140b6820d2ced59f633482e6acef058c1928e63016637ec0558dad020e2acc138863f04ce190473a81e50b5600dc72c8061091202540504007ad1224f49348e81064a398c9258e4b09fe1bc426e80071b9a0a74b3b8e6c853b492c72580352d12251c462863f0c7a1124970858b1c2259f47414007864a398c74086f12496392c27f9689127a49a426e8681087e041c5598187030a16347368e750ade15b42d5829d1cb2001c01788e71b1a1a44b46c06125d55a26740924b1c961a041928e6309fe5a32b3bce812496392c34083251cc613fc559856f0ada59dc6c69689127a5a36226968b96de39d2b44ce812496392c34083251cc613fc378843f0c7e190493484db0a6239649c880611bce4bac147869111cd59de740924b1c961a041928e6309fe1bc421f863f0c8200bc25589c5127a49a426d85311cb24e446f3828f009e2232925d24b1cda59dc7418e81064a398c559886b10ca21bc31e8e750ffa5a242cb8e7b1092179441785d11acd5a269258e6d020e2acc13882671cea07942d596691cb1492e74096771d0619fc22183251cc61bc421f8107156609c431f82670c7a4b842c88e111b9a0a4c3b58141069a162473d81e50a062304b3489c913a2396493488e7118611ac9258170ad0f08f471c56698c7e1904b345685a556250a5b7cb6f092a3962b41cbad0c2e3342b3ec141069a05c2b3bc107156609c431f82670c82163c2cd8e6d1cea07942d58e592cd3018425e848886731404963429d8c8218fc55985ab1cb24e446f3828f064a398c21f888d00960a7497543258c7e18f432096751bf60ce47369655064a37342c881550b1a164c72585871cf63a0c339868309e202ec6d680332cce250495c8e812b5b0bbcad656558c7e18f432084eb09d20094af4c6730b0d0c9674084f32caa36b401896751bf602a431f863d088e0ce473692e11c22050417783251c96147473d821901c222cc943816c864b59546d680310c7e18f422383391cda4b8470881410c8210ec19284f1004a161c3bb8e8313a60d34238d5e9128d0c96340843b2cea37ec37996551b5a00c4054863f0c7a111c19c8e6d25c238440a08291156619bc33985870046274c95492eb127a251c72c888d118a11c40b8832511cd595631f863d088e0ce473692e11c22050432092d101763a04279851f09e2392c3348681006a4b1c4a388c502e20d0c9834339956618f432083391b5a4b4405d851f09e219bc2dac63f0c8239d4aef9654867359d408385b51b9a3a04b3b8e7b2cd237ec435886504ce09b431e8187030259f471c83f1106a2eec1e68e1106720eec21c567d8302061c17786f325ee3a0c4f289af24be4cd41e58424acd316d46e696692cef16d46e68e81156659d46fd86f308820a4431f86410b2e16647258e751d061a044e985ab0ed224f472c88e70d22577ab3ac63d0c825926062870109e14cae3bc833e8b6b16d47404b618ec253b22dac5b50062050c0b18441020e2acc13882671cea07942d58e5902da59b494384bd1286274c72545b582c6041c55982710c7e099c3208219042e39ec71c85b51d06) (q (ReplayFast.packedGroup 6 0xa3c3ef867b087e1794722895909aa1d8c33585b08a77393c72387df0cf610fc31f863d0c824e4472086970a761794722844925c2256470284d50ec619ac14985b191ce27243ca834327d114ee138863f10de18f46af8a2f0b3a174c970895916e219c40ef839526a514e631f863d0c8214e2191c0071c9e391c3ef80ab087e35b443788650ffa18fc31e86411b0600ac25c83231bb64e4472084c90a73347c6968d270a7614e432386450bda17ac2d985b126310c8e72384b91c9e1f7c33d863f0c7a0a3c34c82c5009e1b344d189a9248222344cf95f10b3a112497089591c0a1d8c191879486bf21bc07f88650ffa066c003867d0066599c49e926516de0d7c3f087df1c46288c66d8d89058a013cb2181272b35336e01c92489447001c31f86411bc64e442618bdb1bc6397c51195a51b110d7e4ad835e97b718fc3208de3272239525b7c00716de1a6434b851696df001c73c886f10ca1ff41af87e71c5616744ac866b25c9288e01c81df12ff017c04e495b8cfa196434c86970a2e00cc31f86412cce250c4cf878f105e22966f493911cb5145e31f86411bd64e4472e435f8a2e00cc33e843b019218fc31e835f1cce39e4b33893d24d222942ce844925c2385414988e709aa149c6a544d58c7e190426a8d570c2e174c5ed81812cf1256631f863d2c7d229631f863d0cbe1d8cad5963f1ce10d7e019867d2cce250c4cf835f0b3916d60a9833e86bf19f431f863d02aa161c3b1866b0b6a1e520cdc0ff000e18fc31e8e611cfe19ec1af89591c92066c735844925c205547068e730b0e1dac25687df0cd64e841a188a48337398407f80071cfe0d7c0cd8959800e39fc33d886510de164473587fd1ce61f7c4ac84b90942362cb348e5692b30c9431f864111fe16ac72b93912cd237946c5804f058a1b344d588a90ba6020a47fc63f0c7a19046af8d271aae115c2688d4486bf0c940008005006600ac7248d8b0b2259a47358e731cae1da42d584a12ae90c9631f86410d321a5c0decde52722395a07fc0c904ce09b497b8dcb1b86091c07f8dce82f3493c36440ff8a0a001c31f863d0cf205e46e2858f0eee36fc2c38033258e00744a092b901fe36f4346829c82f31bc421f80070bca56ac4ad895924d223fc929893d135e574c4e98db71b7e1a2c0bc8db5037a0bc46de8049053b0dd414f41bd8cf249e441388351b7a0f7c1af842482f31de4003867910ca21bc177933524f20f2c41388351b7a0d7c19d87b3077a20120b0c3cd056903fe41a82f12ba1001e1928179037a03fc0b080070c7e099c136863d02c625fc123829d17b925fe1928007144639d433b897e944703fcb238e4b02c236b40198325000e162c7368e7502862dbc229893d12c6174c2ba497f839607247138d8d06de4fa20dec0ff2c8e392c0b08dad00660c9400381b9041a06f46e685930b320ddc9918e6d1cf639d40a9965316de384422793d92ba506f607f81611b5a0c94003863f0c7a05a410b8e3906ea39d42e98cda81ff0c940de8e7b1cea001c2cc8dcd0396389c0b08dad01fe085c2168e3881ff0c940de8e7b1cea001c2cc8dcd039236342c58e6d0286591c72581611b5a00cc4bf80ff0a02113c4a388c502e626661a1952e838b00749ab41bdac8e392c0b08dad006625fc07f8501089e251c46283250c7e18f42f28e6d08924b842c987771c2237342c38141043200740b9834324cd03fe4bf96471c9605846d68033064a398cb3a8dfb015203fc73685930b1659546e68e7b09e608642278947116e3a0417780e081ff05846d68e632cea37ec05482912c8e392c019843b064a001c6b989991cf616646e68e75038a06f40a18e810a32115449e8947111a22dc054803305de4aa407080dd03ea204494f80ff0fed26660b08dad2cea37ec054897f2c8e392c0199653089e251c45b8e810d020bbc37980e10c3627e24bfd6472d16392a331d54928d211520b0c1611ce917be4eb89988a6718fc2aa8d2482c3591c725863d0c82190c73d81610c6a4b4473184f50c8639ec0b086351d06190431e92d11cc618dcb238e4b064a16646e680350b1639b40038d730c7e5a3c6a08d47144634dc49e85ef0a6505863218e7b2c8e392c19280071d0205843d086332d0253820b0c325000e190c73d85991b9a072c71396471c962dbc72c893d12c605841ad887110ca18f431d85211cc61d842e9863d0c76591c7258b6f1cb224f44b183250b3237342c58e6d028600d40038d730aea59c4331863f0c822f5c0b48cd68cc7050c4b185770cc615d431f85330aaa358a0b0c3250c8639ec2cc8dcd0b1639b40a18e1102c225fa72cd6471c960c942cc8dcd006a5a242294161864a190c73d858b1cda38443b882930b3209b41388161000e37340e48d8d006e591c725803516de10ec2d58e591d021114030868125d6114c348893d004e239c05c86f31bf55a3eb238e4b16de1134b44c6811d01594eb238e4b09e613f4b295647864a39d42ca9688957b14849684ab380b21a8423b497f8ee215da299c80b10f2174c13f89630882050c0de857702061db4469853310b9259e3b4965f25210c961928e4b12ce13cc55e84f51cc50c964b383251b5a144c740432592ce13cc00388650c7e21bc31e864125a2398c27b8e7b0b1225fc73a87fd064a39b46c684d12cd239642d5968692cf) (ReplayFast.packedGroup 6 0x1b225ddc679006612b402287df255a4e8246fc0070bea19e4019851901fe22944ad8e63095a11444a092b9128e22dc49e925f087637d4308886510de18f414880a905de1bcc2cc8bbb266a03744fc95490e3e239c3fe84270796341c0f8840104f21d3c3aa86950446217646f885c9beb398c2c686792cea197c3b18e6d006614642568451127a497c6fa87690ee2166470a8dff02a60d8499a83cb067d37d633c80330a3211444a092b92cea37d417792969cc716347318e690ed2166473c4e6d8b1a39143b485991c9d398e72396751bee10ec33c82910de6274c49e88e71bfb1a6434b8bda93cb519c99d495b914a001cb3a8dfd12b637dc6f980331bf2146c33c84ad08a2250c4cf89e51cc64bdc6ff4e63905e1e3a4f2c76312b237d497b876913c9256e45280072cea256c3b189591cc64bdc4f24a33a8ce11424f2ce7913ca39fa4adcdfd114a001c33c886b10ca21bc97b88490ffa28cc736895b064928ce37982ef052219e429d8e491c9e146c4178a33112539b621d86f3052239d2731c6f3052219e4736843b1cc60c9473587691ceb4f344e94e6d8de60bbc14886791c8a14ec7368e489bfb22946fe4e6d8882146c4178769112537f6b3a80071bfa1f7c6fb8e471ce6398e21d95ad2586274a6fed675000e37f46fb8e471cf20bbc019851906ee398c24884972cda3952731c6f30faa19e44fc8bbb104e1d8c9874dfd800e1f9c6fe8e7f1c4a1a349724dfd800e59d497b89e497771bcc14886790876114449e894111ce4ae435c871e93cb146c33c8e4f1bfe00cc256845105de1bcc4a389f9116e55241068e62914b166c2cb88a51cf2190c73f48a58b2e59d44528df90c8637da452c86b10ca166c2cb88490b2259d400388a50d1e4b8a452c6f305de0a4433c80c910d6099c136834306e60d841b694d507e228bc45284410ed21e544e489cd11ce4ae44f28324914b18f47188e6b1c1220c41e68bba8beb001c6e785f50cfa19ec7408e4c8beb001c07f8dcf0bea39bcb3a8dfd1cda2294064863d0c8239d427486eb0cd23a0c72680332b32110414888e70ee2530c7094e83acea165c7414e7581fe59d46e780c91cea00cc726851d1d0539d6279800701fe373c7368e7508a2393428e80c92cea3a0a73dc34306da39ec3ca4e839cfa37f4435886504ce09b431e92f726263a14424837306c20fc471e824b1c260f344198bba9d03166c7424e7b8fc238a273ac943133e373c2fa8e6f1cea39ec97b8e850ed21e5273dce7b1d0a38843f0836d1c5139ee3468e770fce4b947144e759b9e0d0c71045f5808a39b42c889591c9a164c73b87630cd619f40198e850fbe17d49d048a58c7e190434c8697114939b6248966d1cb6128473b44898912125c6e04d658c2e3592731c63d29e539660a6832c9ca314c45594e4b87f2576271cd46708a505e60bc893e8d771aec4734e2789622712708c699009e0b141564d5f8cfa357a6fdc5310b562d7a6e6c86504ce36b61b9843881ff03fc6c6c86504ce361e6b193bf087135ce25895949ac7011492a4d5f895211422b8c501095a11420cdd46908a103fe07f80071b86066c2b88dbf0cfa00cc280849708a224f493485312bda373a66dc29311ce1dc43b58dc50b1637422f5c03b083a0a5a2b8c00710ca21bc2b885951ba2371c3fe87df0b1223fc2d58dc48ae312846e3419b9b8603fc0038dc119b6066c6df8dcf0c8218fc9c88db32cd235dc02782c5005616246e2828f015610fc6ac86790de215c44d195ee8ae322342b888e68337001c6e18501006619f4963819b104e373c4a092b90a0219f437891828337370c0cd80ff1b86001c28080330cfa4b1c49e92690156136c4a388b70896032431e85290bd618ea244c63f0c821244258848900c235da66dcdc1000e09c4432863f04ce21bc31e8dc719b636fcb3481e50b2a37443fe87df1abe174c5b84cdb800e371c055867d006614042568451127a49a426e819b8de2373a07fc0c904ce09b407f819b1b96370c1238cdb0b4d356631f86410d321a5c6d98cf9a722370266dc5051ba2001c432886f1b8e1ff43ef864716de2ab422b8d5896df12e42508d772cd23702556c617178d191e31f863d1abe352c2e784571a590c8e31e8641093a14c468d419b81fe066c19189a9155a14142c8800710ca21bc3fe8b6f0b2218fc66d85e519f2191c22b92250302356630b8bd299f312e42508d872cd2394a66dc63f0c7a352c6af84570b9e191a5b7c5050c7a190473485e51a96356422b85511a592ab60cd80ff064626a42828591000e2dbc3ef8e690bca336c31e86411a7214c472a80c904e6099c31e96691b1204e40938aac99b71794064827304ce18f4320845719b6346c2988e552cd2362409c81271541336e00396432cd2127472a4b6f9cf239c42f2863f0c7a17442ec8d2308ae3502517ca2f0fc21f7c7114a2f9cf21f9c7154a238fbe397a4d4c6431cbd191e31f863d1a5a349ca73861703022f1a322c63f0c821a6434b8ddf272239422f6c65f0cae583a2b7c56f08da22322f5c20d0aae036a2d8c07501b514ee31f86410d321a5c26acddb272239021afc467098d0c8e0cd80ff000e219443787fd06be390c7278e470fbe0c8c29d8ddb09aa376c72382710c7e21bc31e8d5f145e16742e992e116e238141cc81df19f20df470c44d58d32))) (q (ReplayFast.packedGroup 6 0x1adc43287fd14061a440b18db31b9e162419296572cb1373e138826703ca0edcb3493531bb936ce6d186970d32356428b87df0c9e19643ca89d11186359c0a1817100621a3c50c8bba9b47356450186970d321a446d98db502c607246d185a319f259a46e2cddd00be57d26dac6b7047d36ce31f863d0d6e1124970823f1b471a5c34c8d590a2e1f7c32786590f2a27244888691039233e46c2853b2cd237747039353028258e26c2c7df0c9e196425693a29ab31a5c34c864f0cb21a4431f863d1b46359c22492e10b26163c3bb8d590a76161c01a84ad0276008c229936525d624f40e48ddd1b0a381c4888db29b4736d46d1868b2621370e3c488bc9b6b0dbc5014db3ac724d4a6d1c64f0cb214ec2568da30b3235640a1803526ca114c49e89632495368e2b586b70b3e36560b1823e96e3250495c871a94071adc11f86990d2e2f8c5ed87e710de1adc432880504e218fc133863d0c82058c0e581e714062dc40a181411ace4b846c6ce07272237525b8c27104ce058c0f386970d322f6c5f181cb10de1adc43288050fce18fc5b585cf169e18f45b8864f0cb219049b2853b08ae55ecb3286130c8a0c9496885951776145c0188d71aaa255726b3c63f0c8237849c88e529acb0d8c9f44d458d224d4a683c63f0c82121c97584910096020a67cc63f0c8236149c88d7899b71e1434b869910ca21bc35b87fd2a862f6a5f1c63f0c82386c9c88dd6977718fc320963496df49044514ac381720b92191c3231ca928ae31f86412c6117d609980968bdb18fc2dbc5d10bba2ca229bc061098514ce31e8641017613c2291c42d1b71122631e86410a3e4b4211fc5ed088e08fc6e7823f000e148c6df84890b6d148e11f86410bda18f46e8852325a2370c29b800710ca21bc3478dc70ffa1f7c2998367260d16de11f86410bda18f46e8852325a2370c27f86f1087e16dc29b80070cf63564020886b10ca28c44528dbd109620c45134523847e16dc003867b1ab217b42fa887110ca13cc29085231b8636fc6e78761095210fc3788757146218fc320828f145636cc2988cf8946323844a2844c8b6f18fc31e87690ed63714b1d8db68a6f001c11f85ed0bea03fc438886510de1ffc29b85231b7e373c3b084a9146114de6e88db90fc219ec6ac80410c2218fc31e864125a2370c21f8dcf0a660fd412180f701f202e46da93011b7e122427f8d4517a63454226827b0452594449e88d9244a2d6c323897303321da43b285bc8a67373c6e8886b10ca18f43208dbd109620c46ae8d6709a2354a11fc5f50bda08fc020886b10ca18f4299863b0b3249544254533800e17d42f685370a66163402084f30b6e12a497b8ac31cde3a143b4844d1286267c73d82969587001c2f685f50a6616dc254887110ca1d84518c86510de1ffc2f685f50a460104003863f0c8228bc51884c3270e577a518c7571a6116de43888650ec2148c29080070a6e163443786411c9a14ec70c8e451c861d5c22086f10b321ffc72787e10ed228c46ad88e70aa2268c36445378cf219f433d8e4d0b2a3a12299c5f50b1a001c438886510de19042cc87fd0b6e1d842998e711cd21f7ca6545338bea16dc2cb80070a6614dc56184a91c812b0e2db863f0c822b0a2dbc597145218fc32085b72bbd14de437859910ca1ff400388710c7e19043b085371587121c2dbc66725c914de72d8e5d1caa1d5c3ef8d308a6721bc2fa859910ca1ff42cb85ed047e1844003887108ce28a451685330b6e16ac73c8e770ec214dc3ab87dd1a6114de73b8d71000e21c4432863d0c821d843ab8bc51a3a34ac0f98537251914ce43888650c7e190468c87610a6528b625084971c8d28a62cb84c28bdb17d407f8d91277e001c6d786790b1a36942208d990bda364c1478699058616646d887e12c82165c6cf953d1346239c32386f11b2a59d46d1495b8de2239a2f6cd991b5e001c432886f25ee1ffc3ab92f71b62590400387e10c8218fc9c88da11b5e19e434b858d1b4a110431f85971b3e369cb1985ab0d9228b44d1926512c617b447348df8b56369a323c2910cf256022facd8d01fe001c43588650c7e099c136863d0c8236446ac8dcf1b96010433c85f51ba22124417864725a2370c21f86f10a06289c5148d4d0c2e17945ea8dc504924b846db876b0cca267c90f88a51b71191e6e58dcf0bea3744417886b10ca212407f8d910082001c43786410c8e237c30b895b01de22946dc87ff0fc22b0a4adc0ff1b2201044528dd1000e21944378db90ffe1f845f248df81fe364402088a51ba2001c432886f0c7a36e43ff87e11acd22961b382968c8f372c6e7800710e22194133826d0c7a09243b087571aca2f8a2fac0ff1b22111e020955681ff22946e388a50bea03fc064800710d62194133826d10de237c6e887fd0fbe111c6e582471092146c41785a70c8e354c5b784571559111e6e887df2cea36d437982911ab219e4223895b0b123714220876911ce2724afd931292b718fc31e8dbf0b4610ec4e992e1127a336c6db48df81fe229400385f511be162c6e284412cea36d437982ef0cf216546df89d312824ae494b48df914a190c6e548a5800e17d433c80ff2cea22944ad858d1bea237c6f9853b1c8a0a4417786f30882583246fc00701fe17d4452895b1bea398c46f96750b322eec6ff47058e0a) (q (ReplayFast.packedGroup 6 0x2ab62218a2d08ce09c431f82670c7a1adc7238db502c6145c6c184c903ca07245a48b4b0b56539c72287a10b162d4430a8e4894371de43d9499b8d1a0dd414c48ffa9c6203e4b789d48fcb1a341b782988edb06e42bac0370ae91976346836f053d17d643e94fa8aeb017c2fa405780ae378a29cc3df084914d643888650c82115c5b040578d6e197402b8ddb0a7208fa02bc6b7047e1adc556867d0cba110c2508d6b087a0c9431f864108a624f44a38943127e49944b188c5133e25e49278cf91bca349c47f8de10b5615dc2ba8a1b1a3211e43b6880f0206015c69184a102da4cdc3f281f304f6097c29a899a91ff18fc31e844925c2162c47f4d278c7e18f40a181411bc258ec6ea4d238cba110c25083250c7e19042ee86c90ba6155468c4cf98d6e2ab422184a10cfa114c4a388c5127a49940b1865d064a18fc133826d0c7a184467c8d2308f2184c30b800d009601446888bc102da35e412380f101de06e404c4cf98c221adc5568443094219f42298947118a058c225863f0c7a16ac6f0844925c237542d3814119f2174c9b283432ce533e66c982190ba605b232ec44308ce1adc32e84c29777009400e80f2955b00d411f48ff9baa55bc6f5465d955a377c22184a110ca21bc35b86431bca16543fe865d0b1233e447f4aad888610f423383250d6e59d46e98291155a364c07f8bbb1bd219e437984c30b2a16246f58de1028616ac3b495270aed2ab624484c28a73110c250816310ca18fc133826d10de18f435b8d271bca14e46ef84891b26091c10c8bc11786174430a8aad17921e843fe4d2788861284432863f10de1adc2ca87fd0cba349c2c48cf98b56378229cc4431ad6379429c8cf91bd514e6250886510de1adc3c287df0ffa14e267cc5951777190c6f2465d9bd61f7c6f145178d1a280a26ac02d2b11110e221867b0a2e19f426a86770d6e08fc0b1865d19f209c431f82670c8216540f281bd17b607242ca804902c6359c14f444397b62eec2218d8d0a2e371435b823f1b9e197467c802d03924c4c1a18d709b1b2eec32e8cf90d6e08fc0b182710c7e099c320859517b607940e48d8d2722395c9898d6784ce09b431e8d669b1b197467c86b7047e2eec5ed81c902c6099c13881e50b2a09b431e8de52626359e1ba87af04922b5a5ddc65d19f21adc11f802d0c7e190426a843b0962273c4a388c51ca64e446c68d671bea1a342c58bdb1bca07245dd4df59b1a359c26a843b0cba33e44e78943133e398c28b4d8d89aa10ec32e8cf9139e250c4cf86b7047e373c7368d8d1cea145cab78df49ceb135432e8cf909621adc11f8dcf17b607249b2834328a539b6736836328a539b62b586b72cee08fa6fac43b139e24f44b1891109620d34ade9365037637d2731c6b7047e18fc31e844925c23634ab78bda9777373c9b2816d068608649838bba9ca7135421d865d19f2273c49f924f09621adc11f8163064a09c431f82670c822f6c0f284c903922d245a385d11c0f15543644dfd8836213226ac63f0c8213526fac771065615dca8987bf274d373e0a181411b9e359c3c18d8c9bbb0dd4a974dd98eae396a6e7c63f0c7a04ec0a185871acd371631f863d0ed21dac6b392e11b19197632e8db38cce280e01d829a8cbb1adcb468ddd00be280c6c6966f0cba359c5f1823f0076592c28b83530fc236cc9808e409b671da40a1867d006a4e843ca849113a2027446192b69b47050ca9b4a03ad1a377402f827110de0c7c501839505793566488829311ce0cb4375962094075a346ee93531b6a341c28b834d1a0e145c33d8a029a0f0dbca974a039bba1dac6ac8911139255745ed4645806e04cc04d43258d6e1a4434c8697064a33e4b468645047d1976b468dc48c8b1a6434b832519f2280c1a1869127d254bc335851706a60d345f186451b190c9650183430d2e1a64348827104ce1adc0378dfd09720c9416386bd17c608fc98981630392079432e92eb1bba132415e83bd169d197611f8163262618fc31e801900460a7c335868d0a77161c2d1432594060d0c34b86990d220c946c6853b1bba4bac00c8db5069a499c28b453b9bfa12e450183430d6e190431f939100de09c4133823f02c6072498981e509922ba2192cdfd097201bc50183430d2e1a64348827110ca18fc133886f0c7a190435b853b17c607ac40281cd1b461f9c5a785170ef219749c884c908ae2d6c2ca957106491976138886f1bba0e5c9758023067914ee6fe806f0d2e1a64138886504ce21bc35b8db502c607240f2853b0a2e1ff43ef8af48a7737f4037826704e236d40b181e50d321a5c0e48a0306861de429d967307ea058c133826d1776091410b8ac48a771a6434b966f1ace36d40a18dfd039200b450183430cb61974348863f0c8219149c892eb1a0e14ec6ec804b0046228c5dd888d067e02a41ef8dd28c8b37741c2833d004657d229dc6990d2e59bc6b381431bfa07240168a030686196c32e86910c7e19049c892eb1a0e37640258023114622ac446833f128e0f7c4e78dd30a7602cc24486449b1b18fc3208d8c9b47280c35b8353047d280e34b869914062f6a6c2c36f262535661bd83851c0e05041954cdb806a114c49e891102820caca7c936494071a5c34c86b71ab2145c501853b1b0a08fa501c6b7047e368c34b86991ab2145c3ef8cdb10de) (ReplayFast.packedGroup 6 0x1a6470892610d952ade55b854d155d54562b59514ac671e34a71521d9e72487478e562587c20cfab10c5db0bba34c2b0dc6270af61672b0cc8a3010117d62ee85f4ac1f21d43c687eaac1b1b2c93082aeac170b94b00c01b00420272afdc7b9032e4c6229ec0190a7957de2e88b06abe30eb45f455ef9616174c65355eb845e03caac4c03f2b1157662eb9402aa8b006caa255d1874e0ebc5f555c38bb22c02adec2430b4d56c67ee8f59069a3e2aad7cbeb17f20e9c56f55ad848603daad5c14f032156a625284b123914d2e9a58080ab2b1f84904558d90224f12ac4c23d03220094079558382b2161a071c7b90fdd037e071800301bd55c60179570ab034f34949557b897e0184b0c55758aae3282ab8c0812abb4b744e255598bde1fbaaa8c0b901e9551eae18172aa8b008404c5543a3ca47fc2808fdeaa7b055c19e553787e2533c10280f896df00bc258804f1c222dbc0405527850a0912a8bcbf7188e1c64631550f806a53f63b592e693571a6425486cb134626ac920894524c61142a79c9110659539e9a08528a9c31dac0a0832ca987589c228489f9c4e227c708549986b20fbaa41c1410a0950a601082e4a7ef356449e53e78cd6199c1c295f500460d029ecc67d2b794f2e21f93ca91fb0bc447e530986a64c229d3c5d72b1927e634089f8a74719ecad74e078bb6381a19cc035067115c6019857080fb0b0403e53a18cf257ba9abc3552b614cde33f95f6a62b00acb0052978cf24a5a988c27b2a1d4b5613192d493ef0d344fb49f5869a27d255ac6811569373e2b28dce9acf09ec6b34b498c2e2d22983c033067111b633e846ca5d71a64b1252e18062582a95bc6792b514ab634095d0a55319e4ac1529f85da551a93cc6352851499e31993e693c321f44f042d585de0b52925c2c52be149262009516a46718bc9fb49d38876274a4e7c43b139d489601d9246a43f221498a51ed8c7a48ca6f3c0571bcd389e33e8e26a307010c28f93e09e53155c62042d581521bcc16a4e838d065512740c5f709dd39ee27181150a8539d63e894989ce71a9435388729cdb1aacb0d4e638d0e55626f0c62b1bc1394e3dc837e9bc315ec3054ab589fe1132550cab51542155c68d4a9f9bc22a7a305c1ff0c152ad62b285511569381e03d83a329d537d66fa84ab093e47126facf2709263c726f4c6f909e137862b285630aa22ada6efc6ad0915375603282749553156c2b285511551374e2b285630ab62aba6e7c5610ace344a6bcc285021a09d26b8cd791b9e35c424e8f209b9f373c6bcc4ab1af1373e6b88f169b8b0ee415c4db5892612a48f64d8d8d320ab26bcc4b7093e471a6b8c4a909263ca26b7c781067d35ae320811104e9359e30b864c9a831f54abd85dd16a928062e88a009a4f1d0433a4d2381720b9a67cc8810ff9327e0f883f910fa09ec30b864d131a26244c589d71252235c3f889a5069a088a5eec63d29052f5e14280ef03d92f06143843896c31ea44014b4983e62d225a5c27b04452d2613d8224940321f4a71456f89f214c469d45359cce59d46ff45058ed60caa244c63d17861884697446d892e4eb2191c443087a099c136863d0c821adc236858f064612246d38e6901fe00c40b18595048e39cc10c85351402141472f967509d637dc0518e7705220bbc28d80e1179e2f2c2b788ac8a0b17942828bce8a6b1adc07f8e7304321adc29a448988da163c32184890b2a39aa244c46d0b36110c23685ab0b2a1adc11f844308da0c8c2508643169618fc133826d1b56091c24482171c6a3774138863f04ce07946c581c908ae2d225a5c63f04ce09b432085950b36091c5b08b4b0a9a2f5a5b0c63f0c8234dc43888650aaa1d846a14b4b9b5618fc32080d70a9a327a556ca01145b18fc31e861f0c2e3502500c63f0c7a2f343098bdc8913115c5e0432388da163c221859509120c8a4ccc61516b91226244887110ca18fc32086b70ec2190c7358e611cfa1d5c29885ab1aa90c8e23685951ce6122472f858f1cd2179422184671332122472f84570645266631e86410a6213dc69c446d8d6e11b411f47f7a5a2397a3bbc9630aed11ce2d5953888db11b4b2584728cbb15546434473888611cc2368aad145a19f43bb813b0b6619723bbc99926c919760a181411c1117c61dd81e68b6718fc31e84d78eee161a239c46d155a110c516867d006a114c49f924f08e6135c19286c90d960ebc6838e2289af11cc3ab8e7688e7174c5568443145a19f401a8453127e493c49e9265064a11cc2ee8e0688db058c23684d70c22167c31f863d0eee161c00e85b31b12071c32e8e228b6718f43bb863f0b0e00740e581c90cba35f226bc46d09ae162c73981c91b15135e236816304ce09c40f2844308ce1adc2648aad145a19f401a8453127e493c49e926509ae36240e387e51c45135e233832510de53f42e986c90aaa11ca236c16304ce09c40f2844308ce1adc2648aad145a19f401a8453128e22ac462893d00ae219431f886f0c7a19045a48b4b168e28042368b611a46135c09d8143028239a470494e70ef220143d495ea89af11b421e816d0206223413d81f309ae16cc67c8d888b6716cc2d58d6f0fee17c2691c16304ce09c40f28641168e00d422989471156162c6c58cf98aae01fa5b0c1630c7e18f430886170b3e05b43bb813b0b0d))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c16090aa845308a4627579d8aaa2fcabcdc55518815e6628984f91f8d4c9e4de932705a942167799085058a457abcbcc350aaa30eabcac07b03a95e4eb818b4c9d2b3a5424b8e9eae9f5d3c68957918fbe53f2abec0b32af95e3e5d0978d8aaa2e6abc5c1c706fa2b92bc4c28d083e4d32bc3c68326c9310e62185d315d55e1601794fcaf071abc15d52d78d5e4b5abc0c02f25cd5dfe8be84cc96df0b145b7577d8ed21dac773577b801a01fabbcc50b2e3d5dde0069364aeeb1da43cb57738a9a30d2af1cc331876153c61a479f90d2218c42595e30f3e4ddabb8cc3d0ba230dab8cc5d92e315bfe4348863083e5bfabb7c74125164562bb6c55318815dae8449185058a3beabb4c54d1a395cfeb9f8d14aecf30f42ee8ae8aecb17642ed8af4aec7410c2558eb8ae935d2476884a91db55d2625b9748aec35d8478884a91e095d8625b84ab23355d7e33c868123a903ee29f80faaebb48d40f5563f938a00bcb1f575b806a4b9aa1fc6f305de02a4a1f80dcaeb31d5c68957579f4213ec8bd441988320fc28b2c4a9093a4592b7ac3a72de95d5664d85dd16055d4e497890d286d5d461679436969707cc30b8b4aae9f1554687574d8b96539217fc2cf05fd5d2e24c8fc4ae9312ac87549bb93761d6aba3c1c920315d163d18800ae872c2c2ed8c8eade3137c2a1534fa6fe5bc49a7574184c609bc09c573f8bba2d12ae1c5dd2b855cf60af85a2ae77202c0f9861b0be55ce6a57863aae4f5c9cb4f56998d5a5a62729ce5304ae0f62b9bc629109153be92894eeae6b0164157569583325a54a715733831a5b8a939c8750bba49cab98c3ad0bba59da916d22d2861248648689208447101c1115697ad2e009ab97d4bf15522a72b88c32f2e220fba04cc037013114ee313853aadbb21b4b6e8d26957f06e455f572d82aa167272cc76b1cb15c0e2b19702a8c31884a30569790e2055cb4b568fa31a3e7c28c916aaccb09fcb47558d884e56325b4d6650bba17445b4572b8d5a123ab94c5012089456608885428adf456c2b79158a76f4edc32657278abe155469e57258afe1722793d725096e127479357259e72127c8f44cf78f6e1ee467b5723ae4612b425c8f04ae47466c2578f10ae4339d4a7247f18d5a121a3a5c6670e95112622487f0ae1f1de4b874cb78bb2174465b474b8cd21d2ab8fc6812ae14c3e3bc930e9e5302dc05a827494c73ca4531854d14c15c76032848aae371bec17257198b9e315ab8bc0c104e93586b8b8d610b9e34c2b8bc5d90ba23492b8ac5d103425aaab89c31f13495c461348394ae1f5b4c2d1570d836a5b4c1cc570b89623a6ab84c01b05c95c1e43a85dd0c3a1932916d22d2a515636ac68d668447202c30d81f30445334630e861519a123463c6887d11a15aae30b81f325194c4631096ab26215c1637d82e2ab171edc0cc958b0fdd5c0e2aa8b46ae03010405056db8c565b6ab7fc7af10954ede3db93b6adfb577c26155138546544ab7dc52919315be635286e2adef1594b644223844627b64f6933eadeb065c3dc96beab97572c20656f3872a0e4c0d882baade30814172567790f205a43109676addf15f42e456df90ea5b7ab76c26924f95b7e13d96deadd7115c2d356e98b02137c30356e79152245ab72c03f03215b8e31a824cadc321a4431884aadbf101cb6f567784ee19344c6898b119a235cb3b81d2adbf18843c688d191a21932b6ec47b2d99349e3a28d26adb7160430556d983fa53fab6bd18722d214647cd549986ce5262b6ac1871529112622484450b895b4e22487830ce927fe4ff8674ada308c407c4ca78bb2173c65356cf8d821b1c5fb48578f06168a3f8d2390b951fb63f888570fd95b362be85c4ad97058ca2e56c994e6154453748d1931a262c4eb89a10fd6216499f437f91a20dfa703c1971c0d15ce2b994eaad8f202c0f9883b13da088a9ead3d512455b1649588e287af20341eb435f80de0d7aa30d4612a5156860778b82a397035cad04db59b6a478c24e91caad8721d430e85dd04fe4f4442c9500ad8318e44274a838a9a2a0ab5fd58b0fd532f62ab856119795af60698b96ad770094011811ca92b065ca4a56b9836a0e624f3c2a313cd5ade0f888c69e53158479456b584ee21d431085dd2d675184b1756b183be1332b57c86310da1ff2b56c5670aaa29cab55d2c10c995aa643e8c60a927174c62b47bf88521efca4995129ad70a146b556a78ae60752b52c0d70c3e5a82b51c1971ca55a8613d93e387fa4f8ab4fcd5b0a9a353ab4ec7b70b7d59e60cb81d2a66359e4464521da6624872ad0c169044d4d2e028934b2b415a6e3dc83a70fdd5a6623d874aad2f056c13a5695a5060752910d2211f423e4c27f8f96ad271844292569189fe1152b47c5dd10fa075494187eaad1706d41cb51eb9e86478424c91eaac3f1a84b0f527fa4fe544ab44c5df13cd5a062ee95eeacf324741c0562582b65892128c1f328fe248a114c54d188d089e11382510451217642e9310abc721a443195e2acef095c1115671ac8201ac3a48ddeaccf4ceca33d467089959965ba85d31ac1596666c85571525595e533855514c557ae05b95eaacab49441cc565386ce4a12b28c7130e2a345ab23c62d1091590e2e98d2487e708241f9564180d60aeab1fd2dd010d58e63898715189558d60279570a4c3) (q (ReplayFast.packedGroup 6 0x4e749d141bd8d320df416186cd1346490448882af001a0caa067cdcb000e08fc0678d8b00764a141a18e7d26020a6c33c8e490d1a616401a8d5f1cfe250cc29899f0f2e4e8c4188e252ca638d2067cdcb047e00b40de8e6b000e4c04724843b30b219f4713893d128e24fc93288ab249e033c2ac89fd0886028c147888c819f4c0472480cf1b9608fc01681bd000e395c1628a19088619a494c85331cc127f66e5800726023924c2c8e27127e493c4a388ab127a4904932867d019e010411f802d037a365472b826704da55c42ac8083023e110cc0c80f31c4a10b412440cfa60236ac093826700de09cc09c826d1b963654123823f005a06f473580071cae18fc3208e490876616433e8e272ae224f44a382c5116e37946fc9391098e27f452a80cf1119372e34493011c9261648be8dab006648946c5812730ae251c46288b71bf2491c14c80450686372c7358e0d019e05cac2bd3011c9245f4c2b8daab0b31434c2c8daab0bf01149234e579cae4c04724585d852202a44464e0d868610ec735985d1cfe1a0cc299293127a251c4a18911118a267c0b881730f2a085c71a835d06ce383471283a70a096176735834306c60dd47068e350526085c0b988bb111a06f49128d8ab0b71e54ae7871eb0b318f432084f309ea4b447304df981ba561c0558df92cea39824acc9590b39615e4e98e7ca8d751ac4e241bd8c7e1904027805103794a6627a85311abe4a644c94e578c8212a424984ab000e395cabd8d8ab0ab10249554e6b8286050473558538ed61da4735ce0d2cde39aab59c8792d65394e3b4857892372bcc5c5816918290d5e1d08321101a1e34729891b06ad394e48e89291ca56146ae6811b3015613e310827b27a16136216884ab09725f44b8534587864d12c20c7a50f3619d23a3c74710e54f9613d93e4890f1aa42434207840e6102c24c57b0c1151fea3f883ab08f0ef45e058458412208c1f75843878e0a2c21c55638d52558a242c745090a151abf6c86310c25fb2c20c203004d60fe1e281e8adf31cf4b7c583d8b8e1714137886d0a8d60ee14281ec8b9b15042a1886d04de1732a39c5410a8621a4a39481b9036207c33a58398e7a49b2c1bc1110a8d14fe436853f0b9960d6030981eb0671a9c3e48674b0630c14ae6582f808203ca4afc95f129960b61a993a2b057195c38d495592ba2552c14c8870ec1609e44397f0b04b018425e809cb04702ec07a582185f60c72c0fc03b0139607605a80bb24d9606e34886e282ab055401358198d3212dc92583a70d99605e3b8832a89bb1bc426e5815805602026b9c699009e24f46b9924129595cbe418867f0e3952fe01d805f0135343eb9794bf0aae343a174d70505d249b2c09c7c710e5004613e8075002160462ef969aac070314b01580b80d6602ac07c42310a1603687090eb094a3b42b5ec0d52d79602e35a848ab01301ec03c8a3ab00f1f342e554ab87ce52aac02c66f0cd21b92c01c781067560065c18075159d13f6832904509fa41423bdc77f0ef621cabffc6ab05792a765a28a9d00ea30ca3bac95f12811dce3ba877310e55ff613c840901a20892b74c81b2dd158563b5814d0a0a58542bb57fb8dbe1d82181c1090605388e71182748f871f0c3e08674aff3119ca6357f7853249ec34697f0afeb22241e197eaafe71edc2eb87eea81f0efca0757f18f8a1ff2bf7c7c52fdb11ec95d826f0a8d5a760cc85d72d395fae20e8bc0afd31b5c36e8812afcf11eca6357e58ca250f406f40878b8601a42464085810e0004042498586ea59ca312c9850c495f8e341888f0ed6597abf0c417299d198e28c866283130624078824cafbf1ac443944d78b4e135c2cf57dd8352078a032c541091a019493657db80c2026abecc2790812034412856898d8e5a22bebc41d07822f02beac63710a15f4e434885f0ec15f4636a86db102559560da8e75251e5734b2a57cf8c6e5f363d78850af871e8467c56ef8db21b4c40941758646001a0b7c175000a05ba222c4452f8545968b2916b092645ca2b8c67d0ae101f6016807ca6af19fc9ab533780624cda20cc81908315b6e3e496eea61f0d8c98756a3874e5a8ab66c7c92d993a0e0178e82ad17206cb6d56418fa25a2aae6c6b52c8152ee20d94baa453111491453298c564ca2ad9c2932b99540643a9500a91f0bb4ad95489a91e52229ded48f277959c637582e68d5f1abcb385771830e169ab8cd7192ee15a066958617178957de28984f91f2d57beaf796812bed5f0e3568674af7b5f0c6a74fcb9f96142cbde57cbaf96142c2898f92af9745b42868fa0af9321f432657c78e365f16961844caf8717745ac57c1803a008c04e46a58d4a1a1c37157bf8a424f82bdec4f90a263edabddcc930aaa32627e5cfcb09f614348e84fcb9f8213d47e557b99876157c619570dae1a4a3abdbc5630ab6154469d57b5a36212a48cb57b383b609d2bd8c47b1ce95ebe24984a923415eb602f9782930b26144a057ab8186180c105579daf3a2fdabd4cb8518520ff45f8539f8d0600d49cf8798845308a4bcdc55f2f355d9ebb29766af4f2b7c2ee8bf8af4b22dc4dc8650af471abc15c48fd842e23f2a49d49315ea174457754938bba524abd0c6890dc5197632e8c8c9d7f3b6c1618ebe9d133a7c1618e88af3f061c0f44ec9a1563d0c1618ec8a157) (ReplayFast.packedGroup 6 0x186cb63550184fe54029dec62727795dbebb79836adef1244b7b5677880e59da9e5c291279549ce13b9272b25f1a0438d592d8a263e0ac95c11124d964a6319944090bb21e442e59278c36529a4abc9572af964960ff862b27e9648e0199548b2430ffcc8fc2cf21b964761318438a88b0a1ca2252bf85f64afac8dc28b269964664418760aff7221cbfd591788ae130a9f6c63927d9645630893ecb22718d40c696eab2231b7c962590f89be5202c86c7430625642e2ee88d0b2130ed4bf54259859e1cbc12c875ab17b219c4308411317a0fbac83c4132c59641643e80e2b207108497d569f9a7a1554b4f57e9803e1e8443397e919f164061f783eb0dfe2b0a407d7f3101e5a72c7fcb2b0e262cb2b22c0352c8963f62b3855f14e163ee01a81432c8b591422958f99bea63d625398f4b1ef18ec26b577daefa3bc43b88f36b1eb12d424d8f16b1e75fb496258f1b1e23c14252919ab1e3126424b8f10b1df1a0c229556b910e55aa2a4c0fd0a9143ce25890f2b1db18cc44a58eb913a235410f58e990f21932a0ec101283a5ff2c73c41317816396442841508715576017955cab031e2c3c39580aa87219c4264fcdaa863f348e985071f854f3633e846d0d2e4f32c71c87d1acd565e9da97c8932719ecacb8992a397100c8e558e1882647a2c6fc42d207163761d483af15295c1e13f9706b1b7222cbf5548d882e52329c1c40127051dde3bb89c8b1b30e6cc5d5513873a544ac6bc283048a635613481e692ef25dc22751c78966471aa6ac41d29a94a861e081e689a3134495058d38f8e2002c68c3190135633e1368872b19b1f1c1c954df87724dba91ec3cd065a48f415a529d892614c4c42929d2bd947a60fe83eaa39b124c25491e89f8f537c7e391cd0a0e3eeab55c8792d553f1e27f8fc6a62321e49884fc78a323f1ac65c6f109fe1c7ac64cf6705e2424ac63c68105de1c7c96189c4aabb557404158c590ce217c400574591025d12b9ac6a12e69630e433884a84bb0ffc12e58c18c661492c5fc19708525074a5358bd84c210e2c5dc28708424d32c4dc401313562e620f97ccb16f09a41318248b16b099418958b38e7a1502429c11b10a54b5e141817f049106c61de87c7072a0e4c13881b125ae21ca9c9c7c707264e4cb79417b83f205ec12458278dbe609ab2ec2872cb962c61df9454ad4709fc93989252d4562be14194d0b15b2f941d78adcb15717642ee8b22b153100491647758eea15a2c53c7a710056296151908aa7cb07c430f83fd01ae4f92c51c60f0c75628606184f0b13f18042d254898c4e5222c4ec5dd032e0e9ca755731880e5cc2b86c4810fa25c32c4dc8790c4248b2abad57514f162662ab8c4eae4b1f14b92589790da218c40258958ac22a4aacad59524095e664449798b12731841d68c14b1231774584588f8afe168ac46caeb0bba3122af9c8852be556f64c295bcb1170b9417086ff07dd62260628528b10f1ac43e2848eb10b14340198450b107178cae951fba3f6620c7ed587b8a1661eac41d1fb0a163efac40c48f0cde13c2c3fc65f065961f6be28650b0f713e48e758798bee18eac3bc63b0bee168ac3ac03508a161ce2ee8af2950732f454149ab8cfa26aac38c03330df19f434c94c29a130f3468482d6b0db4a949c8586b8aae2d8ab53c5d703325a9cb4e45738ba20ebc0cc85732d395cae39e972aafe31f142e452f9b0825fc241bc83725f21d6a1a3c1a90e4106f63b5834703794ea69d4816eb0d361a4c358a5b00f628e2c35c07900ee2b7ac34cbef14de01d458056b98fa25ae24f2c4b113ca389ac33c47b306d5f7614597dcb08f4644c238fa2aa170feca4ec321293a542ca45586586de0d8c9525567809e559ab5ec01b248d4b9634492e4aacf0b04ab35609ad7a29ba3c7c6d90f851c16062870105c900562d58697087a1f7c3b49609002a003423c894f24ca252c4cf89a311d21c143c756098ed21a5c33f85ab0fbe15dc4b28963249e2724b04540f8f8e503aac7c1972b1e5a8a41fc4070f1a20fa922c2ed0e46491415a586383e2100411242518c360942c21c889308553bea7792a4ad83221421096c085d30b8408a82e8b0c312c4ab842ab92220a3c3b5814111ce22341558504ab8b5714447567f8ce219ac372543b8c7e50eaa60d4c111a9553e3c0834087ab07c41ea46098b4e3a042d145838ed2050caa742038406160c304567b86160aea0aac03902a9234e214819711a5242eb3f967a9207240c485571590fa5c52c2cc2c1058a1fbac2bc81925f50be606b871905f1614e23d9158ab3719f4258959aa8530ae415b866f2851611e17790ccb033470417790de86af0fec1ab58179112611ac07c639301d5c5e17080bd2e2d52a6a548380af330ef43e38804ad130a8cb445299a5323f7c2858fc298235e6454a83af18215e661d483ad189151a60a69816a533143428991e4a3f7143428991e0a3eb21b4bd683969cff466c24e91929cfb1434019845128d2036a730c4a90a1a3982735c6810cfa1a0c9084e618336037a72bc5130a163eea724c4fb23f538d6bcc8fd509f647d2658ccb1195a1c646b44e258cde19a43704e0d9cea5734b204df986620e426f2c6870d5212ec3724dcba88e09126d5c0490d1e1192448c8910559362e018821701c127f634c86ca8ab31bcc3914533889a))) (q (ReplayFast.packedGroup 6 0x122493c829e92b31a144ac59778936127c6c44bdb8c862f6a0c8c03903212566308866b0d0e2562cbac6ab0dc565ce9728d94ac0f0c94b035971862a5022cb7d5e909e165b624d8e40b2d718fc3208486a75300d49d45881830a115c308863f0c7a190426684d700c20094c405915806a05cc981844eafc716ac40356c5b22a0612244c4890c2e18545e45683824e51aa68dc6412cb126a668d85311351346e31e86411a36190c72f4d298bb217446944e6f8ed66562709c63f0c7a384cb1d8e6eacd71e5c32f92f0aca718442d0564f869a5f8aadacd81039238caa5ac68d0ef254cc19e53f58d821b145c6531f8cfa00d496352d19af6389c7024e63803a491a6e3d293006a11c26a4cd4925ca371c34481850c224c4c731829e9a9336546a48dc786de371a731c0410a59371e3088d4ba602169a6a4d313030a184431e864105320a5c98594b499ab388c6c481c71b8d2ab60e481cb1af9225600381750c9335cc71344f786e64b8c3448d94830b13dc308886b10ca18f40c28cd51a922ab473192d12d0622545e78169109209fc3c287a11a9619241d693a6912b13dc66a889532d6185c5164109884e0424b62942ca5a333546a486112c9d398eb358ad09cbf397c2f28e6899ab18441368cd51a7f0634b2e4cd58c22335269cc04f08853356133826d24f64c2c6ca8246830b0614308826d03024fd444a861110e209c4432863f04ce18f40f281332b76135c731876099a3312c30a8c44992f008404d4185830a2254cb584f7145b0c6c2ab8a56830b18f427b8617192e08345168cd50c2221ac138826710de593496896831a96100c2e8818503ca38ccb2981e6830b061414b4895ab6a33440b184f70c2221ac432863f0c7a1904cb6931f10fe155469b8d3916a6185413f8d3f084262ec426889507361e149d38d3ca63f65b4668816309ee184443588650c7e18f4320931f1a862d6421098bb04fe213444a839b0f0a5a7c32493a6b2db0604668499993322d5aadac4f70c7a56d2668c4f70c22099c136863d19a2091cadad96d32d54b461e3951a9a9313dc31e8cd517aa18545e74cd18c2235249688cd11a9b0d0c9854cd199a218f427b8cd50c2209b46a686152cba2f3a6a6c26d2cba2f5266ac6170c423532668c4f70c7a334466a52d190d6219442485b3320656d26a4c63d0c824b44308886b10ca3524732997132dd3526cb984f70c7a19042f28d490aaa34e2cb9ce6f32de21ac432861132e3213c4c28848ad0713dc31e9682b2df13dc31e8641263e65bc38985551a7d65be64b8615193965b62aa8bd10c2e3522cb5c4f70c7a190469c8617179525664ac85a6b2d309c4133864102c607240f2890ab13f013c02884428a231da43b58e452cde381227bc5110a1e13dc73245118c7a1904968850f0a2236bab88c5fd313d4ef643688630e8a1d0498ec7a710011e3e0ff93bd08c61e3a4f4c3b5317a5c441ca885f32391d4e43c931d13d2278c4eb89970ea61fa2cb3c3c32f115ece00d80210182025c0f097b2b2cb00dca3147a78f4e1e7433a596391161deacb0d5cd1ce9346668c86df16bf5a1c5b285d116bd5a1e2e996869a3334642e98b46b2bf18ccabf595d8ed619fc41886f30f2e272492f89111a11656e08a8119296565663418515105e5a1422a4a1b8d0a1fe450d55c98a4256b2157d5c9055d0c06180885b285951f6a88947d30c5655e2bd848cac8f205cb2359558f8a2002c93c1f3324d654e2bd85c6aea70b3cba99510a79f48d40f2462f8c5e07fc9e74dd580d23752ca8c6dd0dae19d2becc61b2fb15936442964cb29f519412353cf850a4f3a9c6c4ef0dfa213a8f6c28326b60912318c287110a10840ff91ed0c624e32ca6c119004d51561db9454b29718cc42856ed850609a412280e501d648d2a93c0ef2a4d52be2bd94af0c525bb2ca4d5cd0a8a602a9fdc4bb08c925f6405847908ea1a6c298899d12fa4feaca3c001001a05c24a8c95108ed15e60a18578b28b3cec25591d6b287205c4255941901618544cb898931d1571e34187952eb627442ae95c6afbf0d649f3829e8da3039c09c46cf8da2193c367561f8d5a5f7a935d26b2c3d64fe202933e8f1f18d40ff93bd09be03c4293401f803e1e3a97cc01f25f1055600f8154b083007cc20481b803e206ac19c01f3065081e00f82069b97007c6e552cd803e4b32a23c01f288d5bbe00f96ee8f87007c3e15425803e5092be8c01f2fa15d7600f975cad2f007cb4b479f803e1e7ab6ec01f2db9349e00f8d26aa33007ca8c5505803e54129d9c01f276552ce00f94b2a93f007ca4f5339803e4ce296ac01f25a9519600f9464a653007c9945377803e4dda409c01f102548de00f9236a46b007c91a5239803e48e2013c01f004d19d600f8674b27b16dc54a477f8efe17e42c3593b8a0e146484d5427a84e1b22c9cc4df325564de3e287a9100164464439910a78b1edc9e29272b26b12a4c425737ae6e245ac99c68113e564c630185a4ae6f25842b4570f82821dacad949e185462782b15c6df0f8a58aaa30c27b28c14c46335970e8c3309ec98844d18c32134294ec681253906c644481b09ae70b046b94d0f902e5cda554caa91a1d5f761dd97dca68b22249a24df9835a37e2b74c6272dd119b600f866cabf710a4afd453b8a76169aa30c87928c15c3e338970ead8f) (q (ReplayFast.packedGroup 6 0x8fc1a980070686078c9898e4f250a06146c741e3873621bc11f8345000e0d0c02b80cf10ca099c40284390b2a211c942930f1af638140c2cd73139d04ee177866280af0d946ca81e303720d940038d49030a184411f829d039604ecb29966f0b4e39e466a96eb1c16118c1a981410ed660b44e4891106560df44bf805682770a741b28007047e078c0e5818509e6184431f863d0bca391c26b93a3263e00d409d8345128e23140b9821b17b638ca2f2c365047e078c14e81cb1a923354432886f100a09c40ba82a1072e001c0c284572cd2370424e85e5073e0eb467645e58c7a179454a8d2d0f5e53c22f2cd4910de09c41b2817505420e5c0f1886504ce0e9c66285b386ea10e214ec365047e184431f863d0b66169c26b801d02761a3414e8d4910de09c41b2817505420e5c0c284f3000e16cc70c931f128e231401a8e17043605cc1a18349296a38022d9c18508ae078c0dc83651a9209cc13888650c7e099c136886f100a11a6a728e2283c717941b28d49030a09c41338d391b2a11a46c181e308ae0d946a488650c7e21bc40294e51b1111a61b2823f1b2a34e46a481850c2209c4133826d10de22540ba82a1072e26a406482190062091c2d988bb248211a45158ad33102149a569c36502ea001c6a48e19058600ec720973506fa4cf47024a2b86ca22540ba80071a9234e46ca823f13520864308826d04ce032412384691c320b0c437827105420e5c01885b3117649045158e091c82397c702446986ca35240c2827110ca18fc133886f0c82115cb34880503ce53945678ad515a611a472a49a9912a0d946ca80071a92061413888650c7e099c437922708ae59a42c7880503ce53946d38e550a3e12744d45227912a1a3469c8a191b3d22561b2823f1b2a34e40038d490c2209c443793011c321694727966f06a60e54702876b305a2724488948306fa225269ccd39006a0d9411f4d399a720d94003867d030a13cc9638947118a112c2f28d490c2209c44378d95047e489c02b81750b4a4b44b378d7b072a4e22913c3651b2a112c30882a1244e169a968cd49028205c41a2834d1c55489e6a4886f04e20e5c1b2823f000e19f40c284f3258e251c46285e50b66086410d8e09244e05049cd8171092e0d146be8a2b1c35489e70189851b2d38266a4886f04e20e5c1b194b49acb0cf400e933c8b6705b40b7813b0282050c1a185b3244e382269cc365000e19f40c284f3258e24fc927844b0922365469c92d12736359497593a38c22167cb378e0a9acb1a342f28d491afa3594700539b86ca08fc003867d030a13cc9638947118a35240a0936502da0d141a482191c2e26146cc52d1830a1844b754e69869a4e6a72fc37d2e6934e61b28d95030a18440ba96ea912b4e2402b45e586ca08fc1b28d4910ca21bc2f288051cbd17960b185e5112a59bc1b280071a92061424884571a723864700867d028259149b2821904360d346cc8e17130a38aa69cc18508ae12440b185e5112a59bc016806f06ca001c27984d5114e22ac943894725a205041a2817089ab0b1c016808309aa34e272fc1630bca2254b37826704e201bc6a481e3005a0d9400382730c7e09b4a728e0b1c4605041a2817127b2230c72389d10b1e39e43b593a2912b099c138806f1a92078c1b2818509e6219431f886f2ca6387c44a8e4508ae2014a728e688bcb099c138806f1a92058c0f18365000e2194437856b2ca605d4162965b0bca397cab988052cd955ce1b2800702c635242b5965302ea0b140c284f30922115cab995211c3155ce1b2800702c6099c138806f1a92078c2b5965302ea013c01682c50922020c451828f02861104446818508ae596c2f28e5f2cea13cc44a8df3015255cc6cf566d84ce09c40378d4903c60d94003887110ca18fcb3694e51caa129473b87610eae2d3272fc3651a92061427988650c7e21bc70e88951c86115c40294e51cbd596e6a4827104ce058c0f1863d15e155ce346861104ce09b431e8041130a0924b2d829e9ba338acab98dd0aa6b4a4c49e8911028254d2ab9c1c71b1d54d63b594830d064a4c6e38943074e54d293cd279006a00bc6bb52799b7e00b46c14bdb830a18444c2852c891318fc320848888e300d4238893a92b3258c239436586ca45f4b6244898d52123a1b2cd4904e609c4133826d32d649e47118e1b093621bc6a4863f04da09cc138826724f2388c1b281e729ca546c308997909110d966a4996b24f2386c136827304e2099c7118bdb1bae21bc1cb886531a22564400859306ca387c70092e38b565f8cab9953892b3352493c826d04e609c41338e2312b218fca72818725c563466a4996b24f2386c136827304e2099c24d8e22a4f36344cbb996b1a921844138863f04ce09b443781e729ca546ccbd81cb1b8207346bb809f0266091c93c597b90de352431f997704ce09c40f394e52a361844136863d15ae65e68be8246b2ef6344cbb8d4904ce09c40f389590c2209b431e917d048e2b5c5018cd4b2ef352413388650872107c93d58d19a9225646d6c86504ce36b49715279893612226e0ce550396370266ac27304e2099c1368cd497b71aac4ac86e3054249e4c68997717b563466a4861104e218fc437863d00be4d4ca04839531a258ec01e80390b3d49e64ac937d10de352443288010f52546c0c2826704da) (ReplayFast.packedGroup 6 0x33c31f85ab12b22dac2cb8aad1b7116de437839910ca179419d88010c7e198c136827304e2099c7118d7d08d212440f18057019e190451785b7000e225470d89590b2e115c6dc957f32d2153468c495984da09cc13882671c46387c7158e190b4600bcc778361127a2564700489589120064923446984e609c4432863f04ce09b4437880108d121ae33f8e4c86770cec33185e5073221ac3448895135236b466a49a9912a21bc1cc88650676198c0f1827104ce26a41cb8de3058210e45728ae306ba0df470549a987321794331833b10d61a24437886510024df431f86412722225413982671432369c09c84c51cee049c28984571485225644a83990bca198c19d886b0d1221bc43288010c7e19043f194e529260b046f58a19272236c42628e8508ae144cabf48958cc621bc1cc88650bca200419d81e3152a373444a886b0d122864331886f073221942f288010c822d9413982670272155c5264895839a3352435c86f10ca2004003823f058e28bc0e38af48677198c2f2839910ca18fc437886b000e1ffc6c4833b29ca524c34782c30992119c221486b8d120cee2f28d8f0cc60e640f188650c7e099c43788011b121f8ca728a95092228644358d7b0ed610e41b9930124f20cea435cd7503c617946c787e3152a198c133826d06c20d746bb82451b02072c10b8ada8cc70e64138826703d517961cc826710ca266c21c45b383c6219413385b30bd916c61ac930a89ef1334a724399885a0e64432886f09ee14e63f287fc89ef1f9427b452386ce4c2a27bd30104e2099ccb981e50732001c438886b10ca18fc42584cd0ec2539473c8e331b12391c73b84b110621d5c6994399a60245f493d836706de65cc02b80cf10d6219431f826704da18f43208245109618ec731853b0ce614a4b31924686cb07249b2433b83c6360c9738d8e853f10ec21e8e4083c70a7c21681e28673015c2ca80ce8647015c06785951c8d0a7e14f8057019e0ce4191858b2cde3852191c33903c60a7c1a183231c2a341c6bd832b000e05d419d93131c090cee437827105420e64162989f064a078ccb9829f1b6e00b41a1867d0962273c4a3893f1156493c04186cd03721f541e44323868649ec435826d06ca0fc419c834306764c4c11f803109ee001c1918e711bfe363c727844102860a44054989f27be273a27bc34325090cee1a1928510d609b41b283f106720d0c9898007064a078c1a183231ce236c46ff8d8f1c9e110402089cf2fbe3a1449e8deb2482191c16294ad0ec60dec19d432386861a34191436586ca0ce40f199730686099c1368d4d048a0cac003823f28a6353416683430a6a36c427b92851b1d13de10b8343313e00c40558e71028611049898e4f0cfa14044e784b1127a251cc7d888d116e16c450243658672078ccb9834300ae033c138863f04ce38c46de8e3f0882050c6838d4d1b360d943fc8a1b262638b471e8e3303ca1464caf436586ca35346cd96751c5e02ac0f199731b7a0ce471f8d071b0200b43bc8343000e05d4192989f058a0a3c44d88f1295a0dec6b24365867238fc346834310d609b41f8832286730cac11f8355067235346cd43398c7a18fc0f1997306ca58ec195823f06aa38c43b48441000e19ec1928343067237c414884f711ce24f49898e2d13a638f227bc6f31c790ce6195823f06aa0d0c19c93131c590ce6195823f06aa59d471780ab0062001c33d8343067213dc9428d8089ef0cac003989f127a18f431f81e332e60d94b1d832b047e0d54718814308820d0c446828f1bce0e1418293a486cb0a7c70183551b6d078e0f1834306ca38ac27b8e1706aa36e49e4823e89ef0cac1a1829906ca078c715829f1c0213dc71488270cd2001c192863d0c7e58ec70f8769088208fc3478e190a4613cc949893d0c8e37bc1ef92a3004a0b9a291c67b064a1da4220863d0c8213a470e86f109fe4a4c49e894111ce4ae451085550e3513de334800703c6015c067823f0d1e38a470c84f7048618d40f18d991c3238a41b28e2b000e19ec192886f10ca1ffc31e863f053e3804b1d8e1f0ed2110432084e92442387498386f1128a2384513878d144913de19281e30c7a18fc14f8e012c76387c1b28e2b0ed211041a18057019e18ec2799293127a191c29c8dee86cb078c14f8e010ef20d0c4378271065605d415083971ac90c8ea99932a853f0d0c14f834924f608fa14fc1e30686015c0678365069a0a7c70b8e3f1a0e3604016927b000e05d4162804f1c6656d425c80831156251c4e785951c590a7e1b2834d063e078c1a1827304e2099c136886f085a0e54715868d0646001c71184f71bae0a7cbff44f783c60d0c9ee8d7d00ae033c2c58e1f09ee135c70d44f786861a34244829f80320a7a26bc4a325c50c8e0f18057019e0d34715858b1c3e09cc138826704da0c8c27b8e1b09ae388a27bc1e3130a3664018868d06461adc0f18057019e211c0b1834304e609c4432863f04ce09b4437864103ce388c40287b30b2a53943388e1909225a34247867d08a635f4556804b128e0b14ac944d789424b8a26aca470ba229321b2c1e306ca13dc291446d8032521a1b2c1e31c2e36f4972823e83c7078c195c34324f50a7600c82ba83c70d0c0038d95047e0d4c0f1817508864c4c727849708da251c45592850736374426a8d8e83c7)))) (q (q (ReplayFast.packedGroup 6 0xc941db83991d0a341c71443b7867636646838db0864b0cec29a8d071bdd05d61398663099e099c01a8007089e357c4a092b90cfa05d41928e851b6214d41ccc75725790c96003817504e6198cb3a8267006a113c6af8941257219f41dc82a187320a8436187df1cee37dc95e8da68543099c01a8007089e357c49f924f0cfa0c941db81e30d92571c3ab876b1c2509ce1338035000e113c6af893f249e19f419283b704e639943ab86c9088605d41504443876e001c133867d064a00d42278d5f127e493c1398e650eae1b241dc833b0586387468382a19446399a139c267006a001c2278d5f127a49a4932832507720edc0f182730eae1b0c1508e510a6205d423b8e850016571c32f84da854321c44328761000e099c225833b10de19042218e5b05865a3471486671a0e28643fe85292d3d09ce43888650ec2099c01a8007089e357c49f924f0cfa0c941dc83b708960cec037863f0d9211bc22182c304e60a842448511143214a42b98d428a23001c221828f076e099c33e8325006a113c6af893f249e1b244a092b908760cec333868d2d1a396c72e86f12b021c6a244c26708960cec5ac85290aae04cc52542a1876e099c225833b054214a468980950aae2aba150c33b03c6286409986671a365a341e08e1a84e7001c22182a1076e099c33e8325006a113c6af893f249e1b2419d803b10e221943b0895d0772112c03781e304e618fc3208d3b0ad233646aa8529023e15cc18e8b6306265f5c050446f90e221943b08267006a001c2278d5f128e231449e9265064a0edc225833b03c6190472885311bce11dc69d99470eda14a2227c2670a1613d473282670a1a142c3318dae87730edc13380350772113c003846b8cfa114a227c3b9076e099c01a844f0c8213cc114846f0dbe11ac279833b0c7e1904a49809514c511be320977288d7099c28685e487730a7c1dc893f249e0edc1338007064a19f43658007067600ec3ab829b0d1a3a121dcc33b244a0edc49f924f08de0ee41338007064a4cec95b846a88df099c341833b2d1a01842448691000e1b2c366875708d71f7c73b43b984ce1a0c49f924f076e0a7c00383251bb21b2a1dbc267067618fc32084910926129cb188e548733099c0b1844b28b90c662b687bb0b790a7e912833a84db2ae469e85571561099e9808e4704ce190431f833b092258c4cb6426784da219431f886f053e099ca7283991001099e14f826d1c9e078c31f82670fc6386418c83b70ba2332218cc26d1c9e099c3f18e1906761f7c003829f03be168c31e863f0faa59fc2c3801d0046026cb8c86e727b6376c18c85d1196e0a8c674426784da078c138886504ce21bc1dc88012daa079a1dcc1e307820dae1e38a9486730f0c400429f84da393c288833b03c62194437864106721f5440087fd2ad655ec14f8e410c960dac1dc85550a9a14c472196750cc637cc7268d9f05de19fc379985a8773190419d886504da21bc3fe957b1c8220043ea8e4f0a22078c23583b927b6376c559894f133e21ac3ca446b83c618fc3208b270ba6335a1b5c33b03c619041e2809508d6346c2b38a8c86730cec0f1827104ce190419c957b053e3904325836b012a11ac23785d1152a061c950446f84da393c0f1863f0c82355c66b87e307823862235c26d1c9e14446b681e300ae18fc31e85550a9a155c2988e432cea198c6f98e4d1b3e0a44177867f0de61c7c4d789b7136a497c93288e7116a267c99a869f08de11ac06f879703e225f455d436b80ae033c31f836b0a9a14c4abf8e430a4259d46cf8df31c9a0bbcaf7436b8c7e19045af433984da393c28881e30c7e1904003867b0fbe1e544e5924f2c0e0ce42aa968716c90ce61368e4f0cf61f7c28881e30f2a272c92796070e9a0cec320809515810c8e35088e684db27cc1368057019e09c4133859903cd09b619d8d0706460ce470c8057019e18fc1b585991b7e072c136800702ea0b0ca49426d867209b46cf86631c86015c067858b1c8a0cec31f86412af637ec720436b8f520ce41368d9f0cc6390c02b80cf0b16391419d81e310ca18fc43786410bda2a54402957b1c8216ac2988cd684db015c067858b0672391419d81e30c7e19042cc83231b7e26a413689590f5255ec3fc8e411c3216ac0e58b2884db26a41918057019e16642c583391c8a0cec0f18641140a55ec72085ab0b6609b41b585ed152909b66df80c90c7e099c13682451c5a085c56a85dd17bd16ce1918057019e162c19c8e450c820cec502957b1c8216ac31f89a90b3236fc70c81cb0b662daa502c32313520ce402b80cf0b3236fc0f1827110de001c0ba82a113e638641cb87e703962a5459c87af06fa4c3c70249f39a0e0cea4d4c057019e166419d827104ce341c0f34959867621944378d0710091fde093850d13e5198e02b80cf0c7a190455e45e59b4e18f432084f309ea1fda2dbc4c50d521b82234c1c90b050e661cc83c303c618fc2e98cc88733078c1e18b22867716dc1cc85e50cc60cec23484911c56015c067827304e2099c136858d2cde16246dc8e011c46386455688958d0639a22dbc399067635f433185e504e609c4432863f04ce09b443788011c46524c2db895917c6386c1628895000d2566437839910ca179419d8e1f1002078c54a826d04e609c41338e230cc635f4234849100ae) (q (ReplayFast.packedGroup 6 0x385c17882eb2195385e8b082ef2179373670b8dcd05de3752769c045030e0a5a673c299052e19a400d84ec89d313a4aa984ea996b0a7c2d14c17982e2bdc1d68c64872b0d741b3839493c3339c6198d15196a27845a2477f8efe168a74ac6a70fa5353630a8d4c9d0b220c4254e7f96ba2cf41ab8b329c0709bc13281e69bff380c6ff4e798f6a58f203bca6900ee30f26dbc0d11b6d39de38186749ce7138438140c181820b9a2bfc57f0b8d16062c0863a9ce300fc0f44e6990f61fba733c5e50bda168a5edcbdb05413996085949e92471c4c4914e5f90da218c400493b895e24ea72ec6a9300d384e15083251c25396e38198329cab651425a84a71e4539364338e4c87cb0f943314e4f81ca4b321f3c6ff07cd393638187ca9c8f58845ba85d916990fce41183f29c8b38ac2d94e438c7a03e26f3c0211bcd3906952940087cf0f9c1714e3f89c649b271ec27f321538ce7e987e11fad38c622b84c69c5f33ac1ab8d309c5b1fcc2464e2b90ce0f8c1ca4e299446315270bce171d2a12c4ba54e23883e105414b8299003659f270fd30b2e02286420b8dea9c3b3cec8eb84b1240936b614b8299003236b270dc621020d38661dc82bc9c2f3ed47df84a51d2538561c482a09c27207433a4e0b80825542704cda71d76072c79d4e05a9ee5652701d32d1d0e072c74d4de38cf6378a700c5f72c9137fe9968e8e9bf73e6c3ef8f9e9bef5ca48284df39ea63d6c27f8f54957f1c64a6d47cfa98e5922245c77b09151f2e3e787cb0ce9135655f84d4956f4b2c55b4df18dfa0a8255bc561156d37be2ca88029bd719a46914de7804a06da6f1c76b0a650f961f282749bb72b0c3348a189b4b369478384931e09369624f84ab2325367e6d281cd1b3d36e66dc8ddb237e1f8c8d84ddb8fc21f9c8da4dd9af5e39fa6ebd65f02e537568f595a91e46125c7954dd1805e19f49a54dcdb01a37348798ed29b9b125c24c8eda9b8312dc7794dbf81ae035452a4d77b1e235dc8c94dbd9fa65c2c7dd4db9a2c6457c3ef915c837b1f8433d81bc9b6f07c430c4db1a4ee3f2a6d7c0b701e536b633382bc9b4f07340e3905e9b4b3ab40e58f0c9b433c346cfc1c72061366e779974722b936661a083789b2f02dcb684d958b123c2a6c9c7a31b2322044254d8f857a511c91b82749b131dd44e24d8384d609941244d8190ce217c3ff4d7d847608c413a464f805e013c327493b839224ec96e80848c9f0204ab888a30c9e56fa4afc95f0ad135ee3ba8e269af306dc13a4d77a34212c47834d7585064962282d7370a0935be91a869e9adb19f4a614d6583c2076c31e4d5f83c2076c13a4d578cfa589cc424d558c4234ca6a4c3852ad9216602786992b4d16ee09a812d04e916e64c6898912e625ec2dc85bb10b235226a6c80b31d226344c4897312f616ec6a4c2570be534e60f9880b28fd346e409884892d348d44b44c87990e5b2268cd8ab152933a6061827499b3055c0db4c87adee155c6434271b08209c266bc0c3017e166255ec7b9157933562e785d315d13336ac3985d1159332626d833c998b222429a4cb78dfa13c2653c6f324892f8e0c3837897bf1bc421f867f0ed24b4c0ee4bdb90360a7a5e1d519004e161c0738b6b840e13940634b5f911614d2594c88910012c9e6538c8f0ba2322256ac6210c2a2f0a102c2050402009a569c03d248d2af615183a524fd2aeea8c8138957306a413a42ff8e5e0bfa556d89d094a6042517c177030619b2515c7a9307e48944014a27b06611224f4c32f082227a2512d35f0a51288e2bd86272a39248e0f988770812186c49193f9278528861ef9250943706ac0f34a058cda0c4a4f9c3050e09019e033806304e920f613592cf24461d042a340558926143434180330ed610f40a09293112a0d344a4893d128609dc973820f1222267ca41832d0f2e065c4068875107a48b44d0985d00aa238a4e5c02f0a1a5a0a4d4c67b247525f609b827492b30fa413a49538d064eb24a7c34d29052526447930331dd213640c84151099237e08d930490e7177443e969b25066272438c0c104e921be4068401309d21ae14381fd08260912432c7f9191a32143888c908ff3594468987191a65001e00399628fe7001c6ea47bb800e518a3c0c00732c91dee003961e8ee7001cbd9476d800e653a3a3c00730051b2e00395aa8d3f001cc574663800e5c5a325c0072a9d190600387468c7f001c6b7463d800e3ca22f6c0070ef5179600387728b7b001c66645b3800e604a2ccc007252915b60038d788a6b001c7394511800e4c3226dc0070f011226003922888df001ca684159800e0562227c00728c90e2e003838a8887001c9aa4423800e25221dcc00726a10ede00392e88677001c3f94325800e254a0a7c007029d054600381508543001c4394275800e09d214fc0070ef6560a139c4232f9d09c63e1880084cf5fac14c423f800e08acad540ff800e37542454057801e001406e40078676001c02b922501fd078e32b84da819f1f8c973405780ae45f4003823e80af001c19d81e300ae033c138886f0c8236442c68da51b2a4b949ee957b1b324bdc1b08da11b620e546cb93db1b260df446f9614800f0a7c00341758cbe1e5a003c3b904ce00d4003867d089e357c4a092b904e6133cb3a866302ea0b0c192878505410c96133867d0676) (ReplayFast.packedGroup 6 0x14eab86c66f26a66432b85d26515653f262868fc89f7b5c2c7de821b1ea55c2e10e8217208115c694d857085ef035c17b570988fa138433a55bd84d256f22fdc5a70bf6168a4afc75712bd2916522856730d508be11c822f04e939363d49912981721b47264b1f952a2c7c54a8c0b074e2b8ab81d5d1074631f29d5c03527555bde2a68ca0ade7055c01356ef8b86130ab6ac3a319f95b46292854731415466a8c90acad9b30445754b1f875e2c7ab64cc0f075a2ba26fbcbef191e1b0c6464df39be637dc283851920755b1651d85d3151d5ae659585d319b957a634b876b0c8d056e2d185a70c1217dcaf4415782b6055c13a45fb8bf6161ab46cdf109dd5a1e1ce8b38ad0763741cf8c22abe31b0c5ad46fd97f257c456f46f98df21bf41db8e248fff22043ff5483910a520a6f8c6f91be14b2ebdc8563188d1546bc997030aa22d8a69dd76d188d2abe9658aaf0aae34eab3ac5610abe299ab2cd7b72e9d2a36b2c85670aaa2a32b37c5b31c3159b62b18c98acd3054cb9e4a459496155452245818b02168a58fc3a5163d598e444995499a7290c2b38b589517334c2b38a8a8abb64ec7b2454b8aba152c6274db1a98e36c282dd8452c053f467e8821720b5597e33786690ce62892b2dc835043a5f92b2bcc3f184e21bc5c156558cde19a4371497fac0225fca12485790ae14ea29bc03b244a14dc04b565390ce217c3fe5651b1fa3262b22d84509e138062948e010a594fd69fa8be10d8e2e2ab1ed6573132159cb2b563b9a4e151ab18cc470ace2982300c6010bf2149ab13cbd10aaa2f2ab0fcbd10d862f4ab08d2ff0771581ec488cacabdb32645f886c3193505e633e817908a556f613182449aaf12a46ab4dd1892e37424e5c4ab1395099e4458266873319e41cc47f789561fdaa9ac34d2a69558e1a5995c847b08f4ade44a18a3257b200ac4a100294a0e2499282929300d44a446d182161b4217cc40905f104ee019813aa62319cc98845b5808a16d2940c27b25012136442884c923312fcab141af835e5c92029c91900a5507613c941cabef09dcc5f483790ee20da448c28f112114ce3418532a8d700bca3555ed8de6631aac7c4292b1d005633d8014ab8f6374c4955c3ae1a39d2730c67d1cc157062149714907f21d441f55bf8fa25952930c2c524c156d62a295cc9a7b56d42ab8d3d0bba2d4aadaca430bba2ac2977c01b25dd56aea91811c9b6313cc6d84e579cae475c2868fd4ab534b0c95e55a78a164f62acfd209228e225482f5599a32e439c8ec91d732ba44b23b9c0bd0ee556562d185a70c56161a951d2a30a51564e29484f10c4e14b264bc01b192d56460f894a6ab0f2234acc5583ab9e1c722dac3612b8216d2abdc66f00420aeaa56d601295955ce31d85fb0b4545de961871c85b345dc16c91869cff39fc5ad556d8bb601ec77d5177a2d23e6c8c391770d0200cc38f943d2bfd007e3698887003e4c72ab5cef50a323c020bbc17703cd554e19a83eaaa9f19cc37f8e95054139de9bb8e76846708ccc5185a6aa67650c105551fadde3a12a8ccfed069a4202280c5011d2e13fc75045018a3214047984cbb99760a8c676477f8efe169a688c5f90b452d5668885cf0bb62d52688cd11168951862009460a9e301141b082969e0f0ae478382b689d7030c27554db80ce0aeaa68c6db0ce9530e07280eb004d52d6c3b85a6a95b5f042274e798bba39e2a4fc8191d09521e3c297d4a907205c150547f82663bfaa33c0ef2e65322614280ef02712c1e64485cf0bb62c1aa32d72b0ec1518e78684b723615176acf92bca7f34fe478882c121294fe616382c31d8539860198e609cb7219c72d4183830605dc01353df8a16144c7d24c899602174c64453dd910e625c3b053d98d025f1438f44e78afe5b3401384e70ce94ca614293289243570cba1430385460e044908302a7a7042c08694b2a75b1d849628de8a74b6584b5c4c959606174c64a53a38cf62162697cf05058a423a56acad51792185c697539b8496093401c9446a6ab09a406392369713184c30f8b88a39b607424751c78d324ada8e2c18d1b953f2627a8fc89ccb21e49e9456d81de0a14ba093ff027215b47324a338cfa28cc36442338b4e168c11985fb0c7535e62218d788937126c8e691c5093a475224dc4a70936471a95bc67d256d4d4601e98248aff06bc2bf42418c7609042d1473f8e7e5eb29a5d19b237e448ca879034a67b3c547828ead2a1e3b82995d76105da5d22987c8612c214ace00c802125660a6a986c6670cde5c2414d5307829e05642d152e986c2168a96ec2c520e14b4627c8fc8a59f0bbc86d4859858a216202ac9c300a90a7614c82970cce0a72966cf6f05da3e4295bd4670d914a8e27885ff0a594a86061820709e139c6738975c8eeb142c3ba92f4a52b1774b1e495f9ca214c44af528389ea497637b925ca4ff1a0441797c6a4bb02cc298925d1ca134462e98d10a4f348d4013814f03cd494637f82e2a48b0bb47b9509180a2013c848523ba2da3e4c17790be9cbb539472e86e4a45b00bca8f807ea45319d43e584db2de5489e37f82a092ab14c4af689550ad147aeafb9756a1e70b846f38662986f2ba42e98c369ebf0bc41768f291d160b147af4f79a33a3c4c25891bc9e530bc41768f789e0f199cac84edba12e3c4c16291bc9c2f))) (q (ReplayFast.packedGroup 6 0x350e039917d248e37fc53082f11b360bbc99280770036335436b930100e645f43448dff14c20bc46cd82ef264a01dc1ba8a650ba619cc5128d4280e74c042ee85db031e01dc1a192f706e60d84022924705364434334879905da0bc4866807322c706348b140739d1e3e8c7c980731efd0c3e1828411086210bc1f395692e0a0c3c150838f07c953f60ab834080e701cca7e5221af7a1c4c6a94d47817203e26a1c889082220049a087c52442350c3898d46aadb366c50c82f11bfd458e56183152e01433676690c9217e433485780732f2144368ab91631de636e4bc2910c8f3353dc780916d0f3246429c8d86509ed4d9e37393011cc71a242db4dc39bfe298417882ef1b364c9466ac41105cd2bc673a85c70e4216349b385ca94cb107c03b4a619c12540a3ccd7810ed644523c9c7c50b25194e3cc86530f2524ee2d18593111217b2450d5b52721164e731853a8b17370c0b7418f831e29844509767285655b20c7ca6111425d9c03b8a6519aa063c57a87e31142524cbb38af70b1624ecab6458b95ee389434286e130661aa49b185c529b209a42b5858b0b262bc4b2e8923158924ee22b84f30e2621fc7a399132c3647945628af104f6159c204893b2d8d335653088a12ece01dc0c78a6114ca2284bb2976715ee1c4c780956d09e6115c8b69521211a1a249b74a6594c22284bb380770bba33540e681cb14ca063e0c7956d8abe6232532cc650e26299266ac5dd14c22284bb3807719aa55b40c7c7af0c66063cb754cd598ca1c4c66a556db11a1c5466a556b8c66107c4284cd59e0207240c7902698875fd45624c378aaa2bb2532c18f1d75298603b8b6100ee298466a8a652d062bba532c5db2d0630da530ca61023e55b4b18811f2ce929865328c430976298403b956b0abe4ef42a68c4eaad7311c9de979a94c3299c2af8a60988729942628c432ad6157c579556b898a174c2af8c5508f608a2621cc472ad6310a532c6dd08ae131403b8a650536286400c96b5310e5892b5ac28d03d9299651b85d314ca5a0e3e296258f522ca2ab6c11f0dae1b74b1e831d111215142708270831f063c92353bda77a60daab5c47b2f354ebe53d85dd14713c0e2ab8b649dff0c5c58b4dfb9bf63e8a68cc3172b992ce698084cc956b0c5c706445fa89e1cf423d85470afe131408a845f004d01de55a8076962b18ccb754151825a054257dc45728952ad698089bba4f613324c7c4151819216e389827f10fa188493984092d6a39944c787e110b626ea52eca5d15ea0e845724a5d875a5a0a510ca950bba2b8a450d87318c11abe184971a86a318444264079928a2ad203bc0772c4a01dc03c8be906a25dcc93d979886a32fbc56f85db2f5d01e603b807915f631c4ab694530746631472f88890b6631ba03cc07900ee5ebca299773069f2224c69407980ee5f3c583407780f201dc607834f063629721a7cc0f0ac6305203bd76d00f25d9ca29834f16465e4c1a8831b00ee159451b4351aeda0d3c59180792ece514c373835115ea2bcc360920706a6388482e4351aeda1b9ca2980792ece0d3cbc98b23075a01dcb419301052e0a6418a921d0032199c706848c869f5db4bd98079aeda01e468c8a952f5e0ebc59196db152a2c8c3638d190dce3ce4b64980880f3514cbb6834f00f25eba1a7d4532eda2284a7286af162a63741d5839d14425d1c59c928f0b12163418b83ab0dce2dd4b9186c506a20d3c8354b15a4f65ed2357d76d29ca514c4508b230d5e2d3c77f829726160a6493d80190cce0c5ca288b15308e1f7c70682bd314a2cc277fcb4f16461b9c5a686c326024c2c8c7878d2d1e5f1a357d76d1646514c45086af063632ec7819301052e4c2c93d80451bfe3bfc755956b0fbe05a468a8635178d32ee2ee93608d5f5db459194e5052e01149858dff275e32ecb9087d12c821abcc1882a10862385a65dc5dd19754ebebb68b2329ca0a5c022930b1bfe007442f8869275e5c84b2081b5254a60c431f8e2b1c2d4ebe2ee976d052e01149858dff197758845918cbb062a159c5524cbb852e006414c8667057a514465d93ae94bb159452e56db86365b6abe7c7c528a62ca2bb6d4532ed95f1e5a886331689589649086fd2f5d2c8eb1298dd169e0eac59145c7a51e48c42e285c70d661c82450d45311415f1670682b72b9a0ae40d99806af6b5ed425c84af260245aabdaceff260212b477a57b3aece5ebe0958298af5b1d5c61d56db8aca28ea03cd6db31ba0eacbc98b4f00f2293203bc3ad00ed5e4e79e83531c423ad237ec6fd31ba2c2c1d58afaadb7637418d86e707562d3c5ba86c51e725b261608315053a4292b12d6c918792886a7297671a325d1cc6e839d07562ce4b9092a5036a4a3cb2098512db628843579625085e0e2a662ccc50dc55dcebb983a9073a2bf2bb9cadf073e2faabb6d27b10055d7659b871316755d5e4458bc0ae9f5d2c07b963991122f02a8bd6392a2d5d2e14688890871228698088a1052d5d1ea7297671a323834b43d8dd07565a1aba1c56714d114de980853680ab449481b91c1233a38ec02a8fb0ae7b4a8c22157378b4617dc2d351a38a1a467202ac05523455cae9ec91472412252482f5729a6821512b92c53b02b55c6629685290bfa32dab8bc5fb04e9486ebda84a7243532f61ff8e64950332f45405715a60e) (q (ReplayFast.packedGroup 6 0x1324262458d8ce61f2470982e689931d743af8e670b4619d42e086ff0a210cce039875f30be45f4344822f063601dc1ba84c91246163421c826304ca39749f78333066228dc2ab8aec899301cc03b822f099213de3af9247003645f498086d50d5214d498694c731ea36c4b8c973e89931d7c3ae85e506c61a2433a86ff0a220c5c224d8bd2aa9106605d8cb686673c0c5264331875e0e9451e8557166908be03b87a900e6221c40188010dbe1f043e29301248e45f4c2f801b003a164cb928fcb16a906de18b82b8831f0af439082b9061608bc29e4073866206dc03b87a900e64c049c8407380ee0cc43d787a9066606dc039818f12ee10641ba8447089112261d285d91661112656b81cd039629846ff82f11d5910660c7807300ee0cc43d489770f5e0ccc0db92312602555c264801922260adc66a831510cd0cce97b8331836e063c03b88031cc61064224837926020cbc1998331091259045b488572b2a55fc38a8edb29ee29849b444898892398c20c81b7100601cc27b8e751c1a0c542e384890fc61f9c6dc94f730620bb488445c7b06216360e681cb14c23a9c1768eac89ef4c0440184f689132dd42b38a4c889310640db880300ee4c041b08e8e8833398c0db8073031e01dc20c93010b1a2b6c1bc93011006168c2d393112cd2556c2e397eb050e565431a886b03fa218442f80412a6e02e46ed83070912112256dc3790b4657ccaad458d836e063c20c80731006398c03b8045053616340c685c695af335476445c792ee171c2ee83a3176a33f438984091db5171e66a94f71db62b6c2048b788b1b200c4289789269a57942c682630b92657c2b084d48833063c03981b7100625dc731807724622b5c1bc93010992539488985c72ab62bc4855841895e34c049188dd488334d34130841895af48c40c78073036e200c4bb8e6300ee4c041b0804509920a6c0c694e52226199c2e3872115e216342bd974d19aa2b5cc5e94f726d246e2855c3052851398e0db88031cc64c048668e6300e606dc03b818f2602200c20f8977221a444c66a94f721562d3c7a184ad1e45375666a94f71baa2d3a889c5db0bba0e8c676510d836e2ce23bdc2a10ef61f4a866d64109ed398e0db880300ee4c041b9835d083e104420e8e8f0b46200c91884c929ca15fc2bd8431085e398c766c0210416019a747d2a509ed398e15e92ff1c3133563898cd4836f4c040db8e630dcd3356bae83a516f125de4bb85dd074633ea4bbcb75074a2cda433ca610ace29341d28a3c8f971f2c1c94793862a550216ec5a9046725dc2f041b780ee1ea411981b7248e0074c2f868900ee631472f8379069e2224ba588010b660c743e182dd0c950d3e444974b087262d418e423380ee1ea41a79384836f06dc980823300ed0c3e006847084670dcc1ba888910021f043c941b780ee219c923801b19aa219c380807706ba219c18798cd06ea6314923801d00320dcc98085a72fea107c208842f046655ccaaa81b7060e09d2187c30f00ed219e03b83750d120dcc98088670f862ca2433ce5f318a1c0cbfa841f29691a161ba98c506ba06c49c24641b28e01fa2f6c02f00fd01ce8668447219a19042f6886700e6063c03b834326020d8cbda8ecd0d0a1ea474790252d1e44348894685a6023b348b1955700525ed41a186850991458e33e868123194336320886700e6200c98097b5219a2d3c5a685a729ee1c5438997c6a19b190459c5085805e00d475546859246114c4a388c53062299486682f12109190603b86410d0a4c043d485b70dcd44360a084709b875d2c18e46418bda45f4491924700361a246e186e72caa1b8cc6287c305ca22243204dc38d124c046e185b6a19b409c8b08f7f842e05ba766cf9322ae0bc48b64dc38bda219c03b9247003645f449186af003a1a2498083790dae63142d196d311125d2c2d9864b05ba0c722f6c86700e6063c03b85ed26020dd41ae97b51006370c2668e8f969a1b0c5a74dc3a04a45ac8c78895222517b6433807300ee0d0c980924722fa0dd41ae801b0052370c2f68e2519a917b603b83751cbe491c1a1807310ce4c048be835d0052370c00e8019061e63344448411085e168c40085ed2aaa1f1418381b72e2d385e5ac871316b9370e91d98471b86385c2ec8895204e3fcc1778f4e9c2f1dac341953125ce274425789451e02274c7474dc3a22a42bc1778f7e9a871a143704d2d88620a8219dc6fb0dfe0cea433c0770686617c98092f706e60d8402297b5053619a46968d4322c6219a6c9d0c91d9a0b14837486780ee0dcc1a1985f26024bdc1b097b510ce01cc0c7910d0f3213341768b4f169a1b0c8644d439f3e3e8c7478f931efe1f7cbc24d2da21a0bc43cc4a659f3e3a3c1628f60857f4de418289e925660afa491ce17259a3e82433d85f0b772d8403b43e99b26219cba24335969a1c4c5a8407380ee177498080731a86298469689231b360bb417893251bfe02e40208a191bb6555c334866b060e0de469183e9066a57cc65892210a7648e42dd8275050e60ba491c07700e6350c5308d2d260217742ed837514ca32c491085a70b46189c4914d2d9006629c1ba956c924718d42b584cd178e588469a89231a59350e0398077248e45f400d8d431c4a370a6a1d247003601cc8be8dff14c20bbc99282f11b3601dc6a1965519a9) (ReplayFast.packedGroup 6 0x45c20c7cfd323620bac87f41858912028403980772602063c131818505c61c0c2c9927106ea0dcc1ae848515e62bd470285bb0e2a1b044f0418584ce047c03b80730912063c1319301066a1b4c9028f3b23ae061485346d380e61224980818f00ee098c133811f066a108c3cc85bb84ce01dc0398489031e098c98080a1083a5e2426686d888475d7c38188873192108c36987c905f612c42dd87051f8d0cd677d9185230e5b5c8b49089009e5d7cc30426780ee01cc244818f04c6028418e82fb04ce0b8c381859324e20dcc2428af30ace28da133c07326020cd403b8977110e028420f841d1672099a4f0d1d520ba481ca9a914492ef38744bb4887910e108c36984b10f9125de9028f3b23ae3f54853867d0b7603545b74887aebe108cc6486d324c2384447889450f921c544e247c99f760bc48cb46d39d360bc478645bb9ae62712211cfd305e246c21c9cdff05e2368219acefb230a5b5c8b4889f2111098e15f82e30b2649c416387c904c50afe1c9976a831f4c0424480a100e601dc50c86670256063c09681350da613343cc839304c60c54bc482bf05720aec21188652b9a107419a89e900463b341d796f12995063e0c78887014201cc98084890b75099e3cc86d8831f221c050831d00e62864095866700824c04244807707260afc131842306ba57ac20e841f085e063c952982f1c5a02ec90e8853066a0ebc133488789122ce2390c863140901a6034923919b1108e21182c71dae0bb47864423a1fe0bb48d8439388460e4c76346d998762ba461e8c3f10b62e0a369c4cd0f3230ec5748c3d2f1230fc2af885b2b4230ca2ddc799091b30ec2b38a5e891302849b34333866612241788f3b0582429a244cf0d0582424a199ce9b05823d9a198c28d027108f63a4823c814301dc0508b6106620284443807300ee1d742449301066512261718703270a0dd4c6285b28667028403b801f0da61b7c198888700e6491cc2f801906661224c7c848d0f8a200419d84c986ea1c0a244ce570dbe12242c984c9058212145744489803e19cc36c86d30dbe28945a287211bfd0cce77d916909561222198d17d0b760286039807726020ccc050833105c6164c381837506e60d749388485099a25dc6e68e41246125de9388ae9169e0b1c70287c99fa60bbc87f47998f323ce42548f1c8f3312dc25591d488470b0c1608f3887270b1c16090a48663028419993010e9a01cc03b83310726108c26485930e060b041ba8373090a2bd45748e051b7a0bbc87384b121fd108e3a693010726108c6de8e1d05e25d8418b84112aa9108e18d888b062e5facaaa89e9084608be1178ae88847171c21183a3075e33b21c9cefb230a45a42588392890b4cb46d381c705de3ff21c9d6d7072511261d38c1c87273bec84491851f3645a41629870814301dc50c866701420c6c44583172fd614f415d433186662ce2131d205058e3cea050c333167201dc0398a1902560284980831b261e098c1ae839311165fac3b092c50a7a377c7938267090a0e9c1988c1a84c7098c9958e5484c74c3c18d888b08724b141318267090a0e5c1d383af18350286020831b1c3e5d5c0504333a48e00641998073260245f472b86890ebe0c6c03b84490dca1aa429a98f9062e4c342c98703153a104420f85290a5a17f497f444980e64c048be8e5730be01dc2488489089213242c982c1009e1c0c1ba835d0f321f24433d1d71c12567a3e4c2ef21ce1f0609397788f333eec6ff95208e071c0c3cc910105d646ca3ccc2f105de435a381cf771faa0bb47d545939e763a6c1778ed6899341d485382ef1ecd112636a9301098a491c00d985f0d121d743af8077062e0b94aaa89e9064a553c2248363099112269238029003645f435b83431df642247cd918722d2408402782f105de4bd434087f722ba43144a1837506ba52ac4cf9189222214444e18e792a61099e68f8557154908f608d8312845f306c1d38c3c80e708bc039823d0e06539418b97c4847b099c1178073063601dc11e87032ece53942e396410b26222cbf5911309124cba211c423265d164e03b8267260208f4bda822f0e065d9c2c985c700e65f2c390c31b11160c5cbf587050a524cca381d30104ce13322e3ca651d120b1c1608f688b270d0c4918a651b260dd41ae82ef0f3113de1d18cf288bf168c2d385c12e7108f6133822f16725394133822f00e6590403b8a190cd6111c980831b2fa6117c70580f72b765f8411e818d1b31117e03b8b392ece111c980831b08be5c0429e982f0176222c18d8761258a377c6b884851976444c6c98ef51dee3be49418ec0890b29042ab8b4688bf18d40c685a685c70c1485589e905c655ec1704423874a2cc2133d247003201cc1338333862e5012133c0730eba1d7c923801d0036617c8be8689260208bc03b833329ca1b542628e670cea108c133877f2e4a1c0a133c75d30be4c043af9247003a45f41ba83630f5e099cc8e839084cf1a2436a8e670cea3a543bd8df1103e099ca0998f68847539436a935f144a3f2cabf433380e6491c00d985f22fa1a24980822f00ee590419984f72c821d7435b85a30af6108cc0286e51cba1aa413798f5090a0c4cac984f11f962782211c5a70b461d743af8e670daa131422f86750b82170c28884232e325facb9c44f7b0be1a2498084f70dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d42b94a5394a6159c5d74cd5850e372a662c47d098d32ee632862117192d1e5a3855f2425325664a8355069a447a64ad011069640c258cc5d10bba2c62649c87d0fd52ce6a418629167131f63ef879098df59642af9768956f150c2a081192f052abe55b8aae966309ac13282448f332cc43cc4c439a6a101c5e34bf39e4a12dc8f14beb9a6615546904b718aca158c5334b6facea58c25b4c87d10f221fc6b44115822a65325a3cdd3242a344a0f2d741051204e49e981e496732184aa1472d8e5e1cb46014a898ace2a22598c4b5094e12cc7904b29818e48e227dd1cf09f63efa58fd61105752a665988075153105760ae97aa95fb531c918823c95172a2c2af989492ef25dc38f4af187fa10246804adb845a4d6a56bc18123d92ad63f187e71fb92a6e677855715352a7637986f121a51fa643e87e890e300d40178eac83bb204c42540bd817a21c2014c1dd00522a541d28c6e94cb18f4a3b4a6182a618fa52eca5d26651126624844915d5297e6de8a5f1d3e12b47494a5f895e12e47df426384c656ba52ecdbf2c1128f65288557173528965cb840118fd281614098e88d831b0422a49ffa4d62aca4f2d2271a45278637995b692ef4b0c228495984de4d5249dcebf058e0b0483b4927970e102462948fda5366212443c0c52b25219e60896cd164a0eac5ad47f39f4a433c177919c8f93324c2ab8a708f4f33644ac479d82fa08ac3f980268dc70a0413d8a348db30ff468646d388120ffc5dc457d8afa5a1c58f46c1a58664ba0c2c18517e11a1630892948b771a045b892f488bf168c2e1845e8b273c0484682c5231916362858f048afb297458f44c98d0245dc22944898afa168a243c51322c1121691882b3036a473491b44838d8a32b2211cbf717f61c445f843e994e22fc403a8b0287670e9459943b1aaaa1044a28439398761c4c61f434f8772536a19dcff51ea20bbc81b43358516222c21c42d991164b1215fc4bb0a5107765fc8beb07422fa2050c48300d901dec44802680e70b7c189402987560e7463e401f803e3b4c0f4401f80ee007c5b0802900e60774050833483bb0b64014801f00e60afc98080a1069e0cec1c98f3930d20c540ee43938d8a37da1a7cefb230a45a42588df686772c241d78cac85b3007c03b8b6100e60284490402980ee007c5b0802882b75084940402980520c6c00f8073062e0284c348efb02b60afc98081ddab9a487458083af191d056e5f7856514b5028600f8b388053007c03b8b6100e6007c490942b2eaa0c6c9d797a72bde01dc44583172fd65f1407b85c701a62e8c2ee8ac6803f028400f86e70052056c03b82d903ba4ef219acbef0667158c5fb42d98142007c014815b063a531c0eec6a92f41007e0148073014201dc18d98691e764c0418d98690e9a3c74340850b03ba007c375871f136e25148be89d31d35077618d98691e3a142c340874d300a59fc18b81dd136e25148be86891d3619d4c4286a931f10776adc81dd1dae1c14796415ba60201cc643831b2caa1b9c03980770cba37d435484870f4e598a050c68922fa4c04039802900ee131472b86a901421b840ad96b5063a5944444854509c21f0c98e415b8d124c0426286a901421b84923801900ee123cc43815b1651028698084c50d52119c014917d1cae1a24c2f84910d6e01cc03b875f0eba1b7c16c847b06660cd45fc8bf504fe21f405043358a5e1d3472b83352e060ebc18b8c9b2452138429443359df6461c8b480750d023622199cb030a52138473389fe85b31b7c3ae875f06364c0426286a9248e006c00c868930be45f4248802900e6123c55a82d914b6155c5f942d986361d3472b8073066637fcb818efb230e45a403a84a105b243142c6935e866728e42ab8b0484cf5424584418599360ebc58140a18636296c56f819917f2203cb4e95d112e60c5cbf589e917ce2dec5f6842b02025ada014d30100ee00a434480a10dce59543e1962482b71a243ce98650f4e0dd4918833b1b864ce41a740a180ee02843d49247003a006cc2f917d00e60614b41815b1f9632520c2d85f00ee02843d48e5f12765a0c03b40a18d1216dc014c07300ee1d343af875d01422484af797a70db61b548be924730be00a47338675030a0c5c7068263ae062c2c1d28afc830b1bac49084c5092257bc1a197cb2eaa504c5128df10b82168c1b18375030a540c8b69181204e44540a68470830b4f6485f915720363e4c47e910e81431b7cc9b8b0680e74c040c2807300ee028417182631006132403b81850666098e03b80a105c60614039917d0d0a1c0a050c1850faa0284039807704c6200c3d18267066a0dd46e1842305f625da19ac18504c601dc199d8a71431099e15f8efb230a461c84491690d32545c27989e484c706143ea80a100e601dc131917d0666491cc2f868906ea0d7401498c5319a099c2488cc484cf219c19a83931e3a3ad479e8ee904ce54d21c9c393213a40fcbc5912c87270d0c3408267138a251c49383b30762071c7f5837d20210cd61c982c11e3a3ad479e83351dd10e4e84e8feb215241fc19ac68126110cce1f4833330be0cd48d98fd51c12417c10b8c42866b0e4ca0d426789e6107ca8b426386863bec8c391690d02098c8be8f9b2dae0bc44e2915d12860dd41ae899f231254c488842638256124424c86e30d52) (q (ReplayFast.packedGroup 6 0x2afc043831b1c2d37de6388c9118ea0d5c63f4267810e0c6c1334661842e3f0232ac6610caa1c8a0d2ce8d0a263bba0bbc1a502ed141e02780948a03140428345c18b824b2a144c0c30512633a6eec0ab09b936fe9fa8b83178e1b0c5e24afdae522bf25f4c06b004d18ee5f48ed71b7e2dea2f5c555183d06f60de8fbf05e2466a0dec5eb05e23e4c7e18f65037a3e0a2f5d08f233e44640de915685131814277408f9cea54ca044c30d1c29021e31d81330c76022414480870302023c2f58dca8c77021c0c092db0c7607a25dbc34d237d021e0438133176d36667358d3d9a7a478c33f91e09a7b19e433d91e49a233d1c1aa8eba99b319fc39192c325252ede5db801e99ab2064c764bdbb14214925dbc08707824c2a598c7992a7663e2578c7a13295215e216801e8b03336454a41e583ca3bb42548ee283cb12dc2559130812b17b4017959c810f2cc4043826f02160434a59812f2701021e0f28095011e2cc42c0930105120c6c94285170536061c1bc85a30cce079c04381ab10ae10e4431854718dd28965128af117920ffc5db4a25944a32422c0cbdb051207940978275062a023c98085810b324a146ee83b1246a107cbb89877018d1606144812f04ea069492c8599062a023c04493011bba0ec42c085a28da70c6c3694581853619ac5e14483890616025edc26916620a24a958bda97cb12742548fb523920bbc8704bdba50a4ffa241cdf72d9e120a598c3c1250a07923f8d7e91b210c4ea008313047a1fc240fd7370b0d1c6696e8ece8db31a0cb4246d383da31ba358d1bd20d20d54908463da46a52cc0f3463b885a5bb22e2c187262517062ad97b88a37146c5ea458197f25b3c5f742f78e320bda244c4f92af90d7ebdd855f2ded0c96a9781e8853f185c62d41e1919a25cca01835f2d39001e00392e51b31001e2c085a30b4e001c18b888b085a10cc3588325078e0eec14f988f091215ec9c581ab2a4a4ddc04680930ec2009c25f87730c7a525c66a8e5b03c218ea14fcf630daa1d747338e950cea14445ed8df1103e504414f84bf31650c9600386b111160c5c2e09827079256fc3e883250b891ac636d93c08b83001c445927b1ec51606441984d09d75f44be9429f853e5aec2c344458d62123a0eec75f1be1001e3a683170782001c0ee818d3226169c244862b088a1b5436d86750dd60a1c20e820d07820f0c1a1849122fa0d6443595bd1662091433193ef09d63f2c2c08d3d0e051606baa8d10888b10740c6888b099a130c3b092ef00c21ce42228131052a33520eec36d03b9117e36986d917c9077622f86db0daa222c003842d03ba169c2d184890af619d431d917d0b46504c6f885c1244a131222fc0070782222cbe984cd098663cc6cc8761085a3a1497792f30e72564c22f400791163d8c2c0818d3226107414385a70b461d743158007053e5654add8b308b03222c7b186db0daa10b43ae836d111607741da83c30b4e399c74a86751c8237c48be85809ec71334261806128c905760ae820b0bfe1692371c6e3286539de9ef8e769e8b3d1417582f1217225248764f458bf2252477cd2451f8117e67b682ed1f19161673385f889cf3be47d741e1ae6e168c26281e1011a024c2738f451a3e13842c286749e8b56ac14f45818a52160273bd1a31f613446acc8e572e5516062c0863b1a2239da79cd0ed01523f02796ce791da13c9e7a385151e813c7628a84ff2099141e7918f190a0e3a4a781c67d08993c0631985a69df33a441628f629def07e41244cbd901a32f277ac4091cc917e622f85a70bf2168a76bc40307ee2e026e9c0190046374a766c43b087a470a747ce8f15293ad6a518eb51aa53b1e04693ce955717445554cc58daa33126ccd6b11b313b0630e861f171d3afe8db87df23753ad6a51861f17c93a3e2e88a8e9d1346c434c90928bf318ec2fc877a945f09941378a2f03cd34de2ab85d11a6d1b5e43d887717c913ee7e484fa84e31f0c40286d704e138f61d68e3c93530b0c4d44c6faf6e31ba1ccc513073139e617695628f9b0464a2c44818f9a1202089c413268501ce08980729ceb1054af943118df60c42029c03500a50aae1a682aa92a310f44a84e638876560272ec42b2839396e4368e5a9c831becaa74aad90fa2ab269cc61b1a7135ee2558d7a847f098411f4e3f8bae5a52716c0bb2719387e1a6970e9c2710a4a424e09887a4f32702c51524fd37fe25597788e570e6c70247298e521cac4734df58e92377e6e98cee9bab267c3294dd388fe347a6e6d6ad2ae92ca6134826f1651370e677848e9b7f0fe45f64dbda88e092a0bec18b02fa009a6d8cbbb2dc93036b2885610abe29e25f4cb7f17d20ff460646e384fe1b8a188c311272d26a63f089a896e7184c5b94da78126368604680269b33130c266806126d516de2db84cc9a930404ac7424f849e16822e2d5c31cea35249d2448189021712259d463096612d47884d0188fa1d142a04a899a022a246654ab78a8a573455b4d27822a23fe693926c8b7f175c3db819911fe16fa5a3cdd3168d215eb348856846f08dc11684429b2719f4b334d89850e4e6a690d62d09dd347e08a85469a03158c2b28a9299e717642ed8b5a99df009c08a8e3e97e72fcc25484ab1e891e7611a879c99db5c4497f4cd98ba233725d7d72d0b4d162e2c580828ae7) (ReplayFast.packedGroup 6 0x25da1f4c0c11de20db480b802d06ce449c8aa917d1432454c9808677226a12c41f4811f0eae142c97a88591282420c95c909d21760bb4adc43e9a60244d48be915300820304778836d202e00b41b3912722aa0f040ed82ed2176376c84e955105f6420c279889e83b745f48a99301226a286433b804107d213cc0ed8e270de624f485d92411bb6427417d8e1121050fa607a80bb227a13fc1f441db89e6116a060d1550076229489380c105da0bc414b829b277e42ec7c786690172348c9cc8133305e07f4b2e823b1afa076c3dd40c1a50a45549809135244a454c01d88a5224e0d0c1b680c102662e445638947128224dc95c8b9301ea2e54c17914f041a103a5cac521255244f2207c835081d2e4e6b292ee972313cc27f8131017644f2563d31f202d03061b69017260244d491291530cf200ec45291271f1e144c10b80c1136e22d44a280df30ea047c24884972fb644e2060c36d202e00ec45291271f1e085c9129153053603ec33495bd158e21ac17380c112fa1dca563c399217525f6097897c81c302a447d88b125724cd407084010ab1294601b95eb192e261c2de4a3d806a00cc7ae4a27a2da463408f8e6093cf1a04254875730f92266b2095cd29dd21fe14280910116372a429c861318516ee28585ba8a070c6c85443138626214a27ec4fd1e3a4104281903a9003403c27f900a8feb50f4c9141fb849607ec0be4741aa9250f42ac45d59dde3b844188ef08417104410545b9849a3f2407d447d80765f6a22dc757095225da19bc4b724c1001e18d8006866304cc3c042b98a2e007a07dc0fb158e021c52883310ace2e8207dc337172e0cc45d082b901f6159c2aa8a510abe2e6c5cc847d022248bc65543379ece0cc618d80fb0b72473419b8a3d1732116c23e944f19de2eec68042b98b7203ec15c8ba306622e742ea831b30ce5e3a198cb7b075e21f407d85d506362e84361855506610ae644087a12fd222643a082b88e93489400f4741862a175215cc0fb11021d041508b7b0b662e4c1d187a117220ae415190890fea10b47bb474181f617742e985db17462e745cb88812fd21f141504675805a19ec2f3c76b0282375a2eaca5101f616e48e68567147a2e645d0847d23da3402198c80f1736119cc1b410783321754bca40fb81f6041c5d040fb8ac62e5c07d856714a103ee436831b174203ec2aa8b9b08f647345cc8e7b066248e495d40fbaf1a2e74393873d0e922e845c8842b10fe47342b38b9914a2021c0888ac701f62e8c5bd87b70d860ebcbf99295101e276c4ea846712ea265cb78950d0bce2e7a2f2c4cf2825041e18d873d147903ee18d8ba110c621b42aa91cd17362e643a487450e82115cc2096af10021b74912995107365b74a0c96e9173a119c07d81072dfe3c0431981510a4d041e2e98b9f04fe2e946558d4d2d96041a198c31b17420cc42b18b96866303b40888091066116e65cb8f6d0aca470a23ed1cd1732179426f8b9f09c219d419b8ba110fe159c5288087306e619c563846708fa2e7413f85d3033219344c685b9119a25cc2b5969d174661042d1816303a607441cd91d48ceb473422b8b988bcb47345cc992b14a215942b38b971742115c19bc31b14a215945cb8a3d13ce2b1c39e831b14a20a048e68b990bca19d435b86df1746331425f8e7b0a82133c26f84e1066e2e7a33ad44f098611ec4459464866f1cf418d8a5105021adc36f86d50db62e8c33a8cc5012612fc68f8a270a8e237c5ce93970ba20cdcbe48b9521ce2622662c87d098a007c23d839b173a17449db45e58e7a0c6c3088d01303a51dca589411198a133491798390db632ac27086751106179468d49e7863628f45cb873d16f648145ce97ef2fce11ecbd88ba31722130c5c9887d0bba1adc4f3520596f60c6c528920509861adc36f8ba310fa0042902cb7b0e7a0c6c52884670ae65fec5d151ed8e7a047cc0e94b101e6116c26684c50dbe119c23d8ba316f615cc5ce4d018c221cf48f6845989be149ca408d0108b2206a8f6cafb19554756037801ea39b157c2b08ba123870c6c52851a38ad64a3a084c811021146265fc917715bd461643f96a8a2ef177413f959703a545c61468abaa2bb1244043809d2227018424d511186360d7a886c08706365a7c2ee890a85af1bcc16b51019f8620c47d2419b8066066ca1a50ff84fe0744466898d0c9a63a443f8c62a1cf25eca0b50e18cfe244c48a8911257219944e4871b219b1ae43c850c5b1be40a2855d7ed2fde1d14b6e87410dba4be22cfc18b048e010c2cf50a9813e007a336d2350cd91a7e41a87228cdb0b9c172866d0d3d429e3b89469054e2382852c34d29c1427618282e328a12136319884ca12732342b38a6ea0ff0074011809aa0eb0f0404f504d87120ae2211d51708453ca6794904c8a574d04295504d9fb646f417591069ffb4b3c8de4feb8e32436a37bcd3d23ca4744822913321da10fc37b83cd1c3d054604381509fa33c548cf84b1237d3f1e31c88509daf21f47e34e679cce3b5c6424fc99f9253d47e84fc9a0623eac10c91ae9f8f21fc6564fb58d0e11927bbd6531b213db65cb8f678ac62e827b1c0b928bd3b5e2af8c8c9d2b03bc72dc2851cb5399e2ad966c9cb74ffc12246ad8d5a03ea720c4b723c1385e6568553194538566588d530e26353a55fc0870636))) (q (ReplayFast.packedGroup 6 0xb0c84b4903811602444f489030abe340a481c12f026e0e6c18a978913d206b409986d70aaa341236bc2e90dad06b60128df9035a2f74a828861163d1b5e0138cef09c625648fa42ff82660c6c17f86d731ba0e8c4818ae59a1627a467d490385fe04bc09b813307361b5cc6e83a3011602445728bb5083a5fac6e5885f10c6053c4814ae585fe04cc36b98dd13d226b45dc49a99a1a27a467e4903804e157c2aa8903325633bcaf08d02920733d44f48d048daf0c6c6308c2f171a044c2af863518910bfe09983150736022c18d82ff18c2301c5fc8b8d3176319443b845f0c22362420e855f0c2a30449948c5c85ff04cc09b808b0122637417f89a901f50bfe1cd98dd2f120c54099813713520bfa22fc72f0e26097217fc3cb010e0c6c5f08ba908be62b436b82cf101a1c4c17ac25905860bd448182fe935b02440458133026e26a6a2394d491d72bec6244839901a21eca1c89bf13c61d6c3f08838914f379c05e48a391120ef4c6945a1866a0c72291d321312e59ba1bbc59d11d6168216ec6211de90abe94983531baa250a0e6c95918160e5a03ec07d1daa489487c831b02663dd487d87570a26073421690d326020bc4b7d41cda60201f476a808702663dd487d851321864a1491290f90eae00ec18d811f21c614a425480330eea311c5ac852f075e0e8cb938cf10f8e25641ca974a80fb148c16e907300fa0db48618361216a0df4160837721fa021c87b81cd0fc62b94c668af480fb0d0c7fc807d21860dbc1ac90fd216a050487b89ef250e250c741930121c501f67fc834305ba41cc027811f058201f445192411222229c87e8363216a0df40a082ae914f3fe416e9073023e01f445589ad114e4a1c0e38343172226a45cc8f7493530b74839917d21f212dc4d44b999efe434a5c8c2dd20e6047c291836706ea0d741b990c321fa42d47fc837d00fa5b9c4a749858a325c7a291c52324f643e2291c2dd20e6013c08f82c526264c2c8718f750cfa12c4ab8851921f50b7698090e306362e4486982dd21f21aac34499750dc212443ea85231ff249ec1a1837506ba43f4a8790b48a470dcc9e442dd9722434c16e8d631ff10b7698090e309622e4486982dd0a46261498590c321fa0d740e3889521690b7698090e31722434c08f8f75133643f416e82c7085a430a16ec67d096200bc2298947115624f4488959b05ba021402590f1038e1ad491890c32bea0dec4a790b497232e647ba930121c60c6c8ea8b91277e43e47fc84b1042e1f9487e8949216a2e6e1ac83851b592e6698090e321f61a040209247052e555c87c834321fa273c4188943133e1e5c329876b0fc242d41ac90c2972f085c07d42bb8d560aec00c8689278e37149b74b918d1249eca6f9384958f0e6c00f48fd843605ba34fc35d262516661a98dc687d30ed49a943918a2a1a7a187c4af2acd0b760288499302908e647e82d482a305446d8417f8f8e1ffa070c75d1a3d03060bf80c126163e3a060c17f24f608e40bf9313226a030488b91530cfa0b7477882c70962038480b81c7024e58fa16ec17f250908e60bf9313226a14648aa40e182fe388204ec45101c2250204dc09b010e02720bfc17f0182007a0bfc17f1f1e45540609117007608e416e8373224e0bc49129153061e1d5c14d8bf70cce0b0ccb89082861f48940bf8f8f22aa0b741b9912705e200ec060830f26b2025c02e8391222e2d84131430f85ba0dcc0608be285bb0b74912915285bb0b748aa8239007605fc7c785130182445c980829b226a199c563893d24be0c3c8419409213a0bec16a90ba861f0b0c3ab8bf685bb4554060817f1f1e445c1779301217644d417190830d320b0c3ab8d568473489411c915522a619e406083790e9a05fc7c78513062e4c041d89135217656a4563423986361d348aa817f1f1e144c060911706e6280c3478689226a454c019833526b2027c8418491058661ba0bfc23902fe021c18d91550182445c8be8133213a454c77890bb058e1d5c5fb8af305da071c4c09126847305fc08f804122aa030488b90832602491c89a9153058604cc77881db809e37fa0bfc239008245540608a19260219a489a841d17820a1c8938379243205fc1158d230f7642ec77882ed03b508e602080c1222e03cc6d780b5248e454c11c82c705863bc484192f3271216641459454847308e4020831d01e602ec2a2963c84730304187901706f20fa411c804101e602ec05a80c1222e286498092470cce007c89a803522a613cc9798a51037212448a484c330721f9c16e95de84730fa4279804101820c3c1bc95eb202e45541a19117041a08e45c8913d0a3e44d401a8455128e23140b781b9038e1eec7784b9181820c3c1bc83e9099e090c980852487d303041878379083a03da187c18d06e6449c8aa80c126ba42ec176833525e64c04778913503b700bc0ed419b861e48b2060c0c11de20fa40cd9313226a12bc8a4419ba77e066c21691268337066c1f4930a8337405c1f480c11de245547c7851305e2085c5c891350d02066c4e2800b015602a449e913d217649044f9927b28a2420c8a98b9585f60b146c64b91a6260fa61f49301226922ce0168127262a22cc45792870f125dec0b543e986da405c1b3912707d23e3c10b91550686030477886812292227e0e484af2751103e340850b0956) (q (ReplayFast.packedGroup 6 0x20c433f8893287e1da4019803122fe45ac2c89024818704cc0c783f11246124415b80c31f2a3dbc7d08f610d2e19e43ab95b9135e26c4932924f100e1b242e88f9a818704cc0c783f11246124408f92250186432c86090bd0eae2554b2d90c3218e121c5148ff2890f063c85e81330636047c0b1821710fe39845e8851d217d030e0438133031e0fc44918491023e48940978137056e022c048831b0152121c8ba9161211a10f402c925d02ae45ec01380c305fe037466688ad24ca490440385a91af20decb9a94f110fe409c0a182172302289c3c18bc326262d84b0f42ff806600c48b682ff204d121e05484910cf21d5c1cc89af136e26c492f9265116a493c99a80dd079600c42da8fe5203a1a6440386c90ba240821f8c35d25090bfe1b0931285ef33a401342f5890e3e4215bc09104cf0c549c3940884b30af433894fc831f48941cd818f035b2d84942418f8736063cbc49284831f0adc0438315073604dc045809106360bfc0c78b75163a2c2c5bc81ad1682081412c857d082210e442f886307e21c14c95855516c90966043831b16ea0c5458e8b0b16f206b431d8b40835b21dc38983ff101a0b3c17a418f810e0bfc15b8133062a0e6c09b812f01160244912831b07560e9412c8b7716762cb44f481ad0c1a2db40c7841d15ba2d0c43d8b0d0ba24f942aa8b5d0dae2d9a0c7cb0d0d8617440c7855516cd063e174818e84b3021c15b8133062a0e6c09b812f0116024418d82590dfa098c58489e9035a099c2af86d7030909660438137073617ac21c886310be21d417f83a5056e0c54045809106360bdc5888b370e5e1c4c36182590eb62cbc4df820507e224241668705286e64ac59a42f78bd60bfc17b840907fe18ec04382b702660c5409b808b012213948e28acc85ef0bfc15b83150c7613944d682f68c7727a494245eb90ea0bfc1d58087056e0c5409b812f0116024418d85eb040a104420982750dfa15f45878b2b31fe2b2c0da872f0d861d6c4e38991327a4a022f5c3f5010e0bfc15b8133062a0e6c09b812f0116024418d84e5083a0bdc13180fb15fe2be458481ad0e5e1b0c2f581850dae099a306c315073638322f5c80d0e22188c41c87d9106d0bde1d2808702660c541cd8137025e022c048831b0bd62c6c56c8b3f166e0b3ca889753035a24bc5b189050dae0bdc5ac45eb90ea0e9404383150e261b0c2f58b13159a1cbc3ad89c7138226444d0862125021f8cb1745eb8e26021c18a839b04b22c4456494611c1a2c62272c3ab010e0c6c37e8b0f1656096459042ff856e021c18a81370116024418d8ae115ea2bcc56f8af709ca0bfc2be85eb04b22b9a2f5c08715ee2bd418a8ae106362bcc56f82ff15c61e341fa8713026e04bc0458091040a104c13a8ac5036a2bbc13d86210ba25aca272c08706362bcc5708adf073610e442f886304b22b9c10283f10e0a64ac61b42598e2621ec39783ff101a096217fc713083a1044562890d15cd0ade1cd81370116024418d82b7075e0eb41d385dd05fe139494285eb083a10445c08c2d17da216c61845eb82660c541cd8137025e0c6c21c885f10c617ac6168c19035a157c61485550dae30aa2f5c31b040a27a41f88c210e0a64ac2f544e5af12263c9a642ff856e17741d683af07360bfc272978931762dfa272c2ff056e0eb41d7808702660c5409b812f01160244037831b09ca203443a860d0d961bf4ae3863b17f91b2e43a880d075e0c5418d89ad171603ec5be863b8e261cbc12cc2590fb620e2306c3f507fe1bf48e28b7a89cb021c18d8c17171e511c20e82751b7a372c0c9861102c643fa17fc2b7075e0e6c17f97890bba13941fe840117f5139618d82b7075e0e6c17f9789230a0e9c0998315026e04bc045809109ca183470683a7075e021c18d826310b63082306ce0d184913961e583a7075e0e6c31d8c63184a2fec62c8c09035a4f943db872f004e312cac68c5f040e2dac272862724a2183231dc427075e203431d8bf717ce2fd439793c48c7720340f883af10b63014939926f28590bfe0438133056e0ebc1d6831b2b8e1bf4510855f10b6219c57d8c16856f021c0998137025e024418d82ff041a0adc1e589030dfa2a54c6e95c70d9618ec0b48959182e157c4754959904e1c4c212903692070adc17f820d062a0e6c18d9789120631846038bf918ca1cbc389887719760972481c39b2f120bfc15b83cb02660c5409b812f0116024418d83a31206256467e81ad0abe354c36b85551ab9256618d80910116021c097813702660e6c18a82ff056e5e241d189030796256413181ad1352157c0c249a9810e0c540998263056e0f2c1cd808b01221b5c2aa8ca292b30e8c13b839b0e2625644868cb292b326a41e581ad12b126a63898877041a3ad422f899501ae32fa4acc71307961b5c2aa8cc1121b0b3cc4d4903879632b46618d6919f60ff4a8882cf035a24bc482890d05ee50dc6a786d71ab50ade18d82b72b8e31841d18ae4856f0bfc043839b026e04bc0458091056e2a542be98dd185e081413a8193036a240cc728c16920705a413b808700de524c0e888cd131a4a0215bc39b026e04bc0458091056e0e8c6178205082210e442f88630abe0fbc624855502ae377c62842b787365e2417f8087062a022c91289a912060adc1318c2319ca1c4c2048411237a) (ReplayFast.packedGroup 6 0x41ac33c874d0a82124498090470a9e1bcc942897705da40e493a856f090b1a5c34c904b1fde0184ae692d9246212141cad30f072915be98090470a821244912906b20da19e4228893f249e1d3436487e720c1153e3798f5d147a0bbc4bb45418a82150e98090468a8300ec912906b0e9a0c6cbed904b092e4a142a084f30d2e52fc7f7809f20ea0c5c2d0902914a20b0c51e8d6c8a8300ec18d97db2096325c83f809f244a41ac8368dab208e125c50181310cd23d7428c8a5d190a19b417790048a3b129c83042ad927a49040178699009e0b14c37874d30420ab2272c1272c69137609393a283c7202c30a8e6482fb49a493280510a62078c23b411984ca09bc05a811902fa2992243c48726160d841b6837325ee2f8c979801e891f280c00f4487831a4c2a222cdf7191d0f9625595a68623266430e8b7285ff0bfcb6a8b7885ff0ebc1d28b3a85ef4494417912085eb07d4a3a42d3a62636141ac80c0856f086c141c03502e64c0c96341f9850609241269317016e07e401b8da0843b2dbc6ef963c839f1f242b0854d14e506f63098cd0831f1504188854282af07f4141841725ae1484a6940dd84d20f9206dc885014d030e3418796814f0a3421c408b802a133203bc6612089015604887f306760154045843b127a250495c80a71ffa0e64868907121be42c4147876b00ed029e7d38fb31f5e3e04af48f708123024449e89431222267c05380c305d6400c88582171e89030e2fc8f7b1eb63f7c1e690a4814f0bb41788f4b1efa17e47a290a50ed6392a048c0911df261d47ad82ed1e950246178988505d643b2045c7f330ea0cea00ac01501160ed4942408b810e00549129301098604cc09b812f0116024494283c3014e030caf7847b277e1f9414d85a30cd2170c13a92a10a524442061c015277e4a1405380db01ba00541e18315244a4c0426195cd085a10d40998137025e024418d887f0b7203ec9bd80c30d5a0a6c335877b0bfa32d206ecd070029036e00a8d07260204cc00a80a7244a130c23d91110a524efc9129301098604dc097808b0122168c98385c305ed029e0438015250a0f0c9129301098610d40998315085a04dc097808b01220c6c3f293bf053621fc33480db0e061c1405395550a525a6473a858481b7021c00a8091053619ac9df87e5260204dc09780db260e17ec6bc40db802a024414d8669277e1f949129301098604dc097808b08f6036c95082752dde168a06dd2252602130c23d801502664a141e185291f96443206cc2772bf5030e2948fcb18ee31a41518bf0814f43cc45382050f4e622a00ad3010a2e4894099818f056e5f2c00a8f9f09223e843ab82f480fb1bcc96995b880ef19f4c3a8e0912861c3495540158266063cbe58015056e4894248807700fa248c91d92850a2e358c21d916300660d0cc238451127a250c488899f014e432c88a908d204e02a485282d30555029e21d82ef219241bc857828f0d321dac05388e680fb01f418a83b0814f1c343cb407d831e01dc09997cb002a0adc09b812f01160244912849105364a1428b867706860de40a780270146031405e8529032601f405381bd22d9029e043831b16b2063c94280150a2e0de40b18091053619dc912806f023e12440198451127a251c93488b701b609dc0e788031196353c46b80a722c2456c5a584dc814f08748bb407d823e121c90b803305e2114488a9191128639f43b5985480ef04cc0c78015056e04dc097808b01224894248807d00ee028c099812f06360c54382945f0a520d7a03bd7cb0636047c17f916d22d6121c03b80dd115e22dc4ae89b90ad24aa494b852f22ce1bac443911080ef5f2c018901b029e01dc64c407daf96047c03e82ff22da443c85f916b073226bc4db925f116a4a7c06e91570062358c80d407d8636047c00180a30156029c05280a9219241bc6f6807d217e432c33e869908a239843ab845b127e1dd437586ef0dda493c13d852f2542009c3648275294221f40c9923919ee4c6200ac2b7031e021c0998137025e022c0489225023e124400a9351018603640ab844501465bca222d7cb088a121c17f8f9f0eae3e82243d16d0eae45aa222d7cb2c960bd417f916d217e45ac84391691a7a45bc1cc86990fbe509a17fd16328d90bd67cf8f611f2637ec8e3415787e2248a061c087026600549a8818f2f96022c04892250a52030c0ab992b312e55fc095829a82af36cc24740c38122022c043812f026e055c013801526a204cc15b92252c8211ec0618b292dde0bd416d964b25d2514217ac137025e53f43358a02818709d410280c32c8211141cb40c3a9fa556c338877d0b92123a00ac18f026604dc097808b0122005406c91eb002a0adc0c7808b0122124406140d9818a5bca061c133026e04bc912811f07e20a6c98094f102ae19dc01380a3018a456429480c31f3e3e547d08f6112be3e5a061c31b023e0364061917322d64a748bc40d9a2da458481382171cf9030e3ab8c9905e215ba00ac133031e030cbe582b7244a0c6c08f849107e2592c989892305ea200c1b0887f002a3e848ba90cb211a0bfc8c39027015253dc10b80d917c222b42a7970a802b5f2c289850f1f3e3e547cd8fa31f3a00542c48f9881870adc0c78133244a047c1f88923018643248458f9f22e646348af8291087a1a84379964b231e)))) (q (q (ReplayFast.packedGroup 6 0x1a7c7d745858bd63f3c1af85970b2a3d647ee8fd3028619fc3b485ab0aee258c4e4977506a616147cf45eb8b120d7e2878fd8839f0d7c18d81ce8b1f1dac3b88fdd0b1e3f3a27cc58923590b4e27c82d28b8705043b596608b730d540a0876b247916d60a183552aee4d5a2c2c35926250b4ec3d850f23f20b4c2cb904e85a716148f982d309f261ec28791f90b2a47f42798dab0b1247c42da81430ed20d549ab89c913a2258c461857713de16ac79784bd23cd16d6ad691a685a704cc27c987b0a1e47e42cb904f23e60b4c79781c909e62afc043831b29b90b4e27c850f23f261ec27982d30636021c2da992b0b2e413c8f983472bce242a2dad6ff2a990b4e27c987b0a1e47e42ca84f305a656b4b7042d3808613ccc8c82d28b0b144c96842f590220bd206ec26b01b9046608881188627046c189423f84d608fa15cc7e50571018e031967a8afb1054c2b42018402554a2bac0150da115be21f8ecc80e71d0c039454f84d65b422a1c03f0f3915061428e4e8a3b21e4ca045118cf631f2246c3532f0d02563409777012904be2b6812f068e48bc4349232890b17ccc25950c88bf02f4172440f8abe15345ec4395802a021c18a960a87230b3c1fe94b686fb21dc22f420b883a082a1a3c13306360054637830f851a00540438a03303e580498086692e790aee3d286dd10050ab675c84a91d5d076e52085671699038681584a92069037e31a8d82813b2dc424640038a16116a000d0612602411c83681db00023af4257809d1fde000c8be906b058a1334bd64003813a3fbc980904720c2000475e84af068e41b43408f5d0a3211444a388ab061e40a400182f131bd000e04e8fef00023af483083472602411c257906d0d023d7428c8451128e22ac18780e120d649ec93a809d1fde000475e9061068e4c0482384af20da1a047ae851908a2251c455830f20520384835927b06b203041a192470036000c80288b7127a10ec06f86570cbe356400792ae81bf02747f780011d7a41841a39301208e12bc83686811eba1464228894711560c3c81480e120d649ec1ac80c10686491c00d8689000640144a092b9116e24f44888945009e0a3c21d89f90722419c15690a720b2049caff805701be414c20087010e0a17dc19684f10ec6531c354935e855b12bc340955d037207041e1918881c34c04823906100023af4257834720da1a0428c8451013a3fbc16282ad023e0aea04ed06d213a40143798001068e4c048238681003e0e6c04e906b01c2000e8369301208e41840008ebd095e1a047ae82ef0006637a1a3d301208e00bc1a342bb896219f415d434780023af2169c0f5303a2aba15dd571001651aa0eec5190d0251720edc1db200a0aec0ee8f5c857741b437980011d7a4c04823802f0e9a0bbc20741dda0da4c0482380011d7a00bc0ee874d22fa41ac28584b11ada61bc34b8fef1a32412a0edd301208e000475e81db20d612c48368681005e07743a6909d1fde4984c3782fb0a32376c7ae41dba602411c0ee906d00023af48be909d1eba3fbc09381da83bb150c15d906b20da000475e81dd205245f47ae851305823fbc3a686810a3a153c84e900483bb0aec835906d00023af418d874d22fa1a247ae96370056049c81c82f103ba4014980924724f627ec823801b06860d6434089cb081e147497a80c1001e195c32f93f683bb0aec83580011d7a45f47ae906d0d1258dc81c82f100561d3437981dd081e411a15dc0011d7a0b1c1628fef20da19e40008ebd0e9a4c0484e9047200a00bc25886f309423d74070d30b0a1649d4176845a813b027418b82d2813b41b415d842d20721aaca02802300420064ae6904b209a1d3428880e106fa489475e849f05e2144c093965b12aa419c82985fd013a13c2169c34707960e6c182830d200a0b4c06083cd21890d1e1a382ba86fb45f47ae4347a2fa0c148028f5d244a3af44ec906c85a70e14b0e93e70046192c3fd875f26dd07769128ebd13b2012445282d3079a40e204ec1dd0df10006912906b20da1d5c0004003947a146404e4001807648948359301208e00042488497013601848254001a50a000401d906d244a41ac001809b1876323402f8fef058640a493a82f11eba04cc83a4003a602411c5018669250a0004912906b007641b433c8015063a142c0018f5d147a153c2289005127e250484e8309249e4ae47f789fd0d320b0c364902924ea1f541e084330ee60bc40e287bb05ce57b4c658ddf041262848294003807641b49809047002a142c000831d05f6280c3348667250a489483583471fde000c8148b93078210cc09880f3038a1eec6fa823103fe2f6a1a3c05f2cf615d41a3828b04ea511c6d74003858626aa000d06d2602411c285906d244a41ac33c874d0a8212449809047140619a40009005213a3fbc34c800320520b0c6b689fd147a268c6ed924105f6498a001c31b0ee60c5c1724001a0da489483586790e9a4a142b78003000240a493a835905da0304adc83cd135e497c16b40018ade0004836922520d619e43a6854109224c04823854f250a0c6c1cd837d20720bb4adc89af24be23cc17d888b0b425fac979437da0da489483586790e9a15042489285130212141ca8fef05860df4b0643959406199c94293890aea0d1c1ca4485807648948358485250915be01d906d244a) (q (ReplayFast.packedGroup 6 0xbc4102836d029a1544912917d1d0d15461b68eb91eb204cc5c98a1907d259f20a6c205213a0dbc1b6800110620bc41a1814d1d0e3d2401d869908aa00843b9801501351156149843b0cfe1e5c4e489d111ce35644a2870f000a11520a6c43b040a42741b7836d000220c433f8343143202e433482e707d23a9434c814d0aa21bc43878eb12aca3adc25488c1273a3c0a2a8c293087615420a6c0011d661e5c0a68d5913910fa66ed830706da04ccb8081fd2cba357c11d8780840f12c4017854b1ad908161b6836706060dbc000867f06b24c048be8a19040a199c103829105da1bcc815900908761dac1f48ead139e24f447386990d2e3f9c81683b524610fa6815843b02662e4c09883e909e63f9c34c8647127a12a4781420786da0d9c1818a190cd2199c8be8205260201041b780010cfe0d641a18ff51fe23fdc41882930ed610ec1038ea702662e4c1f480f31fc247a434c848b1ff21bc42a8c665133e030a245c3b5026204cc290965d03fe10d427893ad15fa0c72103c36f06da00041ac8ff10ed60a4c1b38ff510624c047fb83031432199c8be8205008219fc1a1802f040e656417d8fff0916152e21d867f0e2a1c24713893d1286239c4cf90cc891700bc25892611fc21c940318d7d2f7e3fe437885ba840f0db49808ff7005e0d9c181917d040a12c421d836f00020d647f8876b052619fc10382c50d320cf408f831d0e9a61bc4fe870f28e10cf602782c5005e12c442c87152ae10c0e19d82ed05e23d2a114c4330a95081e1b68fe1076a3c1a102d03505da4002086cf0505da3b42085cebb1dde3d1c4a48f2281ff16dc34484cc81b301b418a828d0636023c06c80ff040a04340854205a6024c2c14c92850272199cb8e8d70821b0e6c1e183b51c2e0c0c2a9887b18d65a2463c410b810e0c6c5848553160903fe18d80fe81b3023c2168315010e0c6c98080ff01b204ccc0f9835256604266ec8be51e51036618d80ff01b2023a07fc6e7078649ea047c31b0cba4efc3f29301011e0a34085812d0082039c50c866b01fe09d491c971481ff042c50c8669011e03bc09980c9062a03fc08483b51e0e0c6c37393bf0fca4c04036842d03de043429286110c66021c18d8551299653b45f582770812089476d88d70e26262cb1097c8821b039c290993109e1042e18a828d086a023c07f8109076a3c1c1ac83430fca4c0418d86e71b324efc279842d0a520c3c382813900aa0434085971909150426980930b05320a5c334801b2b2503fe9df87e52602023c279806d085a0c5414683c3077a4c2c93d8299250a0a5c14e94511b32199c33593ff003a03fc19e863b00a902de221981e811f0c6c637406d8636023cbcb806d011e02dc8be8087306a03669808798816f021c047806d306a02dc9808435051a0c6c09c810d2f2e122cb8c822880db02dc0479301063601b406c830f140619a42768fcb188e31042a98c3281b34c0418d98f92f2d01b605b808f260210b421a8315051a021c18d812d026616c4985917d143201046b883c3076a199c335874b17de2ffc61a8c3b187a306c5748f0710f6065c06c806d04ea07bca238207040a2e0c61c8c2704ee0ff408440d9987a306c3dc8bff0e6a10ac5f78269247264043e98c2705420b3c404890f286d02de0479301051a021c18d801b004a5804923829b22e2199c07380b701fe35c4af1408fa6020054bbf8015260226ec14680150272042c07e93ff277e10b472d83150a960c6c1e183b506b20fac33b860d011e1554336408f862a10d421693010fca021c18d884b3286023c4048cb72e323f2c6148c4715d631245c28c1d03e21cb43ac80d88a97376ca28813927fe0d64085988a8453152c69d408f811e0a3418d861b0036009455d80e70451186e9808435085a650c73a884b0cee0c5465b861b0082652c07c461b9f965c646008c292f52647a047c42d086a0a3404380152f8258043f2981f011e110a306c42d0636183430d8c530fca3f1c114461b8c1a0c54601842b0636313c396808715da10b41cd88770c3610141ff8c1318560f0c1da94cf23d2314460f8809063e525230dc31b189e1c4c306831518064efc21690dd059e30ac43585b123d1183618a8c0308560c6c627872d010e2bb49df842d170e18344938c530e2621dc86e9037059e05a46158c132c5a0f0c1da8c4d18a2307c30d880b0f724f52306c3151806021c57693bf085a1ab430690dd206e0b3c0b4869e8c1b0c6c627842d0e2a1c4c6208c530c661832358c6330af91ab61fe84030d3f30ac6098e7506b64dfa33bc31b2f390c0e5fb8ca118da32b463d81970f720c0a338c7a11b21096e484891d04b519b66028b8b18c65d4c616463b8cda19c431d8f5f1fd519c63588edb058a3442336d5190c763d7c38c90768cc3155461a463b85da0bbc2e3842d09cd14e693d85388c1b221405385f98fca21422f5c9210f8a2c1a2c7d27b13361ffa2c2c813109d0d7e2798dab009212442f58fcf0b0a3e2c2c7835f0b2e16547ac8fdd2b623f4c33f85f91f8a12f474f802d0b6a11a47d787e3114a3e7a2fcc67f029a0a4c220847325c616ac4b6925312c63da4b0a88c513920dec4f797751d3e1c2c6a286648b0b16141af85951fba20c42fc45858bd63f3c2798dab0b0a3f1425e8e9f1fa6143c7ec85970b2a3d647ee85b50bf3) (ReplayFast.packedGroup 6 0x3562206d603308a4d021f4c36d06b24c04805402b801e0dbc1b68001000620c40a6867f06b20d0c32f86590ed63d342898723135e26dc4da9265115225144cf865313a61f5480590110fbe404c5698de51d52403401584a300a211e42eb82e5824e01fa0abc00f06de0db400080031062053433f8359260237cc0ab865f0ed61c8c7a6900f201626dc01989452d21055e1b6800f260237cc1b78001000620c40a6867f06861e5c4e889cd128a4ae439186f11eaa274c81d4149a0160f947fb400fab4645f4007804106de0db400080031062053433f835906860b940a482d310020a4c3b581570172382c50c80f9063619a41068d23079652ec2068bfb142e32bc49a87070d75055e3b588310cfe0d0c0ab903b1fee495c1e68207279626bc4e490cd2e5d055e27f8e791ff105261728157001e0dbc1b68001000620c40a68359068611441f483e502910fa67f88ff907d23fda228c04106b228646cb8c9d0cd253fc69142e586de0d9cca582e487d31dac418867f247e4ab20a4c36f06da00040018831029a0d640a4901287cb20c433f86f30ab226bc103d25f1222081a191c3cd194d0b96279800f01920dbc1b68001000620c40a6867f06ce0d641a182e50e4626bc4db925f1222251419190132086081c8008551065312ac4e24323829a0dbc1b68001000620c41ac834306461dac0a443238cfe1c8c4da899f142e285444987910d7a2fea172c6eb0de21bcc8278ff90eae02e45618d23195e0c6ca039219305d081e3b58d0882af055c00795a30a49055e1b3836f001e0db4001814d2b462144000883109fa3272054c0412f7d003e05d836f06da00040018831029a19fc1ac8343001e13cc290851f015205243b58797139a4ae4964414993ce402a054c36d06b205241b7836d0002000c418814d0cfe0d0c3b58e790f2e27244e692b90caa1c8c32b917d20c640048219959000a3562007c00306de0db4000836706b2080400780a91cf205268be9012815345f4800400f8eae0d641b382010176000c0a6836f06da00041a1800f1fe21bccad1813120160f94754400f906219fc3b58e790f2e08144e489cd0dd6258c95c928b0ca2178cae98ffb0bee143c7ff4003829a0dbc1b6800106ce0d641a1800f015205248178157206a000c09042058cfe560c3cb42018e02416c6914003a0121dac43899592066148400186eb0de64a2c7fa98451a45000e33f800282af45f400741498152003c1b7836d00020d9c0a686f1008219fc9809247205640d443884ff08b502a6007804106de0db4000836706b240243b58293029a19fc1da8149015240bc21f9247271240d47f3869911ce26bc95440a9801e02a400a8b9300820814046802706ce0db4102815704022e4c0208bbb248e0a6c334848a82af1c04691970102ae382a102cb9300820db404b843322fa286402e805b04ea60bc33481fd09150526007836706da1bac37983e91fe902a6007804106de0db4000836706b2026c980802100c2017c815902d1fce1a8421d902d20121dac149867f0a16124c51886eb0de21bcc8178ff51bb6348ca639644801f0dbc1b6800106ce0d64804876b052619fc7a8800f00764c0481580330a32052404d804b0042016c030805f205a3f9c3508493253a1144817893d24ca02a423b86eb0de614bc7fa927725460d1c6af809e82930db41b3800f0292489481a414986de0db4000867f06ce4c048158f51006614642488451127e493c0a6845b0eae195c36487df2061051603084bd0135003e1b68367001e0482054c43d0645003e1b3836d1ea2003c7fa8ead06de00040a680a90cfe272a007c36706da3d44756836f0002053433f800f260240ac9a0902f0156272a092d81b11cd003e1b3836d0796003c090d3012055003e1b3836d1ea23ab4015836f00020d64804876b1b7605341a1851932b2274c49e8947122222dc196800f028a015c0a4943502420494a3d414d86de0db4000836706b20d0c102814d201242749808fe72056081c81a922522fa491c3448ead10e23d4400d86af0c360b9c17283cb05f614643b5843b052619fc09384ab25ea193c49e891106520a9c473870d08a9186e33786ff076e154e372833d800e1b82103c36d06ce05341b7800106b240243b58293040a0d0c1038ead140619a419e83e987d2348a19ec36d029a0d9c980902b1ea2274c1b6814d06ce0d0c1b78001040a0d6480482930ed642747f38699260240ac21d867f127a250c473899f0e1a030a103d09d1fce1a64980902b0cfe00bc25882c5067a154c7a880d5040e1c4cc3745539bb60bec3ab9260829b08141b7836d000219fc1ac834305e220c4980909d029a3fa47a9900b1bb645f450c876b05f6410c3348d2307d23abc70892ab11dd0536102909d05e20dbc1b680010cfe0d640a6876b1e9a3f8c6ed917d14320bec80986691a460fa47548e11096223c493089450e2a389a0a6c205213a0dbc1b6800110620bc433f8359068605347a68fe31bb645f450c828f05f6404c3348d2307d23aa4258854b24c105361b7836d000220c433f8343029a154c306c797273a273a2a9c36f06da00041a1814d005e656410288310cfe154c8be8a1920c619a469183cb0f2e27244e88911128a3964b4890552aca413a2a9c36d05e205341b78001106219fc1a1879713a225147418f56829b))) (q (ReplayFast.packedGroup 6 0x86c1b781491b3208341ac836d068600b402782d123ba478403b84b70a421a6416291d10dee10fc05c97011ab2047cb0c42d1800a086c1b781491b3213cc41882d123b63efc29091cf064643ac05c8a190cd20b9c1e589f685a313cc34c82c505a11416ad983fd11250b4641887572742268c4d3807d92224ae485283fd0ca1005e1b781491b320154002836706b25d847829119233a467c8cd8fa5005a1d5c00b908f1a5e0cdc9d189fd023e268cb808911219e2fbc16790a4802f05241b3919b233a1d5c1b7919f06b244643b5800502820154782802d1f4a5d846cc84f30686005c8c9980b0a0a6524271811f305d005e3ab8293087a014434b909d219e1bcc03e88e52b660b4400b467786de05246cc84f300aa00141b383590686032401882172ec23c1488c919d233e466c093829302821dac3ab84dd211e14148c98697213a1fcc867843d00f91416918980b06f614bc282466da24a085c7c6465da0f64274858465583e208947d788d50c9f1a4ca1c461b85e214221f2c3e5068620bc2f391191f060bc407d45ff8526593c2f3876b001200b43cb8f231e323c844cf8e790de23b443328699213a3b1210cc21904360f947d28fb31f6239bc7c04157a1c21e5c85289cd07fa4ae4978414982ae1a24354814906de17fc30d463b8ed64ee21f2c03107c917f68ec91e51f863c9417885fc8c37055c354868907861b820abc6891432055a304d91523b917fe22b80068bfb072445945118a223eaa29acf0d1e7a20c479d4157a602055a1f2c02d006a3a4a1dbc3e51ee5055e1b6836f06b20d9c00280550d120edc0ab83c306361adc1cd84c5300a59fc37286a716be0ed41e0853531f217f45d88bc7159e0ab443945fd8a6a0c6c30485ff29ca5364ca58825062e17f22ffcfc90bfe184454c93610f721b8a304d76715d2306c61e8fc90f721a122ffcf0d042e3a6a2fed30d07d5055e1e181568a6b0a1c12241578dce14a429681570d121b8421a85350bfa2bec97f45fb91a62774b4d4157876e0d9c1ac81568ab33a341788eee8aa3030478a919f236a05040e484708a6f19fc341919c8a233f5c4188fd482af0fac0ab8528876f5af4135868900aa0edc33992a30a8e1314b7c43b78d1214b429485ff04d658ec6f49719076e4a8c33786e50df20dbc0034509906219fcb3544fd829a197c66c44f5842e00c40a0876b079a4bb40b944f19cf216e48e8408f8d0605043b595da80ab0f04251805500760a6c3349301244a0dbc1b684f120ea58048ae808f0c124562278c3c109af128c9129301098512f62d485fa894700ec0309835092b005404b4493806a1f7cab796230ca6449432c871302f101561e08054821343bc17691e480b71dac958405580aa04cc29b809e80ab00ec14d8669260201540848493002a0f0404b92ef00b601742198275092a513c9514495878210cc01d9301053619a402a81090926005404b805d00b609d40e292ef063a37d49514493a0ea0ed463a8bef00de0e6c18d8c8d07860c542418c8f18ce0b2c12d88f4821300ec98092250922444c04d40558212005401d829b0cd24c041e0843325de07143dd80550d5e377c951439582824eaa02ac0150076025c030849109e60dbc91293011b320ed49c4836706b20db41a18054821313cc01d829b0cd20dbc91293011b320ed49c4836706b20db41a1809b00c241d41ca810900a9122e76897491dbe25247654455842e10247498e8d1d4612a43b583e888a33c5478289491dc10fa636c98ee855b600452a40598cf6016207fc43303da036202cc8330c19003ebb184b7055900169808003801e000c1b7836d00020d9c1ac834320be405481b9069208a36643b587df095a54c497389c9000a00cc488832d1eb649341e59003005737ac50c400f80060dbc1b6800106b20d0c82f90150ed64c04822800f0faa03fc9128eba801f0db400183e920921a24015937d1fda0164373831b0dca1a44c02905f2602411424a836f00021a0c1ac90150ed60d0c0078033310a4b9c49e926508f211dc72885d70a5e41443fb97371d76325c27843e980561a24354814987861b9207fc4af2f0100ae1b7836d000603fc36f802b20923794003402b8922000c1b68359202a417c1b78001068600ac82b85ab25c658547f6837b270900ae1b780ff00060db4003802b20bd03fe1e1849106da000c1ac901520be1a241b7800106864dbc71286e11fda1a44354904901fe3aec56990450d064b8c82b8149089a621427a85091eb64144ab290648293124480a8059000224f44a19265133e11e42e8953081ff000c1b6868926de1b84354904900de03fc001836d1fda0d6480a905f09ae415c015c5890c864192007d17d1eb5000e1b7836d00020d0c001883100560524007814d8cfe1e5c9ce89d2801f0524015800f06de0db400080031062053433f83430a161e5c4f389d11eb2251419492251d0d05261b68149001e4c047a94157a6821c14c2287ce82930db40a4930102ae4894821415786da0dbc001800110624c042d3903f06b2402c0158157029a0d0c28889c9139a497c4b192b9253e3fdc38080c50eae19442798e812c06620c81e414986da05249808eae829300ac0ab836f06da00040018831029a19fc1ac834307d24c040938513029203143cb8513139227444e688b52572015c32a87230cae) (q (ReplayFast.packedGroup 6 0x38e048814909e60154002836706b20dbc1a1839b006a39ac0719293128e250c462899f111e08448918eed22a2383c44f883109561e5c32981750ece1d9443d87ef0ea217ba108c359000a038c04884f32526251c462888f068605241b78e6b00aa0844777889f228d0846108800501c613cc94989412572250c4cf814906de39ac1a188310f2e197c3ab992e84230014071809109e64a4c4a388c5111e0d0c0a4836f1cd601541b383591dc2227c88f40e382920dbc73580050896024402a8359068603045f9839481b30bb41e680b305ad02460a484f300aa00141b3835906de0db41a1839b041a4c046cc8091042603640718bf3237e4844c3a821b127a2504906925f257214848fe948f04224422071c0d907360d0c1b6836f06b20d9c002805502924c0404882130192366410684f32526250c4a0899f2572038c89191510a120bb485b8211ae020c546ed40e3a526250c4cf8947118a24f448881410ed6253c852808f2a62371c06191bd1e2221d413b81c9105e038caea986281b30e6c1a1836d06de0d641b3800500aa05249808091042603246cc84f301b212a4c3a893d128e250c48888c5133e08447898f47011e3bba108c4a930ea250495c8943133e24f448880350eae08440608f1502821372108c757095200d40ba882f0baa22544a790a52ade09dc0cb81d519c2618a06cc39b06860db41b7835906ce001402a81492602024410980351b3213cc71384b1127a251c4a19265122223144cf821901b2086c1088215011e0ad422a8359229a148489d95a5226e652484042b59c4e251c455893d248212c434c82c5009e38449258d932a42352404040d989e64c041b7814901220e6c1a1836d06b20d9c0028055042608647138943133e24f448880c901b24494852956f0ed607c430c80c281b34c0404884f30eae0ad408f8d7b0a5e036215ac20d26020e6c1a1836d06de0d641b3800500aa05240488213096208642798d990eae389c4a1899f019200d4b80982f017602d42928a9d0b76116c4158493064e0c742a282b4864f60e415ac62729f62a82114c4b104510866980809109620e6c1a1836d06de0d641b3800500aa0524109820d0432184410d88510a4a470405d8757305e0c6c6aa4219a60202442798e27127a4994258839b06860db41b7835906ce001402a8149042600d410c91bb238214843ab91a92b4a4694ca4909904530b14c374219800a0d641b780c102824c0404884f31c4e24f4932925f07360d0c1b6836700aa052410980351b32083410c920f0a4247fcad291ef076e0c9c20482b522165c0418a8228864f0dbc1ac80c1000a05041a19301012213cc713893d12220e6c1b6836700aa052410984b1076e0c9c1bd9241143248c433490ad058a384461f8c2705f64d3a1dbc20d07960f3488587932e0108667138941257224f448884b10a09084e01a8d9909e614a410c83b7095261d449e89471286250448888c5133e4ae410983ed042e12240608fdf028214163ab84dd89ba16ec328865f07fa0cb226ec409080261fc22d4489895200d4047866d08ab1d5c418817582ea16ea1f6c4f31b3212a4c3a8943133e24f4488843b07da3ec47d98f81112a42943b5953104ee0f2c06187d70fba4d0432a86471ee10fb627984a930ea251c45b8035024e0fb48e08757137a216486f909d21310fb609384f30952066c0e491b30952049c0cd81c90376059410798751286267c4a388b7127a00d421d8757137a13746bd865d12220a4c4a79531020610a43ee928c842712a41f6933d1d223c547898ee10fbe084c1cc876b112a253c85280c3032e0754a52943087db00d410b84551d42142475143b7a6e23664194893d128e250c48888c5116e267c1db82171f16023c7ee43b7895646fc89191bd1f5e4d2c3b58141129e42944de87b9018627bca18882b2bad01f6418876b0f2e272403e89cc8647447478591ab05a30504abc41578fbe11a2048c20d029213cc02a800506ce0d641b78d990cee005c10d809117e6477c8f191e51e4a3f0c2908757005a474c0ab90a3156e65249a48d1d2fa6427474283ed1449055e3ab820d10b21a64162811f27425c044d189a721de497c95c948e812300141068677002e086c1b781491b3213cc02a8359012207948978f8322623b8c89985210eae20c489586f10e3626bc4db89b124ca49a44b0924f2b4a44a40ab852f301641f416289fc82af12242b490b3023e5c02048c005041a19dc00b821b06de05241ac836d05a202448ee91e100ee4284290994923921a5c84e86f6812319dc106801705a2001410d836f0292366427988310122476c7df909f0a42473c191909d21d502461068677002e20c400282930ed60dbc0a48d9909e60d0c04886570cb6055a048c20d0cee005c418800504360a4c3b582d105ce0dbc0a48d9909e60d641b683430a0a3d9425b909d01220eda282c20d0cee005c1b781491b3213cc1b38505017614844288757096e34cc18d982e8a0b00140a083430d0a141421f856f3292426a342c6f124ae427484d450585261412173c36f0292366427980551e3e3c8c7908e931d8a14843ab883132923c6478b856f0de21a5c17342d18ed60a4c002821b06de05246cc84f300aa0b4478f8f231e423a4c290875710621a6478c843f0de20b9e47389af0e350b463b580050282) (ReplayFast.packedGroup 6 0x36ac0abcee322fa055a071c00906b2038c2488dab095612d489640e3a602038a0bac02d118622a432040e382ea001401681a5002e0d641b780c100120d9c88c917d01c6085c7c141d58d1201249fd4175800a00b41ac836f0182069433f80170d1201541b383430896114c4a1897903aa05d415686a9223e07242f087d50aa50ab6016867f08a624f4932844b2236201ca9f907b0cb25d6c3ea84c526f905d6002835906de030401681a50cfe114c49e81d512824ae44a1899f24ca005c1a1883107d219640ba953f055a45f47c242ad8a32186a0bac343000a0d641b780c1034a20c49cf87d5005a19fc2298943133e005c34486a90dc21d340ba41d586b2005c1b381d5055a0ad48be8f80856b00140ea8343034a07240938094855b0d641b780c1000a06941a188310ba24e7a0eac359000a005c0ea82ad042e45f47c442ad86b20d9c88f41e58bee580a0eac005005a069400b86b706b20dbc060836706860e6c88f867f275604fc9d48453128e2314948893710624e7c1f487b72a1a197c3b3897112de24ac4ea8e6909920bb41ee840a834b0d648a38359034a4c0489941a586b20dbc0608683000a01541ac8eef002e0d9c1a1889f22fa19b20bcc14326ae16ac3bb41579062156474681a509f9038e418867f1f0664b41788741012242cc206912a802f0dbc1ac8367000a0154004801710a20d0c06080e30736055c98080c1225e0794898911910661d5c2878d17000e35420abc67f064e05e48a58157224505e601a867f08a6250c4cf817905ee0b9a0bcc0350cfe114c4a1899f08a9055e28a82ac81c745448928eef229a451c41987df0392194c9ca88fc802f0d641b780c100aa00141a180e3002e44cc8a88eef0b1219ec016914302ae451a00bc0e3001201540bc8017092236ac3cc417986b20dbc060800506ce447c8968589227e4cdcad18f88802f0d641b780c10cfe038c02a800506ce0d0c00b911922463b842c487df005a11a4191401786b20dbc060800500aa038c00b8ee30b120ad200bc35906de03044188367000a015407185b502f2030489884cd0eae1f7c00b96e110a6646467c8d3082f300140e4835906de03041a1858922821f7c32989d11186568c0b782171f0d038e1ac836f0182002402a800506ce0d0c071832702f203044a98943133e39ac01a83370faa0e54418878703aa448a1cac50b02ea1d343ab8b47228a021cb9f43378a1603049cf8d151062584cbac912282f30c9c4a98943133e251c45588c5006a454477791470fbe0724b1199470cb217b42b38178864f112c0f242e78eae05d2156c831273e00d4c3a8943133e030c32f86c110f61d943b3821b275217743ab87511c1e55620ead623223d040e3b580c3105254c443a8911129e1ee444a8197129209dc85281f1011e10ec0568f112ade040c0ea83db1192193c32340ad9292225413b8911214a07c44a7876b02820a4c01a843b13de040c1ed86f311ce01342fd86932bf5013602680ad1119040e3dc8429032e05041498035087624b4498892b123e275c12f899d19b65a6c08186930e9e1bb417e8736846307c4a948995315227acc2e804d04bd038e22580e28433072401685c28423572c852414992224292048c2f10de202ac978943d1b15002600481490122038e02a84cc8123115c004c05506de038c004809126023c92048c0910292038c004836f2602478a048d30106de0d9c04880e3001212dcca5821100aa0db48cf91e5106a1d5c8ef82191d2a08c45518a9f024e440429093ea84630db41b380551d2a0024071836f23ca467c1188fc305e2049c537423182925f4c1b783670012038c8cf8359018208c450c94990cd2348c87781092b0908665e2831b07820ab2108c4b70012038c048836706de2f24108919f192230fc08482c5213a428a108c3672b465cca00bc7df0972072469a83c516a10026980836701c60844173800904321d5c00b8327105e18d48cc401782920d9c02a976101c602445e280170636049c52a43278422038c1b382e706b244640028009005a19ec04883430bcd0b9e17382191062038c00482110cf60244279800506b20d0c3ab8327072a194438d82ed0dd642cc561909d05f60cdc83e4395936e230c0718359000a0024048821106860864193816f039244b2193c8310ce90b9e10c8831000a002401682110cf6038c048835906860b9c2f38f8285cf20c427982f10eae5e9498a40098432084433d80e30122052402a800506ce0d641b7834326023c1477188310eae002419389af122242941e583cd0916539c02a80e3042219ec10c930106ce3c14418875706860dbc1ac8005029202440048327135e1844771876b0526032429082e71e321a6421f895a864f13cc328871b05e21bc474985211e310026771876b028220c4279852d0a4a3c7c05d88c10bce39e44e489cd0012122c95c982b1ab10ad677393372b463a3210cd3010432209c10880e3012213cc02a800506ce0d641a1919d1e4644cc41984b7005a0504304863502e622ec48890a50796289210cc2110cf6038c0488055000a0d641a193011e4644cc01685e68423038c0a4821126024782108c0e30292015410893011e410846002802d0cfe038c048814906ce0d641a182110bce20c4109d30123350846016867f2262448c4188967228216248a286432295))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac9dc8e89039255bc84a804f054e162a0bcd301020a0d9c085d17d1f4902ce21f80b328f1041600b800500a612ac4a440a9802e1dac0028053005a0d0c1cd8105277210a405441058cfe0014029802d002e050400483670686179c0b9882f1176230c488896313a242941e5810500921a3c232810b2ade05e401590d921b6162425d90d508e643420bcc68f009211947d68faf0b1212ec7d484731f4d042e1b390d700563eaa082c3671f4a00ac86740e38ba25f22061c05300120d9c24884b51b56465a054c67f0ed600b40a082930876227cb27888f12924ee4141882b105222ec94388c309621c2c488866513a242943de95312ab21fbc34e89d5123a24a4a544053800a005c0a0800900aa0d9c1ac836f06860e6c0298dab0152030c78a8d7f0a6e3c1407182cd014a3a4410082e71e1208340bc40a5806a10ec3b581410a3205344e98dc7050620ac414893d128609dc1078911133e253c8529531032e50c43dc892d126224ac48f825f133a0e0405286ed0555038e02a800900a636ac1b380c31e0a02a41b78f15000a00d41a180170ed6656421d85371afe0504149839b1d9e1bcc07192931b8e0a0c49e8943128209dc92f891111ce267c95c894f214a1e5ca98819707a60f44415810b044a617495e82d5020a1ca4afd410b8f7a236446a891f132e1a741c040e381520d9c06180550012014c6d5858c818702a400480531b56001400b805506de038c0618f250a1601541b78367000a002400b80530152038c06183431b563c940a0835902161a04141417989fe0a0a085c0c30686085c751820d1dbe0f340a08dab02163c94176804105ed030e6d583430ed619fc4188f2d006a6564b278e7902ae030c1068ed91d16274402089452d225efc76a40e3815200240298dab000a005c0a0805506ce0d641b7836d0686038c085867f106205e4b2782ad1e3e09341f24179841a0b9c9b6410b9e4a3d047938681056d038e054800900a636ac0028017028201541b7834301c63c94340810b1d46085c0d2410b80aa0dbc054800900a636ac1ac802b1c160b9c8be831b29762fcc43240e38152005c1a1876b0cfe20c4071810393921e5a071c0a90012014c6d5801700aa00141a1891112c642941e5802b01c63a4c99b83231e35038e418876b01860534b2789cd07fa4ae49568e972c0607942f192891d3102a600480531b56005c02a800506ce0dbc7a38f131e4602a476e81792c9e223c41988bb250e3cfc48889631286429494983cb00561404b0181e50bc64a2479a40a986de01547a380050012014c6d58f23002e1dac1b38f1306860f3427a90a51d42245c48880411186272444780c3041a086c2048f3f0b725efc7984053802e002402a800506ce0dbc1a1849100a63d1c789876b0152038c76e83cd214a245c488896b128a27244a98f230b123cd479d84732c463cac0ea8f4281c70d9c02a80531e261244004800506b20dbc1b681790216040c0718f4282f3083410b82e71d41040e054801706de01540298f470ed60d9c789800506861a3c2c48a191e6a3cec75092e1272a588a071c0a906ce01540298f130922001400b814106b20dbc1b6834322fa3a84018821702e6042c45d85890976258c79a8f3b08e63caa054c36700aa014c789836f092200141ac836d1e7e086c980810a80a74c041b7805506ce02a478a867f002e1dac6bf8491052600141ac836d06860e6c7828451267a10ec4a98895021a1f5449e8947128624fc13b882b24d2258c462899f02061adc34489f12a723c2c02980e31d9e1bcc47386910679038e02a8367002e0dbc78a876b000a3c1401a834332b23c3c004917d03ca3a442808ddd1e1102a6248801700120154002836706de0db41a180e302f21dac33f8831021a02a415a81571d250c8e0f2850101223c6215ac8310cfe1624428936d049a055c5ea850f1d3902a61a18005092205e400b876b10620434071800900aa0d9c15a820d04360b9c05485891cf23b62054c0a91e3d043601a83e881530b9c768810d0b7202a478c42b582f2124400b80051292568c156c8310cfe005c0048055000a0d9c1ac83431cf23b448be82010bfd05e60718005002e0504004805506ce0dbc1b68343055a568c2488f250d020ad4106821b1e820b9c76f850b30ea24f44a0925f2572523c0bc42f79b2e5efc1f58f3309fe3202173c0411a8d0ad67928681092205041a193aa855b3a8c10b82b50b120ab479242b59d4621447a0824d106a146a156c681034b146414141578062085c2f340e38922038c980815682f302a4799415786de01541ac977d000a005c0a083431b32055c4188f25006a114c9d5893d080253ca0abc36f00aa0d64bbe8005002e0504004834302ae3c9479b803508a64eac49e89411222258c95c832d2ba60f341fe85e31dbe4ab4b018f3282af0dbc02a83592efa005c00283431cf21e5c4fb89d1079625144a98f1b1da24cdc0158e9281c70dbc02a83592efa124400283432602055c41880e282af001400b814100aa0dbc1a18f250d024eac10b917d1d45038e33f879713a225144a98f1b266e45f4749401780aa00141b3835906de0d0c0608017034a038c77082ad02ae12ec7728ee9056a1624773977d02f10ad677486431dd5055e0ab80c0855b01541ac80e306de0d9c77081a5002e030400480050686) (q (ReplayFast.packedGroup 6 0xf2c1e6802b220e12c406c8401129101c604280050092014c016801702820a4c1a180f9011e013c0388911129e42941bd83cd020a0f2c0154105a1ea48c483c4071805a22ec49e817100e2254a047c43b02820a4c44688971176272448a808e81f310ec02884992b0d02060028085002e016404890a512220dbc6cc804900a600241a180808123012400b83cb079a00ac876408180821dac0168141117627240b98797041a086c20482e723ba43b4bdf84f080b3005c042876b00920014029802d02820a4c004836f06864c046cc809100b2085c07c91e1020a13d40b990ed1176499404091c9087a014434b95f92a8e239c29784d924ee4742040c0050092085c029802d0686005c0a08173117a1e24042863b06f648c48508127009e0b14040410581220d0c002801700a60124042930106de366472080f980b2085c0a093ab050612c48fd40598ed600b40a08fdb1f8212c402c93ab08a6036410a893d105a26540a4409180920214418836f260236640298017000a0d0c048815710621dac7df84ab02190246024808510620dbc9808d99002e1dac02980050686024406180d91cf23dca06cc4b10219030e418815681230dbc9808d9901860d0c002808500920bc44188017042e08441e5964f0ed6014c0168141052600241b38359081a4274aaa82fb0122013c34c82c51b1a282c476889111d2028cb3840918aba024484d40c3809202141b793011b32005c002805300120db41a1839b10621dac01681410526179c2e187970c1a3ef40dd89c9139a367448892b9129e42941e783fd01863ee40f28fb7087e1bc4b9788e70eaa1ca434a86992bf9030e4b1876b0526110472995390bc6580c7db86f12e5e239c3aa87290d321efa059c2ed05e23df2042c36f010a02cc98091d8816702cc0428049000a014c016801700120d9c1ac836f068607240618491097236ac06c91e28187001402980b3010a012400b800906ce0d641b780c326020724016834301b345f40a08fc3042e0bc40b588bb117e497c458929f21de10348e98fcd2ac1030e042836f2602012402a8005068613340618fc3042e17f2061c085000a014c0e480b30092002402a835906de0db4061810905ce382c01596d9157d030e5808087078a4c5ca0880f71aea2c9a059c08506de02a698091e4810b0014029801702820dbc1a1844b010a48240e484af26ca11c46cc917d2531021602984ab06de0014004801700a601241a18681005a05049d5936508a6083410d8217039224f49018fd724be0104173910301b25efc8fb404980a6001400b814100aa0d9c1b7834300924704980919f0d0202147e88365236902161b3836f00924704980919f00aa00141ac8343010a45f47d985190aa102161b7836700924c048cf8053095e46d2024c08506860d9c002801700a601249808537015202cc061408586860d9c002801700a601249808537015202cc082919b01f200b40a0812702e227d445e837b0f12021403f82a500965ffc847410586ce4c041a18005002e014c0248537015202cc168919681f30d9c9808343000a005c02980490a6e02a405981c9232d02ce3b5802d028214644e9814d1b8e0a0c49e8943105624444cf894f214a54c4056843b096201c4c08985d29d102a6980804900a6005c0028367068603248ce89c3233a10ec71d85370ed600b40a08e772526371c14184ab127a070c0dd975b07d2244443a8231214901261b380491f62568c1b380491f6238ec00b876b000a014c01681410526002402a8343233a14dc21d80a9237a3de430689cf12922254bad8875127a08340e181bb0fae244417390a50ede43740f88231009a188c98c86f50d26398a054c367009245f47d8404986ce02cc054820d000a014c00b80090092047c07c810b26020412085c4ab1129041607b8fa480930d9c00280530166012407cc1c922fa3eaa024c34306ce001400480170282014c059836f0d1219fc0168055009203e4354817111862744a9887d52892001c2db40f98092369444a810a80931a2401681410092119425d849102e205d445e89170f12253c03f837b00965ffc84840b3a60202a4106867f002e1dac0298009000a0d9c1a18179092202b47d2919b008203e49f08367001204143798fa500820014029802d002e050414991950166423c35a872501ee04d47214179802e0014029805506ce0d0c0bc9761015905e61a18367000a0154004801700a602a410681790cfe1dac7d2919b020a01049f083670de60014029802d002e050414991950166652484741799aee03e2082cfa505ce433a07cc67f0ed600b40a08293015a3e948cd80f905ce1bcc86740ad8cfe1dac01683e912a65d6c4158829127a251c49f88c5015903e67d29193008210f4028869711c2226c05180f8815319fc00b876b000a014c01681410526002402a8367068602a4379810502f206946d5919b2ec21d5c0b981d51176557c8c941a58cfe005c0028053005a0d0c2f3836700aa005c05486f302f2132c24881050cfe1dac41781a523361d5c0eac00500a600b400b814100aa0d9c1a193b902e60dec45e9231249e423c69789fc834b124400b876b000a014c016814105260d9c1b78343277205cc1bd88bb11862744a989231034a239c22081d5235e16248d541d5aade13e475f41a5805a05040b988c313a2) (ReplayFast.packedGroup 6 0x635a103cac7040e0054142803b01360184221883d22b20492103c39b158e04cc043830f09464a14c1b88632fd50816315860a828b0514bd18dd2840307f4209824883cb00640108ec683ab09e469c41c3806e39c20dfc3f92b2106ee42b974a834b07c41ec418f837e071cc75417982d2000a0bac73d321d05c652b85571795024604e8c3d187630fc5b480872ece2ba40488dbf25025cc44c68989181e23344eb831517fe1cbc0b8841113d2306c11796a30f72490c0908173863e1e140b180d882e330fc61396570fae50e2048c171184e2fbc61f808715d209fcbb38c3b07260ffc65e866103c6184430e8c3918660244317923301de16443004171810e0a3461d81fd0826198408885c1191252b4a93415782ae32320b5cd230a55055e0688bc4829b021c18e4149b08605241df87c702ae05340b5951b08490536145888903524e3c1df8869029a62c20b5c28b1112503c1df85b307720c34a048adb069d055e14588890352503c9c783bf07c238ac13a83b900c505367228a60829306a4145952c828b5734bc1983682830d241a58000824b31bc18d8aa8812b072404a412184ee59e2086c31f0f0a0362085ce7f164902f605e927882131e1473a410599e65cfa081c03d02890386b8488fe81bb001498940d9800a0de2041c00527d10156a638705031d002e28f98228007048481b8055010640d40018f5100a6250495c8399213a3fd2001c44b000640640058ead010640d481b87570952142c81887e7088e000494292b706861964299400380064c2a041c083206e002c7568055281a0bec02f8e6d1fea02048be8f5081031a0411c405580163ab4912800b1d5a00ec040903500aa124424b80dc80ab3f9c81a869901c2002c75692850a2e015400090190fc20b0c6c94083894e40c2005c4ab01b240dc34081051ea214644e28947116e049c4e589bd00163fd46ff909d1fce040c02790370d0204147a88519138a24fc9278947115624f4920802f01050416017903725ea24fc927810481070b1434c8d732496020c99d901906f606e43ea8005079104168be9035206e111c03e800120321f8416387570d9d036681b868101b242747fa8303052245f4223807d261640d4000901906861f841638105127e493c36786cd0e2619642a54105a06e00bc97a40d99fce03640849035001204141609018821300bc81b850b045104167f3804f206e45f43e08f5081b3013c81b86810e9a1c544e2893d2482041480c8649058240d4b8f917d01b104160278081001240d45ca831c81c3142c81b4081810240dc28581208103020400a8ead0922047c81b930120561a044e28947116e03847a889bd1fea42747f3804f130a0b14081c2c1020a40d2070c081002a4c04bbf4081a60240dc815868101c2040c9128ead138a251c45b831b023e45f47a893ff137a3fd40408fe7009e55c4160810580124062081c0e120560c6c08f9037206a1d5c689810302663ab44388d7b045214bc7f3980b205a3744163807d2031040e18d80e1206e1d5c646902b023e3d4419d852900661c143ba83050a5e30ec7f38347058a3ab2070c0e1205503e6849856314f1038625580e1244a3ab206ed7db205903660938f5081870c141f3842f086203741a740b38166442c1758fde8157011c01f852c81472e2c0688bf6812364e426f9616810b0eb4b1940818d560c14a6d828d063901f6002930a80ef20bc32940718fc2000202dc68105de1fd4adc4059a5d612b471c40538cfa64d2024c1c7091900ae54f8457155d005e21987ba802700149424009a4f600161a1836f06ce001400b814100a60124042801300b6002410b8401214a245c46189ef22fa1442004c059005602140028053005a005c0a0834300124c048e491d7039227bc4fa9629117a0dec048878924623f04850804f00e20b92004d301002645f40298051087a01640158005005a005c0a0829300120d9c1ac83432a8e3f0479c80ab081a474202dd30100b200ac009808500920014029802d002e0504149800906ce0d641b6834322fa01dc7e0805b081a42748e890a1087e02ac027954680e300242488dab0056015472a405ba1da0f3410882eb22fa3be202cc08500920014029802d002e0d0c25586832bb900ae0098689002e02143b58049052600141a1867f106201643a6805b139227444a29301005610ec086929309221c1c092405b8686005c02480850cfe016a02cc343000a005c02980850cfe0124418821900264c04015964f00fa45f472b402b8686001400b8053010a19fc02488310432004c8be867f01863eea009c017010a1dac024800500a600b4004834300b201c433f88310102028c01580d90026179c3cb820d13920b9c488896321d242941fe8757040a1bac92b928b01763a042f1928921c9004e418867f0ed60bb41e686f3214a081c48989af139223ec38e879105ae1ae40098e1e811f0c6c0438af28057023c01540a3906219fc10d85e6811f0204024808500e220c402c80170ed6002402a800506860434b278e79041a0b9cba4402b8092021403888310cfe005c3b58005068600ac8528911020500ae04080590092005c1e583cd005643aa040d5a300b101c602c95a300b201040428017001200141b78d99010201c4051808f214a245c46195c4811f016400b80850ed6012402980050686))) (q (ReplayFast.packedGroup 6 0x1244536855b0ac60c0c0978a7714b6185470393b531d10c061d4856514b60c6c199412f825e0c0453c430399320c6c53843018f1e321a17bc81b1bc10bb607c97e71b990b9e38c8ffc81ff0014942930b01fd0b960b481970f720c841bf812085ab20344f6938285a307c4a4d42c78266027a115c0870b41070e1338087297d0556163828b02aa0b4416a81c30042110c115896885ab0b1c3228154858f0554043848703d1070e00d81c282ab055414583353086021c9eb82d705aa1b9cbed82c685ab0a2c0f592b5034e2cc46d593b305a1083e04381e9056a16f20aac20f02a90b46c218335003e0554043847d0dce4c0424d42c78b8a126a0aac2d102aa0b1a168c28b010e061c16a415582aa5e7c043815505160b440c382b482ab610cc8d82e5051610e4430833532360bb4043815505cd0bb66678bab081231c2173c2e7080e29542b38bc485cf30fc1d58d2902550b966218a9482ab06ac0aa85ca858f0cd4c2186e7010e08ec1638db8847708ec55242d7810e0b560f482b505a300ec2de42cbb2b6380a163d2f706490a4624a809a84cf00ec1339358850b160c6ca427d849a4db400840d5835254f2069c0d301a908ee2b38d308257475477d812b140508a630a8a76837b51fc7cf41318a260d7a062ca83150102e60de8c450c3a317a04cc2a107c618fa018c031005a3a42021c3c103d1002e021800a80f301b40534063a57a4afc16a405380a64c0480d4053a04e007c02987570189014e0298f4f00c63fcc22580b922fa4092031c0531e9e08ec0988eab204e1a0437980630e3e26bc92f90270de61a0411d844b143245f4333902500f2116ca0482fb24b5018e0988eab204e1bcc0298f4f0082112c1769225203240940998a19250a0d74254807914a2199c93a93592712018c70281a9254a408c04c88a1098504c60298f4f0476010401784ab026245f481282291fca111c9858001204e1bcc1768e052032408c1ae82432f7e407c55b827d203a61b4918413180a63d3c098823b8a16409a098d17d204a19f47138941257256e48134053803e014c062d2252049014e225805312824ae400f9027073204c403c8ff32032017c17892a9203e0314b02413180a6250495c850d07323fcc0988285213a3f92098c05312824ae41cc8ff30896030c03cd01b0eae12a433e8fe50d3200ec03c8f4f310a24fc92786c92aae00043ef9020812f00ec95983b10b42025a03cd01b1fca1a642858757095219f405c8a031fe61a3437980011c0a408c03c901910620bb44f3407994061a340008ff30de604cc7f2828f203610ec1f895c9200e407c3b5807911c102e681380412036142c25487570cf202e484e8fe5050a04cc50c813129624a14334868d041a4e64691800103fa35bc20b87810946406411d80551062408c2929649089a178c31242859d5642141144201850e080213ed5a50a62255c4a6426f8d6a01ac6c7414f807e053c5f4421baa3e214c3ff41fb9082210c15041f7850a510ca6181fb049905c644087a12fd221220a5cd412f620412094c1f1059e0c02066d45711c5004607d82cb15a20b1c10d8bcd0bae0a4418d8a57170a01d4137827d280623244b7950d0ad623344c688cf11725a9c23381990f6e281c50481712f924c1446f861101fa09ac5d3812908560334463887d2cca052c00885e90ed2394c35e86bf179e25b4929927d03ee19945ea873128710b2e148831b11160b2c35b92c502e10b2e1488317174e0b1c43e82cb170a086c5e68abd17660b4403789b285a30b1c43e8b8504362f34165826f0f6e0b5c3f742cb84362f342e882c68523086c5e682c70ba22f441688bd104de0b1c10d8bcd0f6e1f545c2961f1cd2276c4ba887b010e0a34568950d2d3a15ac23382cb002a09fc94a958b0c220a440b1983722b207b43a29183098e350c2d242cb97a209bc163821b179a1edc3ea8b852c3e39a40438ad113ba23dc5de807b059509be172826f17650b9616383a5170909be163826f15a22e141d58bad0583061c155426f85ca0b1a10dc21b177a09bc52b831b0ac62f42137c2e704370c0c17b8a57058e2e1410d8ad100ea05c423d97e7260a2e9c13782c117661f4495d42c1875e1ee4c4e819705464cc210dc30311160b041458d8704350c0e5e882d105ef0c6c148811127e211ec00a828d03da460c26242c7858e295c18182f717a22f4c1e1828d0ac62ef400a8291060b4c2c0f6430385ee2f445e983030ac62ef400a81ba8607295c163c2c705ef2f4c5168bcb32220c6c52b82e78aca2ef2172c3af17090b5e4ee88f705950b060d5828b05ae222c1608d8703cd0b5e5e8808705a3159c52b42c78ace2f42160c3c125090ade0c3877e856b0984c6a42ad90be10c41f742ab851606a42f84155810e06ac953931b03ce018464b8154854f0a9c25784ad1e850a9e8f084b91e450a96248831b013e0a94989930b24f6297a152c0050922140a149c2a110365a3204ccd7d2f7d00deaa28037013257ac4c384428523103cb13428386b6514a12fc4c1003d08e6569801e8463108431b8779050e221421c857d06b6510c19f41d983b2075c00f422f903237f207cc0f90aca424a033c067057908966c0966e84370a2ca9240d581aa03ea10cc4ad08d5085e0888541307508561ef9374842308441d783b2842313dc5ad420f8302) (q (ReplayFast.packedGroup 6 0x23544bd82412e762074a1d85af18ad08860f68c61063629a42ab8c51111615846248565187a0c5c39e84db044208b4120c73d258a0c944108e72845b1c1402a82bf2589088610381ed18c20c6c534855718a21cf4c0e982e83db05d46328207171a2fe42048879197609ec389855f2e86158c2aa8c49051a30f46288575062a005408881ed1ec6301c06480ed06fa09446178c5d3272137c1f987cd2d2d05d60ba8c612e860884442828d082a029c07f806d062a005408881ed1ec64dfc1418e74844305d463082210abe3122110cc2f17f205d46308207171a5d0c2b18555051a30f46288315002a1ba460381ed18ba03241c8421f902e18a4b264175863629a410f831b14d205d42ab8c5082eb2fe418d8a6902ea159461e4175862e301c441873d063629a41038b8d01a213ac150817518ba0e446178415325105d63168174840f081c6248561044229a2103cbf9044229a4ba185650aae318461e8c51040e222c39e98bb2eae0c5cc738c6507ea301c61782cf0c6a08b422c8c5d0c2a0bd4267945a845b222cbf5930a84430c6c63085630aaa157c61e8c51189200545eb4207863629a4103821f8ac23122103c31b14d20a1c21686352886081c22b852d299a03a42ab8027289e314210dc98d1316233446b81d304ae0882103c31b187a15945344139819217949fe410588860a4202dc05b19a6086c0088207051a04145ae805b16b22c0c389856312160c545a28111162e005409c8f6300d22cf41ff82cf21ba10b4865406981ca03ac088828d320e11bcc70976f246e01a210dc28d020a2d7402d8b5916061c4c43b862104f610242b1890b062a2d140888b17002a04e4397825d01923d8c59e825116ae58b4208930a82ff5c4c06c410595d6016c5ac81050d861b145ad821b168904160bf8433043e2d6c9a28104843f041402d8b5902fe0e6c1da8b33043e0c5458b825b054623d4164417f82fe107c082421f80b6334a10dc7a100b62d643f88567148604ee00a8856825f514c4284105960604bc0bf930b2626221493d928528a60a5c429801b027614e438184cd020905fe02d8b5901b6159c521413b910a39d4a26884a825f2c0c575805b110a1054210842d085e2cf4008813b01a2290c18a8b17059e04ba0a5c2e10cc6006c01082912e8104be064899b24f64a149899555053a388414b829903da24ec00e874b1fe6611c91d90cb0c7e04ba09dc421002210542168885164a2bac02d8b5902760c5407b899b24f64a1471082970b8e00741868dad0c7e05fcaf895b082772cf40f883f5164a2c0c58b82cf05e6241c48088dd121224a4094975107aa094c5a9821f05d20d149858f6e80b70c6c521813b00b60fd420a8421167a004458180d1062e2c5c08082cf02522404179410b890e000a02dc10b0636290c3a6831715d62c0c10d814b26264c2c942829d28a21fcc273822d1db6016c173414b960604ec085814b1649086e085927a82970fdc2018b3d04ca004209dc10b164a2d740a5821b02762bac581840524f60c5c248874d00de4c4c985829d28a21fcc76d84e709420b9a116c20d01a203dc93d829d09cd04ee085928502962d740858b250636290c18b8b03080a4c4c98594510fe63a447898ecf01a204ea10dc31b168a1594521414b866e10bc10d8b5d02162c9418d8a43160608b400880f701a20a942ab8b4516a664445ad88670f1a052c1e48fa2845b104c59e8b0307ea2d7411686110c562d5c0fa8311278615ac9808240862320340858b25130625ec49989e307b264fc1998b5a845b352c0c5822d06360bde3dd885684370fd45ae810b04360a1c2098b03167a0bdc308831103fe4c2c7108246866f042ca29433382162c94445833285ef203418d8a430502042c592888b27a21e143c68b5b05ee0cce18f832116660ef418b939285ef0c6c521828110f219344c4892907ae0b3c77f421b87ea2d74a6b831b14860a040858b250aae2d4c2b28b4532222d6c43388d082170c6c521810b04360fd420f841d08222c0c5ae80111b6e2cf210dc10b0636290c10d8b5b10fa0bdc13987af00222c0c3cf80d116722d5ca7d83fd293e2cf217bc00516ba042c445831b14865fac58180f705ee004210dc10b0636290cbfa83c30f520044ba7821b16062d7417bc0d108123eaa132d49f046252ea085c88b02162d5408283c3326d042e199875d000a007c17b84bf16a6151c1328333000a007c17b8b53097e62cc36f957f307a2c0c18d8a4311165fac00880d101ee2bac18b84391c1a107c108810b30f23e72199c88b0636290c962855716a50bde18d85571485042e308831128de15ec240951d05ee042c22e87b10b390bde18882f729ad0cb65558ab080b319f402c43278cce19bc15987ca864b1b54a68418399ae060a08ac115004e33a49364323b06e0d1a094c909125204a2181c01503d90c06a0297830ec108a6a918ce8815b0d34056412f85de42bc341834d05de37b405290ae820f21e418085db2cee03ec09783230aca09fc1a1849114b6041c1de8a7b0f1a158c36387ed14f2276c2ad8c87132208a2083c4910aca041c07c888b062e639c44c41078922296c43c827f0bb629d408388cd0ac6156c07c8c87131a08a6181878f04521932191c5db09220c8a097c5db06021244097832381fe04aa097c5db060259dc07d856504fe) (ReplayFast.packedGroup 6 0x32bc65680d3030a31ca069ccad01a603ec03d8ca500522c242e9827f033205a40d288cd0606074a0d2ccad01a603ec1fc8029161205a40d78855029a32bc46c892d169609ac0d28ca918f60c7c40b81b0835f05346578cad01a603ec444807b194a00a458485d3035e31cc3d081b50c2e591c65441b584fe193496081be835f32b40a68caf030b107c578414d995a034c07d807b194a00a458485d304fe13cc43c92810c4226244c5892911ae26840a281bf08022034924886f28c2618ca18922b0ed61e54ae792bc828b01ec65280291612174c940898d119a22240cc8c83028a31cc1e1841113d2029c63d8a7917ee0e8c03a94ea828b01ec65280291612174c181967681a722240a28c8301a6639a0a2d7f518e600a45848145060605260148b0900f632942e9812a828b051465797f518e601ec652839b077a31eca85842d0c6a09246544145828a5fd4639888900f63294c6c86390f4262ec318822f077a32a4641949d18f50516bfa8c7307ea58e40a28caf0c7204ba0a2c3fb1906034e31a93bf040100a6769802918e60f040698a2b1959034e76980d3055631ea069c07b194a17440148c730782034c09540299da6021c53c807b194a05146568ed70ba21edc014839b07762fdc63d8565191a052448e89d529c6583c6068785162a32ba0a4c07b194a1744a898c6d0292276c4ba94232ff237320a4c39b29160c7ca71842d192900a603d8ca5028a32b42e883431da60aac014812a828b0a2c769808702920f1c70181e903ce05140c28093063a5c3416f9234828b01ec6528c8d0b9e0512070c0e12c75051609580f985e62fda069c3a517ed01ee03d8b09010e0bb40a6407b80f60bb418e40a1875e2fda03dc0f9195a034c0508c8d01fe62ec657810718e610745fb84830dce0ebc03d81bd1cce0324b9940a181a600540da8315035e044410b8145014106be00a81af01a506d60698015036a06bc00a8bd730a611ec41e8d6a835f15b40e740f984a21f1444487fd0f525fda069c0d3195e03ec0dc887901f20644656960724e62634466891f13ae06bc1da821a835f034c65780fb01f206446569273131224a44c689d7123e23340dc960710f206bc10dcc7b29f21ee4c4e985917ed06be17b92a483231f143d48889067103e607d80d3195e06e4639840702d25cc465681af060603e42169323000503e60298191003d034e0698c7301f222043d183c332a903e665680d318e603e407d4121874e048207cc0f918f6086c4c4897b13d2087c6418ca903e2204430b91a30be5086e2ee98e328de32a20cbc5dd131a638c10f8ca881f30e9c2ee80050255034e07d81690606034c07c81b9032e581c2ed97c3191a4894bf488570ce1065ea578ca9025603fc0cb97e9085a19c20cbc61704ee32b4c7191770436064c06492bb1942153457d8c9881f305a413b81b90fa21f1463d8cad1dae581c0cb96f505ca45dc3c283511905034e07d80f907ea034cc948c0c81a729e4181888501f603e41fa83f9190620643388565191a06e4b038cad02d209dca578ca90c2e638c8bb821b0326034c9b1863324ce1612181c3a917ed03e653c8c0d05da373407c8c6d0dd2040465497b10c2e07ccafb8c7a85ef0c7c197924919050bd6a45892501c507b60f68fac85e70eac1ce83a9195a31ec0a48b0881a7034c0688c98825332c409442e78f86201205cc61105ce02e421085f93175062e1d6805481730b9c2798611017207fc69f818b26166492174c42d04930a1c0ff93bf0491062e174861105ce13cc05c81ff050e062c1988287003e4efc42b824883170a1c0ff9445048e062c17b42e9863618742af8c6285cf3b045c4821f28a6221468742e188ae080e313940a82e318cc0b8418591120f1c103406d81b60a3407f830300d9056e310815b01a2618a098c31b010e080c3738865084604c470a8abf075e36acc1a916482630c6c0998087040601bc373848305c206f40c2813123f50b8618d8865010e080c289805b1936177c04381850255010e049804285bb1744a71937301c505060a0834d00050b46164800100060d2c80942c98592448c1aa80c085930d245db42bfa9ee1cac09542a58952142cc37429d800a007a144c2f1172d02d6985800531b602d212ec1ff0a9d03ce25184c2816b4c2c002917d00820c6c07b8bbb0a7a03cc6d7825d016a28649808667003e094c64b828b05074964b7e42718012007a135c3f905a10996203992684bb1cf467741b3800a2d82050c1b30141077601981dc84b737c4144425382664bca128c0090e9108fe01f823e84830dcc1ba800083c3175c0f0422d8ac234da0eec2ef03b905f624f817c844309ec16e4207857609c204cccc9071a0262101c0ff013d019654f84df28e6080c33384610a4e019443492330c0e14f4cab406589be48bc032826b3091080e26f82032dd2349c231852483db10b47ce417581a629ec06b8a588253385464d405582ea31941038b8d03da318418d8a6917f203442048cbb062e301c0808055185e5a8409488d480ab08840f68c61063629a42ab8c51111615846248565187a0c5c39e82410e0a015411692c524da11ec48c981d04d6215cc45424183da31840ba8c65040e2e3418d8a6917f203442ab8c51111615846248565187a0c5c603873d081221e465d83f318ba07cc5a494fb1cba)))) (q (q (ReplayFast.packedGroup 6 0xc540478b8b04ee00e4631828d294e0994113825703de316c0648823085a10c4b98834f00aa02a49409677131a0e7c4668c2103a21f1c1cb806f2e8102a604785d31c5101e618a8c050072318c0348b8b0812023c13b8c2d101a544449889291322278c216843110f21884c7492731076174c02a878532aa3152036c029062a30140478069171609dc01c8c63188e02e406b806d082251f4616406d817200e463180691716023c60a91cb11b6241417c406980d2104c616802900720c5460282cf00da03bc1219541188e108c05c910480db01a42098c2d00520c5460282cf007210741468087029601b462384231ef6143498990ec80db01a420e92850ad901a601c8c63051a023c04380692e9600a418a8c0500da01e40548c2d02960ffc16790bd28ce571a054c635022501e60368069011e5d2c02a85dd04fe00a4053803918c6311c21180b9197a30b443594f1243101b60348315180a023cba580550bba09fc01480a710be00e463180ef01ca03ac0968c47084602e4b838cbd131230b44849537059a517ca1b8c4e80d303fc00a93bf0072318c0438315086a01e460280291d2a396c08884231ec601a4c908c2c8073221401c8b8b0c621084c5d863700da03fc0fb807901de11fcbb7403981523054014808f080605a401c80db277e000a01cc08f015230540b48087085a030401c801e818310b40548c15011e014cae3839f18421f1c2c740a9800a5e22050c01900420ac4a12409b8a1a1392048c5650ac6292a041d3db0a45017e04694b2807300e4148823708d9016601c9254802f00ec009922510064c0450192850cce19ac00b8015063a135c046828b02ee28bc013805f00b20aac15a92590fa6020c18482db0682036421882b70541020e00a831d1406199c9809225047a5bf202cc28b002600ec0eb805880bf0b049c44059817a1c846c34017a50a4c049128013100600ec00b81c301360084011806100ba012c04f82c7062a5e24098897d0a5201646da8705061e137c04884830166611c10582c3213101664019207231e2484bb3972100f61c4c17f404b851605546b182d6802f489400b81c3215a004c06f4017815200ec14b9225242200148c88017215a0b0c0504017802e058c12091c106c203049129211002a121c7ef805f04ce42740c1910b016648248ff857102c1005e01d8017248e484200bc0d304ce42b4904930123ca000401a84a323de1a8401d8291009600540e284910432016449e919124ca020c00b84790cd612f206fd211057e200c8c882c300a9034e01d92472422004c8c880a1058642b4155938881430afc4018054810b367c6cd407b810e0c6c723404d86be3f6a014c0d3005229e42b08c98805301341cd807b002a06ec0148b09014232b203dc0d31ccd01360148b09010a09dc0698c9900f632940cc8a131422174c30f80df020e32bc94088791c3626344c4898b02ce059446689291342500c0978cad028a109c406886f249250c40f88401251a48aca98804d139104be13b85d3250226344669403131225ec4eb89731c3621e43db95010f0e1e2ca86969d2fe601442528697025e15e44b2894b0a9a11da097d3fd09a2134c4a8410781be31cc04280d31932187c03d8ca500522c242e982770332209c10f8ca9020e32b476b87b705ba065c94a88cd12e65764b4e831900a212942a68992820f037c63980d332ce303206fc0d3068630340e78e67051a0054182408581f6021465697f501be32bc21080f98c6e04ba06fc0df01f6021465697f518e600a4584807b194a09fc2e998e9131a233448f80f90292500c1de8bf718f601d4a898a79062a31b207cc0fb010a32b4bfa80f918e5037e069861d1931021607d807b194a034c64c8029161209fc43e8085195e636431884211952184ca4382dc810b21f40148b0904fe01ec65285d701a632640cc97070c3a26344eb808518e6107406f8c7b074e0bd48bb817305b9037e0148b0901a63264b83807b194a175c43e898d13ae021463989732d3a119c4c4897b0c3a09fc0cc89e93212320c431842701be32a42a6941703ea328426785491139037e03d8ca500522c242eb887d01a63264b83898d13ae0214639990910be25cca86856b0409034e06f8caf01a621f403d8ca50f6e00a458485d304fe13cc50881070c2218d431397c901f632a44c689892e62202c0f98485119a25cc48f89d712f631ccb4e93fd029a31ec4f48c8310de5184a1c869b17bd05360f9880b10fa1edc2e9827f08520e9cae0989d29f22ab4c82851d0b5a0b1417e89fe820f0694002814d01be32bc069887d00f632943ea80291612174c13f8c732e621e34083808501f64e9c16e85bf1c7e061464641a5829a05220c2c9db02c61854233806f12ea32a4718950d2d164eeca8a414d81a600a40508b0881bf034c0148b0901420534654863301a600a4584827f00f6329406f86b7030a323425b849d2d4d061622b887d0ba609fc0f0898d1ace03ec14384212886115ca259903299a4d1c29280e91bbe32da06fc14d195218cc069887d00f632943db80291612174c13f958b101e27c494a816308ce01bc30b80fb084215b406f8dcd268e151a0a6c0d310fa01ec65287b700522c242e9827f03322214318821f01f631cc0b483ad2d7e1e14b2340d3995a053465780d31906105466a40d3829a) (q (ReplayFast.packedGroup 6 0x1bc26391bd00d64bd44a388b7015d014603780b10116652402840b1a3361a042858329128e22dc0378077098e01ac057d5cd021e02bc07380ed0a42009c09a814f02b2555c2d240af9f5e26f4c1890da80ef466c340850b0652251c45b806f00a2041cc1891b721b614844de8fae80a35d848cd8f11005e4bd449e92650a16047c8d080511bfe64cc05780770a5e11d42e991b0815f4fe407f915e80ef3c448cd9761005e4bd44a388b700ee3ebc29489bd13e6436a03bd19b0a165d8408f8f1100a264cc6ff802f25ea250c4cf893d24ca38dc06480ed01de01dc8db97bf234e14c40be8bbf08ea02c4057827f0332033203bc07d088e4c2c8af91bf06860ebc03b4107b016184429680ef0a4a5d8426f8ad510a21ebcb3940e5a602486a06ac78506a60b242d8915e81231b7c9ee404b80960242059d2c50249024618d809e81070c6c05940738fce38d2036d3010636124423e849a808f1244c1a849a807b02440ed402b952e18545484025878e03549c78087004a03940f281e91c0600f4260927910061a2c444806d063a020c0394025804a011c01e81e8804b04347da80230d4a00ac0834023804a008c31e410d9006166c10740d5878e03540a9810d0b3616444018e5f0d0e044c1bb802b808e021c569802b03d6069c6774113878e03542cd825f100503561e381130ef2079c3d480d48227044c0f48ad31005044ec58810d078a093a086c3c71bde165c083cad303d103aea72812a81cb166c11c880281bf0c5c04b40a5869a029206bcdb9010a12cc5a740d38042006c14840c18422112205cc0bb305d02ce003809e81530b3c9f296a503e20ff442a94c08147101c0bc406786162ae4033400787820a5c00980068087010c0598fb2814342e41758f8c800f02d41e082990cd2001c13893010036222c96295930249001e1e0800680f30eb4095406d91120b9a021c0b3303100fe0a88002800f4c04a298006807301b4631803f00aa010c03c85dd0ba22bcc62a828b0072286c0548187080e305201cc0a1007e015403c85dd15e6176461d85d118aa06ac0368c630086083443c803914ce0a041dd83c1184230541ab84070f1a30b405c8c5b014634e205cc20932a6208c511962d0c1e11ec93b40a1807e015403c85d118aa17745798043041a01b463188790072299c1fa80a907760f046108c1506ae1e3461680a30ac207540508c46815300fc02a80790bba2bcc14585d118aa01b463180430c4200e453382811436058c0c38c150ac20b541118c47185a02865118c5a80f301b463180430c4200fc02a80392502262c4d08079182a101c41f933f1016316c21180a9013901e601c8a6700da318c02192811316235c5068281141e0d0c0ad8c2d13d230844c6891f00f22bcc14580a10736061c50d8c55034200fc02a87b701720c7c1c1841112e6508c115855705f615944ff40b98516104421c818717c60ab43d88a0326b5028603c8af3051601b463180432502262c46b898d13ae247c01f80550072299c1408a0f141a5b7c60a815b030e0f046168a1b13d2104462a8c2114020434a45407980da318c02192811316235c4c689d7119a00fc02a88790072299c1408a0f141a5cc460a815b185a27a42088c210f725a8c1d3812102e61faa021c0b9000a010a034c6151409010e021806915e600fc03c406980862e2c14380b9031a00fc02a83c1143631542e8812a808702e45c58287031a00e41cd97eb10c60284579806902ee010c10e40a1807202e45c5839b063a5fac4318861083a0a1c0c6803f00aa299c1d38c210142158462386352c7a06240bd98b7022902e65c5803f00aa305405c83ad07422bcc6108181055502e6014806d18c63054202803f00aa1e3401c8a6701722bcc71e96c30aca18546238c3b18b602a601c80a8817301b46318c15171600fc02a803914ce06042b08c470c6a0aac1008c2106ae30b2054c2e12c79023e46e893902722d2201fc03916de00a40368c6310f200e45338281013a58f422b820318b6202c0478b8b014610240f98b491a7223543c2897b11465cec9fe8c210ad6133c2d194130f9a151408c803f177633bc60293f10e4e04047098c54811f00e404e94151c9a4c2a036c03900da03040b8809c80db01b4579921f007201b4579806901522e2c14580b901821ac4047842d003e0c7404680930c7a00946fa963c811f30b460a808f32360eec97d88511842552c40b8321053e4482060c03916dd02e601c863316dd02a60c08637084207e2047c40317ed01b601c8b6f0c6601b4c5c95c680db01a422b863300da1ebc03c97cd06d2169a03cc0550bba04aa036c039037201a40368a67014600a45c58c15080600e40dc806900da2e2c02a85f518b6299c374989880db115c319831d050e221413998bb08420f243589443268e5f5497d863f0f562054409816b25f901a661d80390aca299a01cc069171600e4631808f023e00a4204806d10f201e4ba58055062a5cc42ee9273180a30544c68989119a247c4eb89292a2230b44f48c210f720484c4e94f92d360e9c649816700de37049d1407980da00e46318069171600a42048087277e000c002891a80db00a40348b8b0072318c036862100d201e401c8c631716102405488d71316023c0348b8b04ee00e463198e90bb604ec61d40a9810e01a4208891b182a) (ReplayFast.packedGroup 6 0xfd402b8d2b00ee2f140f98b4d00f603242fa8d31006e107c0c89643009d00de03d8047006e015c6958077178a0fd40648b4d154607cc13d968100c2332cac481691b923adc216807900a501ee03d8047013d01ee5a6804715460fd402b8d2b00ee2f140f9827b2d02018421681571f3a36a474e80798246063a032c3f500ae34ac03b8bc503e6344c5a38015051a01b436980c900ca013a03bc07f00ee021c5a3407780c22d3403d807719fe07f410093bf1a7e58e46658d312c4201e203bc07b00c201dc126808100fa62ea040c06100f6015c695807f1a26184c69980290ff20ffc8dc407b969a09fc03f80571a560fd403d4077969a09fc03f80571a56020403b807b884234cc4328c8d00f601b40f14081831a332c1fb802880ef063466580571a5601fc689861300c201dcb1091ae80ff01fc69998bb08424efc03e96e280ff01fc646828700c201ec0c092d5040233fc0408ccb1a7e0f0415a408183ce0f1c1dd8e2e80ff00542b6407b969a09fc02b8d2b0c2a202c1438061154601ec665818d2fea1074a46962119fe01a41ff898927a224a43c2817e80f72d3402b8d2b0c2a01842028e3d1a62222403d8cff04024efcc73407b969a015c6958615080a38f46988aa300c201dc216809f007201d41d48efc80ef0f2c1a1828700c2510cc0b949119d501aea5d841b04622142030c06100d501b607f8015037601ea035cb4700ae34ac31a8bc503e62a8c140806b1a6621e43088a1d143e2a7c646815708125ff4bec8d390c32235446d88dd0e2e1c344bd88b927fa5cec267856b0ed2151465c81011cba277c0c981470b5e01b40e085771a4a25b492985cd2fe217240d1866508ce34c43da82a90e661f7c351406d833e06540ce8d25169a33ac96f82aa80d718dc5e286331a2601ac5518087169a01b4423884500ca01ec2e98d2501fe6552036c06b154603fc06d406b8c66373a032c31501fe32e406d8c8d082a02a467f405780ae2a8c030c01501fe007a02bc11f1b9e189c032405188ae564a027cbc50c3234ca024c015158d011e2168033803e005600a80ff006500d63ab82a4806748940d68015010e034cbe08033026e0d1c00a8087250a00ec25180b724720c8c8ac853f10c6180c10580a680670d1c9808015010e0c6c07594e5006a00cc61d8d31075e2d32019c087002a2c8c2af808701a6044418a945f026e0054be08133094600cc05b826301821c0cb78820a806b021c912804680670054043803b094625fc4369836805f1d5c8e3402d8a4a14b405d85a7175e1674055802708fe65ba006d301237a466c016802f0d02142c01980351f5e00343a6806d310a250495c92bd01be436a006d19b0a1600cc01a8faf0d0200bc006847d0386468424d9095310a24f49328ab30a5e2a7a006d19b0a1600cc01a8faf007600b424884c300c2128c02482fb0102436c1838517051646fc05e81d9001900d6017848700690126017831c806b003428b91be8067466c016915f2ec200cc86d909d1e22142c340802f212a4fe4027809b2aba3ebc0e3810a80671a042858f110652251c45b802f137a3ebc243800d088e46fa016c02f000a46f40168faf090e4c048cd850b001a59cc8df402da77e00b43f291be805b46f42898213001b000c016844b2ec23c443418785001a0d4c16480d522be2e6c7d79095024e01ac283400d88965d847889293128e2314341802f1c6e00d48af8033038e003409f813d02de066c3fb820d04f2048c7d780f701725a4c066403588965d847888051237a049c04a91b0805b01dc001802d236e0e6c980919b0f0a46f44178db9055d00b6980919b000600b402491ad237a466c00195352246057c3c1861106a60e6c9498943133e1a0c3c28035005e38dc8d888031b72486c0e582af0f2a11c49d4823310521d9409f813d04f603342d4885d01fa161c29d87270bee49b41364049805a46b48de85192a6a448c0af89d3128e22dc01d80c90736112c3c2802f0092022c2cc807f00ae200c6dc804b1ffa2ac404b8df51c01022e8de851913a6251c4628353006a01240b780d123620394067865f0ace4f6203fc02f237a00b48d685192a6a448c0af89d3128e22dc01d839b08961e14024859900ae3ff4501831d0cce0c246dc807f1006039411d407f9006130ca5c8ac100c211ec6e14049839646c2016c02d1e224c048cd91bd0a16012403bc01322bd0126980919b2526251c462803506a6368c8d8402d80de050c980919b005a0144bb0804922bd00b6980806b005a466c28c91bc80a346f48cd806f1f5e5d8405685b1224500b60a1919b0066457c949893d128e22ac462802d00de11043c28dc702da0b245cd9095051e013c44680512ec201fa028c0cb01aa3eba019c1c70b3100be98080870636466c019802f1e22005409980ff1f5e457c286805b0946126c61983af2e9652f2017d1bd0066466c285808700b601bc0178faf00fa007a017c4ab005e4bd44a388b70d02142c037811f137a436c84e909500ee58d2019d19b023e13cc028909500663c44bb0804f237a37fcc998077a7f2457c9df800300d707248d84033826646f48cd8faf0066014484a80870946468424d92f5127a4994559852f061d014603580511e2204cc294405180a246f2035c077002a01ac7884077a37a021c03b82671e2101ae8cd802f0956))) (q (ReplayFast.packedGroup 6 0x49e450d8023103e031a012c2012681002e21097d50c621084c5d8287004a640c9a380eb27da002c07893bf006e3bdc6ef40eb884251049a38631110a0a1c716825b0495039e0028dac81cb01e43898092800f012c38980068117022c2b3808280ef040c29d404b800e159c03b40258c66012c0624007800e009201ec0070079037e00381008073001c01c40db800e04a200bc007002d00a6003802881af001c2c040d5800e120a067c00701d5033600380e6818b001c07240c1800e037a05fc00701b50276003809c816b001c06740b3800e0332058c0072d7102be00380c08153001c05840a7800e02ba052c0070dcd025e00380a88127001c0524091800e331a032c00700c9020e0038b2a80e7001c66e4051800e338a026c00719bd012e12887af0b2a54bc2664015800e00f422b805b0ac2157c0524007802a012c128810b016a222c3b0873900a2001c0268251002a50ac0254051803e00540258457002a094444587610e72042c05a805104c209a4083405184a2005402580b511161d8439c810b009a005402580b50a52094444587610e760c5c085828b011a029c141404d81a60142025c04b000a043c9898015016a0a6414b86690036222c9629592807f3e0499390b0804300bc00f40159116005400980dd0042133405940218012005601080b5021600547e591eb0106035c11c807300990056025810b01aa0c5c44580210122020c06b83af074a016c00a828b020a00fc00f81a9016a024c04691f506021d8436d81cc8123012c048810b01ae025c095822d01ed025e025810b062e031406a888b016a58ac12880d7003e1d8439f81cf2c8200541d282a3012e4ec2041c09100950086980810b09d2339c041801b0042555c14e80d303065cda041c10b19ce00142768669091d012e00f80830095029e05f80a6809b13ec1698e49009904561458a1b2e29044e3d08d9104a2594a088c87d05b9008e00e8022821f00bc138410d8f0a0502082c007066903fe0028538801f2fcc00783552ec103be069820b02090266218830d013103460aa80ee80db37ec55a8e32802303fc0088c9b01a201b2047c08f13d501c603880528217094416c41078a5208a495141038af6654c08185a2802b005454d402b802a00aa01ec0150079025e00a80968203005411d40b9802a02e207fc01502e903de00a832c8017005400540f5802a121a077c015215103b600a8e8e81d7005452940e7802a2a22072c015168d037e00a8a8a81b70054522409d802a0272062c0150189035e00a826c81ab005453140cf802a2aba066c0151519032e00a96c4818700540e240c1802a2dba05ec01509a902de00a98688163005454f40af802a52e2056c01501e902ae00a80f68153005418e40a7802a0472052c0151495028e00a8a86813f005454b409b802a2a1204ac015151d022e00a8a3a810f005453e4085802a29aa040c015147101fe00a8a3e80f7005453f4079802a293a03bc015154d01b600a8ab080cb00545494063802a28da030c015148d015e00a8a4c809f005451a4049802a2a42019ca49002b005401980ff260200d600484cc8063348c37d89e4805f00bc00a809e805f4a14017800502a900be01d88a5005e10bc16b402f80b2077c0aa400384a24c047898f050a165d840068679006200bc7708d7f006a0e6c3f2807d277e3c54748800310e2252405289e101a2077201acf131e0a142c0178ee11de600d47109453000654d478a40359de63c4c782850b2ec200340178ee1068600d497b8de31e2900d67898f050a165d840068679005e000c43880d930ea111c49e89411d22012492f92b900c63b3c1718ec327f200d2018c251001a1d5c789402fa9e200c4128802f0ef24c4c34684b3001a3c4c3ab8f05099a142c012930b261e4ddc02781fb30521eca017c25109663c340068f130eae000c78a87df00c23c1402b84cd10e2142c519802f06a600943488ec31de60e140db4061a62600c6128800d1e261d5c001800506c63bcc78a87e100c200c40d981e9010a02d45ba406184a23c4c1a183631e2a0014779800d0fc2015c33c80610006143c7878085050901860f480851006016c22b80d680af00343ab80031e0a5d84438850b2eb61964519404f8a5a09f2023c92118e231fc6478c9f191500fe0d480c3042a198a01bc525083214b2012c05700c201dc5e29681191a00941cd80ff000a2a8c6658157080601f40f64025804a018401b97cd00ee009401b80db1546055cc8d8b4d191a015cb408bc500c2332c2018169007e3eb201bcc8d004a015c03b9681178a01846998409008e01b401b81551546332c5a68157014636c47d64047991a01dc5e28d33081221e4012827b00ae5a040308d2b29f6078c06481570ff20bbc55190d9002a0c5414697412602597c22f4037804a00dc0aa8b4c806f58842e981911a49009603b80471546055c014804f1996011c55180571a5601dc5e283f51692155c68e88d512f624a401b968100c20094699857d19fe2044a5b839104d62694a0b82cd197233ac18f84cf07764a941894025809e332c02b8d2b00ee2f141fa8b4911ba27ac46a897b006e0a2c032968100c2202c9fe993f099e34c40128524809f00dc145804715460fd402b8d2b00ee2f140f98061083e061c1e08d33009e286c43c81d51ac21e140129770806f) (q (ReplayFast.packedGroup 6 0x2c07c800b001e001c21680050686012c0068e21016e006400183fb18fd002e0078007086a10b4002834307360044089800b28a603ec06a8e753286011a005c42d0022044c0078007086a00141a183bb28a6388406a800a802300441e3800f0096001c21a842d000a0d0ca2980b701fe17ac29a4011801e012c2168005000e03ec06a8010801b0eec1e3800d0889003e00080dd099900360c080188017002c16896e11cea1d1a004c491000e158c0144005800a002a003c097001e001c01080010faa0294216807d26020052003c09d0026001c00680a9018a08f42a286b12681001e00380090095004e0068013047a02a2009c0d10002003c3ea80a50026388c003401594be5d8417882a71c39003e0008017085a094400a9301277e00143f2800f00150066012886a80130004004401581be00540118112802b012c003809d0002005c004c00d085a0024002800b080a3b6a009c00d1d92164a006c025001a004c98085288027003455b80b4801b00349808097061a0c2c00980bb0a4203d40208a190172009c334828704de0972009c001003e025c17d800113e610b43f28b9b277e0014021800b021a004c1aa80a105e23d32009c003007e4492006c2b904a20004006829d052d00360098015012e0c2c1869301000227cc00c801b003a0114015802d086a10dc444800d1b5a0af406c866f1a420962006c923012e5f74006802f01b227a40ae838a805f00cc005402d8056011400e801b0032004c04b830b061a27cc016800d005e0acc01882990cd200d41c3808909de10cc3028274806b002c04b830d12460894019d8dd031500c6022801b01b20a541c68292805f36b415e80d90cde1acc32588f909dd00b600097dd0516039c21c402b80260054218842d085e007400d809706160c3498089f300560a6404c866909de0fcc68784248057011400e801b0032107c208835d052a00ac1938293071e057413a402b857a33b470c40138176004a00ac287002a358c20e8299052e19a400d922309de18ac1234015800200ac56b89f32c72248c00a80af075e029a015c287012e0c3403e842d086a039c1c493bf04b60912013c0b92cba4c2a006c00d00b5009603e8016802b02fc006805b299a18d4143801501d2025ca63811b0a8a09bc2a1802504790056006805b282a00f2006c5610019004e02080ac801b024c0098081007a003402780150066185c13d802700f2115c3198afb318215f406484cf00fe505ca0f93e2804f003402780150066024c204808f29910056049855f017e00f4170805a801b003414381ff0c560ba400f83310186034c3b6400d801a00f401380930abe02fc02d80150c6a00ac29287a50f365c242709951322d00ae05f8015215618d4a0a802d2dd62ebca62823f046a113c262400d8126004c01e800d00660b8405f400d80ae00ac03087b7017a009c005800d00f21e34049880b0c2a00bc4f5899101c6020412a84050ea500ae013800b00ae18d4143800d00f200ac019861501021014072920123720944216920b0fce462a017c00d00f2185440580270016015cc9f8080805718d40ff857b0b3e5222006c057012600343618062801b1084128863700d601fc013800b001a0fdc04040278056009c04080e500f21074143818d0c6a34fca4681ff00fe541c0194027883a0a1cc0786392d8262ec44287ad06e201aca20817b049a06244098097006203a408b80268057024c009c55f00b50046203800c8017025c06080b3002200e403282810046033401594c70a8a5f9c026846709c61384039802f152a035c2b9808300260144005991b019e0e6c1dd86170222042457e401380ca01a44c689730026508c048402f802201cc06680650046044cc21888900a2022c0588075033201a44c688cd040e0e6ca75402ba7e60302011c42d002f000400f40118ace004454a88890022033454a80c1016642ac04a82e1009205c404f8457002e022c065819900460e6c15d82070ce6138407085450a4a03f403d863508565aac0674023952a030405990ab012a0b84065808b02e2027c015827f31d2263446684570256500c0378034802f02cc06080cd00222a5400b82bb0596081c33980e0802f0dac008c567018203340598457002211ecbd88e7b322e15fc262809b0d6e01bc6d38873011500462b380c1019a02cc170804908ae005cc6080110c2e002c0674011819a030422b80173182133c3198567012a1edc3ea80ed01660b8402492010eae00444c6898913ae25ec3f494170f0a21340514011819a0304c718011019d005e2b387d501da005c06080cd01660b840158049004618d49004023813e202c06782210109005e2b3809f0e260212009c2ab00be26ca008c639001650ba000c02f0a2e004c0089225002e025c01d829b0cd64a1415f93010002644cab58023006e094c6dc806d05e220c40148567010d008e0c38a2f022900060098011244a025c01d829b0cd6199c94282bf10064c0426b808d030e28bc14582ab00024c1c50d877f2b2a1f4c055806d00460a241848d2d1b7100469128013260200ec14d92850cce19ac00880f2806f00ec148805d01864c0402c842f00ee03ba008c097100601540c38a2f0516487c15a93071436019c29d959501b600440558fa11fb60b0c7b5400180a6000403887e320b9008e70182b50b46) (ReplayFast.packedGroup 0 0x6005c19580008007001400b40018002002421680050686)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42311 : (runProg 6 (evenMask 217) (s42311,get4 s42311 0) p42311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s42311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3120 u108 108),Z7079,(R u1 Z3 1)⟩,⟨(R u79 Z656 79),Z4081,(R (R Z7844 u108 108) u118 118),(R u79 Z656 79)⟩,⟨Z1510,(R Z5213 u84 84),Z1510,Z1510⟩,⟨Z2338,Z6404,Z2338,Z2338⟩⟩,⟨⟨Z164,(R u127 Z3291 127),(R Z7330 u118 118),Z164⟩,⟨(R u48 (R u15 Z767 15) 48),Z4804,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1799,(R Z5354 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2547 49),(R Z6704 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3527,(R (R Z7481 u108 108) u118 118),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R Z4942 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1931,Z5671,Z1931,Z1931⟩,⟨(R u113 Z2745 113),(R Z6827 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u106 Z498 106),Z3739,(R Z7676 u118 118),(R u106 Z498 106)⟩,⟨Z1366,(R Z5061 u84 84),Z1366,Z1366⟩,⟨(R u106 Z2115 106),Z5988,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2956 113),Z6960,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u127 Z3165 127),(R Z7113 u108 108),(R u65 Z24 65)⟩,⟨Z693,Z4589,Z693,Z693⟩,⟨(R u96 Z1542 96),(R Z5244 u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u48 Z2364 48),(R Z6473 u108 108),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R Z193 u84 84),Z3333,(R Z7360 u118 118),(R Z193 u84 84)⟩,⟨Z917,Z4863,Z917,Z917⟩,⟨Z1826,(R Z5394 u86 86),Z1826,Z1826⟩,⟨(R u49 Z2610 49),(R Z6729 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z354,Z3577,Z7584,Z354⟩,⟨Z1236,Z4967,Z1236,Z1236⟩,⟨Z1959,Z5767,Z1959,Z1959⟩,⟨Z2777,Z6845,Z2777,Z2777⟩⟩,⟨⟨(R u15 Z531 15),Z3791,Z7702,(R u15 Z531 15)⟩,⟨Z1398,(R Z5085 u86 86),Z1398,Z1398⟩,⟨(R (R u106 Z2185 106) u108 108),Z6068,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z3003 106),(R Z6980 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3209,Z7133,(R u82 (R u65 Z67 65) 82)⟩,⟨Z716,Z4741,Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5277 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6536,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3417,Z7425,(R u65 Z237 65)⟩,⟨Z978,Z4901,Z978,Z978⟩,⟨Z1860,Z5486,Z1860,Z1860⟩,⟨Z2664,Z6767,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z414 1),Z3635,Z7620,(R u1 Z414 1)⟩,⟨(R Z1287 u81 81),Z5000,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2024 u104 104),Z5802,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),Z6880,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z574,Z3827,(R Z7732 u118 118),Z574⟩,⟨(R u96 Z1432 96),Z5151,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2229,Z6136,Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R Z6999 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3249 127),(R Z7166 u108 108),(R u65 Z118 65)⟩,⟨(R u79 Z742 79),(R Z4775 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1755 106),(R Z5310 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2519 49),Z6616,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨Z272,Z3460,Z7444,Z272⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4922 u84 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1900,Z5584,Z1900,Z1900⟩,⟨(R Z2695 u84 84),Z6807,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z455,Z3694,(R Z7641 u118 118),Z455⟩,⟨(R u82 Z1322 82),Z5031,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5860,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6920,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z608,Z3868,(R Z7766 u118 118),Z608⟩,⟨Z1479,Z5190,Z1479,Z1479⟩,⟨(R Z2266 u42 42),Z6272,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3086,Z7053,Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3124,Z7096,(R u1 Z7 1)⟩,⟨(R u79 Z660 79),Z4155,(R (R Z7848 u108 108) u118 118),(R u79 Z660 79)⟩,⟨Z1520,(R Z5221 u84 84),Z1520,Z1520⟩,⟨Z2343,Z6428,Z2343,Z2343⟩⟩,⟨⟨Z172,(R u127 (R u96 Z3297 96) 127),(R Z7338 u108 108),Z172⟩,⟨(R u79 Z789 79),Z4816,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1813,(R Z5376 u86 86),Z1813,Z1813⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6715,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3536,Z7487,(R u15 Z320 15)⟩,⟨(R u88 Z1159 88),(R Z4949 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1935 40),Z5701,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2757,Z6831,Z2757,Z2757⟩⟩,⟨⟨Z502,Z3758,(R Z7681 u108 108),Z502⟩,⟨Z1376,(R Z5068 u84 84),Z1376,Z1376⟩,⟨(R u106 Z2167 106),(R Z6012 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2972,(R Z6966 u108 108),Z2972,Z2972⟩⟩⟩,⟨⟨⟨Z35,Z3182,Z7117,Z35⟩,⟨Z697,Z4620,Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5249 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u106 Z2380 106),(R Z6488 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u1 Z200 1),Z3357,(R Z7391 u108 108),(R u1 Z200 1)⟩,⟨Z935,Z4868,Z935,Z935⟩,⟨(R u40 Z1830 40),(R Z5409 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2623 113),Z6735,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3589,Z7588,(R Z374 u24 24)⟩,⟨Z1257,Z4973,Z1257,Z1257⟩,⟨(R (R Z1973 u104 104) u118 118),Z5778,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z2808 63),Z6853,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z544 79),Z3797,Z7711,(R u79 Z544 79)⟩,⟨Z1408,Z5100,Z1408,Z1408⟩,⟨Z2189,Z6085,Z2189,Z2189⟩,⟨(R u106 Z3007 106),Z6986,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z3224 u118 118),(R Z7143 u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨Z720,Z4746,Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5283 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6556,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩⟩,⟨⟨Z247,Z3432,Z7431,Z247⟩,⟨(R (R Z992 u18 18) u24 24),Z4906,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z1868 u108 108),Z5545,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2668,(R Z6777 u118 118),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z423 1),Z3642,(R Z7626 u108 108),(R u1 Z423 1)⟩,⟨Z1294,Z5015,Z1294,Z1294⟩,⟨Z2029,Z5808,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6885,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z580,Z3842,(R Z7739 u118 118),Z580⟩,⟨(R Z1444 u84 84),Z5156,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2238 u108 108),Z6153,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3056 127),Z7013,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3254 127),(R Z7170 u118 118),(R u65 Z129 65)⟩,⟨(R u79 Z747 79),(R Z4782 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,(R Z5318 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2526 113),(R Z6656 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z282,Z3467,Z7449,Z282⟩,⟨(R Z1075 u81 81),(R Z4927 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1918,Z5611,Z1918,Z1918⟩,⟨(R Z2699 u84 84),(R Z6813 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z471,Z3703,(R Z7647 u108 108),Z471⟩,⟨Z1326,Z5044,Z1326,Z1326⟩,⟨(R u40 Z2053 40),Z5872,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u49 Z2920 49),Z6929,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z615 u108 108),Z3876,(R Z7788 u108 108),(R Z615 u108 108)⟩,⟨Z1490,(R (R Z5194 u84 84) u86 86),Z1490,Z1490⟩,⟨Z2302,(R Z6288 u118 118),Z2302,Z2302⟩,⟨Z3092,Z7058,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u63 Z3140 63),(R Z7102 u108 108),(R u1 Z13 1)⟩,⟨Z677,(R Z4301 u86 86),(R Z7852 u118 118),Z677⟩,⟨(R u96 Z1527 96),(R Z5226 u84 84),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2348,Z6440,Z2348,Z2348⟩⟩,⟨⟨Z180,Z3319,Z7344,Z180⟩,⟨(R u49 (R u1 Z830 1) 49),Z4821,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,(R Z5381 u86 86),Z1818,Z1818⟩,⟨Z2594,Z6720,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z335 79),Z3553,(R Z7573 u108 108),(R u79 Z335 79)⟩,⟨Z1171,Z4953,Z1171,Z1171⟩,⟨(R u40 Z1939 40),Z5755,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2767,Z6836,Z2767,Z2767⟩⟩,⟨⟨Z506,Z3762,(R Z7687 u118 118),Z506⟩,⟨(R Z1388 u95 95),(R Z5073 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 Z2171 106),Z6032,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2987,Z6971,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3195,(R Z7123 u108 108),(R u1 Z40 1)⟩,⟨Z706,Z4721,Z706,Z706⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5257 u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2384,Z6512,Z2384,Z2384⟩⟩,⟨⟨(R u1 Z212 1),Z3375,Z7412,(R u1 Z212 1)⟩,⟨Z960,Z4874,Z960,Z960⟩,⟨Z1834,(R Z5417 u86 86),Z1834,Z1834⟩,⟨(R u113 Z2634 113),Z6740,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z390,Z3595,Z7594,Z390⟩,⟨Z1264,Z4981,Z1264,Z1264⟩,⟨(R u40 Z1978 40),Z5786,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2821 63),(R Z6861 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3811,(R Z7724 u108 108),(R u79 Z555 79)⟩,⟨(R Z1416 u32 32),Z5117,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2197,Z6100,Z2197,Z2197⟩,⟨(R u106 Z3011 106),(R Z6990 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3228 u118 118),(R Z7150 u118 118),(R u1 Z92 1)⟩,⟨(R u15 Z726 15),(R Z4752 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1735,(R Z5290 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2510 49),Z6572,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z261,Z3437,Z7435,Z261⟩,⟨Z1031,Z4912,Z1031,Z1031⟩,⟨Z1873,Z5554,Z1873,Z1873⟩,⟨Z2673,Z6783,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z437 65),Z3649,(R Z7630 u118 118),(R u65 Z437 65)⟩,⟨Z1301,Z5020,Z1301,Z1301⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5815,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u40 Z2862 40),Z6890,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z587,Z3848,(R Z7746 u118 118),Z587⟩,⟨Z1464,Z5162,Z1464,Z1464⟩,⟨(R u48 Z2248 48),Z6168,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3063 127),(R Z7027 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨Z150,(R u127 Z3260 127),Z7296,Z150⟩,⟨(R u79 Z753 79),(R Z4790 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1785,(R Z5330 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2531 113),Z6672,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z291,Z3505,Z7453,Z291⟩,⟨Z1096,(R Z4932 u84 84),Z1096,Z1096⟩,⟨Z1923,Z5622,Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6817,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3718,(R Z7655 u108 108),(R Z483 u42 42)⟩,⟨Z1330,Z5049,Z1330,Z1330⟩,⟨Z2102,(R Z5934 u108 108),Z2102,Z2102⟩,⟨(R u49 Z2932 49),Z6935,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3881,Z7805,(R u15 Z621 15)⟩,⟨(R Z1497 u95 95),(R (R Z5199 u84 84) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2317 u47 47),Z6308,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3097,Z7069,Z3097,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3154 127),Z7107,(R u65 Z19 65)⟩,⟨Z689,Z4385,Z689,Z689⟩,⟨Z1533,(R Z5235 u84 84),Z1533,Z1533⟩,⟨Z2356,Z6456,Z2356,Z2356⟩⟩,⟨⟨Z189,Z3324,Z7352,Z189⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z4828,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1822,(R Z5387 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2598 49),Z6725,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3561,Z7578,(R u79 Z344 79)⟩,⟨(R u88 Z1218 88),Z4960,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1943,Z5762,Z1943,Z1943⟩,⟨Z2773,Z6840,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z519 15),Z3767,Z7693,(R u15 Z519 15)⟩,⟨(R Z1393 u95 95),(R Z5079 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2181 106),Z6056,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2991 u42 42),Z6976,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3199,Z7127,(R u65 Z63 65)⟩,⟨Z711,(R Z4735 u86 86),Z711,Z711⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5272 u84 84),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2394,Z6524,Z2394,Z2394⟩⟩,⟨⟨(R u65 Z226 65),Z3395,(R Z7421 u118 118),(R u65 Z226 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z4881,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1838,Z5470,Z1838,Z1838⟩,⟨Z2652,Z6745,Z2652,Z2652⟩⟩,⟨⟨(R Z401 u104 104),Z3613,Z7604,(R Z401 u104 104)⟩,⟨(R Z1282 u81 81),Z4989,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z1989,Z5791,Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R Z6875 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z565,Z3817,(R Z7728 u118 118),Z565⟩,⟨Z1424,Z5136,Z1424,Z1424⟩,⟨(R Z2210 u47 47),Z6124,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3025 63),Z6995,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3237 63),Z7162,(R u1 Z104 1)⟩,⟨(R u15 Z732 15),Z4766,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1750,(R Z5302 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2515 49),Z6592,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z268,Z3454,Z7440,Z268⟩,⟨Z1049,Z4918,Z1049,Z1049⟩,⟨Z1887,Z5563,Z1887,Z1887⟩,⟨Z2684,Z6789,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z447 65),Z3666,Z7634,(R u65 Z447 65)⟩,⟨(R u82 Z1316 82),Z5026,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u40 Z2040 40),Z5830,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2873 40),Z6898,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z594,Z3861,(R Z7762 u108 108),Z594⟩,⟨Z1470,Z5169,Z1470,Z1470⟩,⟨(R u48 Z2259 48),Z6252,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3075,Z7031,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z160,(R u63 (R u48 Z3267 48) 63),(R Z7305 u118 118),Z160⟩,⟨(R u15 Z760 15),(R Z4796 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,(R Z5344 u86 86),Z1789,Z1789⟩,⟨(R u49 Z2542 49),(R Z6688 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3517,Z7465,(R Z298 u86 86)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4937 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u40 Z1927 40),Z5645,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2738 113),Z6821,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3729,Z7664,(R u106 Z489 106)⟩,⟨Z1337,Z5056,Z1337,Z1337⟩,⟨(R Z2108 u42 42),Z5968,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2947 113),Z6943,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3886,Z7812,(R u79 Z645 79)⟩,⟨Z1506,(R (R Z5206 u84 84) u86 86),Z1506,Z1506⟩,⟨Z2327,Z6336,Z2327,Z2327⟩,⟨Z3112,Z7074,Z3112,Z3112⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3121 u108 108),(R Z7080 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z657 79),Z4116,(R Z7845 u108 108),(R u79 Z657 79)⟩,⟨Z1517,(R Z5214 u84 84),Z1517,Z1517⟩,⟨Z2339,Z6408,Z2339,Z2339⟩⟩,⟨⟨Z165,(R u127 Z3292 127),Z7331,Z165⟩,⟨(R u79 Z785 79),Z4805,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1800,(R Z5360 u86 86),Z1800,Z1800⟩,⟨(R u49 Z2549 49),Z6708,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3528,(R Z7482 u108 108),(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),(R Z4943 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1932,Z5678,Z1932,Z1932⟩,⟨(R Z2750 u118 118),Z6828,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z499,Z3741,(R Z7678 u108 108),Z499⟩,⟨Z1367,(R Z5063 u84 84),Z1367,Z1367⟩,⟨(R u106 Z2116 106),Z5992,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2958 113),Z6961,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z3166 127),Z7114,(R u65 Z25 65)⟩,⟨Z694,Z4597,Z694,Z694⟩,⟨Z1545,(R Z5245 u84 84),Z1545,Z1545⟩,⟨Z2368,(R Z6476 u108 108),Z2368,Z2368⟩⟩,⟨⟨Z194,Z3351,Z7361,Z194⟩,⟨Z922,Z4865,Z922,Z922⟩,⟨Z1827,(R Z5395 u86 86),Z1827,Z1827⟩,⟨Z2619,Z6730,Z2619,Z2619⟩⟩,⟨⟨(R u40 Z360 40),Z3578,Z7585,(R u40 Z360 40)⟩,⟨Z1238,Z4969,Z1238,Z1238⟩,⟨Z1968,Z5774,Z1968,Z1968⟩,⟨Z2778,(R Z6846 u118 118),Z2778,Z2778⟩⟩,⟨⟨Z536,Z3793,(R Z7703 u118 118),Z536⟩,⟨Z1402,(R Z5086 u86 86),Z1402,Z1402⟩,⟨(R (R u106 Z2186 106) u108 108),Z6072,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3004,Z6981,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3215,Z7134,(R u65 Z68 65)⟩,⟨Z717,Z4742,Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5279 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6540,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩⟩,⟨⟨(R u65 Z238 65),Z3418,Z7426,(R u65 Z238 65)⟩,⟨Z979,Z4903,Z979,Z979⟩,⟨(R (R Z1865 u104 104) u108 108),Z5506,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2665,Z6768,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z415 1),Z3637,(R Z7621 u118 118),(R u1 Z415 1)⟩,⟨Z1288,Z5001,Z1288,Z1288⟩,⟨(R Z2025 u104 104),Z5804,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6881 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z576,Z3829,Z7733,Z576⟩,⟨(R u96 Z1433 96),Z5152,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2230,Z6140,Z2230,Z2230⟩,⟨(R u127 Z3049 127),Z7000,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3250 127),Z7167,(R u65 Z126 65)⟩,⟨(R u79 Z743 79),(R Z4776 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1756 106),(R Z5311 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2522 49),Z6620,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z273,Z3462,Z7445,Z273⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4923 u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1901,Z5585,Z1901,Z1901⟩,⟨(R Z2696 u84 84),Z6808,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z459,Z3697,Z7642,Z459⟩,⟨(R u82 Z1323 82),Z5033,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5861,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2912,Z6921,Z2912,Z2912⟩⟩,⟨⟨Z612,Z3873,Z7767,Z612⟩,⟨Z1480,Z5191,Z1480,Z1480⟩,⟨Z2295,(R Z6276 u108 108),Z2295,Z2295⟩,⟨Z3087,Z7055,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3127 63),Z7097,(R u1 Z8 1)⟩,⟨Z669,(R (R Z4191 u84 84) u86 86),(R Z7849 u118 118),Z669⟩,⟨(R Z1523 u32 32),(R Z5222 u84 84),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨Z2344,(R Z6432 u108 108),Z2344,Z2344⟩⟩,⟨⟨Z174,(R u127 (R u96 Z3299 96) 127),Z7340,Z174⟩,⟨(R u96 (R u79 Z790 79) 96),Z4817,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1814,(R Z5377 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2575 113),Z6716,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3538,(R Z7488 u118 118),(R u79 Z328 79)⟩,⟨(R u88 Z1161 88),(R Z4950 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z1936 40),Z5705,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2761,Z6833,Z2761,Z2761⟩⟩,⟨⟨(R u106 Z503 106),Z3759,(R Z7683 u118 118),(R u106 Z503 106)⟩,⟨Z1381,(R Z5070 u84 84),Z1381,Z1381⟩,⟨(R u106 Z2168 106),Z6016,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2976,Z6968,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3188,Z7118,(R u1 Z36 1)⟩,⟨Z702,Z4637,Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5250 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u106 Z2381 106),Z6492,(R u106 Z2381 106),(R u106 Z2381 106)⟩⟩,⟨⟨(R u1 Z201 1),Z3359,(R Z7395 u118 118),(R u1 Z201 1)⟩,⟨Z937,Z4870,Z937,Z937⟩,⟨(R u40 Z1831 40),(R Z5411 u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2624 113),Z6736,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z380,Z3591,Z7589,Z380⟩,⟨Z1259,Z4976,Z1259,Z1259⟩,⟨(R Z1975 u118 118),Z5780,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z2811 63),(R Z6854 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z545 79),Z3799,(R Z7718 u108 108),(R u79 Z545 79)⟩,⟨Z1409,Z5105,Z1409,Z1409⟩,⟨Z2191,Z6088,Z2191,Z2191⟩,⟨(R u106 Z3008 106),(R Z6987 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩⟩,⟨⟨⟨Z88,(R Z3225 u118 118),Z7144,Z88⟩,⟨Z721,Z4748,Z721,Z721⟩,⟨Z1712,(R Z5284 u84 84),Z1712,Z1712⟩,⟨(R u48 (R u40 Z2471 40) 48),Z6560,(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩⟩,⟨⟨Z249,Z3433,(R Z7432 u118 118),Z249⟩,⟨(R (R Z996 u18 18) u24 24),Z4907,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5548,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2670,Z6780,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z424 1),Z3644,Z7627,(R u1 Z424 1)⟩,⟨Z1295,Z5016,Z1295,Z1295⟩,⟨(R u40 Z2031 40),Z5809,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2855,Z6886,Z2855,Z2855⟩⟩,⟨⟨Z581,Z3843,Z7740,Z581⟩,⟨Z1447,Z5157,Z1447,Z1447⟩,⟨(R Z2240 u108 108),Z6156,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7014 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3255 127),Z7171,(R u65 Z130 65)⟩,⟨(R u79 Z748 79),(R Z4785 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,(R Z5319 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2527 113),Z6660,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z284,Z3498,Z7450,Z284⟩,⟨Z1084,(R Z4928 u84 84),Z1084,Z1084⟩,⟨Z1919,Z5614,Z1919,Z1919⟩,⟨Z2700,Z6814,Z2700,Z2700⟩⟩,⟨⟨Z480,Z3704,Z7649,Z480⟩,⟨Z1327,Z5045,Z1327,Z1327⟩,⟨Z2083,Z5890,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z6930 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z616 u108 108),Z3878,(R Z7794 u118 118),(R Z616 u108 108)⟩,⟨(R Z1494 u95 95),(R (R Z5195 u84 84) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2303,Z6292,Z2303,Z2303⟩,⟨Z3094,(R Z7063 u108 108),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3151 127),Z7104,(R u1 Z14 1)⟩,⟨Z682,(R Z4303 u86 86),Z682,Z682⟩,⟨(R u96 Z1529 96),(R Z5227 u84 84),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u48 Z2350 48),(R Z6444 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z182,Z3320,(R Z7348 u108 108),Z182⟩,⟨(R u49 (R u1 Z831 1) 49),Z4823,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1819 40),(R Z5382 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2595 49),Z6721,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3557,Z7575,(R u79 Z340 79)⟩,⟨(R Z1181 u95 95),Z4954,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u40 Z1940 40),Z5758,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2768,(R Z6837 u118 118),Z2768,Z2768⟩⟩,⟨⟨Z512,Z3763,Z7688,Z512⟩,⟨(R Z1389 u95 95),(R Z5075 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2172 106),Z6040,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2988 u42 42),Z6972,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3196,Z7124,(R u1 Z42 1)⟩,⟨Z707,Z4731,Z707,Z707⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5268 u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u106 Z2391 106),(R Z6516 u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u1 Z213 1),Z3376,Z7413,(R u1 Z213 1)⟩,⟨Z961,Z4877,Z961,Z961⟩,⟨(R u40 Z1835 40),Z5441,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2635 113),Z6742,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3596,(R Z7595 u118 118),(R u88 Z391 88)⟩,⟨Z1265,Z4982,Z1265,Z1265⟩,⟨(R u40 Z1980 40),Z5787,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z2824 63),Z6862,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3813,(R (R Z7725 u108 108) u118 118),(R u79 Z556 79)⟩,⟨(R Z1420 u32 32),Z5118,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2198,Z6108,Z2198,Z2198⟩,⟨Z3013,Z6991,Z3013,Z3013⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3229 u118 118),Z7151,(R u1 Z100 1)⟩,⟨(R u15 Z728 15),Z4754,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u42 42),(R Z5291 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2511 49),Z6580,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z262,Z3449,Z7436,Z262⟩,⟨Z1032,Z4913,Z1032,Z1032⟩,⟨Z1879,Z5556,Z1879,Z1879⟩,⟨Z2678,Z6784,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z440 65),Z3661,Z7631,(R u65 Z440 65)⟩,⟨Z1304,Z5021,Z1304,Z1304⟩,⟨(R u40 Z2036 40),Z5816,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2865 40),Z6891,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z588,Z3854,Z7747,Z588⟩,⟨Z1465,Z5163,Z1465,Z1465⟩,⟨(R u48 Z2249 48),Z6236,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3068,(R Z7028 u108 108),Z3068,Z3068⟩⟩⟩,⟨⟨⟨Z155,(R u127 (R Z3263 u95 95) 127),Z7299,Z155⟩,⟨(R u79 Z755 79),(R Z4791 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1786,(R Z5337 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2534 113),(R Z6676 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3506,Z7458,(R Z294 u86 86)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4934 u84 84),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1924,Z5623,Z1924,Z1924⟩,⟨(R u49 Z2707 49),Z6818,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3719,Z7657,(R Z484 u42 42)⟩,⟨(R u82 Z1331 82),Z5050,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R Z2104 u42 42),Z5942,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2940 113),Z6936,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3882,(R Z7809 u108 108),(R u15 Z622 15)⟩,⟨(R Z1499 u95 95),(R (R Z5200 u84 84) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2318 u47 47),Z6312,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3099,Z7070,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3162 127),Z7108,(R u65 Z20 65)⟩,⟨Z690,Z4565,Z690,Z690⟩,⟨Z1536,(R Z5237 u84 84),Z1536,Z1536⟩,⟨Z2358,Z6460,Z2358,Z2358⟩⟩,⟨⟨(R Z190 u84 84),Z3325,Z7354,(R Z190 u84 84)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z4829,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R u40 Z1823 40),(R Z5388 u86 86),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2606 49),(R Z6726 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3563,Z7579,(R u79 Z346 79)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4963,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z1944,Z5763,Z1944,Z1944⟩,⟨Z2774,Z6842,Z2774,Z2774⟩⟩,⟨⟨(R u15 Z525 15),Z3771,Z7694,(R u15 Z525 15)⟩,⟨Z1394,(R Z5080 u86 86),Z1394,Z1394⟩,⟨(R u106 Z2182 106),Z6060,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2994 106),(R Z6977 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3200,Z7129,(R u82 (R u65 Z64 65) 82)⟩,⟨Z712,Z4737,Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5274 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2398 u112 112),(R Z6525 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3412,Z7422,(R u65 Z227 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z4889,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1847,Z5471,Z1847,Z1847⟩,⟨Z2654,(R Z6746 u118 118),Z2654,Z2654⟩⟩,⟨⟨Z406,Z3620,(R Z7610 u118 118),Z406⟩,⟨(R Z1283 u81 81),Z4990,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z1990,Z5793,Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R (R Z6876 u108 108) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z567,Z3820,Z7729,Z567⟩,⟨(R u96 Z1426 96),Z5137,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2211 u47 47),Z6125,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3030 63),(R Z6996 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3238 63),(R Z7163 u108 108),(R u65 Z115 65)⟩,⟨(R u15 Z735 15),(R (R Z4768 u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1751,(R Z5304 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2516 49),(R Z6596 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨Z269,Z3455,Z7441,Z269⟩,⟨Z1063,Z4919,Z1063,Z1063⟩,⟨Z1894,Z5572,Z1894,Z1894⟩,⟨Z2685,Z6790,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z449 65),Z3670,Z7635,(R u65 Z449 65)⟩,⟨Z1318,Z5027,Z1318,Z1318⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5835,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R Z2881 u24 24),(R Z6899 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z599,Z3863,Z7763,Z599⟩,⟨Z1471,Z5170,Z1471,Z1471⟩,⟨(R u48 Z2260 48),Z6256,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3080,(R Z7034 u118 118),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z161,(R u63 Z3269 63),Z7321,Z161⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4797 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1796,(R Z5349 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2543 49),Z6692,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3521,(R Z7466 u118 118),(R Z299 u86 86)⟩,⟨Z1129,(R Z4938 u86 86),Z1129,Z1129⟩,⟨(R u40 Z1928 40),Z5650,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2739 113),(R Z6824 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z491,Z3733,(R Z7665 u118 118),Z491⟩,⟨Z1341,(R (R Z5057 u84 84) u86 86),Z1341,Z1341⟩,⟨(R u106 Z2110 106),Z5980,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2952 113),(R Z6944 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z3987 u86 86),(R Z7815 u118 118),(R u79 Z646 79)⟩,⟨Z1507,(R (R Z5207 u84 84) u86 86),Z1507,Z1507⟩,⟨Z2328,Z6340,Z2328,Z2328⟩,⟨Z3115,Z7076,Z3115,Z3115⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3122 u108 108),Z7081,(R u1 Z5 1)⟩,⟨(R u79 Z658 79),(R Z4121 u84 84),(R (R Z7846 u108 108) u118 118),(R u79 Z658 79)⟩,⟨Z1518,(R Z5219 u84 84),Z1518,Z1518⟩,⟨Z2341,Z6412,Z2341,Z2341⟩⟩,⟨⟨Z166,(R u127 (R u96 Z3294 96) 127),Z7332,Z166⟩,⟨(R u79 Z786 79),Z4813,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,(R Z5373 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2569 113),(R Z6712 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3531,(R Z7484 u118 118),(R u15 Z317 15)⟩,⟨(R u88 Z1156 88),(R Z4944 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1933,Z5685,Z1933,Z1933⟩,⟨Z2755,Z6829,Z2755,Z2755⟩⟩,⟨⟨(R u106 Z500 106),Z3745,(R Z7679 u108 108),(R u106 Z500 106)⟩,⟨Z1369,(R Z5064 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2119 106),Z5996,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2965,Z6962,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3175,Z7115,(R u65 Z28 65)⟩,⟨Z695,Z4613,Z695,Z695⟩,⟨(R Z1551 u86 86),(R Z5246 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2373 u42 42),Z6480,(R Z2373 u42 42),(R Z2373 u42 42)⟩⟩,⟨⟨(R u1 Z195 1),Z3352,(R Z7389 u108 108),(R u1 Z195 1)⟩,⟨Z925,Z4866,Z925,Z925⟩,⟨Z1828,(R Z5405 u86 86),Z1828,Z1828⟩,⟨(R u113 Z2621 113),Z6732,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z364,Z3579,(R Z7586 u118 118),Z364⟩,⟨Z1242,Z4970,Z1242,Z1242⟩,⟨(R (R Z1971 u104 104) u118 118),Z5776,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2779,Z6847,Z2779,Z2779⟩⟩,⟨⟨(R u79 Z539 79),Z3794,Z7704,(R u79 Z539 79)⟩,⟨Z1403,(R Z5087 u86 86),Z1403,Z1403⟩,⟨(R u106 Z2187 106),Z6080,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3005 106),Z6982,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3219,(R Z7135 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z718,Z4743,Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5280 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2466 48),Z6548,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u65 Z239 65),Z3420,(R Z7429 u108 108),(R u65 Z239 65)⟩,⟨Z980,(R Z4904 u84 84),Z980,Z980⟩,⟨(R (R Z1866 u104 104) u108 108),Z5511,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2666,Z6769,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z420 1),Z3639,(R Z7624 u108 108),(R u1 Z420 1)⟩,⟨Z1291,Z5012,Z1291,Z1291⟩,⟨(R Z2027 u104 104),Z5805,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),Z6882,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z578,Z3830,(R Z7736 u108 108),Z578⟩,⟨Z1436,Z5154,Z1436,Z1436⟩,⟨(R Z2236 u108 108),Z6148,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3050 127),Z7006,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3251 127),(R Z7168 u118 118),(R u65 Z127 65)⟩,⟨(R u79 Z744 79),(R Z4778 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1761,(R Z5312 u84 84),Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R Z6624 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z275,Z3463,Z7447,Z275⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4924 u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1906,Z5596,Z1906,Z1906⟩,⟨(R Z2697 u84 84),Z6809,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z460,Z3699,Z7643,Z460⟩,⟨Z1324,Z5034,Z1324,Z1324⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5867,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u49 Z2914 49),Z6922,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z613 u108 108),Z3874,(R Z7768 u118 118),(R Z613 u108 108)⟩,⟨Z1481,Z5192,Z1481,Z1481⟩,⟨Z2300,Z6280,Z2300,Z2300⟩,⟨Z3088,Z7056,Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3128 63),Z7098,(R u1 Z9 1)⟩,⟨Z671,(R Z4241 u84 84),Z7850,Z671⟩,⟨Z1525,(R Z5223 u84 84),Z1525,Z1525⟩,⟨Z2345,Z6436,Z2345,Z2345⟩⟩,⟨⟨Z176,Z3317,(R Z7341 u118 118),Z176⟩,⟨(R u96 (R u79 Z792 79) 96),Z4818,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1815,(R Z5379 u86 86),Z1815,Z1815⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6718,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3540,Z7567,(R u79 Z331 79)⟩,⟨(R u88 Z1162 88),(R Z4951 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1937 40),Z5707,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2762,(R Z6834 u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u106 Z504 106),Z3760,(R Z7685 u118 118),(R u106 Z504 106)⟩,⟨Z1382,(R Z5071 u84 84),Z1382,Z1382⟩,⟨(R u106 Z2169 106),Z6020,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2978,(R Z6969 u118 118),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3190,Z7119,(R u1 Z37 1)⟩,⟨Z703,Z4685,Z703,Z703⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5255 u84 84),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2382,Z6496,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z206 1),Z3372,(R Z7397 u118 118),(R u1 Z206 1)⟩,⟨Z940,Z4871,Z940,Z940⟩,⟨Z1832,(R Z5415 u86 86),Z1832,Z1832⟩,⟨(R u113 Z2632 113),Z6737,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3593,(R Z7592 u108 108),(R u88 Z382 88)⟩,⟨Z1260,Z4978,Z1260,Z1260⟩,⟨(R (R Z1976 u104 104) u118 118),Z5781,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z2814 63),(R Z6858 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3800,Z7720,(R u79 Z550 79)⟩,⟨Z1410,Z5106,Z1410,Z1410⟩,⟨Z2192,Z6092,Z2192,Z2192⟩,⟨Z3009,Z6988,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3226,Z7148,(R u1 Z89 1)⟩,⟨Z722,Z4749,Z722,Z722⟩,⟨(R Z1733 u42 42),(R Z5287 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6564 u118 118),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩⟩,⟨⟨Z250,Z3434,Z7433,Z250⟩,⟨Z1023,Z4909,Z1023,Z1023⟩,⟨(R (R Z1870 u104 104) u108 108),Z5549,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2671,Z6781,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z426 1),Z3645,(R Z7628 u118 118),(R u1 Z426 1)⟩,⟨Z1298,Z5018,Z1298,Z1298⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5810,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2859,Z6888,Z2859,Z2859⟩⟩,⟨⟨Z585,Z3845,(R Z7743 u108 108),Z585⟩,⟨Z1452,Z5159,Z1452,Z1452⟩,⟨Z2241,Z6160,Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z7015,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3257 127),(R Z7172 u118 118),Z139⟩,⟨(R u79 Z750 79),(R Z4786 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R Z5324 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2528 113),Z6664,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z286,Z3500,(R Z7451 u118 118),Z286⟩,⟨Z1085,(R Z4929 u84 84),Z1085,Z1085⟩,⟨Z1920,Z5615,Z1920,Z1920⟩,⟨(R u49 Z2701 49),Z6815,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3706,(R Z7650 u118 118),(R Z481 u42 42)⟩,⟨(R u82 Z1328 82),Z5046,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2095,Z5914,Z2095,Z2095⟩,⟨(R u49 Z2926 49),Z6933,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z617 u108 108),Z3879,Z7795,(R Z617 u108 108)⟩,⟨(R Z1495 u95 95),(R (R Z5196 u84 84) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2304,Z6301,Z2304,Z2304⟩,⟨Z3095,(R Z7066 u118 118),Z3095,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3152 127),(R Z7105 u118 118),(R u1 Z15 1)⟩,⟨Z683,(R Z4309 u86 86),Z683,Z683⟩,⟨(R u96 Z1530 96),(R Z5232 u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2351 48),Z6448,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z185,Z3322,Z7350,Z185⟩,⟨(R u82 Z910 82),Z4824,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1820,(R Z5384 u86 86),Z1820,Z1820⟩,⟨(R u49 Z2596 49),Z6722,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3559,(R Z7576 u118 118),(R u79 Z341 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4956,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z1941,Z5759,Z1941,Z1941⟩,⟨Z2769,Z6838,Z2769,Z2769⟩⟩,⟨⟨(R u15 Z517 15),Z3764,Z7689,(R u15 Z517 15)⟩,⟨(R Z1390 u95 95),(R Z5076 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2179 106),Z6044,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2989 u42 42),Z6973,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3197,Z7125,(R u1 Z44 1)⟩,⟨Z708,Z4733,Z708,Z708⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5269 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u106 Z2392 106),Z6520,(R u106 Z2392 106),(R u106 Z2392 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3378,Z7415,(R u65 Z221 65)⟩,⟨Z962,Z4878,Z962,Z962⟩,⟨(R u40 Z1836 40),Z5464,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2636 113),(R Z6743 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3598,Z7596,(R u88 Z393 88)⟩,⟨Z1267,Z4983,Z1267,Z1267⟩,⟨(R u40 Z1983 40),Z5788,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2826 63),(R Z6872 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3814,(R Z7726 u108 108),(R u79 Z557 79)⟩,⟨(R u96 Z1421 96),Z5125,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2203,Z6112,Z2203,Z2203⟩,⟨Z3018,Z6992,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z3232 63),Z7160,(R u1 Z101 1)⟩,⟨(R u15 Z729 15),Z4758,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1737 u42 42),(R Z5300 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2512 49),(R Z6584 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨Z263,Z3451,Z7438,Z263⟩,⟨Z1046,Z4915,Z1046,Z1046⟩,⟨Z1885,Z5558,Z1885,Z1885⟩,⟨Z2679,Z6785,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z441 65),Z3663,(R Z7632 u118 118),(R u65 Z441 65)⟩,⟨Z1307,Z5023,Z1307,Z1307⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5825,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2870,Z6893,Z2870,Z2870⟩⟩,⟨⟨Z590,Z3858,(R Z7760 u108 108),Z590⟩,⟨Z1468,Z5164,Z1468,Z1468⟩,⟨Z2251,Z6244,Z2251,Z2251⟩,⟨Z3071,(R (R Z7029 u108 108) u118 118),Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z158,(R u63 Z3265 63),(R Z7302 u108 108),Z158⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4793 u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1787,(R Z5342 u86 86),Z1787,Z1787⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6680 u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3508,(R Z7459 u118 118),(R Z296 u86 86)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4935 u84 84),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u40 Z1925 40),Z5630,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2713 49),Z6819,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3722,(R Z7658 u118 118),(R Z485 u42 42)⟩,⟨(R u82 Z1332 82),Z5054,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R Z2105 u42 42),Z5956,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2943 113),Z6938,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3883,(R (R Z7810 u108 108) u118 118),(R u15 Z634 15)⟩,⟨Z1500,(R (R Z5202 u84 84) u86 86),Z1500,Z1500⟩,⟨(R Z2319 u47 47),Z6328,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3106,Z7071,Z3106,Z3106⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3163 127),Z7109,(R u65 Z21 65)⟩,⟨Z691,Z4577,Z691,Z691⟩,⟨(R u96 Z1538 96),(R Z5238 u84 84),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u48 Z2362 48),Z6464,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R Z191 u84 84),Z3327,(R Z7357 u108 108),(R Z191 u84 84)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4859,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u40 Z1824 40),(R Z5389 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2607 49),Z6727,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z349,Z3572,Z7582,Z349⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4964,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1955,Z5765,Z1955,Z1955⟩,⟨Z2775,(R Z6843 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z529 15),Z3773,(R Z7695 u118 118),(R u15 Z529 15)⟩,⟨Z1396,(R Z5082 u86 86),Z1396,Z1396⟩,⟨(R (R u106 Z2183 106) u108 108),Z6061,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2995,Z6978,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3201,Z7131,(R u65 Z65 65)⟩,⟨Z714,Z4738,Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5275 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6528 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3413,Z7423,(R u65 Z232 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4891,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1848,Z5473,Z1848,Z1848⟩,⟨Z2656,Z6747,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z408 1),Z3632,Z7611,(R u1 Z408 1)⟩,⟨(R Z1285 u81 81),Z4993,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1993,Z5794,Z1993,Z1993⟩,⟨(R u127 Z2840 127),(R Z6877 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z569,Z3823,(R Z7730 u118 118),Z569⟩,⟨(R u96 Z1427 96),Z5148,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2212 u47 47),Z6128,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3036 63),Z6997,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 (R Z3247 u47 47) 63),(R Z7164 u108 108),(R u65 Z116 65)⟩,⟨(R u15 Z738 15),(R Z4770 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u106 Z1752 106),(R Z5305 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2517 49),Z6600,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z270,Z3456,(R Z7442 u118 118),Z270⟩,⟨Z1064,Z4920,Z1064,Z1064⟩,⟨Z1896,Z5574,Z1896,Z1896⟩,⟨Z2687,(R Z6791 u118 118),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z450 65),Z3690,(R Z7638 u108 108),(R u65 Z450 65)⟩,⟨(R u82 Z1319 82),Z5028,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u40 Z2042 40),Z5837,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u88 Z2892 88),Z6900,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z602,Z3864,(R Z7764 u118 118),Z602⟩,⟨Z1473,Z5178,Z1473,Z1473⟩,⟨(R u48 Z2261 48),Z6260,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3082,Z7035,Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z162,(R u63 (R u48 Z3270 48) 63),Z7322,Z162⟩,⟨(R u15 Z763 15),(R Z4798 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,(R Z5350 u86 86),Z1797,Z1797⟩,⟨(R u49 Z2544 49),(R Z6696 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z300,Z3524,Z7467,Z300⟩,⟨Z1148,(R Z4939 u86 86),Z1148,Z1148⟩,⟨Z1929,Z5652,Z1929,Z1929⟩,⟨(R u113 Z2743 113),Z6825,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3735,(R Z7673 u108 108),(R u106 Z492 106)⟩,⟨Z1343,(R Z5058 u84 84),Z1343,Z1343⟩,⟨(R u106 Z2112 106),Z5984,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2953 113),Z6945,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4009,Z7816,(R u79 Z647 79)⟩,⟨Z1508,(R Z5208 u84 84),Z1508,Z1508⟩,⟨Z2329,(R Z6344 u118 118),Z2329,Z2329⟩,⟨(R Z3118 u108 108),(R Z7077 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3123 u108 108),Z7095,(R u1 Z6 1)⟩,⟨(R u79 Z659 79),Z4153,(R Z7847 u108 108),(R u79 Z659 79)⟩,⟨Z1519,(R Z5220 u84 84),Z1519,Z1519⟩,⟨Z2342,Z6416,Z2342,Z2342⟩⟩,⟨⟨Z167,(R u127 Z3295 127),Z7333,Z167⟩,⟨(R u96 (R u79 Z787 79) 96),Z4814,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1812,(R Z5374 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2570 113),Z6713,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3533,(R Z7486 u118 118),(R u15 Z318 15)⟩,⟨(R u88 Z1158 88),(R Z4946 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1934,Z5700,Z1934,Z1934⟩,⟨Z2756,Z6830,Z2756,Z2756⟩⟩,⟨⟨(R u106 Z501 106),Z3756,(R (R Z7680 u108 108) u118 118),(R u106 Z501 106)⟩,⟨Z1375,(R Z5065 u84 84),Z1375,Z1375⟩,⟨Z2135,Z6008,Z2135,Z2135⟩,⟨Z2966,Z6965,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3177,(R Z7116 u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨Z696,Z4617,Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5248 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u106 Z2379 106),Z6484,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u1 Z199 1),Z3355,(R (R Z7390 u108 108) u118 118),(R u1 Z199 1)⟩,⟨Z926,Z4867,Z926,Z926⟩,⟨(R u40 Z1829 40),(R Z5406 u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2622 113),Z6733,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3587,Z7587,(R u40 Z366 40)⟩,⟨Z1256,Z4971,Z1256,Z1256⟩,⟨(R Z1972 u104 104),Z5777,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2806,(R Z6851 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z543 79),Z3795,Z7709,(R u79 Z543 79)⟩,⟨Z1404,Z5093,Z1404,Z1404⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6084 u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3006,Z6983,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3222,Z7136,(R u65 Z70 65)⟩,⟨Z719,Z4745,Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5282 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2467 48),(R Z6552 u108 108),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z244,Z3430,Z7430,Z244⟩,⟨Z990,(R Z4905 u86 86),Z990,Z990⟩,⟨(R Z1867 u104 104),Z5518,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,(R Z6774 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z421 1),Z3641,(R (R Z7625 u108 108) u118 118),(R u1 Z421 1)⟩,⟨Z1292,Z5013,Z1292,Z1292⟩,⟨(R Z2028 u104 104),Z5806,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6883 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z579,Z3831,Z7738,Z579⟩,⟨(R u96 Z1439 96),Z5155,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2237 u108 108),(R Z6152 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3051 127),(R Z7011 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3253 127),Z7169,(R u65 Z128 65)⟩,⟨(R u79 Z746 79),(R Z4781 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R Z5317 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2525 113),Z6628,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z277,Z3465,(R Z7448 u108 108),Z277⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4925 u84 84),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1907,Z5608,Z1907,Z1907⟩,⟨(R Z2698 u84 84),Z6812,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z470,Z3701,Z7644,Z470⟩,⟨(R u82 Z1325 82),Z5035,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5868,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u49 Z2917 49),(R Z6927 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z614 u108 108),Z3875,Z7773,(R Z614 u108 108)⟩,⟨Z1482,(R (R Z5193 u84 84) u86 86),Z1482,Z1482⟩,⟨Z2301,Z6284,Z2301,Z2301⟩,⟨Z3091,Z7057,Z3091,Z3091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3136 63),Z7099,(R u1 Z12 1)⟩,⟨Z676,(R Z4243 u84 84),(R Z7851 u118 118),Z676⟩,⟨(R Z1526 u32 32),(R Z5225 u84 84),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2347,Z6437,Z2347,Z2347⟩⟩,⟨⟨Z178,Z3318,Z7343,Z178⟩,⟨(R u49 (R u1 Z827 1) 49),Z4820,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R Z5380 u86 86),Z1817,Z1817⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6719,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3543,Z7568,(R u79 Z334 79)⟩,⟨Z1167,Z4952,Z1167,Z1167⟩,⟨(R u40 Z1938 40),Z5753,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2763,Z6835,Z2763,Z2763⟩⟩,⟨⟨(R u106 Z505 106),Z3761,Z7686,(R u106 Z505 106)⟩,⟨Z1387,(R Z5072 u84 84),Z1387,Z1387⟩,⟨(R u106 Z2170 106),Z6028,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2986 u42 42),Z6970,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3194,Z7120,(R u1 Z39 1)⟩,⟨Z705,Z4704,Z705,Z705⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5256 u84 84),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2383,Z6504,Z2383,Z2383⟩⟩,⟨⟨(R u1 Z207 1),Z3373,Z7411,(R u1 Z207 1)⟩,⟨Z941,Z4873,Z941,Z941⟩,⟨Z1833,(R Z5416 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2633 113),Z6738,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3594,Z7593,(R u88 Z385 88)⟩,⟨Z1262,Z4979,Z1262,Z1262⟩,⟨Z1977,Z5782,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6860,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3810,(R Z7723 u108 108),(R u79 Z551 79)⟩,⟨Z1414,Z5112,Z1414,Z1414⟩,⟨Z2193,(R Z6096 u118 118),Z2193,Z2193⟩,⟨(R u106 Z3010 106),Z6989,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3227 u118 118),Z7149,(R u1 Z91 1)⟩,⟨Z723,Z4750,Z723,Z723⟩,⟨(R Z1734 u42 42),(R Z5289 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2509 49),Z6568,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z255,Z3436,Z7434,Z255⟩,⟨Z1025,Z4911,Z1025,Z1025⟩,⟨Z1871,Z5550,Z1871,Z1871⟩,⟨Z2672,Z6782,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z434 65),Z3647,Z7629,(R u65 Z434 65)⟩,⟨Z1300,Z5019,Z1300,Z1300⟩,⟨(R u40 Z2033 40),Z5814,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2860,Z6889,Z2860,Z2860⟩⟩,⟨⟨Z586,Z3847,Z7745,Z586⟩,⟨Z1454,Z5160,Z1454,Z1454⟩,⟨(R u48 Z2247 48),(R Z6164 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3062 127),Z7024,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z3258 127),Z7295,Z141⟩,⟨(R u79 Z751 79),(R Z4789 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1784,(R Z5327 u86 86),Z1784,Z1784⟩,⟨(R u113 Z2530 113),(R Z6668 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z288,Z3503,Z7452,Z288⟩,⟨Z1086,(R Z4931 u84 84),Z1086,Z1086⟩,⟨Z1922,Z5617,Z1922,Z1922⟩,⟨(R u49 Z2705 49),(R Z6816 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3716,Z7651,(R Z482 u42 42)⟩,⟨(R u82 Z1329 82),Z5048,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2096,Z5930,Z2096,Z2096⟩,⟨(R u49 Z2930 49),Z6934,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z618,Z3880,(R Z7796 u118 118),Z618⟩,⟨(R Z1496 u95 95),(R (R Z5198 u84 84) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2313,Z6304,Z2313,Z2313⟩,⟨Z3096,Z7067,Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3153 127),Z7106,(R u1 Z18 1)⟩,⟨Z688,(R Z4311 u86 86),Z688,Z688⟩,⟨Z1532,(R Z5234 u84 84),Z1532,Z1532⟩,⟨(R u48 Z2352 48),Z6452,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R Z188 u84 84),Z3323,(R Z7351 u118 118),(R Z188 u84 84)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z4825,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1821,(R Z5385 u86 86),Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z6723,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3560,Z7577,(R u79 Z343 79)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4957,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z1942,Z5760,Z1942,Z1942⟩,⟨Z2771,Z6839,Z2771,Z2771⟩⟩,⟨⟨(R u15 Z518 15),Z3765,(R Z7692 u108 108),(R u15 Z518 15)⟩,⟨(R Z1392 u95 95),(R Z5078 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2180 106),Z6052,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2990 u42 42),Z6974,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3198,(R Z7126 u118 118),(R u65 Z62 65)⟩,⟨Z709,(R Z4734 u84 84),Z709,Z709⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5271 u84 84),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u106 Z2393 106),Z6521,(R u106 Z2393 106),(R u106 Z2393 106)⟩⟩,⟨⟨(R u65 Z225 65),Z3380,Z7420,(R u65 Z225 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4880,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u40 Z1837 40),Z5467,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2647,Z6744,Z2647,Z2647⟩⟩,⟨⟨(R u88 Z396 88),Z3604,(R Z7603 u118 118),(R u88 Z396 88)⟩,⟨Z1280,Z4988,Z1280,Z1280⟩,⟨(R u40 Z1984 40),Z5790,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2829,Z6873,Z2829,Z2829⟩⟩,⟨⟨Z562,Z3816,Z7727,Z562⟩,⟨Z1423,Z5128,Z1423,Z1423⟩,⟨Z2204,Z6120,Z2204,Z2204⟩,⟨(R u63 Z3024 63),Z6993,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z3233 63),(R Z7161 u118 118),(R u1 Z103 1)⟩,⟨(R u15 Z731 15),Z4759,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1749 106),(R Z5301 u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2514 49),Z6588,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z267,Z3452,(R Z7439 u108 108),Z267⟩,⟨Z1048,Z4916,Z1048,Z1048⟩,⟨Z1886,Z5560,Z1886,Z1886⟩,⟨Z2681,(R Z6788 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z3665,Z7633,(R u65 Z446 65)⟩,⟨(R Z1310 u18 18),Z5024,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5826,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u40 Z2871 40),(R Z6896 u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z593,Z3860,(R (R Z7761 u108 108) u118 118),Z593⟩,⟨Z1469,Z5166,Z1469,Z1469⟩,⟨Z2252,Z6248,Z2252,Z2252⟩,⟨Z3073,(R Z7030 u108 108),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z159,(R u63 Z3266 63),Z7304,Z159⟩,⟨(R u15 Z759 15),(R Z4794 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1788,(R Z5343 u86 86),Z1788,Z1788⟩,⟨Z2541,(R (R Z6684 u108 108) u118 118),Z2541,Z2541⟩⟩,⟨⟨(R Z297 u86 86),Z3515,(R Z7463 u108 108),(R Z297 u86 86)⟩,⟨(R Z1100 u24 24),(R Z4936 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z1926 40),Z5640,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2719 49),Z6820,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z488,Z3726,(R Z7662 u108 108),Z488⟩,⟨(R u82 Z1334 82),Z5055,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R Z2107 u42 42),Z5960,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2946 113),(R Z6941 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z643,Z3885,(R Z7811 u108 108),Z643⟩,⟨Z1505,(R (R Z5205 u84 84) u86 86),Z1505,Z1505⟩,⟨Z2326,(R Z6332 u108 108),Z2326,Z2326⟩,⟨Z3108,Z7072,Z3108,Z3108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3164 127),Z7110,(R u65 Z23 65)⟩,⟨Z692,Z4579,Z692,Z692⟩,⟨(R u96 Z1539 96),(R Z5239 u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u48 Z2363 48),Z6472,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R Z192 u84 84),Z3328,Z7359,(R Z192 u84 84)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4860,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u40 Z1825 40),(R Z5391 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2608 49),Z6728,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z353,Z3575,(R Z7583 u108 108),Z353⟩,⟨Z1235,Z4966,Z1235,Z1235⟩,⟨Z1957,Z5766,Z1957,Z1957⟩,⟨Z2776,Z6844,Z2776,Z2776⟩⟩,⟨⟨(R u15 Z530 15),Z3774,Z7696,(R u15 Z530 15)⟩,⟨Z1397,(R Z5083 u86 86),Z1397,Z1397⟩,⟨(R (R u106 Z2184 106) u108 108),Z6064,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2998,Z6979,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3203,(R Z7132 u108 108),(R u65 Z66 65)⟩,⟨Z715,Z4739,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5276 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6532,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3415,Z7424,(R u65 Z233 65)⟩,⟨(R Z969 u81 81),Z4892,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1854,Z5479,Z1854,Z1854⟩,⟨Z2662,Z6764,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z411 1),Z3633,(R Z7618 u108 108),(R u1 Z411 1)⟩,⟨(R Z1286 u81 81),Z4999,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2015,Z5795,Z2015,Z2015⟩,⟨(R u127 Z2841 127),(R Z6879 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z573,Z3826,Z7731,Z573⟩,⟨Z1430,Z5149,Z1430,Z1430⟩,⟨(R Z2214 u47 47),Z6132,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3037 63),Z6998,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3248 127),(R (R Z7165 u108 108) u118 118),(R u65 Z117 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4774 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u106 Z1753 106),(R Z5306 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2518 49),(R Z6612 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z271,Z3458,Z7443,Z271⟩,⟨Z1065,(R (R Z4921 u84 84) u86 86),Z1065,Z1065⟩,⟨Z1899,Z5578,Z1899,Z1899⟩,⟨Z2690,Z6792,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z452 65),Z3691,Z7640,(R u65 Z452 65)⟩,⟨Z1321,Z5030,Z1321,Z1321⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5855,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u88 Z2903 88),Z6917,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z605,Z3866,Z7765,Z605⟩,⟨Z1478,Z5181,Z1478,Z1478⟩,⟨Z2262,Z6264,Z2262,Z2262⟩,⟨Z3085,(R Z7036 u118 118),Z3085,Z3085⟩⟩⟩,⟨⟨⟨Z163,(R u63 (R u48 Z3272 48) 63),(R Z7327 u108 108),Z163⟩,⟨(R u48 (R u15 Z765 15) 48),Z4799,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1798,(R Z5353 u86 86),Z1798,Z1798⟩,⟨(R u49 Z2546 49),Z6700,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3525,(R Z7480 u108 108),(R u15 Z305 15)⟩,⟨(R Z1151 u24 24),(R Z4940 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1930,Z5669,Z1930,Z1930⟩,⟨(R u113 Z2744 113),Z6826,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z497,Z3737,Z7675,Z497⟩,⟨Z1364,(R Z5059 u84 84),Z1364,Z1364⟩,⟨(R u106 Z2113 106),Z5985,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2955 113),Z6959,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4060 u86 86),(R Z7817 u118 118),(R u79 Z648 79)⟩,⟨Z1509,(R Z5212 u84 84),Z1509,Z1509⟩,⟨Z2330,Z6348,Z2330,Z2330⟩,⟨Z3119,Z7078,Z3119,Z3119⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42311 ok42311)
