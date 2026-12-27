import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s18582 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 119852807749648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089973376418857106) (lf 12818907144) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389369947) (lf 882808886963765308) (lf 8389369947) (lf 8389369947)) (lf 3326247)) (node (node (lf 1946296333) (lf 8043681219631762702360) (lf 1946296333) (lf 1946296333)) (node (lf 68723570860085) (lf 108858027245638) (lf 68723570860085) (lf 68723570860085)) (lf 15503777959) (lf 3375481)) (node (node (lf 101715631349909) (lf 9298275991627431346204) (lf 101715631349909) (lf 101715631349909)) (node (lf 48933166948361) (lf 101164465455116) (lf 48933166948361) (lf 48933166948361)) (lf 16712114405) (lf 1135014318951071772)) (node (node (lf 2214830105) (lf 1135009369000771642) (lf 2214830105) (lf 2214830105)) (node (lf 925769) (lf 12348751928) (lf 925769) (lf 925769)) (lf 139105067245757) (lf 117658683834454))) (node (node (node (lf 1409359877) (lf 981902372551442448) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 1062972117002059788) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 1062952873400959036) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 10134659219) (lf 1008889886931681304) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 1099008064269221996) (lf 1564855) (lf 1564855)) (lf 16040960235) (lf 3408255)) (node (node (lf 12550643867) (lf 1135030259721961518) (lf 12550643867) (lf 12550643867)) (node (lf 129207314800843) (lf 846753701665669132) (lf 129207314800843) (lf 129207314800843)) (lf 16577781943) (lf 927841589735833654)) (node (node (lf 417827) (lf 981902372551442496) (lf 417827) (lf 417827)) (node (lf 16309248211) (lf 129755526299716) (lf 16309248211) (lf 16309248211)) (lf 909407) (lf 1135030262339436640))) (node (node (node (lf 11208302727) (lf 7600761203478323494936) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 1564760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892547) (lf 127550328897624) (lf 1892547) (lf 1892547)) (lf 3162451)) (node (node (lf 86321931657349) (lf 85766202359836) (lf 86321931657349) (lf 86321931657349)) (node (lf 1026930679425286276) (lf 108860778528776) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 138554371817700) (lf 119859854393360)) (node (node (lf 85837127663781805736230924) (lf 136347495432244) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7315628107) (lf 93468420816916) (lf 7315628107) (lf 7315628107)) (lf 141303956185273) (lf 1008913531397734458)) (node (node (lf 1908873) (lf 9150566955237920948296) (lf 1908873) (lf 1908873)) (node (lf 103367511432038939215151126) (lf 134155988795496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8658067553) (lf 85764994203664))) (node (node (node (lf 110511187370117) (lf 7600878297068635340824) (lf 110511187370117) (lf 110511187370117)) (node (lf 16711622809) (lf 101161445851192) (lf 16711622809) (lf 16711622809)) (lf 15638241477) (lf 3162467)) (node (node (lf 12282159239) (lf 1134992876326354972) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489704943750) (lf 8560136001704948105224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846332147) (lf 981891931351760920)) (node (node (lf 778267) (lf 136347495825460) (lf 778267) (lf 778267)) (node (lf 131405532717199) (lf 1062930883168403476) (lf 131405532717199) (lf 131405532717199)) (lf 16980598971) (lf 1008916280780783688)) (node (node (lf 25841409253391) (lf 9150593980134220103758) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526963769369) (lf 8707709977384637136946) (lf 66526963769369) (lf 66526963769369)) (lf 3178761) (lf 4295393296)))) (node (node (node (node (lf 1335429) (lf 138546787123216) (lf 1335429) (lf 1335429)) (node (lf 64325255864371) (lf 1044909887320743944) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510321693) (lf 891816086486958140) (lf 6510321693) (lf 6510321693)) (lf 3359023)) (node (node (lf 3154255887) (lf 9298059816646293913624) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311901) (lf 1062972121162809418) (lf 68723839311901) (lf 68723839311901)) (lf 13282196222757368004680) (lf 3539321)) (node (node (lf 828750302635278484) (lf 1008906378532012078) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7047028745) (lf 9395961868) (lf 7047028745) (lf 7047028745)) (lf 8121147479) (lf 100066497314868)) (node (node (lf 2214797329) (lf 8265069188806141919290) (lf 2214797329) (lf 2214797329)) (node (lf 925713) (lf 134152767569976) (lf 925713) (lf 925713)) (lf 1153060609606975724) (lf 1135024766928781398))) (node (node (node (lf 9463472261) (lf 1135024762163740688) (lf 9463472261) (lf 9463472261)) (node (lf 65424633258023) (lf 105013293318164) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101313184) (lf 891820484265033796) (lf 15101313184) (lf 15101313184)) (lf 3408193)) (node (node (lf 12013723795) (lf 1134990677303492632) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 6789032397843495747592) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040943819) (lf 89620398407696)) (node (node (lf 12550627467) (lf 900819985864507444) (lf 12550627467) (lf 12550627467)) (node (lf 1053962173398212802) (lf 9002857861673805905932) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 66528306077785) (lf 1008913531129298998)) (node (node (lf 1368103) (lf 123152819290176) (lf 1368103) (lf 1368103)) (node (lf 16443400389) (lf 13556744266) (lf 16443400389) (lf 16443400389)) (lf 2105583) (lf 138551552344176))) (node (node (node (lf 11208417415) (lf 702645112269930520) (lf 11208417415) (lf 11208417415)) (node (lf 31339772813337) (lf 1826908) (lf 31339772813337) (lf 31339772813337)) (lf 1925283) (lf 3490135)) (node (node (lf 702645114753925252) (lf 1134992876326256668) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 98531217821732469624815622) (lf 129751499767816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943823) (lf 138549404860432)) (node (node (lf 103914654638229) (lf 1008916274136809524) (lf 103914654638229) (lf 103914654638229)) (node (lf 892997) (lf 107762072190996) (lf 892997) (lf 892997)) (lf 1121531563521933496) (lf 1135014320964337722)) (node (node (lf 12550758539) (lf 9298167929425630068808) (lf 12550758539) (lf 12550758539)) (node (lf 999917328870719638) (lf 9002857875967457067046) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658034753) (lf 963856087935844368))) (node (node (node (lf 2885787659) (lf 9150404799263056248856) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665754) (lf 1098983324787834936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047274567) (lf 3211625)) (node (node (lf 1253401) (lf 8265042150715703230492) (lf 1253401) (lf 1253401)) (node (lf 57729259987013) (lf 891787498916200456) (lf 57729259987013) (lf 57729259987013)) (lf 16846315699) (lf 1116982327987077144)) (node (node (lf 1319063) (lf 1008906378532094006) (lf 1319063) (lf 1319063)) (node (lf 1071978770998018190) (lf 134151559610406) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846250171) (lf 1117002666804314147)) (node (node (lf 1466419) (lf 9150566962934502342742) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 8560136028093227171896) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293461) (lf 119852807651344)))) (node (node (node (node (lf 1335431) (lf 109958679560208) (lf 1335431) (lf 1335431)) (node (lf 33538930286613) (lf 9396019212) (lf 33538930286613) (lf 33538930286613)) (node (lf 794719) (lf 909830484728037436) (lf 794719) (lf 794719)) (lf 3424565)) (node (node (lf 13892706439) (lf 9150512885654113337368) (lf 13892706439) (lf 13892706439)) (node (lf 139100906021021) (lf 127556167467096) (lf 139100906021021) (lf 139100906021021)) (lf 16712016103) (lf 3391869)) (node (node (lf 1269787) (lf 123151745286190) (lf 1269787) (lf 1269787)) (node (lf 128106595147913) (lf 6936777489418304241676) (lf 128106595147913) (lf 128106595147913)) (lf 7986667575) (lf 117660831105076)) (node (node (lf 6509830161) (lf 1008916274136809536) (lf 6509830161) (lf 6509830161)) (node (lf 7584096273) (lf 127555966140476) (lf 7584096273) (lf 7584096273)) (lf 1153060609204256956) (lf 119859854573658))) (node (node (node (lf 13221601413) (lf 1117015860944044048) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407757334) (lf 12819300408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106994141370981130044981282) (lf 8707773037675025088580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 1220629) (lf 900805692213280796) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 81372987424776) (lf 680003) (lf 680003)) (lf 15772246187) (lf 100066497314832)) (node (node (lf 1286173) (lf 102258876825652) (lf 1286173) (lf 1286173)) (node (lf 8634058124478159274122) (lf 8707745985290935238668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 113643749955258445950943288) (lf 1135007172595253302)) (node (node (lf 15503646887) (lf 1135043453861691456) (lf 15503646887) (lf 15503646887)) (node (lf 16376283332) (lf 753752) (lf 16376283332) (lf 16376283332)) (lf 2056383) (lf 83567178874896))) (node (node (node (lf 1122313) (lf 819738698689445912) (lf 1122313) (lf 1122313)) (node (lf 66524279136281) (lf 16376127604) (lf 66524279136281) (lf 66524279136281)) (lf 1876069) (lf 3391835)) (node (node (lf 5838659591) (lf 8264979100320919928860) (lf 5838659591) (lf 5838659591)) (node (lf 127008023060679) (lf 6936804508817045258248) (lf 127008023060679) (lf 127008023060679)) (lf 70926084186217) (lf 819744752580083736)) (node (node (lf 846764701413228692) (lf 113257214492724) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 892941) (lf 127553281785876) (lf 892941) (lf 892941)) (lf 8389615731) (lf 119857706909760)) (node (node (lf 1053944578863022218) (lf 8265105228598277226574) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332287348809) (lf 6936804531906789441586) (lf 53332287348809) (lf 53332287348809)) (lf 17249050849) (lf 3490037776))) (node (node (node (lf 11476787339) (lf 9297996766251510611992) (lf 11476787339) (lf 11476787339)) (node (lf 9224227824150620029082) (lf 909834883244310596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040927463) (lf 3285391)) (node (node (lf 48930482233353) (lf 8043708243428550230044) (lf 48930482233353) (lf 48930482233353)) (node (lf 4899528713) (lf 9003074032256896827400) (lf 4899528713) (lf 4899528713)) (lf 68727597867123) (lf 837759151358033948)) (node (node (lf 1269903) (lf 9150485880549023481910) (lf 1269903) (lf 1269903)) (node (lf 925775) (lf 103366038880306) (lf 925775) (lf 925775)) (lf 68727329366109) (lf 981897979403911246)) (node (node (lf 92487031319406406267060242) (lf 1117010363386036310) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1126021967331868874) (lf 8707746009480191049784) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3375389) (lf 138546787024912)))) (node (node (node (node (lf 1597587) (lf 981897974504865808) (lf 1597587) (lf 1597587)) (node (lf 11363464596172608782356) (lf 945832893937762316) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1843423) (lf 103360267747388) (lf 1843423) (lf 1843423)) (lf 3506487)) (node (node (lf 3422724115) (lf 9150548914451132366872) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 129749620613212) (lf 516155) (lf 516155)) (lf 15638241481) (lf 3506557)) (node (node (lf 6107144219) (lf 117655261069358) (lf 6107144219) (lf 6107144219)) (node (lf 1044945627757707400) (lf 828739303156154380) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16712130743) (lf 138551552344116)) (node (node (lf 15100813465) (lf 981897974504865856) (lf 15100813465) (lf 15100813465)) (node (lf 12470512451469747699730) (lf 111063828348996) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1007727) (lf 123156241973344))) (node (node (node (lf 4764803079) (lf 6715317487938654404632) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 13289119814) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 1062957271447470148) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 10182836929063844724740) (lf 85769423536156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1728707) (lf 97865662087176) (lf 1728707) (lf 1728707)) (lf 68727060930661) (lf 109962102112272)) (node (node (lf 51131384569869) (lf 1135009369000722484) (lf 51131384569869) (lf 51131384569869)) (node (lf 614413) (lf 76971988680716) (lf 614413) (lf 614413)) (lf 136905775554745) (lf 927843788759089210)) (node (node (lf 1908903) (lf 963880278936961096) (lf 1908903) (lf 1908903)) (node (lf 16376168596) (lf 15570108508) (lf 16376168596) (lf 16376168596)) (lf 1958079) (lf 1008889885857349648))) (node (node (node (lf 10268778631) (lf 83570400329752) (lf 10268778631) (lf 10268778631)) (node (lf 66524816023577) (lf 1098983324385181746) (lf 66524816023577) (lf 66524816023577)) (lf 7315693637) (lf 3408225)) (node (node (lf 12282175639) (lf 981870486714056732) (lf 12282175639) (lf 12282175639)) (node (lf 118211393151111) (lf 7231970428395444469768) (lf 118211393151111) (lf 118211393151111)) (lf 7852679219) (lf 900827138058944536)) (node (node (lf 270363) (lf 119854284357684) (lf 270363) (lf 270363)) (node (lf 7315628045) (lf 846758099712180244) (lf 7315628045) (lf 7315628045)) (lf 8255135803) (lf 136350381572160)) (node (node (lf 1548429) (lf 981897975981359182) (lf 1548429) (lf 1548429)) (node (lf 48934106505241) (lf 9002839868166017318962) (lf 48934106505241) (lf 48934106505241)) (lf 3219847) (lf 7516569616))) (node (node (node (lf 13624500363) (lf 83570400428056) (lf 13624500363) (lf 13624500363)) (node (lf 35738222026805) (lf 1062957271447494724) (lf 35738222026805) (lf 35738222026805)) (lf 16040911047) (lf 3539313)) (node (node (lf 84628054252200188107210760) (lf 9298140883638609985564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5973286981) (lf 666609716838957068) (lf 5973286981) (lf 5973286981)) (lf 139104933028083) (lf 981891931620196380)) (node (node (lf 1564823) (lf 1116992771199991862) (lf 1564823) (lf 1564823)) (node (lf 7584096335) (lf 129754318340146) (lf 7584096335) (lf 7584096335)) (lf 114852675792889672658288700) (lf 1117005970372755534)) (node (node (lf 133603213598867) (lf 1135030259722092640) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 1044936275599786040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440927) (lf 981886979388424208))))) (node (node (node (node (node (lf 1106053) (lf 123151745286160) (lf 1106053) (lf 1106053)) (node (lf 8929061901273685835922) (lf 882780300131205128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241869853) (lf 8560172059089269456956) (lf 6241869853) (lf 6241869853)) (lf 3162411)) (node (node (lf 10537246859) (lf 8265042148516679974936) (lf 10537246859) (lf 10537246859)) (node (lf 68723570860061) (lf 1044943972181205062) (lf 68723570860061) (lf 68723570860061)) (lf 9076870068535266164902) (lf 3424633)) (node (node (lf 101715631349897) (lf 4295393326) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729259970569) (lf 103363488743436) (lf 57729259970569) (lf 57729259970569)) (lf 16980549861) (lf 123158389325870)) (node (node (lf 2214830097) (lf 8265042167208377647162) (lf 2214830097) (lf 2214830097)) (node (lf 598033) (lf 12348784696) (lf 598033) (lf 598033)) (lf 141304224719085) (lf 1117010366271782998))) (node (node (node (lf 4630585349) (lf 1008923970718318608) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 1098955282677751820) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321753) (lf 1098981670956793916) (lf 6510321753) (lf 6510321753)) (lf 3506491)) (node (node (lf 10403094675) (lf 9150593950447406153752) (lf 10403094675) (lf 10403094675)) (node (lf 11806208975238779568160) (lf 1099008059235991647) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16846266603) (lf 3441023)) (node (node (lf 14698127515) (lf 136347495825454) (lf 14698127515) (lf 14698127515)) (node (lf 120410416439435) (lf 846753701934104588) (lf 120410416439435) (lf 120410416439435)) (lf 16577650871) (lf 963870386754863158)) (node (node (lf 1368227) (lf 1008923970718318656) (lf 1368227) (lf 1368227)) (node (lf 14698569875) (lf 13288276038) (lf 14698569875) (lf 14698569875)) (lf 115457138689183988937637950) (lf 1135030264486920288))) (node (node (node (lf 13355786375) (lf 7895909108658213191704) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 778328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 129749620588632) (lf 1892515) (lf 1892515)) (lf 3195219)) (node (node (lf 10537345173) (lf 900805692213329948) (lf 10537345173) (lf 10537345173)) (node (lf 98531217821735768226848834) (lf 9127526408) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7584210991) (lf 123156241842192)) (node (node (lf 86322065875085) (lf 138546787123252) (lf 86322065875085) (lf 86322065875085)) (node (lf 6241738765) (lf 97866467393556) (lf 6241738765) (lf 6241738765)) (lf 1153058410315284712) (lf 102265521045562)) (node (node (lf 127555698213000) (lf 9298140907827865796680) (lf 127555698213000) (lf 127555698213000)) (node (lf 103367511432038939215052822) (lf 134156257230956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8658067521) (lf 85765396856848))) (node (node (node (lf 13490004101) (lf 7896026202248525037592) (lf 13490004101) (lf 13490004101)) (node (lf 136351858475160) (lf 1044940129259290680) (lf 136351858475160) (lf 136351858475160)) (lf 16443613413) (lf 3195235)) (node (node (lf 14429642887) (lf 7600959364060951412764) (lf 14429642887) (lf 14429642887)) (node (lf 1646665) (lf 7305793433487435923464) (lf 1646665) (lf 1646665)) (lf 16443662547) (lf 1008895936929988632)) (node (node (lf 778263) (lf 138546787516468) (lf 778263) (lf 778263)) (node (lf 1071978770998051014) (lf 103365233573926) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16846315739) (lf 109958679560227)) (node (node (lf 61026049810471) (lf 1117005965339525198) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526426767385) (lf 7453331383668640809016) (lf 66526426767385) (lf 66526426767385)) (lf 3293449) (lf 109955995041808)))) (node (node (node (node (lf 1597573) (lf 927851479636181008) (lf 1597573) (lf 1597573)) (node (lf 33538661834773) (lf 1062954524547579912) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057693) (lf 8560181066288524214332) (lf 68725987057693) (lf 68725987057693)) (lf 3195187)) (node (node (lf 5301739535) (lf 8043708241229526974488) (lf 5301739535) (lf 5301739535)) (node (lf 68723570810909) (lf 115455096979538) (lf 68723570810909) (lf 68723570810909)) (lf 13282196226605860044872) (lf 3187075)) (node (node (lf 828746454143238280) (lf 100063074762798) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57730333745161) (lf 9395994636) (lf 57730333745161) (lf 57730333745161)) (lf 8121147447) (lf 102265520603188)) (node (node (lf 4362346521) (lf 9298140900131284402234) (lf 4362346521) (lf 4362346521)) (node (lf 7584096329) (lf 107764756545596) (lf 7584096329) (lf 7584096329)) (lf 1153060609606975676) (lf 1008926174237950042))) (node (node (node (lf 10000343173) (lf 1008926169741606928) (lf 10000343173) (lf 10000343173)) (node (lf 65424633159703) (lf 1044916484390510612) (lf 65424633159703) (lf 65424633159703)) (node (lf 140752589668512) (lf 8560181070686570725444) (lf 140752589668512) (lf 140752589668512)) (lf 3440961)) (node (node (lf 12013756563) (lf 9298275989428408090648) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705568800) (lf 6936606350433440595976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040943787) (lf 89620666875920)) (node (node (lf 14698111115) (lf 1008906378532012084) (lf 14698111115) (lf 14698111115)) (node (lf 981897982089117834) (lf 7453367388276404027404) (lf 981897982089117834) (lf 981897982089117834)) (lf 66528306077753) (lf 100066497790006)) (node (node (lf 56628540203047) (lf 1117015860944044096) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584277) (lf 127556905664586) (lf 14161584277) (lf 14161584277)) (lf 2105535) (lf 702645106632753168))) (node (node (node (lf 13355901063) (lf 9150287705672744402968) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136309) (lf 15570821224) (lf 66524279136309) (lf 66524279136309)) (lf 1990851) (lf 3178841)) (node (node (lf 1237015) (lf 819740898383806492) (lf 1237015) (lf 1237015)) (node (lf 118211393167559) (lf 134149546344456) (lf 118211393167559) (lf 118211393167559)) (lf 16040911055) (lf 138551552344080)) (node (node (lf 103914386137229) (lf 109958679560244) (lf 103914386137229) (lf 103914386137229)) (node (lf 565261) (lf 108861583835156) (lf 565261) (lf 565261)) (lf 1153058410315186360) (lf 109955995140131)) (node (node (lf 15772115115) (lf 1117002666804641864) (lf 15772115115) (lf 15772115115)) (node (lf 1108007568553951382) (lf 6789203553321033809962) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8657969217) (lf 1008892084880637968))) (node (node (node (lf 9597722763) (lf 837753097870065688) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648923) (lf 103360469106748) (lf 103916399648923) (lf 103916399648923)) (lf 7047274535) (lf 3260777)) (node (node (lf 31337759285257) (lf 900805694897848348) (lf 31337759285257) (lf 31337759285257)) (node (lf 40136939708425) (lf 8560181037701221892104) (lf 40136939708425) (lf 40136939708425)) (lf 16309182643) (lf 1116999920173121560)) (node (node (lf 1319055) (lf 100063074844726) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 103365502009386) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846119099) (lf 1117002671837872200)) (node (node (lf 32439284441139) (lf 9298140915524447191126) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 9002857885863061717048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326229) (lf 123151745187856)))) (node (node (node (node (lf 1204363) (lf 1117002666804314128) (lf 1204363) (lf 1204363)) (node (lf 64325524332597) (lf 882782499154460684) (lf 64325524332597) (lf 64325524332597)) (node (lf 778331) (lf 8560199080687033729084) (lf 778331) (lf 778331)) (lf 3359031)) (node (node (lf 113259295359110) (lf 9298086838244058185752) (lf 113259295359110) (lf 113259295359110)) (node (lf 16980091037) (lf 127550328922200) (lf 16980091037) (lf 16980091037)) (lf 15638257865) (lf 3416479)) (node (node (lf 1946378259) (lf 7516717102) (lf 1946378259) (lf 1946378259)) (node (lf 128106595131529) (lf 6936804511016068513804) (lf 128106595131529) (lf 128106595131529)) (lf 16712130803) (lf 123158389325876)) (node (node (lf 6510092321) (lf 109958679560256) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 129754989428796) (lf 1728595) (lf 1728595)) (lf 1056891) (lf 1117012567442522202))) (node (node (node (lf 13221666949) (lf 1135030259721961488) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957911) (lf 12819333180) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 107758314258500) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 29139004465171) (lf 927827290380156956) (lf 29139004465171) (lf 29139004465171)) (node (lf 1614019) (lf 6936642379230459625480) (lf 1614019) (lf 1614019)) (lf 9224444023324234301610) (lf 102265520603152)) (node (node (lf 33537050976269) (lf 900822184887795764) (lf 33537050976269) (lf 33537050976269)) (node (lf 614469) (lf 909804096448970764) (lf 614469) (lf 614469)) (lf 113643749955258445950812216) (lf 1135014320695902262)) (node (node (lf 1035927981061849222) (lf 8265069196502723313736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14094467220) (lf 15570108504) (lf 14094467220) (lf 14094467220)) (lf 2023663) (lf 900803493189845008))) (node (node (node (lf 40133852274697) (lf 83567179104280) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737953542169) (lf 1044926379995160614) (lf 35737953542169) (lf 35737953542169)) (lf 7315726437) (lf 3490139)) (node (node (lf 5838921751) (lf 837755300114546716) (lf 5838921751) (lf 5838921751)) (node (lf 118210990497927) (lf 828737104401334280) (lf 118210990497927) (lf 118210990497927)) (lf 7584194665) (lf 878301993096364056)) (node (node (lf 846764701413228684) (lf 1008923970718318644) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7315628101) (lf 129752305074196) (lf 7315628101) (lf 7315628101)) (lf 8389615723) (lf 123156241842240)) (node (node (lf 1548459) (lf 963883577471844430) (lf 1548459) (lf 1548459)) (node (lf 66526963769431) (lf 828760193877082162) (lf 66526963769431) (lf 66526963769431)) (lf 17249018081) (lf 102258474074128))) (node (node (node (lf 13624270987) (lf 900803493190172696) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150619963546) (lf 107758515585092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16577798375) (lf 3441009)) (node (node (lf 48932092846089) (lf 8043744272225569259548) (lf 48932092846089) (lf 48932092846089)) (node (lf 57730333745223) (lf 81373255860236) (lf 57730333745223) (lf 57730333745223)) (lf 68727597867061) (lf 89620667170844)) (node (node (lf 1564827) (lf 8265069186607118663734) (lf 1564827) (lf 1564827)) (node (lf 647185) (lf 11946098738) (lf 647185) (lf 647185)) (lf 68727329366077) (lf 1008919577168183374)) (node (node (lf 102816619585683) (lf 1008926170815397978) (lf 102816619585683) (lf 102816619585683)) (node (lf 999919527894007962) (lf 8707773031077955321912) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391773) (lf 100059853537296)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008919572671741968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363716799950966136882) (lf 76972190007308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1827035) (lf 1044938474623008828) (lf 1827035) (lf 1827035)) (lf 3522871)) (node (node (lf 5570207763) (lf 8265123213309972791320) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 134148203995228) (lf 516151) (lf 516151)) (lf 16712016073) (lf 3539325)) (node (node (lf 6107389979) (lf 119854284357678) (lf 6107389979) (lf 6107389979)) (node (lf 127556839325832) (lf 828739303424589836) (lf 127556839325832) (lf 127556839325832)) (lf 16577880279) (lf 837769597188259894)) (node (node (lf 123156108116120) (lf 1008919572671742016) (lf 123156108116120) (lf 123156108116120)) (node (lf 14698602707) (lf 13154058308) (lf 14698602707) (lf 14698602707)) (lf 1007711) (lf 123158389456992))) (node (node (node (lf 4765048839) (lf 6862891440528599253016) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 13557555274) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876131) (lf 1044943972181147718) (lf 1876131) (lf 1876131)) (lf 3162439)) (node (node (lf 86321931657363) (lf 1116978477548290076) (lf 86321931657363) (lf 86321931657363)) (node (lf 11953940559313576148996) (lf 101164197019656) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389533805) (lf 113260637044752)) (node (node (lf 85837127663781805736280084) (lf 109955995140148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6241738821) (lf 1062926485121859596) (lf 6241738821) (lf 6241738821)) (lf 141303956283625) (lf 963872585778118714)) (node (node (lf 12416508041) (lf 9150548940839411433544) (lf 12416508041) (lf 12416508041)) (node (lf 48934106587207) (lf 15838576732) (lf 48934106587207) (lf 48934106587207)) (lf 9445859000902036996286) (lf 83570400100368))) (node (node (node (lf 110511187370119) (lf 1116976278525083672) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416639129) (lf 846777891391242296) (lf 12416639129) (lf 12416639129)) (lf 7852564549) (lf 3440993)) (node (node (lf 14429659287) (lf 1008892084880932892) (lf 14429659287) (lf 14429659287)) (node (lf 7896134315035445444742) (lf 7305757404690416893960) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7986896947) (lf 927848735823216664)) (node (node (lf 778273) (lf 1135026961187029044) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 846758099980615700) (lf 1695823) (lf 1695823)) (lf 16980599027) (lf 138549404860480)) (node (node (lf 1941693) (lf 9150566958536455831630) (lf 1941693) (lf 1941693)) (node (lf 66526426882073) (lf 7453331380370105925682) (lf 66526426882073) (lf 66526426882073)) (lf 3285391) (lf 136347495284752))) (node (node (node (lf 7453250302387237781643) (lf 1116976278525181976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35738222026781) (lf 909835982755938374) (lf 35738222026781) (lf 35738222026781)) (lf 16040911015) (lf 3195253)) (node (node (lf 84122774184073) (lf 1008892085954936860) (lf 84122774184073) (lf 84122774184073)) (node (lf 7047028805) (lf 8707529812508821061644) (lf 7047028805) (lf 7047028805)) (lf 16712114419) (lf 1008913529384468508)) (node (node (lf 1564815) (lf 900822184887844922) (lf 1564815) (lf 1564815)) (node (lf 6510206993) (lf 134152364916786) (lf 6510206993) (lf 6510206993)) (lf 114852675792889672121417788) (lf 981902379597906006)) (node (node (lf 837769598262853778) (lf 105015709261880) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321755) (lf 1062950674377703480) (lf 6510321755) (lf 6510321755)) (lf 3490079) (lf 1008908577555300368))))) (node (node (node (node (node (lf 1138821) (lf 7516717072) (lf 1138821) (lf 1138821)) (node (lf 33538930286643) (lf 891787499385962504) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605853) (lf 7453376421863937851452) (lf 68725718605853) (lf 68725718605853)) (lf 3195179)) (node (node (lf 10537246853) (lf 900803495874592792) (lf 10537246853) (lf 10537246853)) (node (lf 35738221977629) (lf 111057050501194) (lf 35738221977629) (lf 35738221977629)) (lf 1908841) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 123151745187886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7047159881) (lf 107761535320076) (lf 7047159881) (lf 7047159881)) (lf 1135043461982863588) (lf 10939662382)) (node (node (lf 4362346525) (lf 9150485882748046737466) (lf 4362346525) (lf 4362346525)) (node (lf 925793) (lf 127555697705016) (lf 925793) (lf 925793)) (lf 141304224719037) (lf 1117010368419266646))) (node (node (node (lf 1409392645) (lf 117655261069328) (lf 1409392645) (lf 1409392645)) (node (lf 65424767508519) (lf 12819005460) (lf 65424767508519) (lf 65424767508519)) (node (lf 106390194929471084095537184) (lf 8707908141265799938108) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3350935)) (node (node (lf 12013707411) (lf 9298167903037351002136) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601592) (lf 5460866824533992112136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15906726091) (lf 3539327)) (node (node (lf 12550627475) (lf 138546787516462) (lf 12550627475) (lf 12550627475)) (node (lf 129206509461643) (lf 8560136003903971360780) (lf 129206509461643) (lf 129206509461643)) (lf 9150697582724241866934) (lf 963877534855512118)) (node (node (lf 1400995) (lf 1008926169741606976) (lf 1400995) (lf 1400995)) (node (lf 16309182611) (lf 127556637229126) (lf 16309182611) (lf 16309182611)) (lf 2105595) (lf 136350381572208))) (node (node (node (lf 11208351879) (lf 8043483061248158040088) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 1564764) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 134148203970648) (lf 1990891) (lf 1990891)) (lf 3277139)) (node (node (lf 10268876933) (lf 1008892084880834588) (lf 10268876933) (lf 10268876933)) (node (lf 98530627489893313900199942) (lf 9127559176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449960527) (lf 10939662352)) (node (node (lf 103914386186389) (lf 927851479636181044) (lf 103914386186389) (lf 103914386186389)) (node (lf 7315480589) (lf 101165002326036) (lf 7315480589) (lf 7315480589)) (lf 9445854497302812360888) (lf 1116999922454822970)) (node (node (lf 58827831894059) (lf 1008916275210747976) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116066455) (lf 6936804525309719674918) (lf 135804116066455) (lf 135804116066455)) (lf 8658034801) (lf 85766202163216))) (node (node (node (lf 13490135177) (lf 8264961083723387158552) (lf 13490135177) (lf 13490135177)) (node (lf 1531963) (lf 1044936275599810616) (lf 1531963) (lf 1531963)) (lf 15906676933) (lf 3342691)) (node (node (lf 14429905047) (lf 7896107269240841109532) (lf 14429905047) (lf 14429905047)) (node (lf 4899528773) (lf 882780299661443080) (lf 4899528773) (lf 4899528773)) (lf 16443662515) (lf 1008913529116033048)) (node (node (lf 86441664369572614215221262) (lf 900819985864589366) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 999912930287337614) (lf 11140792358) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846315707) (lf 109962102440008)) (node (node (lf 11142328850567594852366) (lf 8265123247394833252438) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12691900407449987498056) (lf 846777890921480248) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3326217) (lf 113254932578320)))) (node (node (node (node (lf 1138823) (lf 981894675969933328) (lf 1138823) (lf 1138823)) (node (lf 64325524299827) (lf 666609717040283660) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369885) (lf 8707755018878469062716) (lf 8389369885) (lf 8389369885)) (lf 3375413)) (node (node (lf 5301985295) (lf 8265069170114444247064) (lf 5301985295) (lf 5301985295)) (node (lf 12685107357) (lf 1044950569250971730) (lf 12685107357) (lf 12685107357)) (lf 13282196226605860028488) (lf 3219847)) (node (node (lf 828750302635278472) (lf 1008908577555300398) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 128106595147973) (lf 127552744914956) (lf 128106595147973) (lf 128106595147973)) (lf 7986896983) (lf 10939269172)) (node (node (lf 6509830169) (lf 1008908578629353530) (lf 6509830169) (lf 6509830169)) (node (lf 6510157841) (lf 12617187388) (lf 6510157841) (lf 6510157841)) (lf 1153060609606910140) (lf 1008926176385433690))) (node (node (node (lf 13221568645) (lf 119854284357648) (lf 13221568645) (lf 13221568645)) (node (lf 93694038668630720082395158) (lf 12819152934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 140752589668512) (lf 909834882774548548) (lf 140752589668512) (lf 140752589668512)) (lf 3506497)) (node (node (lf 14161436819) (lf 85765397004316) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 630578720528236552) (lf 565315) (lf 565315)) (lf 16846250187) (lf 10939121680)) (node (node (lf 14698373275) (lf 100063074762804) (lf 14698373275) (lf 14698373275)) (node (lf 1053955576127045770) (lf 882782498684698636) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 66528305946681) (lf 1116992774085738550)) (node (node (lf 10847144912192639614982) (lf 1135030259721961536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16443400341) (lf 129755928952906) (lf 16443400341) (lf 16443400341)) (lf 2056439) (lf 83566373568528))) (node (node (node (lf 13356032135) (lf 9297861658262689251352) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558553) (lf 15839256684) (lf 35737953558553) (lf 35737953558553)) (lf 1990819) (lf 3211609)) (node (node (lf 3691192343) (lf 9150404801462079504412) (lf 3691192343) (lf 3691192343)) (node (lf 127007486189767) (lf 6789203534629336137736) (lf 127007486189767) (lf 127007486189767)) (lf 131407344877774) (lf 107212584632344)) (node (node (lf 6936696433977169445004) (lf 1135017065582231604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 893021) (lf 9932832788) (lf 893021) (lf 893021)) (lf 1153058410180968632) (lf 109962102112320)) (node (node (lf 15771984011) (lf 1135017065582559304) (lf 15771984011) (lf 15771984011)) (node (lf 1108007568553853078) (lf 6936804527508742930474) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8657838145) (lf 85769423388688))) (node (node (node (lf 10403029131) (lf 8264979098121896673304) (lf 10403029131) (lf 10403029131)) (node (lf 7010609527555859234970) (lf 1098981670956818492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7986798631) (lf 3309929)) (node (node (lf 48929945329673) (lf 9150485866255372320796) (lf 48929945329673) (lf 48929945329673)) (node (lf 5973286983) (lf 1062924286098604040) (lf 5973286983) (lf 5973286983)) (lf 9224480056519836713138) (lf 89620667072540)) (node (node (lf 1564833) (lf 1116992771199598646) (lf 1564833) (lf 1564833)) (node (lf 647241) (lf 134151828045866) (lf 647241) (lf 647241)) (lf 2072701) (lf 1135017070347386952)) (node (node (lf 63225610018867) (lf 1008923971792142422) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003407855819) (lf 7453367412465659838520) (lf 138003407855819) (lf 138003407855819)) (lf 3424537) (lf 7516618768)))) (node (node (node (node (lf 1335435) (lf 1135017065582231568) (lf 1335435) (lf 1335435)) (node (lf 64325255864341) (lf 891789698409218060) (lf 64325255864341) (lf 64325255864341)) (node (lf 778327) (lf 9002920938456868274236) (lf 778327) (lf 778327)) (lf 3408183)) (node (node (lf 1140957193) (lf 8265105198911463276568) (lf 1140957193) (lf 1140957193)) (node (lf 138551150198940) (lf 134153237332056) (lf 138551150198940) (lf 138551150198940)) (lf 136904835899593) (lf 3441021)) (node (node (lf 1946378251) (lf 1008916274136809518) (lf 1946378251) (lf 1946378251)) (node (lf 127556839325892) (lf 7231952416195958210572) (lf 127556839325892) (lf 127556839325892)) (lf 16712130791) (lf 10939662388)) (node (node (lf 10805813401) (lf 1117002666804314176) (lf 10805813401) (lf 10805813401)) (node (lf 12470512453668972421186) (lf 134153036005436) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 1056863) (lf 1135026963804553306))) (node (node (node (lf 1105927) (lf 136347495825424) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 12617244732) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 1044942872669519940) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 29139004497941) (lf 963856087935991836) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630403) (lf 666607517815701512) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 10939269136)) (node (node (lf 51129237020685) (lf 1008908577555300404) (lf 51129237020685) (lf 51129237020685)) (node (lf 761931) (lf 909804096717406220) (lf 761931) (lf 761931)) (lf 113643749955258445145505848) (lf 102265520652346)) (node (node (lf 1515687) (lf 9150512912042392404040) (lf 1515687) (lf 1515687)) (node (lf 16376283284) (lf 15838576728) (lf 16376283284) (lf 16376283284)) (lf 2023615) (lf 927825091356721168))) (node (node (node (lf 9740205138888510980100) (lf 900803493190074392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524816023605) (lf 1098983323848310826) (lf 66524816023605) (lf 66524816023605)) (lf 7852597349) (lf 3318163)) (node (node (lf 10268893331) (lf 9297996768450533867548) (lf 10268893331) (lf 10268893331)) (node (lf 127007083520135) (lf 8560117987306438590472) (lf 127007083520135) (lf 127007083520135)) (lf 13577380161132323242088) (lf 878304192119652376)) (node (node (lf 846763051944411276) (lf 117655261069364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6241689613) (lf 134150351650836) (lf 6241689613) (lf 6241689613)) (lf 8389615707) (lf 10939662400)) (node (node (lf 1400973) (lf 9150548944137946316878) (lf 1400973) (lf 1400973)) (node (lf 53332287348761) (lf 828760194145517618) (lf 53332287348761) (lf 53332287348761)) (lf 141304157634784) (lf 4295344144))) (node (node (node (lf 11476885643) (lf 927825091357048856) (lf 11476885643) (lf 11476885643)) (node (lf 9224227823600260169882) (lf 107758515617860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15638257863) (lf 3457393)) (node (node (lf 84626873552489231146975240) (lf 9150548916650155622428) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 48933166964745) (lf 6789068428839538032652) (lf 48933166964745) (lf 48933166964745)) (lf 13724936103172250681444) (lf 900827138327379996)) (node (node (lf 1826971) (lf 9150512902146787754038) (lf 1826971) (lf 1826971)) (node (lf 7583948873) (lf 11946131506) (lf 7583948873) (lf 7583948873)) (lf 68726792364093) (lf 1008919579315667022)) (node (node (lf 133603213631667) (lf 9298167939321234718810) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126021967331868826) (lf 101161244491832) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490077) (lf 1116992771199516688)))) (node (node (node (node (lf 1089541) (lf 113257214492688) (lf 1089541) (lf 1089541)) (node (lf 93091568025198314593337364) (lf 76972190040076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827031) (lf 1062952873400926268) (lf 1827031) (lf 1827031)) (lf 3359035)) (node (node (lf 3422773267) (lf 9150566928849641881624) (lf 3422773267) (lf 3422773267)) (node (lf 516143) (lf 1062977062656868447) (lf 516143) (lf 516143)) (lf 1117020816129425608) (lf 3359103)) (node (node (lf 10537361555) (lf 123152819290158) (lf 10537361555) (lf 10537361555)) (node (lf 127556839309448) (lf 8707691942095406694412) (lf 127556839309448) (lf 127556839309448)) (lf 16577880247) (lf 100066497396790)) (node (node (lf 319523) (lf 113257214492736) (lf 319523) (lf 319523)) (node (lf 16309215443) (lf 13154091076) (lf 16309215443) (lf 16309215443)) (lf 974959) (lf 1117015863829921888))) (node (node (node (lf 9597689991) (lf 702645109048705048) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 14094426194) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 1062960569982320714) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 10268876947) (lf 1134992876326207516) (lf 10268876947) (lf 10268876947)) (node (lf 15369576645) (lf 103363220307976) (lf 15369576645) (lf 15369576645)) (lf 16980484331) (lf 117658683621392)) (node (node (lf 85837127663781805736280076) (lf 123151745286196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7315480645) (lf 1062926485121892364) (lf 7315480645) (lf 7315480645)) (lf 141303956283577) (lf 963877535123947578)) (node (node (lf 1515657) (lf 8265123239698251857992) (lf 1515657) (lf 1515657)) (node (lf 65426915254355) (lf 16375513180) (lf 65426915254355) (lf 65426915254355)) (lf 8658067577) (lf 1116976278524854288))) (node (node (node (lf 13490004103) (lf 819738699360550936) (lf 13490004103) (lf 13490004103)) (node (lf 16711622839) (lf 891813887665029176) (lf 16711622839) (lf 16711622839)) (lf 15906709733) (lf 3490145)) (node (node (lf 12282159251) (lf 85769423683612) (lf 12282159251) (lf 12282159251)) (node (lf 8486430125394151096454) (lf 846751502642413576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7718199347) (lf 963859940656201752)) (node (node (lf 221207) (lf 123152819290164) (lf 221207) (lf 221207)) (node (lf 131405532717255) (lf 8707709960891962720276) (lf 131405532717255) (lf 131405532717255)) (lf 16980599019) (lf 963880284506996808)) (node (node (lf 1941645) (lf 9298140911126400680014) (lf 1941645) (lf 1941645)) (node (lf 66526963769417) (lf 846774592655032370) (lf 66526963769417) (lf 66526963769417)) (lf 3293443) (lf 138546786975760))) (node (node (node (lf 1155085) (lf 1134990677303099416) (lf 1155085) (lf 1155085)) (node (lf 68723839311931) (lf 945864779774967878) (lf 68723839311931) (lf 68723839311931)) (lf 16577781959) (lf 3277173)) (node (node (lf 101715094462613) (lf 9298167905236374257692) (lf 101715094462613) (lf 101715094462613)) (node (lf 4899512329) (lf 91268860657676) (lf 4899512329) (lf 4899512329)) (lf 16980549875) (lf 89620667564060)) (node (node (lf 8191210140627507527822) (lf 1008908577555349562) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7583948817) (lf 103366441533496) (lf 7583948817) (lf 7583948817)) (lf 114852675792886373586534460) (lf 1008923975214694486)) (node (node (lf 1089973376620322978) (lf 860264503768612872) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 1098979471933538360) (lf 68725987057755) (lf 68725987057755)) (lf 3162407) (lf 102262098051088))))) (node (node (node (node (node (lf 1204357) (lf 136347495432208) (lf 1204357) (lf 1204357)) (node (lf 31339638579221) (lf 74773166751752) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389402717) (lf 891816086218522684) (lf 8389402717) (lf 8389402717)) (lf 3309867)) (node (node (lf 85771370446980) (lf 9150485864056349065240) (lf 85771370446980) (lf 85771370446980)) (node (lf 68723839311925) (lf 1062960569982378058) (lf 68723839311925) (lf 68723839311925)) (lf 13282160193960349040712) (lf 3506553)) (node (node (lf 720660063086346376) (lf 138546787024942) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5973286921) (lf 108861046964236) (lf 5973286921) (lf 5973286921)) (lf 2023543) (lf 136352529055790)) (node (node (lf 6509830173) (lf 9298059835337991585850) (lf 6509830173) (lf 6509830173)) (node (lf 794641) (lf 129754720993336) (lf 794641) (lf 794641)) (lf 139104664527037) (lf 1135024764781297750))) (node (node (node (lf 4630683653) (lf 1117010363385823248) (lf 4630683653) (lf 4630683653)) (node (lf 30239992635415) (lf 891794096455729172) (lf 30239992635415) (lf 30239992635415)) (node (lf 17181712606) (lf 9003056046445689634876) (lf 17181712606) (lf 17181712606)) (lf 3375425)) (node (node (lf 14161191059) (lf 1116976278525575192) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288241696) (lf 76974940848136) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15906726059) (lf 100066497421366)) (node (node (lf 14698111123) (lf 100059853537332) (lf 14698111123) (lf 14698111123)) (node (lf 129207314768011) (lf 8707709956493916209164) (lf 129207314768011) (lf 129207314768011)) (lf 2039929) (lf 981884785264377910)) (node (node (lf 1466531) (lf 1135026961187029056) (lf 1466531) (lf 1466531)) (node (lf 8929206034056095482002) (lf 13556711498) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105591) (lf 138549404860528))) (node (node (node (lf 13355835527) (lf 8264843990133075312664) (lf 13355835527) (lf 13355835527)) (node (lf 35737953558581) (lf 778332) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925315) (lf 1099005860212703324) (lf 1925315) (lf 1925315)) (lf 3424599)) (node (node (lf 10537312389) (lf 85769423585308) (lf 10537312389) (lf 10537312389)) (node (lf 98531217785703672605851654) (lf 127552476479496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449731119) (lf 136350381572112)) (node (node (lf 88521223348365) (lf 963880277192015924) (lf 88521223348365) (lf 88521223348365)) (node (lf 761925) (lf 103364025614356) (lf 761925) (lf 761925)) (lf 1153058410315284664) (lf 1135009371618508858)) (node (node (lf 10994736881380117200906) (lf 9150593976835685220424) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951430) (lf 7453331373773036159014) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658034785) (lf 900805692213133328))) (node (node (node (lf 900803497552822404) (lf 819738702581776408) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32439015923739) (lf 1062950674377728056) (lf 32439015923739) (lf 32439015923739)) (lf 16443547845) (lf 3178857)) (node (node (lf 7896026202252887867526) (lf 8043681221830785957916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 48933166964805) (lf 8560172030501967134728) (lf 48933166964805) (lf 48933166964805)) (lf 16577880243) (lf 89620399128600)) (node (node (lf 1319067) (lf 927841584031465526) (lf 1319067) (lf 1319067)) (node (lf 1071978770998050958) (lf 129753513033766) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846250203) (lf 109958679560259)) (node (node (lf 11142328850567594819598) (lf 981902374027870294) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12691792317210438467608) (lf 846777891189915704) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3490065) (lf 117653515960336)))) (node (node (node (node (lf 1204359) (lf 1008916274136809488) (lf 1204359) (lf 1204359)) (node (lf 64324987412501) (lf 12818939916) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 7748542341442337062972) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 13892706443) (lf 927825093638864920) (lf 13892706443) (lf 13892706443)) (node (lf 16980091067) (lf 6376095832) (lf 16980091067) (lf 16980091067)) (lf 136904835915977) (lf 3375485)) (node (node (lf 828750302635262088) (lf 102262098051118) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 110514274869385) (lf 134149814779916) (lf 110514274869385) (lf 110514274869385)) (lf 7986896951) (lf 117658683621428)) (node (node (lf 4362346513) (lf 9298167921729048674362) (lf 4362346513) (lf 4362346513)) (node (lf 7583899665) (lf 12617220156) (lf 7583899665) (lf 7583899665)) (lf 1139548161054703804) (lf 119857707090010))) (node (node (node (lf 10000375941) (lf 123152819290128) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407855638) (lf 12819251250) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 909834883042984004) (lf 843877) (lf 843877)) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 819740897712652316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 630578720796672008) (lf 581699) (lf 581699)) (lf 16846250155) (lf 10939170832)) (node (node (lf 8043618171440365453450) (lf 1116992771199516724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053962173196812426) (lf 882782498953134092) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 66527500640313) (lf 1116999922186387510)) (node (node (lf 12282290311) (lf 136347495825472) (lf 12282290311) (lf 12282290311)) (node (lf 16443285653) (lf 134153975529546) (lf 16443285653) (lf 16443285653)) (lf 2056431) (lf 819738698689216528))) (node (node (node (lf 7305658333200028598407) (lf 83570400280600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524816023607) (lf 15838576735) (lf 66524816023607) (lf 66524816023607)) (lf 8929278100447367282850) (lf 3277145)) (node (node (lf 5838675991) (lf 837755296893321244) (lf 5838675991) (lf 5838675991)) (node (lf 113812943986823) (lf 6936777487219280986120) (lf 113812943986823) (lf 113812943986823)) (lf 62129856946281) (lf 107212584681496)) (node (node (lf 720662262378037388) (lf 1008919572671742004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 761869) (lf 9932865556) (lf 761869) (lf 761869)) (lf 2056315) (lf 109955995164736)) (node (node (lf 129205167022219) (lf 9298276015816687157320) (lf 129205167022219) (lf 129205167022219)) (node (lf 9076798001593970114710) (lf 9002857878166480322602) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050873) (lf 1134992876326060048))) (node (node (node (lf 13624254603) (lf 9150422813661565763608) (lf 13624254603) (lf 13624254603)) (node (lf 9224227824150620029098) (lf 891820484734795844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6912794663) (lf 3342697)) (node (node (lf 48932092846101) (lf 9298059818845317169180) (lf 48932092846101) (lf 48932092846101)) (node (lf 7047028807) (lf 9003056017858387312648) (lf 7047028807) (lf 7047028807)) (lf 2007157) (lf 819744752848519196)) (node (node (lf 1269911) (lf 8265042165009354391606) (lf 1269911) (lf 1269911)) (node (lf 794703) (lf 101167015591986) (lf 794703) (lf 794703)) (lf 68727732084845) (lf 963883583041880142)) (node (node (lf 63225878470707) (lf 9150593984532266614870) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 882806688208945208) (lf 120410684874907) (lf 120410684874907)) (lf 3490073) (lf 136347495333904)))) (node (node (node (node (lf 1335443) (lf 963883575726948368) (lf 1335443) (lf 1335443)) (node (lf 64325524299797) (lf 1004413776973873164) (lf 64325524299797) (lf 64325524299797)) (node (lf 778319) (lf 945859282015502396) (lf 778319) (lf 778319)) (lf 3424567)) (node (node (lf 10035172900632860393480) (lf 963853890657894424) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 532543) (lf 127550328922204) (lf 532543) (lf 532543)) (lf 16712016101) (lf 3473789)) (node (node (lf 3959660571) (lf 109958679560238) (lf 3959660571) (lf 3959660571)) (node (lf 110514207752328) (lf 7453313345080875483148) (lf 110514207752328) (lf 110514207752328)) (lf 16712130775) (lf 138549404860468)) (node (node (lf 15100813469) (lf 1135017065582231616) (lf 15100813469) (lf 15100813469)) (node (lf 12470404365078690807826) (lf 108864805060676) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1007735) (lf 1135026965952036954))) (node (node (node (lf 2617319431) (lf 138546787516432) (lf 2617319431) (lf 2617319431)) (node (lf 100617327796375) (lf 13154902084) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 1062957271447437380) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 29139004465157) (lf 981870486713909276) (lf 29139004465157) (lf 29139004465157)) (node (lf 1663171) (lf 8707529810309797806088) (lf 1663171) (lf 1663171)) (lf 68727060930667) (lf 13086752784)) (node (node (lf 51131384569877) (lf 102262098051124) (lf 51131384569877) (lf 51131384569877)) (node (lf 893003) (lf 8707773006888699510796) (lf 893003) (lf 893003)) (lf 136905775554793) (lf 900822190994817082)) (node (node (lf 1368201) (lf 8265105225299742343240) (lf 1368201) (lf 1368201)) (node (lf 134154513055892) (lf 16375513176) (lf 134154513055892) (lf 134154513055892)) (lf 1958111) (lf 963853888912556048))) (node (node (node (lf 9740205143286557491204) (lf 1008889885857579032) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524279119897) (lf 891810589130145842) (lf 66524279119897) (lf 66524279119897)) (lf 7047258181) (lf 3375457)) (node (node (lf 10268893319) (lf 900805692213428252) (lf 10268893319) (lf 10268893319)) (node (lf 127008023109831) (lf 8707691939896383438856) (lf 127008023109831) (lf 127008023109831)) (lf 7852679251) (lf 89620398735384)) (node (node (lf 846764701413179532) (lf 1008926169741606964) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7315431437) (lf 6936804515414115024916) (lf 7315431437) (lf 7315431437)) (lf 8389615675) (lf 13087146048)) (node (node (lf 1941675) (lf 8265123242996786741326) (lf 1941675) (lf 1941675)) (node (lf 66526426882121) (lf 8707691962986127622194) (lf 66526426882121) (lf 66526426882121)) (lf 3187075) (lf 123151745138704))) (node (node (node (lf 13624369291) (lf 1008889885857677336) (lf 13624369291) (lf 13624369291)) (node (lf 1548349) (lf 1044942872669577284) (lf 1548349) (lf 1548349)) (lf 15638257831) (lf 3482023)) (node (node (lf 84628054252200188107210772) (lf 8265123215508996046876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729259986953) (lf 666609716570521612) (lf 57729259986953) (lf 57729259986953)) (lf 13724918087124272316468) (lf 963877533110681628)) (node (node (lf 1237135) (lf 9150593966940080570422) (lf 1237135) (lf 1237135)) (node (lf 5302198289) (lf 127555295051826) (lf 5302198289) (lf 5302198289)) (lf 114852675792889672658419772) (lf 113260637323342)) (node (node (lf 133602945163411) (lf 1117015860944175200) (lf 133602945163411) (lf 133602945163411)) (node (lf 1126021967331803290) (lf 1062950674377670712) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522845) (lf 900822184887795728)))) (node (node (node (node (lf 872488965) (lf 1117005965339246608) (lf 872488965) (lf 872488965)) (node (lf 11363716799950966136852) (lf 1062926485121916940) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1827023) (lf 1098981670956761148) (lf 1827023) (lf 1827023)) (lf 3391803)) (node (node (lf 5570453523) (lf 9298140881439586730008) (lf 5570453523) (lf 5570453523)) (node (lf 1564859) (lf 1099005865245966440) (lf 1564859) (lf 1564859)) (lf 7315742763) (lf 3383707)) (node (node (lf 10537361547) (lf 1117015860944044078) (lf 10537361547) (lf 10537361547)) (node (lf 6107553867) (lf 7231970430594467725324) (lf 6107553867) (lf 6107553867)) (lf 16577781975) (lf 900819991971561526)) (node (node (lf 352291) (lf 1117005965339246656) (lf 352291) (lf 352291)) (node (lf 14430134419) (lf 127556503011396) (lf 14430134419) (lf 14430134419)) (lf 974943) (lf 1117015865977405536))) (node (node (node (lf 10134560903) (lf 7379400274593406222360) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 14093639762) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 1062960569982353482) (lf 1990887) (lf 1990887)) (lf 3260743)) (node (node (lf 10537312403) (lf 837755296490618908) (lf 10537312403) (lf 10537312403)) (node (lf 13490495621) (lf 107761266884616) (lf 13490495621) (lf 13490495621)) (lf 16980484325) (lf 119857706909712)) (node (node (lf 85837127663780156267462668) (lf 7516717108) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033730061) (lf 91269397528596) (lf 5033730061) (lf 5033730061)) (lf 136905641238713) (lf 981886984287633466)) (node (node (lf 1908921) (lf 981894677446475848) (lf 1908921) (lf 1908921)) (node (lf 48934106587159) (lf 129757942218856) (lf 48934106587159) (lf 48934106587159)) (lf 8658067569) (lf 1134990677302771728))) (node (node (node (lf 10268778629) (lf 7379517368183718068248) (lf 10268778629) (lf 10268778629)) (node (lf 136901614297241) (lf 105015709204536) (lf 136901614297241) (lf 136901614297241)) (lf 16443580645) (lf 3514795)) (node (node (lf 14429642899) (lf 1116978477548437532) (lf 14429642899) (lf 14429642899)) (node (lf 8486466154191170060422) (lf 846751502910849032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577896691) (lf 963877532842246168)) (node (node (lf 221199) (lf 1135030259721961524) (lf 221199) (lf 221199)) (node (lf 113813078204559) (lf 1062930883168370708) (lf 113813078204559) (lf 113813078204559)) (lf 16980599003) (lf 1008916278633300040)) (node (node (lf 129754989936780) (lf 1008919573745631310) (lf 129754989936780) (lf 129754989936780)) (node (lf 53332287234073) (lf 8560136024794692288562) (lf 53332287234073) (lf 53332287234073)) (lf 3350935) (lf 100059182432272))) (node (node (node (lf 1946263563) (lf 7896107267041817853976) (lf 1946263563) (lf 1946263563)) (node (lf 33539064504349) (lf 108858027212870) (lf 33539064504349) (lf 33539064504349)) (lf 16577781927) (lf 3309941)) (node (node (lf 88520954912905) (lf 1116978477548830748) (lf 88520954912905) (lf 88520954912905)) (node (lf 57730333745221) (lf 97865930522636) (lf 57730333745221) (lf 57730333745221)) (lf 16980582645) (lf 1134996726765027356)) (node (node (lf 1318945) (lf 102262098100282) (lf 1318945) (lf 1318945)) (node (lf 794697) (lf 107764488110136) (lf 794697) (lf 794697)) (lf 139105067245805) (lf 1008923977362178134)) (node (node (lf 1089971177395601554) (lf 630578720997998600) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 7305793462074738245692) (lf 53332555816989) (lf 53332555816989)) (lf 3211559) (lf 109955995140112))))))
set_option maxRecDepth 524288 in
private def p18582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a462f7862c8d1b15541f4468b82ee0432342c01b017a042233bc03d007e05f232fc1951939195616583cc8ca703942918c57073a090c05682008c63170420584248afb02b4275820089b719f42be4049805e01220fbc2a103ed06760ce84da821f008408745df868a32221ccc023125d0b2614e85de858f0a5c63e42ab855e0b1a0f2c2970555071e14e81e4833f067c0e342c3855e0b0a118c2af059108b614d8230835b06740d641e7853a079a0f8c29b045906860d081f0854f0a5c15342a5852e0a92151c29705450ac61588398858b0abc162439585620e521cbc2b1072d0fae20983ea8c5f18c4317461b8c62186a0b2c65f02c917d632f85f48c4b197c32945e78cbe179a2f7c65f0bdd179631285e48003195400046758cee19d2308c6850c21191e34286468cfb1a4c34846518d26194230fc6930c3d183e349860e8bf71a7c2fd461d8d3e1872309c69f0c2519c6338867c8c9f19c4327464d8d1a19322fcc68b0bf1190634586408b471a942d146638d42168a330c6a30b4517ee34e85a28863198c21845f98cc210c20b2c5fb02c917762fc8164800317740004269853209a21f4c41307d10f0620a83c0878710541e144258822109262ac41b193530ee0c98c54956b0a7c55a4b9988362e6220cc4191875323620e8c8c992b069464a4665853e199263bc2b718ed31e62758c7898e30adc6384ca1832e10b2630c1a718c131a614c8c6898e70adc639403b855e00ea237c2b308dd2ee61598bb898df106c637463b853e18ea1b5c41f06d50b0615982c087e3106c1f84331856e0cc2195c2b706550ca615b832890d3069c4344365883e0d921b1c41f06c50da620f8368847b0a8411e424185420902121c2a1048509d614f827484df0a7c137426d853e09b20d9c1a3036507ee0d381fa83ff069c0ff43a785720e9a16fc2b505bd0f3e20e83ce879b10741e643cb883a0f2a11dc2a1047508fe150823e8407069c10141fd834e07f2100c1a7040107460d281d085c30ad417042dd856a0b7216dc2b505b50cb615b832c865f0adc19743c7883a0f1a1e4c41d07910fe620d83f887eb106c1fa43f388360fca1fbc41b07ed10a620c8428884f10642134c9784be325a62bc41d18ad055e0d3815698cf0a846334c9f88be14122f6c6850bd9327606181068c93197c32446178d0a185a33fc121029902e604c80b88bd317a433f4c9b82562e6264cc041009a0c6215dc2ad0575325e150851901b208fa62ac4110b9a109256fc12918a917de31885f6956b15841374aaf8542036411d46838d0a1a0a555caab155e04dc09c8aa4955f2ad40998aae95572acc555813515bd17ae2d385ad0b1102e61568027017217ac15d4c95856e12c4227442b883206642e8842a84e30a7c1384c9382ce05bc0824c3b833210aa23fc66d032a05bc0a8447b88fe11ec2dd466d832a0412332c56104e1178e33686550bc5177e04481e689b711b426d8229086206b42ef866484e70a7c1394c35853e15841394b378242054a58cc5bd09e615e2034c19f00d2071a57bcaf7186a0bdc6144af786060bac61d4af587c626da4a0c3db07aa0f644e34927924e03cc0768af4924f2c640758af690b7216c4938b2f067a2cf2493c85b124e0cec598492f8606115c15d49278682216e59b8b3506a62caa429c34f06960ce4617485190ba2144429892704b224ba429c24d04a22502428c85d10b621441278852992316b42d2854a991f16fc2bc4c8d81b60f2a645c29f09c2139413a4c8986860cfc61c4c8782ce05bc0834c85853e1384272826e9907138c1d94c8182ce05bc08645e98caa17a22f5c6390c4a17aa63fc4c3053a02240f24c7d8b860a9a024c0830092011400d4c7b98ea173c2dd410f81da02e2085c10b02d2043a63cc0ad074d08be14d822e83ef006c62d81f7047d31de037832a8c131a7c30445f38d2617ca63ac55d0ab6113a639c06f065931c6037832e98df158c1d083f498db0a4c2c74c6b8c5a197632f865c98d3156408d826888df00cc160415789d602b40ff415582aa059c0ab403b88de00ec164454d8052021a2a4c54d0b4e1522633c52301ca08fa632c06d001a0014035806718c703fc07d817c98c313a42b5820098af148c07283ca8a6f14dc29d85ba977300c41604b998abe0fd2216c419085919a63348101019119a62fe817d01fa032231dc56904dd17f605180a102f9164624486690bf901260a18147010605f405080488b1f163c2d285908093068c043801b0286051c0244601834e315a1b3c41f06cd177e2ef86008baf175c31d46698d16199a322c1dd1769180e34586028c7b2e641a08b9c8bb7176c32242c788d20b1a2ecc5d90cd1182e2ec863c8bff17fc346860a97572eac1a08bb88c0b17fc346860498bf1a2c2fe4c5d88d61222071c0df01c6006a62dc0e101ba006a62cc0d701aa006a4b6c55f02460fd2154c297055121a605281fe90bb21a44b68257049621724b6c86912da092443d486984aa091c129886898af029427281fe98a705a40b7815298a305ac0b88152989f313c6288c53172931562d585a5039209ca627cc4f042608145bd4c5384122dc2628cb7d189f2e241068b6e989b27141c3881086db0dfc1c1836d1035312e0228049809205f2624c25b01b2042a012c0251892007c5794c49956200960108025154d) (ReplayFast.packedGroup 6 0x115c1ad4827953e209a550cab9041e2ac2548c47505b929a629483e494b312941964a5589620cba528c46b0359121e18484d3090d28f62918d2294770724094826c947328b42994a31830a3332517c0ed00ad28b631786889453172429986890c5e0792512c5c903c90abe51b8a0f03ba0aba4c2c43f086e12724b8c45d09391da614f82a119dd19c6003800f00cd13660038013010d114602a85e3090d0d6e2978488821f11a424340b9945a06e408780b91496115c51b4231887a130205cca2d021e0d6c26c85ab0b6a19c405c84510a9628dc0bc816d037608c4083445186b6136451b867114d228e452582e908a206ec1188a01144a290418c80ed10a911461ad84d90ce234ec05cc2a1017221441318a30817313643f78a69147228dc52582e908a228bc07480b9144a08c4518852f148119c65258a510ce21fbc2948a408ce316ac2da81b50a8917a629587ee89eb111428244d9946e114453482a1149628e451782e912e228c40dd8a01004600e42f48a5109b2083c1068a2514661da42b682bb0c7218dc2f2867100ae13d426ec0e909b91da614f87688bd311445178971146208c4512820b03b628ca118ca4114d228e40dd8a010072008c52582e908d217a431983ad0bae28f41dd823092e30a7c1048207040a29445128a330b0e1da614a814b148a0d5450745e994d20aec1808af688a30a7c15081fd03f610fc00781b286b728dc157ca4d06a62912101c43d036507be258807903a1043e54882bd145a2a44228846108ce119415084330366010414f8435001a10dc0078203006a29040878a00833f067c244410f94d216d40bc83cd1472352c17a85ab0b6a150c14f82a113761da44c289710776292c17a82af053e074423484890cce175c155835b065a043c52c8aa114aa07bc24f85f8821f0bd423484890cd619c451e8a3b149a28bc1d5834109ee28a204cc099041e13dc2f4810e89ef115410784f69a9706d452f4d498bb618fa548ca9114592a7e1ed83e11045209e41387bd07aa20c2046c417011a059254ac7af049e1ec227bc4d909ed2a460bd85b914d20da42d5816d15220afc216880b90160db44d98373101d2a4616081b914d206dc18d4a698542298e240804d0365297e52f8a63152a14ac5484a638a5e14b454f4a5f94be298c2948a689a8f12946384d45801a021a161c4690585350e02182de89ef14a427b4d41894a130269fc02d058134f64d7825112d524e627281fc919309ec49c48c1893e01a245fc8c1117e09f446444dd8a4e098a158c47505bd027e26e809f056134ee2d585b50a9524a64948855049a24ea69cc5ab0b6a151a1e0c3db078125ee14382c685330a642ab85fa926725ec49d827d126525ee140828712f534de13e80d30a2207ac123822f058e184c3134cb989d232e22bdc5570af534d60408183027934ce2338bb89a6305ac1b34d2f894e1302696c16f07f134ae096856b07e934a62e985468d3b174c65041158d3a079203fc07f022a04f2693c1170aae09a2692c28f1869347e2e9842c95eb102c09e43c1819e14241e049ef8c3e198a4a0c50b04a214c244ac9411146220c1eb88949283250457a89ee9133347c1ef88989a4703941e74d2187fa213268fcd1f13760f8443f4d1f87a60f54443489987ba0f4444c4c3f8a1214ca617c85b0bbe30bc1ab8c3e9a3b0f4c4214c37987a2cec19f8c3691f3101c20483fb11f1346e1cd83c69a33101c204884c9a2f062c14385c304a60a9a68ac29f024205f2689c12104e5344668889f7106a0dec4f14d119a220e441be89e09a2320c41bc881e99cf034c6734d0f829217f2686ccef189d330e1488cc28d27064c349480b86de0e1c1bf880a9a13342441883851069342e09086649a130e1c683c38913ed341612387f49a0702f4062801a9a030e6c1e54cf999f2049c0fd4cff88c614120d6c037035933e60ab8cf903f933f605a8181027533ee2aa857a99bb337409d4cf989d20fd267bc02b00cd33d611d851d040133ce0f58c6899e307ac1344cef814a07ea676c0e50799186e117861b0b4533ae1cd85ad07e933a615c82b707e5339e288822e8d0b1a14086810b018a3162342c05900be31643424ce580ce338e00780c899c316942d483f787ee337e0b8836699bb17d431145dd8bda1772303c17107ed067e2ec843082270e6c62b4001833e00dc0008606816702cc0894cdb8bb218d266cc5b10b19335e0cb842899ab15a40e5827299770a7c65d4cd3805619dc00d4cd18bda18ac0f249618ba2109a3f7c7ef071225821dfc625023215540b283bf07d1333e1d7858e998f07246634ccd855204f4665c5f50c5933262e88ca0998f07cc00d4cc5823a047c00d4cc3824230d2660c5a7048132fe2d385ad0b1932f628d85ba997715941388cb989ce16ea257c4af03a132de2b48272996b17442164c8985123222659c57b196319f431440bb818202ec00d43eb8186042a18fc559063e0faa07cc2a70d2203e2657cc5b048132b62b583f88227044c09d4cab81b208fa654c02f010d329e2b2812503f209d22fbc5f70d3532960b58177020d328e06c8240993b0b342274c9b819e03e2644c5c3055131f624082de925f0464202855507d51a9631286988d4704b42b583f68d430b2c1b485b307991a7e2e582a88d3b179c31646938b9a0aa233cc62f0cf1)) (q (ReplayFast.packedGroup 6 0x238e471837111d531561a883371665296662a8a588bc300dc2f0445988b2115c5df437f86fe0e043cc4861849e21824cecb4d01d62e0242dc85b13392d5e5ab8db5870a0e044c8496784a2259a41ccb1d06722fca404c839101126766e4899c9073096441c4c318b960792617c3e107c626425abc99306fe26a233ac67509a91a7e0768b568cf3172c26a86790d3d233615a82b30631216e6e4818b030a211a1dbc0ad076d0c7e200831e90132334126884a89b70a1c26d8db48d4b118c6b145b782de05dc03d8c58895716e42db84ab03a2371c038817c8bbf35f40ae82688af7216c61785df06b20d54618431f8b8609f418f86a50af5136e20684da8e6b28b4299466390120a2c3f0461f83d6198c30f87348d230f6c3484de582d210b26f1c27f050223820a0c0b50281277e1b989de9bc313cc2de818f04aa25ec6efca2d187d37760c581810f89376625084c09b5312fc2274805870a20126c3cdd910e5341668288079b0e201c12b87b09b0f094c12a87bc9a0b1fbc3f082590f592a5654a8d87100d2a5654a8255049e1f7a54acd050fdd27de4fb842c8feb1fd454a825904a21fca3fac8070f7a09343fa47cf8f9e0a1c14487c28f9f1f3c14287f0904f16cc6d48d6c81d303a44134ddb859e013a6a2c0031a89376612b893a9baf05a41204839907a093c41c4dd584e608026e9ccb10afa0eda6e3c0751b8d37462e482a683e303340f849f193e2374c6e888a09ba70f841ed89ec9ba30f4c44b4dcf88f20b826e6cc5f14a125fe5a9820f16f1237627281fe84f709ec49f897f04fe23726c9c867049e21e269ecd931a79372e4c989cb04b222126e4c193030e063441e4daf882a36ba4d8c28b1361371e25581d09b8b33b444a447188be11c26c2cd85127d370e008800d000606bc62d804e913320f4145887c912b226444a41f7953e07da46ac279050a0a1c46a499d90ee060446d4691819e1a423b5c25904aa21523b0c76b0ec226741e9875c8ed71dac3cf499d87ba1d820a0c2851b6a332c0a0476b8f0a0f443b547618efe0f5c3b04907933a0e141b8899a9203117423848d3850a0a1c48048ad915a0a24483427b91a6231c13d893691a70a1413c88d29b830a1414388bc9b7f01b4035817c9b7b07ac6734dbb85720acc1d84db99b460ec2072c0e51b46090a645cc8b0a0931162958c449b6f05a411f46498c9218b26dac185050a0a9a266c43f088a13326d9c2530fdd36c62828c4e9473096468b84f314710e761ce83ca9b5f142414c4b9982de2e626d6c02f019136ae0d181a70479337639a8283022e3372238c471093936a61658d9c9adb132c6b64da78b5216cc24d854298530e846144691831602d414286909b4b0ae415a83c69b47069c15c84eb089d368610b8bb69b3f083c5b94d9d873a0f1a2fbc555023215e42fb813a81f3033c07c49ef882627ba6cdc0e5048527be14d89ee9b2f2d446cb8bc09b33010c1b24d97841e2dda6cac16707e9364e12c824d12f136460b782429b1f03346be43c38a120f0a2eec3df07c2265207bc5dd01ed136e26d86288adf15bc2fd4d8d81ca09026c5c7ed06ef0ddc4a84d89852216324fbc169079909ae055826a858f061414482c68ca31944314413f827e05640a049f193ee229c1ea89f086f725443f6837b12b9361e3f9824b0fc1361643c8257135d03e60c580f89aef00b40334bad975a0c1c17c8abe975b2b0c17e8b9a933b26a41b7899c8c7b04b413a433b8c7a2eb45d0833b17752c161a98b0495432a84565481d903a0dbc417426b84d60802693c39b076114ce2de84f30a652b965728d27157e0b9c5604d2785ea0c045cb4c9b87b6326a548c0051a4d18f631e833d06a62ea2188c31100862a42693c00d00cd17862f080549913010c16e4049834601220fbc44b03ed121e229848695eb061c57a4aeb88e235da212c18708490d6e235835a811b0a74046431f82360c7a54fc0e115d525b606c8a9e8e6b0a0c6934399830a3222156c2ad07311bfe20d896c8de31cd4378874704f61bfa378c27d05121bc239ac7350eb60a0c3794d83824209d2676c52319d9360623884730b7535fe2308bb89afb142c1174d7b873630a609183f495d308545654ae595ca0bf41788c2895cb2ba41728ae49af305bc0b4814e9aef128422e844e9aeb011c0be4c2b86fe0e0c1c0882e95d706bc1204ae7969a082c5b94ae398562b8c57582ef15cd2b8e5718c2b85fa30aa571caeb15c530ae18482f118552bae17d82e515d535ce65c82008dbf062c07b442587fe109236ec6dd0dbe113a6b8c185031e062c3d5479d8f060f543ce4d6f84f209ec462421d83d608726b6c4c9089d35ae2d783669ad316a42d785889acf173c2a14d65830e04ea6b1c4e50a09358605a89489abf02c41d94d5d80ca04322f0cc5f0bc1356e2328bb88d2303dc34882a69ab309046774d57802603226aac0a50191336e66d82ba98d70eec4dd4c3b832617340f28c6b1875354e27284b1814a0802198c07909620cc2658c4e504012bde1c2888e913f32c42bb489b95ee354c44d840b113d354e1ff84051149354612081fc9a9f06dc12049ef8ab227bc6794d4d8b960a926a5ccb10af131e615c8c789a47106c20f8d21894a0ca216dc04305b533362b5812d04e531f60268c7c95ef21146908846953f096c120435b85fe) (ReplayFast.packedGroup 6 0xec1f28a530a5a06ec53242e5803a193c50f8417082a10444e887730eea0b941ae839b057e037c168856307e10d76172841708221dd43b9841513a200743278a1f07360afc06f82d305a2158c1fa8077064f049c00d42e585ca193a17cc49b13c10b962088417082a349c4e840df8736342c68d83c90b5a147c0b780e3089e0c9c1fc401d943e105c208801d1366037c16cc2e51a7e0b64176830714090b6653f82f1140d037e2088417003a26cc06f806b143e11d454989f3060e34fc50440df8822105c00e89b3143e0b7464480030582037a00ec64f003a0e6c16c42e585f229cc1728a7e85f30bb417c8a6e85b3105420889b7082a1044275401d882a104400e84f681bf037c53982fd140d037e18382f91405007632788f3003a16cc2d7835d1a5a0f2a00ec8f305ae0ad43278a1f003a158c00482c107610076327851b02ee0d9c19180df11e60b6415a806b143e288c1e28a8d15260e542ed8637003a34fc504830713c900760358a23082227cc53b875f08b60aec00e801a878b23cc28d83c5081e05e42dd817706ce036c16b82b518ae287c20889a11856220c4b7849d138a31ec2a08db5139235041268a1293cb104406d888308de2ee469f8d7b11d2203c0408a1b141a03b44ff49a188220b0a28dc8f305ae0ad43278a1f08220f2c2d6851b13420d9c190844f00120b043af89f311e60b5c50f83cb0a2e12724d0c17106be0fe2479c3c9078e05dc2d983689043105420989e707122082415c16908510a9e65982a6903337f4227464f8826105441588190c9e25844f5464f905610542098819134201ac51185a102b6279c66b88f30512193c2b886788c9f105440c8413144620ac21385d313d201ac5478a970a5a193a40cc9e5105628641658417082620644b089dc9033105c4f2882b14320b2c2098cd711e22664144881902c21654040840d1461286620b8413142a10b42d385a9079a05dc1b488190712276250ac169079a169c2134a138976299a508c2cd09960da24f9c06b13e52036508880d137d28461c18381105927ce54982f914ed279620989e5070220361c4880c93cb104c4df8383105920ae208841310560e244f949d586c60d942d98177079d208e3cc83890d85181e1b183650b5e181a3b8c3f107e616bc66f467b825a32b22b3c3f902e20d922b1c5630ace113a335c823071227b2327c1bf14c1192e54182e514ed190601c83951a920b1227bc9b709d70e0c411439793e626f41c7882a86ff16cc1ae83ce85870dfc3af406b80d6134c1618305144614a422a8a690c9e19ac24642c3950a01ae54e8a13149e291c54d8a2300d6287c69f830f072e00b4159852914d2192c32685d714fa19ec16183ab142a289c27b8a57034e02b4275864113aa0e6c6a3833514f519066b6836306d201bc252c091003501ae1598a1f1446290c2948a690c9619041ca806b076a286453e803308de27942528771059e0b2c1668a81089e158c63783f1014601dc00d477193aa31cc1f883f30b5a05bc1e5406b9446290c2948485143e2844159803117720c6c3b889e507460e841cd89d5059e35b4035801a93ab105c20a841113aa37ec4e849e5882e104c6a389e5084e16a42e98d3113b51dc620b841315020b2c1cd877095031054208877d1bf61e0a53ec5d70c820b0c1ca8a7c872f2a0454782c3072e29a2252c4a3094a0fc2523c34f148d2876252844e9427284c50e8347153128761a5834703ba287270cc5d10b15284e53c81dd14260d3c53a49e5882e104c20a841113ca0b2c4eb4a9d85f6287c1718309060a29cc69f8a06950b0d345474a6b8062021a50fca2315462a7450f8e1908ca134c1a68337150a00c4208806f010e07646368cd714d615cc4fc4e1988ca293a50fce1908ca287c1a68a1c9c3311941a8834f15312a76551846108ca2a741a68a9694d310542088a689c2f0d3453c4aa3954629d41a68a79069e07745094aa3868e291a54dc1dd1435135e0148e16872b135c2098415072918fe1a48a988137105420880ed07ce026c320864a872f193c31f406b80d601bc1b342c3882e1054161409b8826105404d839694472a6c5518a2295370d3c54d4aa383ba2a6c1a68aa29c2f01bc0434e1587220df44a74e13854214642dd4a5580f22952698cd31085138460cc84289897312c0d94e0f8a3e0f32706ccb903f9382e23282c089bf138426f85ba9bbf063c2e48ddf03c9382628a8513089d36a625e8da88a6b14241ed85349c0f145c2a14e058a2e380e165865502ee0da21e1c0cf07b60f0a24ac2cb0635123e247849518e938062e785889bff2bcc1078afe9bfb00541974dfb8ba6109a6fcc47d0b7536066c0849c930f24cc4c34df7990e053a6c5cd8b128a1f8c1ba87e4928b0e3c1be89449b17362c4a54df5831e0aa24c3c99704f2261a082c0d9020937ce23a849c9be30a1c2e18d4b1a2d37be25683289bdb0f340744deb89fe163a6f4c1b50485377627f8d669b3b066468f4d8f831237721cec51b073936361288d8e9a17146c6ce4c298ac630a25f6c5231b190a461488d0a877f104c1df4b1786a20cdc58b4b1d963a0d241a88b14963b2fc41a58b1c8f3b0cdc5f646e38dc61e7437446e39bd21b8c1ed877c9bd30f841e986dc81cb039462b4de7859633b26e4c5af0b660f3c6e3c16f07e904be03b83ef025d))) (q (q (ReplayFast.packedGroup 6 0x128c2dd44f5868e0d3c59640e58a46039221ac43509e9167e0568c568acf159c2cf824d049224fa2f7c5b30b52152a29fc08f0a7d116622c8ba108a62e7a2efc95d070e1fb22edcbb30a562eda2e8c87d050221aa2cfc859048e21e22cdc28b130116562d282728acf24b4433825312d515065c28529171114fe19283668a37036c28b83ca89ef148c6cd44eb8332036412d8d5c827b045c141813c89ab320c28244a5917e23546f188ce892f1174260445b83d62f4220ec41d1979103e21b84c087ef34f4453436f86de22841b8888c86df0dbc57b43ef82da05e408343ed8b8604642028a30872f165c13441278502049a1cac1dd02a50dfe28c854a86c3062c668435d869e0d3459843278922125c22742c586920b12188cc5516760ce461e42f9889210ec26042d3887a10d424e42d180ca042a162c34b068e2cf2161c18b031e1ee210dc4651a81049e12581eb0aae13cc093860d0435056e0cc8108824f184c30e85de81eb15dc2cc84d480c3048c0cb8150806b140427d844e803b018400e8aa3006a037e21481670752037a01ac417006a104c0308999003a13bc2cd815b0b2a384466b8427111623c42e985d113b6276416289dc81bf0fd42d2842680c300d400e8417082a10444e882c300c20d7416982d1024e0c4420b84130822275c3ba87730ac610544e880f5111a037c1ce816f18dd03d61cd87750ee60fd40958d03190d037e20884170ee61dd4227841513a2104c4eb839b18ae25cc242856309de165407a82f913c2250434086131b1a037c096898903d6253a06fc7750ee6037a17cc39b081e145c29f8d0113f605bc29b84a907f10b661cd8dc71a01049e1618035082e104c20889d70eea1dcc20a89d100c20d74168856305a60e6c09382bf07ea058e0958326824f10542088417006a27441ae841313ae0e6c03082d30eea1dcc18e81630256049c00d802b0765058e20a8411082e00d44e8835d0826275c1cd82c30eea1dcc03082d101bf158c1fa40618586105c208803500c20b644d94061882200d420b82c30eea1dcc20a89d10826275c03082bf01bd03d6126899a80c3104401a841705861dd43b9841513a2104c4eb831701ea018406f40f5806a105c209841113ae0c5418b8051082a27446768973090a0074277815b02c6165444682f906c2145c4f089410d0e17bc07a839b1abd0d8620b8411082a27442098d1b13ad0be612882f885cb065408342c3803a119c22d4035806a0b9403582c306bb1044615835c864323ec1c787ca85cb0b0c1f642c584b20a24162889f1ba10b0e16180350ba2169400e8ce108520c840b383e707ea0ea417242c385862082177c1bd06390b1600e84ef0b3e056c2ca84d307290b0e01a841300d620320ddc8e91ac2220a01ac3ef084e104c20882c3058a0fbc00e803509c623ca01ac413084e1044161878d0f160fbc0dd8d6d06d205dc01a801d11e6383c1d4809b05c906ee00e84130822119c22f81bb062a26f201ac4270822104c161878b0f1a0fbc00e803505de27541b184e31ad90bbe20882c3084e104c1f782c585960e5a161c3ef05860e6c3b842c387de109c161817106c233ac17742c386420fbc213801d08220b141bf85af09c20da416582c3056e0074227809b08ce0b921bfc3ef06fe0b2c1b4839b1b910dfe207801d07de0dfc1628321056e1294227846707ed1296004843b05820fda1bfc4e307ea05bc0b9837f09bd0fde1f7801d081e0e6c1fa816f02e60dfc26f83f708b7118c17243f787de0da416582c506420adc21384110586113a1f7c42707db1054208866a87cf118c26043e5825a15ac13843cf8d3618bc154414184a605021e2c5170ca90e560f2835f945a14c21aec80f07122712177c17b02ee103c2dd82ef056a0b5c1af82cb08220b0c01a856285df0f3c1f6836285cb0b9431f8a7485cb0d1c70b42c589960b5c1b441bb8c960bec1778a6e81370adc2318a1c806b0074231846703762a1c1998a78803b00742138035003a193c2d3809a83770cdc1a48a70813720ac680406b8b52169c7014035882e105401a89d30712205a01ac035003a193c50f89611b76109c66b842919c2059c0b583211a8231bc1b4841500d60e0c1c489b90f023272035c415105220943e484bb081a2a6201ac01d0b52109a00ec01d006a0ec200ec03505ca00743278a1f081e105420882b900d60c5c1cd877d07460e846b6836306d20c8c1f7816b02f6334c1dc406b85720b9400e864f143e105420882cb059a1df42b183a11ada113c19083f6806b0b9400e864f143e105420882b3006a01ac16582cf0efa0e8c1d082bf003635b4191808f06cd01ae159841508220e6c3be83a307420afc6b6860706d20c8c252403585ca0074171864f00d6287c5118417082a06ec04d830d006a281c545864114fd00d651180350c860e5451f4035882a1044172801d143e01ac3278a230376026c18688f305c6182c32683e507ce149c2968035099611cc1b489ed02ee0e246f64035882a10443be830d0566158c2b382bf082a10443be830d05660b8c20b83210646113c1ae8035058a06fc52e435d882a10443be82b30036049c637409b85660b8c20a841115260c6c5048a8d01360b2c16782cd14561df42b180330ee20fd4191832683770b8c20a8411061e0c4c5498a83151a0e54321860b0c9a) (ReplayFast.packedGroup 6 0x17ec13c854f04de1d1a2bcc619034e068c27b8397053a123c2bc8185073218b431386290c1219f41118c4f0bee13bc28b8431044e1ac439380891a02032c0b24227872e0a740d381a3034a091c5e88bc5179a089c0f0816484470e5c14e81a70d5e1c2438a8089098605940f3822704462f422bcc619091e170c0d381a309ee0e5c2bc8c4f0d5e1c2438a86ed1bea130c210862704560a64385448f850e123a2bcc619034e068c27b8397053a15e437686ab0dde1854044818f048e18b40b28bd1044e2f122bcc4ef0b861084263861f0c5219f42bc8643069a15da321c54f0aaa190a2bcc5c30af21dcc2a786438aae35ec39f461f8d2637d43614619834e1d6c35a87550e1a313c2fb85170c321bcc26383910ea518660d381a309ee1c74386828b0c32036c36b824916f9186614581a7189e34041e58751075a10145be8bdd040e2d6a115c6270c1218b414e8089031e0b2411581648c2b170c6fa83990d5510e6398861508721bba30ac6ef0e3610c41de87268c1f069c0f58b7088b7091c22d45f7889a069c21d8db0891f123c210828705121bb2212c1a7034610922f8c1a703460694137826d0b5a36422e0c0cb047516562838298882f068c20b4559834e06946c144c7889a10ec35b448f8e1a1c5c13e870a88970dc41c486ba888f069c0d2828f1569110625d857688731a6c3178398886310143b9442584ba1dba210c1a7034a0a343af441784c2126c0e143978e0a0e24356422f872e08ba1dec12d07790ffe00584ff0b5a123c6b343fd80de32a21f0c5b30b52150a1efc51509050f562e18d4b05490f460e9827485070a0c4a143bd834e06942b58274867f0e241b887b485730ae456c82f718050ae617582e915c10ade2d7858a856b146412042b38aa6154421842918b5a162a10ec18b186104ee13f83ff02750636149808d83ba055200cc1670b29002e19f80190566002c15c83bd0c9e0ecc06483bd0caa19ac1de864f0caa0ad415c8a3d089600640ff829110a2087415a82b9077a0f240b48da50b4e10b432785b3056e05dc1b586810b5a0fc406585070caa28f41e886eb0e5e1e4c3f78745031a046c0f5822f011a18621e8c21d056a0ae41de83c902d236942d3842d0c9e16cc15b817706d61a0420b85ad07e2032c2838a3d07c2171c36986e10d9e1b5414d855903d635f430b84c70cc1087615a82b9077a0f240b48da50b4e10b406585ad0c9e195451e80190566002c372879f0e5209441d883b309de02c430083d10f46032438982910e8207ac6be86150c1e087413b858d03ba314a1e8c2b905660ef432a83b1089610e42b68504877b0f541e884411b3a1e6c1e883d50882367432687a30e261c0c1ef86fb07fa10542258019056e0ae436685bf077a19ec1f887410402153c64b87290a22187a1dec3d107aa11046ce864d0f4616fc36683df0df61c4c14582b905660ec4277870307fa105432b878d0232155464786990d1e18941de85fa87a30f54210842507fa0f441ef83d5088e19fc37a4447888e1a1c32c82850c9a1c62223c44705720acc1d884ef076602c42e0864d0f520e4436545c187fe061c2e085f6888f36ec3bc84ff07fa0f441ea82b305720ecc2f8844708161db22f8c79107221b02223c0b109de0adc15c867b19d20fc46a981110a9e325c6b285f10bea187434c85790e321d24678873287fb0f7c1ea82b3056e0ae437b83b1076613bc058871107fa1dfc0c3844109fe1e2420585c1051617dc3bd867b0e7a354c66e8c9703d61c92220c3d507fa1096383876087fb0ae415983b1089610e438043df87aa0acc15c80c307650f561ea83df0efe196c66486f887bf196c1ef8775199219aa1efc659084a0acc15c83b10d3a13bc27f86e50f1a1c4c3d185550c8637c21eac2b3056a0f7c1ea83fd0db6126c18a43fd85720acc1d884ef089610e422384410dba0f843c2865b09fe10943c487110ef60ff43b843df889610e4223844107a20f7c36e43d58eba0f5436c470785660ad438347758dca0f6c3cf46db87a60f5437546818eea1a0436d43ed85120fb23b6c76d0cff019433f477d84c20b42381c29d0e051b362618702898f131c36647798b9a19623b8c7710cb11c1e0328316877f0a5c1df862d0731023604687068ee715542e185788ee3112c21c844708821b743bd87890aaa37c20bac1750b751dbe28c823c8ebf04841364757980e0ba460d46438f4610043c646418c86190219ecc37067a30b41a28b2c8e0310ac6ce85048df336ec22584390d6f1a7428246878512196212fc25f03fd0cf619e8357166519160d981c287d316b42d28546867f0acc15b8b9b174e0cfc19e864516110ef61de83e88cb31d5c1c486b68caf195c32c87008d030f841ea87790caa1dba33fc49b119919ae225843905660ae428283b08cb319643d1465b80320acc00582b901920eca32cc3ff0f2d195e32b840508161e3232bc6fb07fa1be209ec0810279195628b8da48c9f0ad415c80db0791193627f8dba8be705bc0b48150884b048c674413b822e061c2e383d3084a196c32b86590d0618742f98c690276081c1078c3e8c97065468a464385121292320c4a511aa232231fc63f16aa08345a1463f8416085c5bd46378c6e0f8c1ee88568c6f25241f088548c170a3433f447d88fa148c6a1460788fa145c6a144a18942)) (q (ReplayFast.packedGroup 6 0x1ad46a681db0c5618b431386290c2e17d433e81ad0d8e109413086b10d52045c35983bd088e0a3435f86c90d56067608c819c822f1aa406686270c3a18ac30b80cb013a09dc0f58cf31b7a08ac35f86bd022e1aac0fbce070b4a35ea0d6c6b50b9609141cb84c30196027413b81ad04b61ac428584150d7a1124364828f0d6627bc35f81f70b4e153a224c09d024e13cc35983bd051a1afc11186aa882b0e5c14e84151b7a17ec35983bd088e1afc2aa86c8835b149c35a809d034e068c354826309ee1af428483db035a058426e86aa81f30f6c07c443b880a14fa065c43b09fe10ec225809d034e005422481a50196174c2638295085a0ef40b3816b065e35ac13a443b889a10ec28289610197208c1c380ca8be3174c1b385c182d610b2299c6b1071e1c7a225c53308960dcc3bb413d8306103409e453388961b1226ec2930d9112261ed850904ae14ca02bc48909ba015a2dbc08107d9168613381068b2b012c6ba414d832a324c0a64579972a083c5b845638122006a2a7c39b1732340229fc1190d1a1944163451b8b7e12ec67d448d885a05a4680448b85260552217c48d085e122a010c021145d11e623c8df8874b0e9427280ae8a23095439a897a8017002c6d4432780160c9a01ac00b00691436005881889b7002c2b141638016058a247c00b198911b60058e0888b7002c657444f801616da220c00b198d10e600588268863002c6e14417801635b2208c00b15d502ee00580ba878b002c68142c380161a12024c00b00910a660058c7484d3002c62d426780163162071c00b01c5006e005801a845f002c227422b8c56189c30b822a845b045c0f582190c1a184c115c61d045d089e6ff8b0e844b113421d844908861b8a068c1a70346034438e417582e605d2111c289086107de2af8588835b17240d641a1889a06820c9c1930585079e0378a6a83c7132429f41c58b86136a0d6c2590d2105060c58140834314740fb41618b8628e20aec2791bc505660488dda813b0564362809d070a1b0a0acc389013a0e1c3cc40d380ca105a04ec9610139034655786d681970e14362409d813a1e9c1c486c8813b0344069809d030a063c0c586ab0d52108412d82610d661ac435781270d8d02760d381a5013a153c2ab826f0e860e24359409d81a6170c068824503ca189c0df81bd072e0a74226843b013a096c130848f0a0a032c0b081590d5e05743634161872e068c0d284c30f4a1c542798bcf03c62f220acc6270b860e5c14e81590f4a1c540aec50b09e629b42fd41598c4e170c1cb829d003a17ec115850b0a2207143c140cb8c5219f42e1872b0e5a1c24279857709a6309a04ec0d30b86034412281e50c4e06fc0de8397013a05740b0815909860e5c044824503ca18b414e81a1003a0e3c1be825d02ca1b4438f87210196033c1e2872282b31b9c0ac872a83430e5c04486270c5a0a740d381a3003a0e3c1be85fb02ca141c06582430e5a1c7c3908509092a1c8a0b0c397034e068c36286b1098613dc2f884250d7a1acc6d786c682bb034c2e180d1048a079404e862d02ba0584354862d0bea034c24786af0c1e1acc1de84210d7e1aac0cec40519f905860f28627072e0a7400e822b0bf505761cb829d0b42130c36286e7011203340b2409d8c56185c06980d1048a0e5c0d381a502ba0444136809d0b3a130c3a186c50dce09f40ac872b045a078c5b54159834e068c27b84250f021e9438a83db1bc102760b0815f0c4e182406985c301a206fc0de8397053a079c0e385fb08da05640ce85110a1a123c0d38abd16e206b42ff8267013a06820cec6270c12057c1cb81c7034e0694088826d0d7a1cec0ce878082b3189c304815f072e071c0d381a5022209b411181590d65088e0d381a309ee189c304815f072e079c14e85c302c217ec0d2811104da07143958743045209f45b841c58c4e18240af8397038e069c0d2811104da0e3c1be819d0e6e125439c419d84fa099c5678bdf012a134c58881dd17c1056613e826716e1034606880d38d6a0e243aa40d181a6089c1cb81a7034606942e1848f01a21abc3878715031e37d420a84c30c5a189c304815902220894136823d0b2a1c2a0acc3970d5e022414e81a70346088c2e0816481a3034c2478227034e068c62785f709de1dbc20881590af2170c1cb829d0d621a9c39587230112063c6fa84c30c5a189c31481650c1219f40688c7f0592067421c84210e35067630e84c30aae09a414c81c50aee12e40ce41598346069c2fb876f189e13bc069848f0b8606940ac8111055209b4314867d0af21c6c39585570881034e1138397053a069c0d181a50eb61c5c3d386c90f0e17dc044818f082a1dbc398824701a630c4315862d0c2e05946de811104da1d1a113c1a70346069427b86190822089c088826d0a361c5c398874704f2116a28dc1a7034a068c27b86190822089c088826d02b20e5c2e1848f0552189c30482250bee15e4358871b0e5631fc133811b17a21c9c129839b0a361b422bcc24716f9089630481a7034a04441368397053a1abc38487150e1631fc261855704ce17ec164822517a11046208848f146910462098411034e1c5c39887a10f2a313c12384c7077a1bc452d42278c32069c0d184f7072e0a740d285790e2e1e9c36487310986172c0c78247186218b4313822b044e) (ReplayFast.packedGroup 6 0x1a4614f817c8d1f13fc70042ed95b60bb456e468d962e20e2343c46705811a16027848e8d0321dc61789aa8cff2224439883f07da22021eec3dd10f519ee0f8823e8c6f07c465546238c6e188a2b4c1f10485159622f8581089509d613a85650ad1151e2d985a90a8d167e2cf8c668cef159413a46618b5a1982335c46d0a8519a61998b348cc312cc0f8463d8ad618f232dc515036519664cb893b09e6265232bc16105bd19560f8822c841f2e245b7820f16891946057801a835b24f40d688768c9f128c2b2822e883b107428f822e8bff17fc4d5464d969a367c5db464b8fc21eb412687de8c87190c5cb82f3173d190e17f82e7174915a62b4822e81d703ac55b80ef15d918de4938aa501de2ab2311c927155107c6290851d045d03a607481f08c3f142c43145c7870a171a30ec03507c112b6256822c8b8f0e1c40e441f8b8a171c4e242e997662e6c1748ba281cf107c0a4814501cd03ce30f80f30c3914ae311852b184e14b460d452b8a5614bc60f43038606300c1798bfe86070b9c17f8c0a85730ae41818bfe8c472fac5f4852917c91886241829881d703cc0758b5e8c3f2acc0778adc8c3b03ac5ac461995a21a7c5f2461584b2241a2a2c17102d6054217ec5ad0b4a151217dc2fb157e0c245cf42fb85f60bf456340e781ce05f2181cc0b06062b6a309c4651a7d07e60fc822e88a300dc23584508c1f08545ca460d891e05f22c4c03d1b31037665881fd01ba1622301c48f02a1073e0f981cf003517fe12589688bfb093c3f745fb8c6e1fba2fbc16307e916ee26d83f08b6f08545db43f79a7a364c1fb4595933e09344ba4589856a0904239849c8af334ac0f740e381c60f22115c22b0fdd01ce03b80730849108621081fe8ae315f43518c78845708ac1ee83d712a514fe1168589053e0a52094c12905d7049400d40ff95ba0bac60340fb805e03ec07f84490a7e021c0a183ea8ab301dc1974555942a10a21fcc2a101b205f2095c013025631841fc454f8af22d1a29fc009089200bc05d80868a6f115462e44df828605f2196c26102150cae196832b095a0fd226ec4dd09be14ce07980ed1689137e55d80ef156113764ce8ac282c305842ca447982c211e2263c1611c1912860b084a0892b0584325447b82c235ca225c1611b0111260b08dbe888f058426f444382c2312a217c1611c2510960b08c628843058465c441f82c2343a20dc1611a2910560b08cba87d7058433b43d382c211ea024c16100910f460b08536877b058463243bb82c219a21cbc1610bf908b60b085ba82fb05f40b0c161149108ae4a483d3128d07de0df831a80770bcc01d41f18f721edc1e987bc83d7000c67141e18f5e091c3d841c5805601946aa409f88ea0b8201dc3bb0076352404f41ad849225a20b2c02b0191046e1e8829480770eec01d40f7823603da0b0c161066a05920b0cd2302c105960b2834f03ba285a0b2c34d066a2a220b0c41b083e31dc1a6834f1441050627f85ea81a7095427984bb038903462e1840d01020502065c08f01220f1200bc4070802255a004c0090d5e00241c487148023069c0d1825b155d002600881ad02ca1bf40c181610e56078406980d10196027413b81a70eaa076c0ec82a30c56184400484150e860ef4223878f0b6e1e9a004c6fd013a09dc0d38017034a00240de81bf04c21b9c06480cd016a2a846cb8b4100a610bc3338603043e25fc113822d118105960b081ad0e56078406980110196027413b8755051a0a4c0c782a30e861e9c69b86270f021874679878f02ca06fc0fb41e181a21e940d6c389002105960d3841482c30344008842507121e92069c0d1034e068c12280d30ede2abc37482530eb1034e069824904a61c72069c0d1002205940d680d303c20584123853283c31d54123872a835b1b5c12386d082cb1cb4123875882c30e3c3a641178a2e151a068c117048a0954125825701a1045e00880cb0896027408b81bd037e076c0ec816102ca06b404a8b0e835b2bc42698aee80af1764528822100ad059604e82770eaa17246fa862b0d062edc0b28531035a0c143b241ad892a1e041ed83d30dce38443cc4165834e068c28585090e5613dc3c04161813a045c0ec81bf037a00440b08ac7012a2c320b0c529161202545614117813a076c0ec80f1970e2c041ac8b828023069c0d1811700221b1c07886b109ee08f455786bd0a0e1aa41ed825702c2131a078c0f10d7e1b1400886c70b8a0e5c261809d04ee092c28589ef0d66027413b8421088e1ad435586c909e6155420283d481e300443638117077a03c43594161813a0a4c35a81610d9103c60d381a301e21aa40b282570d6213dc35e83db170103c60d381a3155e1ac412584148023045c06584250d6203c41de86b302ca034c35c83e90a920704640810b0022110c1fa839b07560b7c572416583d6032c04e81a70d5209242638bd903b60a4c5eb86c90ae22f52078c1170d7e06b420984250d62032c04e8277072e0a740d381a507d215242ac81c10d6607ac679811b0c42188c30b83eb0d52092406681f1159a2f2c5e981e101e205920d6c4250d62045c06581ad038208ac26383e90891131e355801700121aa406480b5168911260d381a5190209d4359841583d62dba115c4250d62091c35a41ad822e032c2a441178d8a027413b8245037e)))) (q (q (q (ReplayFast.packedGroup 6 0x33fa053c1bd037e0bec05341cf87c60f5c42140e5839e33fa053c0e5068e029c0de831d19ae1a8a1eec29f02b90f564c989cd051223aa1d3c8d30d7d0d1e0df81bd05f606f41a381bf063a097405381d703b6077407286a30d661d7c310815481cb076c0ee80e48507174413c828710e1057614184a50c820572141c641050612921a5c60102ae0eca1a3c0a7025e076c0ee834702aa030c1a583dd0bf630ac388828701c90d1e053812f03b6077461586a301c90bbe34f881b06e2207216bc833071227e2092c08f0ac5029e0df81db013a12f425f846d12c204bc05381db013a12f427e84bf03ae0774615812504c6195420b880a824b096c0928b570e2e1c6413c80e4824b2ad4692812511b9029e4b080a6825f06fc177411384fe0e1413d40e5868e2e3a053c1bf036a076c0ee829107620ee405380e50b161c4c2d7855f0ab60e9c16b8def066903960ee81bd07aa0d2c1dc83b103b60adc14881b5097a12fc04e81d70b5603941318157156a202c06280c3014e032c1dd812f06cd03964b6889501ca044c690833481cb22546e282d701c91c866158716856f16a415b429d884a15f207bc8031222268c4be8877134a0a7404480cf01ed1c7e6e686328523169c148471d94b2348238dc3d300151c663fb838713051c5e4a583890fc50f560df831c84fb09f41ea4715812a2802389c09d097e0a642c5462199de21a4274c4e91a2516be04e84bf0b5d09a613482428b5f162c2d786208e2320541c489cc8e1f09bc13685a502ce10b2324c64907851b6613c898a85031b64140828704f2263a20ec0db0796169c20e46d98db224f21f9c01712bd048e09183f2883b16b42d9841c81ab21a40ff80d5020d1c360aa8b3709611b0e3618b8e8e172b2c1068ab88e1314a458646e989fa15fc23c800a8d871b0c5de46dd976e08345b9466d971e2d1c09a8b028bbf1b742ef414d8cda05322ffc5ff0fde24f4127892a882b105437786e88bff17fc123825512ed1c1e133804e8e0b07c465147038d720e34331466d810a020c133866c8dd3105437447018a2e152a0f0c1e10c951a660f186988d0b054c62886848dfb003c04986428d6f24a435b88730492259237dc3670db6024416f46938df61dac34987ee8cc71f3c33187c48d471b3435142519012232c41e825111bd1bee6c3899480f705dc03d46f98df6095e12b86f910ed095e12b825313551bee3f7893d04b2215a37cc2551145050e05f814302c2006a37bc4d91b591bd627e8503045d1bce042808308b51bc622480868ddf072c11740ff81fe3002199c3330f3a2fc2370c6e117011bb60b6817902191a2e0b5868a889f031422746eb83e2090217bcac305ee2e8a374ccb7045d1b9e0b38cb68a4b08b423c85248dcb07c411e442388462d3a371c0ab04e51b865c68213176d1a06321820087bb0f7434046dd87120e143f546db882e0d8a36cc93504fa257a366c6cd132e0a2c46b46d786ae2be2366c287050a23ba1f2c63d03a60f92140c97d050226b2359c933130e25321aecc1d09a6306a162c2c506b91a7e1c489de86bb0d7461c8351165d14365858423161112a634f8b24865312a428682cd065118fe25e86cc8a9f18fc2a746558b0615fc32a46918baa1282330c5b30cc1133610084cd08f5190e05486b28aeb15d45de42e98c860ba21bfc5d306fd0ca62548328895b237427280ab01521a440fe44a9895212b230ec4a90996187236ac43507cd0dee1bd838906e21f921bdc7ed06e625421bcc37b1c2a1f941bc87ea8da709646d943b7814a0eda255c36506c605ac0bb84aa88670a8428c84a0846310cc11841cf8a7a073a19bc351066e2cd2368c0e9071227c2367c5cf0b15195615086548d9b12fc35646cb8b5a16942a146c994aa0f940f746c78b6616bc276841687430e842dd46ad8b9e1ab2362c41706d118c62d685af090503e62e480f8881f111420741cf8a72128401a41a5834a073a07cc25901f1146e200851a830f061c31846bd8012006a1e9c1a907a50efe20283be8d7706546fb4441834e1102199c34906662fca0fcc12503f11ad635e86b4884b333463c407580e201d421246b98d721aec143828911891b0e1068b748cf708fc6d582688cd319ec0d1823a868f0d3c1a38b1e854f226c1534335866a19a2360c873016a235a35fc9b111bd1af61a3834d17e11aee49e828b11b51ae647e89ad050a257a22dcdab08b51ac6147857d07651a4e1298886849b1a4c358834f162906b60d6824d10ae091c432424d849a094c49546b79252091c129885e83f302740fc82728d6b2fec1a48bee8d6702ac0be46b18d262fba13fc6b10d6624f413f897c8d6735bc14289348d63236c6b788d0854f229443b886d0aae170c15345dd999604fa27acae717190d2e27a8b39069630ca2cdc9211212247c4828127121907e60e581f904e10a0e141893082bb05742cd43dd8bba0f7443946af80ea0742351c8c312760a244a646698d46214c334441d883a08b2236c46d1bb91ab6236866b0afe08b2355c18503c91aa62d7858c85e32b741848c1a854b172415242ed85da0c1c1788c0687a702e41e946a788aa1142351c853165d01ee0b7807b04d115661398125084209ba0b1c1630ab11a7e19c8c12866b0d3c19a834716551a6e06d846508de041a34cc00d05c11a4e1a3834b1635) (ReplayFast.packedGroup 6 0x5340eb81dd198603020a9c0f71992177c627818d0dc2075c661857d1a1a315c368411f8df20e1c68240c1818206542588cef0342047c0a9418d831a03da09dc1f1045e105c24981b1059a120a07bc2e1035e03dc16e8c4f02760bbc6f381d7053a0ed209dc2e1035e03dc627813b1aaa0714019827f09320c7213fc2dd035e03dc1708c4f038a0a4409d8d5500660a8413f840f0d2212c40eb8523199a0bb213fc4bd1b7104ee032813b0932119418e413b85ba019462482e1035e03dc627829103ae32040048343097a30d400587051b4606e462b8c6f027609fa1ddc52d0a5e2f0213fc27f0a56341c4184343881e17546ec841509610cd6327827285bb06bc07b82e103ae0b743998c4e85bb313c16e81571aaa00cc1d842dd80ca042c64082dc85c306bc2ef42dd90d233bc61a840e856f350419a41af80760b744b08009056e075c0ee81af00c606dc1dd83b8835f2584219803b05ba0adc1708009038606bc1dc821b0ae2315c2cf82bf0afa0d0c00d443392c212646a082b700760b740dc8433047a08ec227c5a71bc910ce5f68570856f0b7415b896110a210cc39982e0886700ec20782310932125c25184a703f218ec0ae8b7c83f307fc0fc81fc85c300ec62781d70fde1c3c17043bb8436109c03d8cc086872b7c21342dd868600ec15b8961038a059405181d7038209b416e434380760adc4b083430776109c2d38429063a05a40198d55047d0eee0f5803b046219121a1c2b7007625842078499092e128c25383430372109c2d38241047a05bc0508dd48687350437b803b081e21a4428870f02ba2f9c5f1834316250dae5fe8bf50a522fe2178c1b917d90bb663c83b085c3057429542dd989e057429587ee856f13ac032819912c2103c01d810b0d161bb4640839703fe10642d2827102ba019434586ed02160e5c20781ff021a002462787ef0a56126424b8d41094e07742274291892606c40e14243971a36845a6417f85961b42083c40d0c8100ee07b8cd7007503560bf82f08077029c01d84650582001c23780f703ae076c06a85d3020e37642608231081e10cc14881ff02ba153c2e982c1000634fc0df87171c0e0b7c1764107814e119400484bd056d0356053803b08ca34fc23780f703b6258410d8dd90462103c12181990d36041c64383ef194a195c06c836b01aa0b82121c0a708ca076c07b803b0582001c4b0840f046213046ec821b037e000c0eb81dd04c606d412184f719da080416e8cdf196d090e1dd80090df6090c5c643bb8cc60e0c35143a7874e1fba1bdcde904c5090e2508b290672305201dc03b1c2203da01dc3bb081e029c23284c11bb2086c07b81d703b6077412185d3086617c4148815d03fa06d40df803b05c3153c1bd403b8ba6150c28b823104360eac0f5872f05c200ec5c74243814e11941dd84c101ee075c0ed8263036a090c62b84f708521b9c2be424383ae098c0ee8009014e0eec10d80f7036a0afc03d84270b4e090c6aa857080772c0c1a18c051826303c5ed803b178d128639b85290951104e398872b11c10c7e2af840d063d0eee4b080f781ee1742191c46508de122a15bc1bf08d9097e232846e82ff0c141838ae081ef076c0ee817f02aa029c23280f702fe103c15f821b00120eea0bfc17f03b6097c1da841304ba055a12fc0a703b6075c07b817f057e103c23284c103ba0adc052825f1aa90ade31d82b682ff03dc2ea81d703b6029c2328dd90982103c191829102fe104e2a785de82ff05fc0fe432381ee103c0538465098237642ea821b03ae076c0ee800900660a4419183bb817e1ce41774323881e12c415bc15d0bbe1b0c1a78b028523128c14f863b0ab205fe1508235094103de00480a708ca12f40df80f70b9e19aa07bc1bf037a12f40ed80a708ca177c177831b059a03dc381854e81ef076c0de81bf06360bbc16687130b560b3c16585df056e0a440ee8009014e119412280b100660eac2b480a5024a006c1b3807715be0c8c1dd8153018605fc3688bb101ee0d3c59040f7882603dc13c898d07121fea209c413070e0fec400441384f20fec1c387f881ef03dc20989a48e07368c1da413b9a120e141c3813a8ae315c41da45898b12019a1d1c013015e0e8c19746438332190a1bbc7030d450dd61ba894506ed1ce6092841706cd0dd63f283750fd910ee1c9843a8e6b1cd41ed87378e6e0e241b989e28e6f20d41b8881e8e6b1cd41c4837313a51cd64128371102d1cce0ab83b48e63100c20689a68e5f2c84608834318311cb656f801a8e57100446c46918d2213022e8cc2b0ba11ca61318c5711291c9e004840f1a821c9636d82ee86070c0c3ab8c0087d705240a283ea863f210441d883d063e211216bc2d7070a0e1c41b4723824a0da238cc29f03f51ba62c186e88e0f05b42164143828e050a35fc3dd1465190620189f48bf7190414585fa8d673144629804e895707bc25546af8afe160c225469f8e0e006a320c847072221222fdc8a5072222a22e8cc4d07120e14407420d96ee2e441068bc082771f34416882502761ff22e3c19702a62cdc357409b881e08c4231809b1bb20daa05dc083010a065405d85a081cb103c11880e48b5f31f462b8a6285df171c177456980160a6427642a790b60a9a2b1c4350ad2098a2afc8930f7e0df445444a58afa354c1d84347990a)) (q (ReplayFast.packedGroup 6 0x2140de816d0b5610b403e8085021a16e40bd81e706ce0bba086c1790542197c131407d810a01f42d585b5037e150a042c07d1a72021403e81790b620a7c2dc85ab02da0a842da83ab14820f2c216810d00ca030c6ad8cef0a7e313c115410d948222541898a5f1a11021605c81a9038611840bc816d021a16ac2168a4100fa16c42dc817b02e616d41d583cb07ea22541128493061a0da463b876909da08bc2d885b903ba021203ec07d075e0aba172c59114a1053611781b10e09047623186ae8177002405d406d832a00240a88155190e01b408e80290299035e06182e501ae065400480bb0c150a9e05182a685bb0b74584441589a62c321cac5ef0d590d762698b84864f054c3f742358b4e08d415b42fd864e0bf2191c043061e019a11fc1db189d02b604a8450810b07542594049809205d405386b480930124428829302ea37aa024c175014e0a4c04e858f0a0632fc54f827903620a642c6823f010a020c024867b003602b41d9423f852605d465f80a7013a122c62980c7047e07cc25242798de6314c12041e58a321bcc62982b482eb3324090c18d0ba1029e053818d0645029e149809d18da119c0ba81e5010a2ee42f980a7032a105432f40a7852605d463681e5075217cc65f83cb09fe13bc0538cc902420e540ea8cc30df2177c684827913da26a46ef882e84f30d741c48278872b31b427f829319920ea40ba85f3197e0f2c3684121852631b427f83a902ea17cc65f83cb0dfe33241ca811f024230ec1c2838707f620b21cac9f1072203a2133c1d5198507962458175875e31b2053c293014e163c053829302ea077c24583ad0dfe2954053817509160ebc2bd4175837e0a4c0538cbf03721bcc0f28175093621445c1834d170d0796149809d02ea020c042806504ce197a0c9c19303c905d666485d0814f0a4c04e84bf097a029c2c1857f008a10844b88901089611cc0ba816d0729108627c8326814f029c04280c70915029e0538293097e124421040a783ba0a4c02284f7014e25c423a8477097a12fc04e8c530dd607043428195094d0c8e6ad8322812f063c04b4279900609e43fd45418ac23622218c43104c50eee1dd85408b2b055c6958cf880d71654035459783160f6c2848259145101ae165806b0b820da22cac2cb0b5216cc4fb45719b5608f4272822e8adf01f4157448d8b521aa21cdc39b091a10b42d68d948ad308b411a84c68acb016464043d987b223d22afc51f11dd14be0b880ae85370a6c14b896489530bdc2548ac68a4700cc27b451f881a100447344f788c20b02267cac701da2d42257c307158d0fb64c988eb137e0fb44e6445189a61142254c2f51749128647688e507b620fa247c5970a6111e65d984d317690b7e23c82de87e312bc1f8446d92fe2f0a19ac09d0669108604e82990d9d104e3858abc881316ac66c4247848e09544bc43f38bfa24b21f7c2150bd105060a08ddc8213099c1e2810885b70b6c644851f19190f9e2978c44874723ac20689cc85ef0bdc18582f315810c7e267856e815f05dc057812485d7142430f42dd8e122c3a08ac40702290ade38c8420854f051406442759ae220f2136c2750529084e4308874802f005c1f9418d83b601120b1c05b0b4104ee2478650822b0fec4d34017802e0fec4ad4107820e23e447e840111ed03960c78115012d02ae1368a3b05d5026e4238d1d1095012605f804880eb01d41e2408d97062e3c1098bbc808b0114053803b075e11940de81bf03ba00240aa808d097a11b418d86e905420fbc131408d8d7e0392022c2b7008a0c3c232802d00ba06dc0ee81d70012026c04686d5075e0ea425e896109fa04ec05587250e3a058c20b87230d8a05dc1d1409b856e0114187846505ba13fc6fd8726808b0024022808d0daa12f437a84090926070a022c2b708ca07740eb84b50012126c69d85ef05ba32440e1863f075e086c1d4823107ce103c08582bf02aa16ec209818d14c606cc0fc80450c76026c0ae8619063e2f9a0c6c155021632442f78519085e0dfc54f818d03e6057430c8be71a320a9a209c2b7093634ec00485ef0c7e086c23282dd075208c42dd81dd075e0afc08581d70686055464885ef00121464217837f153e06340f9815d0bbe2e3c44d8253082507ce0f9872c856f0adc25080090daa12f425484930de912a600484a1056e1b5425485b90dd20c52254c00909420adc36a84bd0812070c032846303ba1954253c851049901ee03d82b4856f126c2f78d3b001218fc25081dd08c60ada250c08d05bb126c2a4413b85ba04ec38e440989fa15fc2c1871a85230a442ca41078812041a19bc34d066d12562e9870081bb139406e44338b0a15921dfc185077d105602d86028687070c531831a85db124c11742e182a6355462742dd80f61baa14ec64f1a250a4612c896684ff00146ab41c5818e02fc00d41af83fe1b8c0fe418d80f608fa090c387100902ae0ff81fd015630d2082c1a9038503de12d8104818312c443480d90929023601d808c809306a405c8048811b03dc66b85df0182103c0468c4f096208c400480f703ae344c3278465024232dc24b85ad03ba21a46298241036e0c72046c08d01ed054e0a9818d0c1e2d1a0c6c21304222d520a9cb7d1712085c5a240c1807603020a6c05b0035030607b8cc90bbe0024627815300ca) (ReplayFast.packedGroup 6 0x1ce04e8059078a01d41de81de80cf016c0e0802d00e60c3c021832707520b6c0334073838200b403982c108ce0c9a039c05b00ca2e3417785550395016e1ad806500b60d6c15e830f062600b404e8073017a05dc0b8803d067a06dc0de83a9065e13ec64882b50bee02bc52a81ae817b0d9430e836880e701cc1ad8cd700b60c3c15e802d013a0cf419780df09ae2954161407386b62e3404e802d061e0af436888f308720e7c391405b86b60af4187802d013a0ebc1d5805b00e602f409287230d8a13240648c2914aa31c416140bd813a00b41ad830f057a0ebc1d58073017e029426c86c9058501ce1b18139014a1b1a02dc05b017a01cc09c42059846302460c8309040a305a1b9cc25164a0d14609435b86b60dcc0a3833c86e734cc1adc045067f0cfc610835116450cfe1a6834f164d0cf60e081bd064d0cbe36d836509c61394297432b8a563442193c52b0a920c9a184cc1905e6302216fcb4716fa081c5b842ad8e3e0ab2039c07307890b562d385ad0b66344c1cb40ad803e114c18480ac855f05140a4817c80a7229c4e580531069073e0e783d909410a061c18381106d09ae5a783ef1779099e0fd84e903fd08e611c84030abd08e628f89c283fb085c5a941f380ca32020e5c735034f0cfc44783730f75047608e84fd081d06960ed815282e710342ee8398822b2aec5748ab081eb16fc07a868302e614c434b859d0ce903d62df86730d2a03d200bc281002e04541fd84070db104262d6851705bd040e1d285048117022c1df402f805e0d6c37b40c183320fe202bc58700ae0a3c6a986b080af161421381a509ca0a3c0fe810300ae08e423385850b0210bc0d384330afa315c0f98201001e004c00381c304ce1b140b581090da2139414781fd0206119c2c28581085e10cc10080070afa354c06082d10395099e187847c834b139414781fd0402040c02b8467002609ac2be81a70349040e23384e5051e080400381a7082e0b042c282af03fa15f462b800f1b9e16cc0f980a90092109c18d8d4f0206066a0f9c4e5051e07f46a984670b0a01240d381f3082e07041578585084e31240cd41f389ca0a3c0fe85810b0a354c217843307a20b444b0857d18ae1b440e5c11f17ea0d345fb41a583a60cac33040c786f2344412a890680930a4c02440c185820eca024c50309fe13941338c5102aa18046a980c1075a0ebc37f8c57009205540638cc30a8207cc0068c510182123465f8cc9034e06d40de81bf034a072c117832f05aa0a4419e41f3834e07ca0d2c1a70862120c0d2822e84cf099c6a9857d014e0eca148c0c3112907b623f85f30a8a0a4200ec01d03d90c7e00e831e845b00742d140578b0a16041164037806e11ac02b42b784ba0ada0a1c08302850be600483c4828f0ef407d854d028e33da173c18d023b0b9c2c3811d013a1042173c2f904620e6a08ec11d0afe0b9a1cdc41108be25c41e4822e85b30e6c2d385a505b1112e303854a8793128c173435b810e03f4080835a828f00fc01e8146878f0f2422783c6822f174c08b41ed83da154430d4449831a072c0ef444788360f4a0b1c003001a058a036c0c300d90a46004805f00b20a42221c0c30d750d7e2e4835f0949073e0e784a087b30f644254395836e25b4033405580aa0e5208ec055023901ce02a807287d701541f5443380aa15a216fc05505bd01d602a8074883b0154378414380aa050a204c05508390f7602a852487a70154340432980aa0ca21e8c05508650f3602a865681cf0154073416180aa05821ddc055098d0e5e02a847a86c30154225435b80aa1122180c055088d0bd602a844285cf01541e842e580aa0e5a116c055045905f602a817c858706340ef42af80aa133400986fc811f023c0e2429180aa0654306427583320b0a0d1c46303461394352822f0afe160c1e94213915a240a102c52918d503fe07f820505ea0b9c56c420597fe0c0456d417b806635520bcc20504222d0a0b9c48b0aed05b602a86430ce105461dd85db1701041623582e481d32eac5df40b980b2017c094403b8daa00ea042c3610dbd0086185802080ab021402a85d080fb0a44109889080ab015403e816d02e606340ec8a33081205441ee4055941e05ec05c803705c6007c0c680e9037e025402a85e50cde292c05c846b090e2932074c17b00a2021415781790b6a0414186849b079a2904376871501d104160bd8051020905ee157817b061e27f40c68351141505ee0bd85b906d2021417741818302363c13a435586b60bfc66d4105820a02e2157ca37055e0d5452244bf8b961aaa09cc12506c904de09b8b5d15f604e45b04021806e008429484be80430c2c01044bf8bc614da09bc4bf026e04cc59e44bf964e04d461044a7983230741a08c10894b06145124491861219e2247c0b5050a087a245c593091d0e8621f83a081f701f407d43bd80fa0ef211ac5b304690c8e0168322828f051c03e84de88a3358c2b140dd88be03720a1c02f02850a7e14f855886eb0b8c1ba43a1886e0e82210c5d30a960dfc32d42ed89320bb20c0c181030606143d8441f91061ecc1c888848543107c4e385cd132908ee183830515a908ae2d2811a844b335c177404583b6011430941a9812a1a9a0a7c17102d6053a086c0e10475015e31986390c6a317c2f28056810b16ac383407d8ade))) (q (q (ReplayFast.packedGroup 6 0x2df209bcbbb16160d5c5ce413381322f0a08ec37f0a320014694404d85ee12a45d940418082013418d410f88c21272081c4db0bed03d61d7854881d70744377820081bb07d40a3409f831a25c44b08230813b109c21485a71b6d026e1a28bae810f2ea45dd83451615013e14a835480971ccc2a740479562085c565403f87fa0cea00dc3531705004e00486f4800b08b4002832f002625841af811e802706fc35a81bf17020d7c0028961045a0cf436883a911e60bba002c1c10012006c1af800508be00fc00981750a0a074c14a839d02de19da01fc1bf021e2e0401f818d008e03b45a283af0d69011e00981d3000a0d7c22f8175045a13bc02388a7109622ac43d84bf0c5219f4111889d0c7a21bc206820e808f004c0df800506be117c0ba8277037208b42778485008e171402585310d1218bc152887d097603d2025c507047a0baa023c849112e0c4c43c403f86be00fa002c35f007e07041af845f002605d400281b9008e012c19e83a9057e0ebc6bc814f009e01f6004813a80970764009404780260764004831700260014023807d055e012c0e2407d86be117c26a4047808e07140a740138026027400dc35f045a06fc22f81b9002b358c21a82aa80270d7c009801503820c5c01f4015837e0d7c22f8475093a063435a8013802600141af845f07520cf404e8031002a35fc1d785f30a8a07040dc82b3009e059c081801a802b00c4002808680270a641d783a9065e07040df81df02aa052c03e83110d1a06fc009801480fb0cdc09b401586be08b40df8251040e06e41b2809a8027188c1a880ea800b004c002801506be08b40df845f00fa06e418f82ec80fb01f4116800506be078c1b786151a2101f6116800506be06fc0dc836510a1004e1af803f0026005422f835f130a06e41698005045a06fc03e83610ac20804155407d845a00141af83d108be06e41698015037e21443728adf01b901be33f888110e62224099813500b5001603e806f037e08b40e0810f002a004c0028139062e047404f413997020ebc2138b450b5203b439181a680df01bc03e81c102720c5c2e84139837e07040878b81045a0ebc5a280ed06dd01be0df807d002a004c002835f0e4604e4238806f06670634078407d86be06fc19e832f013e0d7c22f847500fa08b40df801503c606e4117831f89ca0aaa04fc33300de2c7203ec35f08ea003404f8207065e117c24e833d045a06fc03e831f00de0cca1b2c4270852169c6eb435f8a76109c24d85d086b70e243d9422d845a09b214cc32f058909b670885d0845b0d6c1d7800908be09b42498299065e0d6c11680c309fa1bd4246835f09660ff40ef435f83aa32542bd422d84da161c116426d89360d6c0618009037e117c24981f31ac60d7c0e9826c86bf06fc22f835b0936358c0f980c306be141463783639c22041a1afc35b09362e3c0df81f30186117c1aec50502ba1384138435b837e0b42189c50906bd0ace0aa85f30a8a0ecc186804f013a00c430140e381c62a52155c6e510a10a5e0c781850f9908b60ec82c4821f08b40c6810e845b0474087cad7069a2b4a048c5ed0c8e1a0c01cc313193600e42e182970a6a0f0c2cb850908aa043c23484f10cce17642eb85f905660aac262822c811f0244047814e83532d945618bb303522eda01dc18d007507de0de81f6807700ec2e8435582ba00f21a0c12904e500ee6fd896100750cf6230830d1be50bf62ae855b05f90cd601685888663350c64083cc83db030c0f6432f831a0472195c1570afa2fb421240fb81f636b218fc18d163906be0c681ae8627062c3248a2483eb0e2468241d1888a07d40e841018202066a03ec7f507ee0df403e430986120e341c788a086131eec1c587b882cb19c467b83eb02c903ce079861885eb09cc318833485e311cc4b842c9939609644c9427d8a921fba107c55704f9081e0df82f0840b10043b941c7841e081c1024061816209dc03040c199021a2c0604001859200040e342db81861df214ec43d0d31052e2bc8a54828706f40a581bf013a0a440a1831a8523335c2e841638012058a145ccf519450a0617a8565036507be17f8b80833b10dc0f7414d85160672008c011029905d602b8d62809305d40244255889a0e82125c4d1063d053612d814c848f027414e40ab813a02aa104c2810e21081e1048215168508165aa8b7b040e083a0f7c44509ca18da0e7c35d170d072e0b4817707a506be1ff868e821304242a1417d842a2d4a0b8c45706a9038e2ff839101c5051e6c286d310b2095445340e381c625ac49f824b135d038e12383f281bf074c2e340bd830a063c3e140af831a0b12045c84b04a6237a039c125003601cc1b340778d0e152203ac3e10992132c01a407380ee05f2033c51908b5016e2e183cf0ee500fe4c28c9e807b06f402d803d1bf60bba01ec04500b6070403383af007a00fc18783ab00e6072c1e382ee80e73844195403f983a0d3460c403d807a019c022807319ed00f60168067075e0eac0e0852b013a003401f8043008200f4071808b028e01d2045c7ef189e1b841488ca1032e169c20d8d5880eb016c0e0809d005a019c1d58043001a038c02283af0a5601cc0ef80751a5607bc1f8407583be0cc41b984a7039e0814253858f00ea0bcc4da89bb132a204c4e7808b138101d660683411809) (ReplayFast.packedGroup 6 0x136407d402b8056339202dc18f00b5023e07a8b78803b143c00e408983aa037a02ac28902e500f6129848e801b03bc2b8400b86420e2c0ce400781560572001c1210006001c01d818d03b6313c38b8007007a11740c6800300aa00ec044811700160ac41dc800d02ea1a740f5400b800e00f422e818d0016022623780bc801700f402a803b000634a428a81c10a26002c0eb85d303b604742a383e9053e03fc34e815c80ab027c01ec18d03b6048402a803b007a1c5c04780890182070c5318ae2811301540eb8007000600ec044808f00be335c02c80ab08560572047c0030076152402a87ef00de2e041f187ad071e2162037cd05071e051a02ac03b0006001c11f403d800e097c05e4003831a001c0378003097a118c01d832f00aa04840038583085a05a4334842b10a2077412640038daa048434e84630982128c0038d2f03b609bc0ae81dd0076103c1738495031a08c404780030312350c309803d049a367435b400394c606cc0db8003001a0b040ba8138811f00ec090840f0daa0b9c1bf406f875e01ba003c08f000e07fc20781210172023c00381ff087e00ec09f8199050102e6047800703fe10fc21b81d703f623740ed82470172055c0f8413f811e001c46e8157199207c205cc08f000e07fc2738437088a10fc46e81fb02ae00ec09f8121031a34a40cc89710662070c05c843703ae076c17a400782b606e4090815b001e023c01d8421031a001c705800f0406068c1db415b814a00ec054818d02b6023c0ab81890769056e01d812102b619c2079c5b71699023e0c680f3024200ec0f0837f011e065c0b581a502da075c0ed81b1081e0edc1008ccd035e0bec11c41b1824207840b5803b06fe06940ed820f02d606c400541a589ca33fc0d1843d0015023e090803b03c20dfc04784e5196a33fa047c121196a081c090816b046e078420781c50076076c0d28327011e1a8a0e2c1c5088d081e01d812102da03040f0837f040d083e2ad8e18840f077412f82fb00761a4c126416d836e05ae090803b03c2083c0b582130b4e090465180e1038633dc30983b882d7081c207803b024207840b3816902d609042d681c302da08040eb81db04e5084e2168120840f048465a803b02d2090428e8206841f048401d81e106fe13944b08cfe840f148400541f1876205ec1da41e18076047401d897105e20b4c23b824102d232d424b41af811a06bc3f741c583b615120d7c36b07ce311c2968c40833b0e343e641918c96078412982490fe5062e04b8b8a831300140e1418780ee0c6206dc0db194a1a82039c2e500e5023e1c183810fd90026004808e8207002408140eb801203aa00ac0090029061600481ae8307002417e4181801206720bfc0090d3d01ce004807280eb002403a4175801209d205cc009017104a6004812880ab002402a4171801209a20afc009038901ee004807a824b0024092414b8012114209fc009081104c6004870481f3002436240ef801207c2065c0090195002e004800a806b002401a40e58012105a067c009045d024621d83ca807300e408b4085863605fc17740618296077a013c02702e100f601e8302805f050c017405b8322060466b89908073001424a40018ba200e44c98cd711d606146fd89cb000226fc202828900b613cc4a54001989a000401cc961139900060008c4d05b226e440880390d3a264c44289cb07b616f406782590122018404240398002221401c8992800331346ce8cd70002264a048c9cb0b7a22140c487630ece264c6e58df50c5618bc04840398316170c2b683d5055218b42fa865d11d603e401c89c5030e102c57a813f02be03bc07680e5102100e607c856d07da062c2e183d5055218ac34186470bda18bc3b1876705b226e46fd89cb059200e207cc18b0b8615b41ea82a90c5a189447580f9137e0ce449740f98ba2204404a80f91bf6272a07cc56d07aa03e416c89b88003000447540b78bc22942059c7c7072223aa04bc09701e62e4a04bc34d171d0226295827c8053002401481d5068101fe2338174800317444e588110102061409887670ec6060c512862d0c4e18a448b85f50bce182433e8089012e252c142842b139a0e8c09e8173163202cc03f80b70b32154c00041839c22060c12c88851c22060c12c835a8307060c40941e38c7a27020c1ce11110e0e2416441818306063c46b40f381e6258409041798612107a079c18d08ca00ec09080f3006600b408584c103b605e46fd843501ba054c5c0823b0e2d05e60ed846501e637640c680330242086c01d8005013e054c2f88d8a81e711940c682c0817b063405e817901e502f60c0818d03b605e46ad8155096a078c1c187ed0fc21f0c33187d1017a2aac261849083c7055446186a30cd906060c68d5b03b6055410d8179007a1c8470886a3066a0dd2037c17900de03ce4b0872080df081c23281d7043600146ad84ef02f200ec0ed8155068e141412a87211c2210a4213818102ba013c0f1816b0b520354079806f06ce238a103c1791bf61c820bcc207007605e40ed82de840f0ebc103420b85be05e60bc8b4504162dba103c03b047d03d60ee8aff069e2dd203bc26100ee1df403b849b01e901de03b8033005a042a03bc4f700ed07d621f84771aa1078e14a815d168d07466e08212834f08cc256413b8d8224ea09cc2b90d6e)) (q (ReplayFast.packedGroup 6 0x2440128097008e090c02581b5004203dc069402180422c22012c1d9004a012c0da82e30122046404c80ad01c209740c2802102ae01c41a88bba813300941718dfb01c20084055810f013102ae06f80e3012a035a025c04b190e32941968c490156119c04b816d12c2036c49c8cd50026284417740db92c2025c33281128157012c2338c87065a31240e9807f015604842c0858503ee119c27e82ef01b603941ee412199160a52070c0e11611012e624809100960764399811988da0d4411340078062001c04b40e98ae615d204dc0e905ba14a404d8bc2821f03dc0768af282130e1c1c488a0815b02145b28bb3176a2b0c0568b0881f303dc5b28bb3015a2ed207bc4cf01da2d4c0568b3e81c7037c0af88a681c311e40d440d7958e2b0c2948aca811f023c553809986a22b22047c09906a22efc5da808f02662d4a04ccaf3161e2bfc58680991611034e04a80de81a30d4c36b40c79bf62584233882b029502ae4b0822b0831002600480aa81430a9c0df80c9023602842d686cb06f5023601d8293028217ac13f817104c501ce177815900e5003e1f082b7001e0422005c00b061101c614a8d2b020d01b6048806b836e051c046885c80bf0a8c6a6829680b312dc25c81ab033d015602a87d50712244a02ac0d100be1b4c0488055043a18ac34180d300b2258403687c1117622f41c78489116222d40358371116501b666b805880bf0154071806d00b201c4069896103a2024402a87c1117a0e3c45884eb115e049c02f80c681a70164069896101c21f72069c0550122034c038c0d100aa0e243ed405980e20162036c0f919ae174466b80d700da01c449040d78186065466b80d100aa15b403887d7071e245403280f701ae166a07cc05501c70e2406f40e187120152008c1f319aa0042068c0711bf6016202fc0550b9637d4314867d117a146c45b859507c9016602a83890fad015602a892512c2038202ac0591172038402a884f0ada1a74491809102fa345c279862b0c521a0c33e848912320b64102891a80b3015442787d901a2024202ac0551216096c038891d018201544858071123a13ac02c805f0832169c1ca405581c60154491824f0ada01c448e8cd711720b1c314867d0c56185c110809109e60464111891b0ad604b416c891919ce07a406c40e38fb2063c00080e300e2248c48e824f0a16335c45c82c70c5219f404884f30a22088c1eb891b05b22462071c0011b3a1f641c6891c81c301c448e40558fb21df416d80b11172020402a40c7921e0e243e9409392c204846674071870e0e143ec40398382118401c830d037e126c0dc80930d16384403880c701c603e42228130812700e424d81b9037e01c40a38851011b34141c883650df101c601c8071037e07641994071837e00e40c6830d0382023400281b903be04440a98033014a03843458071024a05cc04940e18382118401c830d011a06e40c681df037e0014088815301c2073408781c9026233ba087c1c909560444112827e81c30294019817f02e61af2046c031037e00e40c68091000a06e40ea8c4f02220cac046858f00b632a40f382e102560d8a02dc0a5030e188201cc005021e06fc2a38523027200e40dc8733056a2fb428c817701c20ac4694836906d900e60df80010a4607040858199033a14cc43985cb01be016c0888277055218ac30b813903d2043c0bc8039023a21fc42f86b719cd067629181c1022a02420ccc10f0a4607040df810b03322e02087c1bf0a4604440ed8139130a043c048819d018a0a3c0d181a501e703cc5c041a58a46070404883070229068e00084bb0411067623981cb03e9002e05a800a8333126c0df809100021adc08e819904a60e1444141998002065e3ff83911321061e16a8278822f2e8408b8bbe8307077c13382d50de502260cb81d501121114386417d924a0a1c489417580f215ea0b9c6b303d505b66b1835c82d7090c18284ae82bf0254067415b9542365c185864c82a7313c04840c5818a2e1a09ec20b012104e60e380908233248c492890f024e242a088c1530121037e3dd80df02221eac08c87bf01221eec6fd87b101a61ef208cc7bb12c2037a088ccd70f76037e1c287b88123037c048816b02be056c2ef896112c6231c144816d0c5618b432385f5081a34d409e8111023224dc4ac856b05b20fd44aa8393078204e20b6c5df12c2258c0af88c70512170c6fa815a82d702442ef8e1110b1057e66b85de82b702443f6413f992200141f4406d852601b2048c5df012204e66fd87ee81230e2404887e70bbe25843f88003097638443d683db0272335c3e1413992c21fc42068c4281230e242ef89610fe2149c70882d901be341466b87e9084e10a43e185a702d2024209bc13706b22c1208bc2ad16cd027e0bb81a6808715240c683af1bf60c541778043059a0b2c01a829d02be027c16240ff96a208545e0401b80a2011400d818d170d02a615a8441015212c46e940fb86f20dbc1298906816702cc47440cf958e134c56440cb8252329c65b80ce818b05f45e140738196031403940f586162ed2022cb7f008a0d345c14045957601145c340ef831a00bc18840e78936061a06fc93f07121f8206cc11b04e100865868b0f15e62a9c0108afc817b02f427f803b0b1d02f627f85cf0306162a05cc0d9051502ae06180e6813f) (q (ReplayFast.packedGroup 6 0x260df800780120634000800b0086002c0c68001001206dc031805d0a9204fc003813d001a003c2a484e50bde0c3c23383df03ca07e2006c091031a0004005801b000e00240db801104222d4c02e813f017a00340ae8b4900520342008cb8d168e2e440c5802716c5003e272834b056a02a40b7816902ee09cc1e9400d801606340008009036e01742f78549027e001c05e830f009e0f7c01484490069002e004818d0002002c2a483af0639002e048818d000e000400480bd001604fc26e800f001a0a0c68981d502a9003e0c583491725003644c8287050a2132005c009001606340008549000e0194073818914c6325c0c08d530a020042005c18d00020b42004c00b001a06340048091100e051c66b839104ad00360c68001003600240058b8119ae0212005c18d01220024000800b00d6006a005c18d012200240038001038603745be86b5039e09ec5c08041057a0afc04282e1025225840b640098012001c00081ed05a200fc03281c30632120464c82d103da0b0c19f800b0b1e0be40e68012801705740e482f88013001c00081ed05a20ebc04b815101260e9a003c001000e00240db81d303b20b1403180650bde152400d832308ce0f7c6fd800b00ce01ec006832501f5002e00d81910ace0e440d64009800e0004032806d0035001e18e8001000e152400483af00ee137402b400986fe0d0a003c1d9058a001c0ec80010012047c0784009800e000408583af02a23422003c1d9058a02440ec80010686030400480070756027466b81f0801301fc04e400789ba054406288a701561052000c1bd0002001c14840018012000405e8007001603546fd83768017002400080bd000e0062000c009005e001c04881b50002003c4b0801705f605ac1d4872900162d32007c091000e00bc00481b50002003c00bc0d505f60ebc0bd820d0dba0c2c385400f8002035417d816b08ce05b40b7814a8003098c1108001001e1b344b080b3050a065a007cb91157a062c1568b628013003c0a0802f00120764162817b008d003e017800904fe098c0da800f05f60ebc0bd8033008e17ac0b8400f805e098c11081b503b2001c0078961051e194c44a8ac317662c240598b65003e020405b400f800e02440178263044206d400481d9016209dc122829503a609940078023075e0232007c2090cb213cc02f88ed110e18ac31686110bea08640a681e903c5002600480070ba10026004802f000e02440ec81d3036a005c2e982fb018e0134007815a802f098c110808d04c608844b0829504ca00840118961041213cc00e84bb002d0076029801d1561008e5e08acb17862da45878b6d14a2127c3028068803b229c05a88fe8013008c00481410046149c003800104ee00bc0488245041216fc0da825d0536015400e81930c56189c308802515622d4c5a88b3f043e086422981050452092a012c001070a06ea004c1d900120b1200ec00109860a6c2df813b10e61d2c4b2874f16a62d4459f80cd003a0162004c007005e06d40ec80c70011008e048802f036a001c01281d903a60b141318023051e0004329889508f1008e1508001048a0824010802303260e1431588e91106271c30884f3007900960178263044206d4003896103b2074c01281a300e100964b080210011008e09d865916a90086233802480130004004802080331a8c04b818b157a116401181b5003100be003826c802f2b2407a8bbe800f06f4003400982be033c07c80de800f0c7400382bd001200c418d8cd703b2025c0ea81b5028600dc04885f3002e02f401783a90a7a020c12e82ef059a0b3c03a86bd00fa032c1dd402f805e03a416b40178286026400b80490295005e042824280130c7400382bf036a00240aa8093017e335c62983ab012e077c00b86bd02b20bba00bc1c900f2048c00b80868013012c1d780070292051401b81b500c207dc0b080ad05de369c12e8e050011018666b80068097001c025814f1af20ea401b81b5057e0af4053814b0a721a7427d853d03ee0bbc03a82cd059e0d9c081832880af042406f404b806e06d40038cd7015a0974399808e806f001c061819502c602ec221800680332e4400c818a805f07f45e14007800e00bc18e8037012e001c1d5804b075e05ec2c78077074e018404d80ee809700dc04b80070066024402b83af0192024c051815d00961b2c06c405780ee024c025c0970cc60e9c1d782dd012a104a01bc007036a00dc4b08101009601cc02b80a5046a359c04f825b051e33ba039c05712c205ec6b480fd00e5027e1318221011b04dc038c1171591012e1628037000e06d4019804b075e0232025c007075e001c07e803712c204040da8d6900e500de0038037009605ec097404b800e00dc162804780660ebc0504037825e001c1d58e11008d001e003812e80332af45b180370575001e025801900e207540ec8007006202444b084ff0336026404f841c8133021427a4007812e119c0ae8c850a0a09746a284d911ba001a038c0990032012c0da80d312c201c2069c0970752119c331815d1a56034c35c81070a1a025456240d3885237ec0b4814a8133006402581b5018e0ea4023807189fe02b2023c07117760d445854025829605bc09040198122009404b8047009602640ea82430b1e198c0ae80190d7217ec0768422803310a400c84268133) (ReplayFast.packedGroup 4 0x14003800b12c20004001800d001e1a4c004400f800a0004005800d000e047435b8961000600260d18b86800f002c0068001000a004401c80910012001c02681c30b5e0eac1d480f3022a0c2c0378b84800f0014000800d001600440488009007201440db8d77000e2174086800f02ca00ac044805a801f0004006800b12c200440488005001206dc01c8051000e004c00781108027119c00a400f801a001433881b7002235dc000800b0122002401c8051000e2174086802d15220684100832303b201fc146815101e603fc04582f304d62c1c09a8b4a801300e44b085d3023a04fc2f78549001e06dc1d783010ce22a440ff8ca11a3e00240b3811a8023002c0068001000a2eb402881c1000e0ba403785d30895003e0e18a630099002602880070a9204f400488dd0422019c5a68b51005a0bfc5a4400d9c22002e00285d0801300445be4007970a07bc0224001807606fc0004005800a07040034005801a003c0048007031a001400581530372029400981d5030636b2009c091001a001c004849b031a00e4007800500161ad442e8153014a126424981df02ea03aa006c009001e001c640810b000a054c05284990372003405c8cd5026100360048153000e00e4006400f800e076401c80ae801b055c1d8400b800e001400380390771))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18582 : (runProg 6 (evenMask 217) (s18582,get4 s18582 0) p18582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h82 h84 h86 h88 h90 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18582 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4854 u72 72) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1286 u90 90),(R (R Z5962 u18 18) u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2356 38),(R Z7692 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3506⟩,⟨⟨(R u38 Z262 38),Z5016,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1507,(R Z6587 u110 110),Z1507,Z1507⟩,(R u113 Z2636 113),Z3858⟩,⟨⟨Z603,Z5192,Z603,Z603⟩,⟨Z1833,(R (R Z6905 u18 18) u82 82),Z1833,Z1833⟩,(R u106 Z3005 106),Z4188⟩,⟨⟨(R u15 Z759 15),(R Z5662 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,Z3210,(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4889 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,Z6096,Z1341,Z1341⟩,⟨Z2454,(R Z7728 u110 110),Z2454,Z2454⟩,Z3593⟩,⟨⟨(R u65 Z434 65),(R Z5051 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6710,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2727 113),Z3882⟩,⟨⟨(R u79 Z647 79),(R Z5505 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1911,(R Z6987 u108 108),Z1911,Z1911⟩,(R u127 Z3062 127),Z4438⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5738 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2115 106),(R (R Z7255 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3244 63),Z4718⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4913,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,(R (R (R Z6214 u18 18) u82 82) u108 108),Z1392,Z1392⟩,⟨(R u113 Z2532 113),(R (R Z7843 u108 108) u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3697⟩,⟨⟨Z496,(R (R Z5104 u90 90) u96 96),Z496,Z496⟩,⟨(R Z1761 u102 102),(R (R Z6755 u18 18) u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2800 u102 102) u120 120),(R Z4032 u72 72)⟩,⟨⟨Z697,(R (R Z5540 u90 90) u96 96),Z697,Z697⟩,⟨(R u38 Z1932 38),(R (R Z7038 u18 18) u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z3115,Z4500⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z5781,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2212,(R (R Z7291 u18 18) u82 82),Z2212,Z2212⟩,(R u63 Z3267 63),(R (R Z4753 u72 72) u87 87)⟩⟩,⟨⟨⟨Z182,Z4983,Z182,Z182⟩,⟨(R u84 Z1440 84),(R Z6479 u110 110),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u113 Z2570 113),Z3765⟩,⟨⟨(R u79 Z555 79),(R Z5147 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1817,Z6836,Z1817,Z1817⟩,(R u113 Z2943 113),Z4104⟩,⟨⟨(R u15 Z734 15),(R (R Z5584 u90 90) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2019,(R Z7168 u110 110),Z2019,Z2019⟩,(R u127 Z3154 127),Z4576⟩,⟨⟨Z1141,Z5833,Z1141,Z1141⟩,⟨Z2261,Z7586,Z2261,Z2261⟩,Z3351,(R (R (R Z4815 u72 72) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4858 u72 72) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1292,Z6019,Z1292,Z1292⟩,⟨(R u38 Z2363 38),(R Z7701 u110 110),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3536⟩,⟨⟨(R u15 Z308 15),Z5020,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1516,Z6624,Z1516,Z1516⟩,(R Z2671 u20 20),Z3864⟩,⟨⟨(R Z614 u108 108),(R Z5439 u87 87),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u40 Z1837 40),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u63 Z3024 63),(R Z4370 u90 90)⟩,⟨⟨(R u15 Z763 15),Z5683,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R (R Z7237 u18 18) u82 82),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,(R Z3224 u110 110),Z4692⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4893 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1356,(R Z6154 u110 110),Z1356,Z1356⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z7736 u108 108),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,Z3615⟩,⟨⟨(R u65 Z446 65),(R Z5055 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),Z6719,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2738 113),(R Z3974 u72 72)⟩,⟨⟨(R u79 Z658 79),(R Z5511 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1918 u102 102),Z6991,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3085,Z4456⟩,⟨⟨Z917,(R (R Z5747 u96 96) u120 120),Z917,Z917⟩,⟨(R u106 Z2170 106),(R (R (R Z7268 u18 18) u82 82) u110 110),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3250 127),(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4918 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1397,(R (R (R Z6220 u18 18) u82 82) u110 110),Z1397,Z1397⟩,(R u113 Z2536 113),Z3722⟩,⟨⟨(R Z506 u90 90),(R Z5114 u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1789,(R (R Z6762 u18 18) u82 82),Z1789,Z1789⟩,(R u127 Z2846 127),(R Z4046 u72 72)⟩,⟨⟨Z709,(R Z5547 u90 90),Z709,Z709⟩,⟨(R u40 (R u38 Z1936 38) 40),(R (R Z7043 u18 18) u82 82),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,(R Z3121 u108 108),Z4512⟩,⟨⟨(R u86 Z1057 86),Z5785,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2237 u108 108),Z7352,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3271 63),(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4989,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1470,Z6490,Z1470,Z1470⟩,(R u49 Z2597 49),Z3794⟩,⟨⟨Z565,Z5153,Z565,Z565⟩,⟨Z1821,(R Z6851 u108 108),Z1821,Z1821⟩,(R u113 Z2956 113),Z4114⟩,⟨⟨(R u79 Z743 79),(R Z5604 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2028 u104 104),(R (R Z7187 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3165 127),Z4581⟩,⟨⟨Z1235,Z5855,Z1235,Z1235⟩,⟨Z2318,Z7640,Z2318,Z2318⟩,Z3418,(R (R Z4821 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4865 u72 72) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1300,(R (R Z6035 u18 18) u82 82),Z1300,Z1300⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7707 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3566⟩,⟨⟨(R u79 Z344 79),Z5034,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1536,(R Z6678 u108 108),Z1536,Z1536⟩,(R u84 Z2682 84),Z3874⟩,⟨⟨Z618,(R (R Z5460 u87 87) u96 96),Z618,Z618⟩,⟨Z1854,Z6960,Z1854,Z1854⟩,(R u63 Z3037 63),(R Z4400 u90 90)⟩,⟨⟨(R u15 Z767 15),(R Z5713 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z2050 40),(R (R Z7245 u18 18) u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z3229 u110 110),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4899 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1366,(R (R Z6186 u18 18) u82 82),Z1366,Z1366⟩,⟨(R u49 Z2524 49),Z7746,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨Z459,(R Z5092 u87 87),Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6731 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2745 113),(R Z3998 u72 72)⟩,⟨⟨Z671,(R (R Z5521 u90 90) u96 96),Z671,Z671⟩,⟨Z1923,Z6999,Z1923,Z1923⟩,Z3093,Z4466⟩,⟨⟨(R u84 Z952 84),(R Z5752 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R (R Z7283 u18 18) u82 82) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,(R u127 Z3256 127),(R (R Z4740 u72 72) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4966 u90 90),Z141,Z141⟩,⟨Z1404,(R (R Z6230 u18 18) u82 82),Z1404,Z1404⟩,Z2541,Z3735⟩,⟨⟨(R u15 Z530 15),Z5134,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1799,Z6818,Z1799,Z1799⟩,Z2870,Z4070⟩,⟨⟨(R Z720 u110 110),(R (R Z5563 u90 90) u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R Z7050 u18 18) u82 82),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,(R u63 Z3125 63),(R Z4534 u96 96)⟩,⟨⟨(R Z1075 u87 87),Z5824,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2247,Z7567,Z2247,Z2247⟩,(R u127 Z3293 127),(R (R (R Z4799 u72 72) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5001,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1496,Z6539,Z1496,Z1496⟩,(R u113 Z2621 113),Z3823⟩,⟨⟨Z583,Z5167,Z583,Z583⟩,⟨(R u40 Z1825 40),Z6883,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2966,Z4142⟩,⟨⟨(R u79 Z748 79),Z5615,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R (R Z7216 u18 18) u82 82),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,Z3194,Z4630⟩,⟨⟨Z1261,(R Z5860 u120 120),Z1261,Z1261⟩,⟨(R Z2342 u110 110),Z7650,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3451,(R (R Z4825 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4878 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1309 u18 18),Z6079,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7723 u108 108) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3578⟩,⟨⟨(R u1 Z414 1),Z5045,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6695 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u84 Z2689 84),Z3878⟩,⟨⟨(R u15 Z622 15),(R (R Z5496 u87 87) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1868 u108 108),(R Z6977 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u127 Z3051 127),(R Z4420 u90 90)⟩,⟨⟨(R u79 Z791 79),(R Z5727 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2107 u42 42),(R (R Z7249 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3238 63),(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4908,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,(R (R Z6198 u18 18) u82 82),Z1382,Z1382⟩,⟨(R u113 Z2528 113),(R Z7764 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3641⟩,⟨⟨(R Z483 u42 42),(R (R Z5099 u87 87) u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6751 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2764,(R Z4010 u72 72)⟩,⟨⟨Z691,(R Z5531 u90 90),Z691,Z691⟩,⟨(R u40 (R u38 Z1928 38) 40),(R (R Z7027 u108 108) u110 110),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,Z3101,Z4482⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5776 u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R Z7287 u18 18) u82 82) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,(R u127 Z3261 127),(R Z4747 u72 72)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4976 u90 90) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1413,Z6446,Z1413,Z1413⟩,(R u49 Z2547 49),Z3759⟩,⟨⟨(R u79 Z544 79),(R Z5143 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1809,Z6829,Z1809,Z1809⟩,(R u49 Z2921 49),Z4084⟩,⟨⟨(R u15 Z726 15),(R (R Z5578 u90 90) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1944 38),(R Z7123 u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u63 Z3140 63),(R Z4546 u96 96)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z5829 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2251,Z7577,Z2251,Z2251⟩,Z3320,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5009 u96 96) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1501,Z6563,Z1501,Z1501⟩,(R u113 Z2632 113),Z3832⟩,⟨⟨Z590,Z5186,Z590,Z590⟩,⟨(R u40 Z1829 40),(R Z6897 u110 110),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2992,Z4172⟩,⟨⟨(R u79 Z752 79),(R Z5650 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z2038 40),(R (R Z7225 u18 18) u82 82),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3200,Z4644⟩,⟨⟨Z1280,(R Z5870 u120 120),Z1280,Z1280⟩,⟨Z2347,(R Z7682 u110 110),Z2347,Z2347⟩,Z3463,(R Z4844 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4855 u72 72) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1287,Z5991,Z1287,Z1287⟩,⟨(R u38 Z2357 38),Z7694,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3517⟩,⟨⟨(R u86 Z281 86),Z5017,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1510,Z6591,Z1510,Z1510⟩,Z2645,Z3860⟩,⟨⟨Z608,(R (R (R Z5420 u87 87) u90 90) u96 96),Z608,Z608⟩,⟨Z1834,(R (R Z6906 u18 18) u82 82),Z1834,Z1834⟩,(R u106 Z3008 106),(R Z4356 u87 87)⟩,⟨⟨(R u15 Z760 15),Z5668,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,Z3214,Z4686⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4890 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1349,Z6099,Z1349,Z1349⟩,⟨(R u40 Z2465 40),(R Z7729 u110 110),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3595⟩,⟨⟨(R u65 Z437 65),Z5052,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1627 u24 24),Z6711,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2731 113),Z3883⟩,⟨⟨(R u79 Z648 79),(R (R Z5506 u87 87) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1912,(R Z6988 u110 110),Z1912,Z1912⟩,(R u127 Z3063 127),Z4446⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5739 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2116 106),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3247 63),Z4720⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4915,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,(R (R (R Z6215 u18 18) u82 82) u108 108),Z1393,Z1393⟩,⟨(R u113 Z2533 113),(R (R Z7844 u108 108) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3699⟩,⟨⟨(R u106 Z498 106),(R Z5105 u90 90),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1786,(R (R (R Z6759 u18 18) u82 82) u108 108),Z1786,Z1786⟩,(R u63 Z2815 63),(R Z4034 u72 72)⟩,⟨⟨Z702,(R (R Z5541 u90 90) u96 96),Z702,Z702⟩,⟨(R u38 Z1933 38),(R (R Z7040 u18 18) u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R Z3118 u108 108),(R Z4502 u120 120)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),Z5782,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2214,(R (R Z7292 u18 18) u82 82),Z2214,Z2214⟩,(R u63 Z3268 63),(R (R Z4754 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4985,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6482,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R u113 Z2572 113),Z3767⟩,⟨⟨(R u79 Z556 79),Z5149,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1818,Z6839,Z1818,Z1818⟩,(R u113 Z2946 113),Z4106⟩,⟨⟨(R u15 Z737 15),(R (R Z5585 u90 90) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2024 u104 104),(R (R Z7177 u18 18) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3162 127),(R Z4577 u120 120)⟩,⟨⟨Z1142,(R Z5835 u120 120),Z1142,Z1142⟩,⟨Z2262,Z7635,Z2262,Z2262⟩,Z3357,(R (R Z4816 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4860 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1294,Z6022,Z1294,Z1294⟩,⟨Z2364,Z7702,Z2364,Z2364⟩,Z3555⟩,⟨⟨(R u15 Z309 15),Z5031,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1519,(R Z6655 u108 108),Z1519,Z1519⟩,(R Z2672 u20 20),Z3866⟩,⟨⟨(R Z615 u108 108),(R (R Z5440 u87 87) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1838,(R (R (R Z6913 u18 18) u82 82) u110 110),Z1838,Z1838⟩,(R u63 Z3025 63),(R Z4374 u90 90)⟩,⟨⟨(R u15 Z764 15),Z5701,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z2047 40),(R (R Z7238 u18 18) u82 82),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R Z3226 u110 110),Z4694⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4894 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1361,Z6159,Z1361,Z1361⟩,⟨(R (R Z2503 u108 108) u110 110),Z7738,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3616⟩,⟨⟨(R u65 Z449 65),Z5056,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1631 u24 24),Z6720,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2739 113),(R Z3978 u72 72)⟩,⟨⟨(R u79 Z659 79),(R Z5517 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1919 u102 102),Z6993,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3086,(R Z4458 u120 120)⟩,⟨⟨Z935,(R Z5748 u96 96),Z935,Z935⟩,⟨(R u106 Z2171 106),(R (R Z7269 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3252 127),(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4919,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1398,(R (R Z6222 u18 18) u82 82),Z1398,Z1398⟩,(R u113 Z2537 113),Z3725⟩,⟨⟨Z512,(R Z5116 u96 96),Z512,Z512⟩,⟨Z1796,(R (R Z6763 u18 18) u82 82),Z1796,Z1796⟩,(R u127 Z2849 127),(R Z4048 u72 72)⟩,⟨⟨Z714,(R (R Z5548 u90 90) u120 120),Z714,Z714⟩,⟨(R u40 (R u38 Z1937 38) 40),(R (R Z7044 u18 18) u82 82),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,(R Z3122 u108 108),(R Z4513 u96 96)⟩,⟨⟨(R u86 Z1058 86),(R Z5786 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2238 u108 108),Z7411,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3273 63),(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4991 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1479,(R Z6519 u110 110),Z1479,Z1479⟩,(R u49 Z2598 49),Z3797⟩,⟨⟨Z579,(R Z5154 u120 120),Z579,Z579⟩,⟨Z1822,Z6853,Z1822,Z1822⟩,(R u113 Z2958 113),Z4116⟩,⟨⟨(R u79 Z744 79),(R (R Z5605 u96 96) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,(R (R Z7191 u18 18) u82 82),Z2029,Z2029⟩,(R u127 Z3166 127),Z4584⟩,⟨⟨Z1236,Z5856,Z1236,Z1236⟩,⟨Z2319,Z7642,Z2319,Z2319⟩,Z3420,(R (R Z4822 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4866 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1301,Z6063,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7709,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3572⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5035,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u86 Z1546 86),(R Z6679 u108 108),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u84 Z2683 84),Z3875⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1860,Z6971,Z1860,Z1860⟩,(R u127 Z3045 127),(R Z4408 u90 90)⟩,⟨⟨(R u15 Z768 15),(R (R Z5714 u96 96) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,(R (R Z7246 u18 18) u82 82),Z2083,Z2083⟩,(R u63 Z3232 63),Z4704⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4900 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1370,(R (R Z6190 u18 18) u82 82),Z1370,Z1370⟩,⟨(R u113 Z2525 113),(R (R Z7759 u108 108) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3632⟩,⟨⟨Z465,(R Z5094 u87 87),Z465,Z465⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6737,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2750,(R Z4002 u72 72)⟩,⟨⟨Z688,(R Z5522 u90 90),Z688,Z688⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z7011 u108 108),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,Z3094,Z4468⟩,⟨⟨(R Z969 u87 87),Z5764,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R Z7284 u18 18) u82 82) u108 108),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,(R u127 Z3257 127),(R Z4741 u72 72)⟩⟩,⟨⟨⟨Z159,(R (R Z4968 u90 90) u96 96),Z159,Z159⟩,⟨Z1406,Z6283,Z1406,Z1406⟩,(R u49 Z2542 49),Z3739⟩,⟨⟨(R u15 Z531 15),(R Z5135 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1800,(R Z6825 u110 110),Z1800,Z1800⟩,(R u40 Z2871 40),Z4072⟩,⟨⟨(R Z721 u110 110),(R Z5573 u90 90),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u38 Z1941 38),(R (R Z7051 u18 18) u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u63 Z3126 63),(R Z4538 u96 96)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z5825 u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2248,(R Z7573 u108 108),Z2248,Z2248⟩,(R u127 Z3296 127),(R (R Z4801 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5002 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1497,(R Z6551 u108 108),Z1497,Z1497⟩,(R u113 Z2622 113),Z3828⟩,⟨⟨Z585,Z5178,Z585,Z585⟩,⟨Z1826,(R (R Z6884 u18 18) u82 82),Z1826,Z1826⟩,Z2978,(R Z4146 u96 96)⟩,⟨⟨(R u79 Z749 79),Z5628,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,Z3195,Z4634⟩,⟨⟨Z1273,(R Z5863 u120 120),Z1273,Z1273⟩,⟨(R Z2343 u110 110),Z7665,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3452,(R (R Z4827 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4879 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1310 u18 18),(R Z6083 u108 108),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7724 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3579⟩,⟨⟨(R u1 Z415 1),Z5047,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6699 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u84 Z2693 84),Z3879⟩,⟨⟨(R u15 Z634 15),(R (R Z5500 u87 87) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6978 u110 110),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u127 Z3056 127),Z4422⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5728 u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u106 Z2110 106),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3239 63),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4909,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1388,(R (R Z6202 u18 18) u82 82),Z1388,Z1388⟩,⟨(R u113 Z2529 113),(R Z7788 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3642⟩,⟨⟨Z486,(R Z5100 u87 87),Z486,Z486⟩,⟨(R Z1736 u42 42),(R (R Z6752 u18 18) u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u38 Z2767 38),(R Z4018 u72 72)⟩,⟨⟨Z694,(R (R Z5532 u90 90) u96 96),Z694,Z694⟩,⟨(R u38 Z1929 38),(R Z7029 u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3108,Z4490⟩,⟨⟨(R u84 Z1004 84),Z5777,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2191,(R (R (R Z7288 u18 18) u82 82) u110 110),Z2191,Z2191⟩,(R u127 Z3263 127),(R (R Z4748 u72 72) u120 120)⟩⟩,⟨⟨⟨Z176,(R Z4977 u90 90),Z176,Z176⟩,⟨(R u84 Z1428 84),Z6451,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u49 Z2549 49),Z3760⟩,⟨⟨(R u79 Z545 79),(R Z5144 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1813,Z6830,Z1813,Z1813⟩,(R u49 Z2927 49),Z4092⟩,⟨⟨(R u15 Z730 15),(R Z5580 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,(R Z7124 u110 110),Z1977,Z1977⟩,(R u127 Z3151 127),(R Z4550 u96 96)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z5830,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2252,Z7580,Z2252,Z2252⟩,Z3324,(R (R Z4811 u72 72) u87 87)⟩⟩,⟨⟨⟨Z244,(R Z5010 u96 96),Z244,Z244⟩,⟨Z1503,Z6571,Z1503,Z1503⟩,(R u113 Z2633 113),Z3843⟩,⟨⟨Z593,(R Z5187 u120 120),Z593,Z593⟩,⟨(R u40 Z1830 40),Z6899,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u106 Z2994 106),Z4176⟩,⟨⟨(R u79 Z754 79),(R Z5653 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z2039 40),(R (R Z7226 u18 18) u82 82),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3201,Z4676⟩,⟨⟨(R Z1282 u90 90),Z5907,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2350 38),(R Z7683 u110 110),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3465,(R Z4845 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1289,Z5995,Z1289,Z1289⟩,⟨Z2358,Z7697,Z2358,Z2358⟩,Z3519⟩,⟨⟨(R u86 Z290 86),(R Z5018 u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1512,(R Z6615 u110 110),Z1512,Z1512⟩,Z2647,Z3861⟩,⟨⟨Z612,(R (R Z5427 u87 87) u90 90),Z612,Z612⟩,⟨(R u40 Z1835 40),(R (R Z6907 u18 18) u82 82),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R Z3013 u90 90),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R u15 Z761 15),Z5670,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R (R Z7235 u18 18) u82 82),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,Z3216,Z4688⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4891 u72 72) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1350,(R (R Z6102 u18 18) u82 82),Z1350,Z1350⟩,⟨Z2477,Z7730,Z2477,Z2477⟩,Z3613⟩,⟨⟨(R u65 Z440 65),Z5053,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1628 u24 24),Z6713,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2732 113),Z3886⟩,⟨⟨(R u79 Z656 79),(R (R Z5507 u87 87) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1913,Z6989,Z1913,Z1913⟩,Z3068,Z4448⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5743 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2119 106),(R (R Z7262 u18 18) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u127 Z3248 127),(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4916,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1394,(R (R (R Z6218 u18 18) u82 82) u110 110),Z1394,Z1394⟩,⟨(R u113 Z2534 113),(R (R Z7845 u108 108) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3703⟩,⟨⟨(R u106 Z500 106),(R Z5111 u90 90),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1787,(R (R (R Z6760 u18 18) u82 82) u110 110),Z1787,Z1787⟩,(R u63 Z2820 63),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z703,(R Z5543 u90 90),Z703,Z703⟩,⟨(R u38 Z1934 38),(R (R Z7041 u18 18) u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3119,Z4508⟩,⟨⟨Z1038,(R Z5783 u120 120),Z1038,Z1038⟩,⟨Z2235,Z7332,Z2235,Z2235⟩,(R u63 Z3269 63),(R (R Z4757 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4987,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1447,Z6483,Z1447,Z1447⟩,(R u113 Z2573 113),Z3774⟩,⟨⟨(R u79 Z557 79),Z5151,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u40 Z1819 40),(R Z6843 u108 108),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u113 Z2947 113),Z4108⟩,⟨⟨(R u15 Z741 15),(R Z5598 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2025 u104 104),(R (R (R Z7183 u18 18) u82 82) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3163 127),(R Z4578 u120 120)⟩,⟨⟨(R Z1153 u24 24),Z5853,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2263 u42 42),(R Z7638 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3359,(R (R Z4818 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4863 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1295,Z6031,Z1295,Z1295⟩,⟨(R u38 Z2368 38),Z7703,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3563⟩,⟨⟨(R u15 Z320 15),Z5032,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u86 Z1534 86),Z6663,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R Z2673 u20 20),Z3868⟩,⟨⟨(R Z616 u108 108),(R Z5450 u87 87),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1847,(R (R Z6914 u18 18) u82 82),Z1847,Z1847⟩,(R u63 Z3030 63),(R (R Z4378 u90 90) u96 96)⟩,⟨⟨(R u15 Z765 15),(R Z5702 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2048 40),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R Z3227 u110 110),Z4696⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4895 u72 72) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1362,(R (R Z6170 u18 18) u82 82),Z1362,Z1362⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7743 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3618⟩,⟨⟨(R u65 Z452 65),(R (R Z5088 u87 87) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6726 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2743 113),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u79 Z660 79),(R (R Z5518 u90 90) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1920 u102 102),(R Z6996 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3087,Z4462⟩,⟨⟨(R Z941 u20 20),(R Z5749 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2172 106),(R (R Z7270 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3253 127),(R (R Z4737 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4920,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,(R (R Z6226 u18 18) u82 82),Z1400,Z1400⟩,(R u113 Z2538 113),Z3726⟩,⟨⟨(R u15 Z518 15),Z5125,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1797,Z6806,Z1797,Z1797⟩,(R (R Z2855 u87 87) u120 120),(R Z4064 u87 87)⟩,⟨⟨Z718,(R Z5550 u90 90),Z718,Z718⟩,⟨(R u40 (R u38 Z1938 38) 40),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,(R Z3123 u108 108),(R Z4514 u96 96)⟩,⟨⟨(R u86 Z1059 86),(R Z5787 u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2240 u108 108),Z7423,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3274 63),(R (R Z4765 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4998,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1494,Z6531,Z1494,Z1494⟩,(R u49 Z2609 49),Z3799⟩,⟨⟨Z580,Z5155,Z580,Z580⟩,⟨(R u40 Z1823 40),(R Z6876 u108 108),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2961,(R Z4134 u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z5606 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R (R Z7201 u18 18) u82 82),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,Z3177,Z4588⟩,⟨⟨Z1239,(R Z5857 u120 120),Z1239,Z1239⟩,⟨Z2338,Z7644,Z2338,Z2338⟩,Z3434,(R (R (R Z4823 u72 72) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4867 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1304,Z6067,Z1304,Z1304⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7711,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3574⟩,⟨⟨(R u40 Z366 40),Z5043,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6686 u108 108),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z2687,Z3876⟩,⟨⟨(R u15 Z620 15),(R Z5469 u87 87),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6972,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u127 Z3049 127),(R (R Z4410 u90 90) u120 120)⟩,⟨⟨(R u79 Z785 79),(R Z5715 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2104 u42 42),(R (R Z7247 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3235 63),Z4706⟩⟩,⟨⟨⟨Z88,(R (R Z4901 u72 72) u120 120),Z88,Z88⟩,⟨Z1371,(R (R Z6191 u18 18) u82 82),Z1371,Z1371⟩,⟨(R u113 Z2526 113),(R Z7760 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3633⟩,⟨⟨Z471,(R Z5096 u87 87),Z471,Z471⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6744 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2753,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z689,(R Z5528 u90 90),Z689,Z689⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z7012 u110 110),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,Z3096,(R Z4470 u96 96)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z5766,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R Z7285 u18 18) u82 82) u108 108),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,(R u127 Z3259 127),(R Z4743 u72 72)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4969 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1407,Z6346,Z1407,Z1407⟩,(R u49 Z2543 49),Z3756⟩,⟨⟨(R u79 Z539 79),Z5137,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1801,Z6826,Z1801,Z1801⟩,(R Z2881 u24 24),Z4076⟩,⟨⟨(R Z722 u110 110),(R (R Z5574 u90 90) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u38 Z1942 38),(R (R Z7052 u18 18) u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u63 Z3127 63),(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5826,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2249,(R Z7574 u110 110),Z2249,Z2249⟩,(R (R Z3316 u96 96) u120 120),(R (R (R Z4802 u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5004 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1499,(R Z6555 u110 110),Z1499,Z1499⟩,(R u113 Z2623 113),Z3829⟩,⟨⟨Z586,Z5181,Z586,Z586⟩,⟨Z1827,Z6889,Z1827,Z1827⟩,(R Z2986 u42 42),Z4152⟩,⟨⟨(R u79 Z750 79),Z5630,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z2036 40),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3197,Z4636⟩,⟨⟨Z1274,Z5865,Z1274,Z1274⟩,⟨(R Z2344 u110 110),(R (R Z7678 u108 108) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3456,(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4880 u72 72) u120 120),Z35,Z35⟩,⟨Z1311,(R Z6087 u110 110),Z1311,Z1311⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7725 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3589⟩,⟨⟨(R u1 Z423 1),Z5049,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6703,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2694 u120 120),Z3880⟩,⟨⟨(R u79 Z645 79),(R (R Z5503 u87 87) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6980,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u127 Z3057 127),(R Z4426 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5729 u96 96) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2112 106),(R (R (R Z7253 u18 18) u82 82) u110 110),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3241 63),Z4714⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4910 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1389,(R (R Z6210 u18 18) u82 82),Z1389,Z1389⟩,⟨(R u113 Z2530 113),(R Z7810 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3644⟩,⟨⟨(R u106 Z489 106),(R Z5101 u87 87),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u106 Z1752 106),(R (R Z6753 u18 18) u82 82),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u86 Z2788 86),(R Z4026 u72 72)⟩,⟨⟨Z695,(R (R Z5538 u90 90) u96 96),Z695,Z695⟩,⟨(R u38 Z1930 38),(R Z7032 u110 110),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3110,Z4492⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z5779,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2192,(R (R (R Z7289 u18 18) u82 82) u110 110),Z2192,Z2192⟩,(R u63 Z3265 63),(R Z4749 u72 72)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4980 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1429 84),Z6459,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u113 Z2568 113),Z3762⟩,⟨⟨(R u79 Z550 79),(R (R Z5145 u96 96) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1814,(R Z6834 u108 108),Z1814,Z1814⟩,(R u49 Z2932 49),Z4098⟩,⟨⟨(R u15 Z731 15),(R (R Z5581 u90 90) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2015,Z7126,Z2015,Z2015⟩,(R u127 Z3152 127),Z4568⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z5831,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2259,(R Z7584 u110 110),Z2259,Z2259⟩,Z3325,(R (R Z4812 u72 72) u87 87)⟩⟩,⟨⟨⟨Z247,(R Z5011 u96 96),Z247,Z247⟩,⟨Z1504,Z6579,Z1504,Z1504⟩,(R u113 Z2634 113),Z3847⟩,⟨⟨Z594,Z5189,Z594,Z594⟩,⟨(R u40 Z1831 40),(R (R Z6901 u18 18) u82 82),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u106 Z2997 106),(R Z4178 u120 120)⟩,⟨⟨(R u79 Z757 79),(R Z5659 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z2040 40),(R (R Z7227 u18 18) u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3203,Z4678⟩,⟨⟨(R Z1283 u90 90),Z5954,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,(R Z7684 u110 110),Z2351,Z2351⟩,Z3498,(R (R Z4846 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4857 u72 72) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1291,(R Z6011 u108 108),Z1291,Z1291⟩,⟨(R u38 Z2362 38),(R Z7700 u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3524⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5019,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1513,Z6623,Z1513,Z1513⟩,(R Z2670 u20 20),Z3863⟩,⟨⟨(R Z613 u108 108),(R (R Z5430 u87 87) u90 90),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u40 Z1836 40),(R (R Z6908 u18 18) u82 82),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z3018,(R Z4364 u87 87)⟩,⟨⟨(R u15 Z762 15),Z5671,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R (R Z7236 u18 18) u82 82),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,Z3221,Z4690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4892 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1355,Z6135,Z1355,Z1355⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z7731,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,Z3614⟩,⟨⟨(R u65 Z441 65),(R Z5054 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1629,(R (R Z6714 u18 18) u82 82),Z1629,Z1629⟩,(R u113 Z2733 113),Z3923⟩,⟨⟨(R u79 Z657 79),(R (R Z5510 u90 90) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1917,Z6990,Z1917,Z1917⟩,Z3071,Z4450⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5746 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2135,(R (R (R Z7267 u18 18) u82 82) u108 108),Z2135,Z2135⟩,(R u127 Z3249 127),(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4917,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1395,(R (R (R Z6219 u18 18) u82 82) u110 110),Z1395,Z1395⟩,⟨(R u113 Z2535 113),(R Z7850 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3719⟩,⟨⟨(R u106 Z503 106),(R (R Z5112 u90 90) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1788,(R (R Z6761 u18 18) u82 82),Z1788,Z1788⟩,(R u63 Z2826 63),(R Z4042 u72 72)⟩,⟨⟨Z708,(R Z5545 u90 90),Z708,Z708⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z7042 u18 18) u82 82),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,(R Z3120 u108 108),Z4510⟩,⟨⟨(R Z1048 u22 22),Z5784,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2236 u108 108),Z7345,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3270 63),(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4988 u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1464,Z6487,Z1464,Z1464⟩,(R u113 Z2575 113),Z3793⟩,⟨⟨Z562,Z5152,Z562,Z562⟩,⟨Z1820,Z6845,Z1820,Z1820⟩,(R u113 Z2953 113),(R Z4110 u120 120)⟩,⟨⟨(R u79 Z742 79),(R Z5600 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2027 u104 104),(R (R Z7186 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3164 127),(R Z4579 u120 120)⟩,⟨⟨(R Z1154 u24 24),(R Z5854 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2264 u42 42),(R Z7639 u110 110),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3397,(R (R Z4820 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4864 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1298,(R (R Z6034 u18 18) u82 82),Z1298,Z1298⟩,⟨Z2401,Z7706,Z2401,Z2401⟩,Z3564⟩,⟨⟨(R u79 Z341 79),(R Z5033 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u86 Z1535 86),(R (R Z6675 u108 108) u110 110),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2681,Z3873⟩,⟨⟨(R Z617 u108 108),(R (R Z5451 u87 87) u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1848,(R (R Z6916 u18 18) u82 82),Z1848,Z1848⟩,(R u63 Z3031 63),(R Z4398 u90 90)⟩,⟨⟨(R u15 Z766 15),Z5704,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z2049 40),(R (R (R Z7244 u18 18) u82 82) u110 110),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z3228 u110 110),(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4898 u72 72) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1364,(R (R Z6182 u18 18) u82 82),Z1364,Z1364⟩,⟨(R u49 Z2509 49),(R Z7744 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3619⟩,⟨⟨Z455,(R Z5089 u87 87),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6727 u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2744 113),(R (R Z3994 u72 72) u90 90)⟩,⟨⟨Z669,(R Z5519 u90 90),Z669,Z669⟩,⟨(R Z1922 u102 102),(R Z6997 u110 110),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3091,Z4464⟩,⟨⟨(R u84 Z951 84),(R (R Z5750 u96 96) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 Z2182 106),(R (R Z7271 u18 18) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3254 127),(R Z4738 u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4963 u87 87) u120 120),Z139,Z139⟩,⟨Z1401,(R (R Z6227 u18 18) u82 82),Z1401,Z1401⟩,(R u113 Z2540 113),Z3729⟩,⟨⟨(R u15 Z519 15),(R Z5127 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1798,Z6807,Z1798,Z1798⟩,Z2860,(R Z4068 u90 90)⟩,⟨⟨(R Z719 u110 110),(R Z5562 u90 90),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,Z3124,(R Z4515 u96 96)⟩,⟨⟨Z1069,Z5788,Z1069,Z1069⟩,⟨Z2241,Z7443,Z2241,Z2241⟩,(R u127 Z3291 127),(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5000,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1495,Z6535,Z1495,Z1495⟩,(R u49 Z2610 49),Z3800⟩,⟨⟨Z581,Z5156,Z581,Z581⟩,⟨(R u40 Z1824 40),Z6882,(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2965,Z4138⟩,⟨⟨(R u79 Z747 79),Z5613,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R (R Z7215 u18 18) u82 82),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,Z3182,Z4628⟩,⟨⟨Z1248,Z5858,Z1248,Z1248⟩,⟨Z2339,(R Z7648 u110 110),Z2339,Z2339⟩,Z3437,(R (R Z4824 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4877 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,Z6072,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7719 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3575⟩,⟨⟨(R Z374 u24 24),(R Z5044 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6691 u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u84 Z2688 84),Z3877⟩,⟨⟨(R u15 Z621 15),(R (R Z5470 u87 87) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6974,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u127 Z3050 127),(R Z4418 u90 90)⟩,⟨⟨(R u79 Z788 79),(R Z5716 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2105 u42 42),(R (R Z7248 u18 18) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3237 63),Z4708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4902 u72 72) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1381,(R (R Z6194 u18 18) u82 82),Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R Z7761 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3637⟩,⟨⟨Z476,(R Z5097 u87 87),Z476,Z476⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2755,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z690,(R (R Z5529 u90 90) u120 120),Z690,Z690⟩,⟨(R u40 (R u38 Z1927 38) 40),Z7014,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,Z3099,Z4474⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z5775,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R (R Z7286 u18 18) u82 82) u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u127 Z3260 127),(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4975 u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1410,Z6415,Z1410,Z1410⟩,(R u49 Z2544 49),Z3758⟩,⟨⟨(R u79 Z543 79),(R Z5138 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1808,Z6827,Z1808,Z1808⟩,(R u49 Z2920 49),(R Z4078 u96 96)⟩,⟨⟨(R Z723 u110 110),(R Z5577 u90 90),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u38 Z1943 38),Z7107,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u63 Z3128 63),(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z5828,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2250,Z7576,Z2250,Z2250⟩,Z3318,(R (R Z4809 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5008 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1500,Z6559,Z1500,Z1500⟩,(R u113 Z2624 113),Z3830⟩,⟨⟨Z588,Z5183,Z588,Z588⟩,⟨Z1828,(R Z6896 u108 108),Z1828,Z1828⟩,(R Z2989 u42 42),Z4168⟩,⟨⟨(R u79 Z751 79),Z5648,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z2037 40),(R (R Z7224 u18 18) u82 82),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3199,(R Z4638 u120 120)⟩,⟨⟨Z1277,(R Z5869 u120 120),Z1277,Z1277⟩,⟨(R Z2345 u110 110),(R Z7680 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3458,(R Z4839 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4881 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1314 u18 18),Z6095,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7726 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3591⟩,⟨⟨(R u1 Z426 1),Z5050,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6706,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2707 49),Z3881⟩,⟨⟨(R u79 Z646 79),(R Z5504 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1873 38),Z6982,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3061 127),Z4430⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5730 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2113 106),(R (R Z7254 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3242 63),Z4716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4911,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1390,(R (R Z6211 u18 18) u82 82),Z1390,Z1390⟩,⟨(R u113 Z2531 113),(R Z7813 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3647⟩,⟨⟨(R u106 Z492 106),(R Z5103 u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u106 Z1753 106),(R (R Z6754 u18 18) u82 82),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u86 Z2797 86),(R Z4030 u72 72)⟩,⟨⟨Z696,(R (R (R Z5539 u90 90) u96 96) u120 120),Z696,Z696⟩,⟨(R u38 Z1931 38),(R (R Z7037 u18 18) u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3112,Z4494⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5780 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2193,(R (R Z7290 u18 18) u82 82),Z2193,Z2193⟩,(R u63 Z3266 63),(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4981,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1430,(R Z6474 u108 108),Z1430,Z1430⟩,(R u113 Z2569 113),Z3763⟩,⟨⟨(R u79 Z551 79),(R Z5146 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1815,(R Z6835 u110 110),Z1815,Z1815⟩,(R u113 Z2940 113),Z4100⟩,⟨⟨(R u15 Z732 15),(R Z5583 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2016,(R Z7165 u108 108),Z2016,Z2016⟩,(R u127 Z3153 127),Z4574⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z5832 u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2260,Z7585,Z2260,Z2260⟩,Z3328,(R (R Z4813 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u38 Z256 38),Z5015,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1506,(R Z6583 u108 108),Z1506,Z1506⟩,(R u113 Z2635 113),Z3848⟩,⟨⟨Z602,(R Z5190 u120 120),Z602,Z602⟩,⟨Z1832,(R (R Z6904 u18 18) u82 82),Z1832,Z1832⟩,(R u106 Z3003 106),Z4186⟩,⟨⟨Z758,(R (R Z5660 u96 96) u120 120),Z758,Z758⟩,⟨(R u40 (R u38 Z2041 38) 40),(R (R Z7228 u18 18) u82 82),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,Z3208,Z4680⟩,⟨⟨(R Z1285 u90 90),Z5955,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,Z7688,Z2352,Z2352⟩,Z3500,(R (R Z4849 u72 72) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18582 ok18582)
