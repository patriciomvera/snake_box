import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s33914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440941) (lf 8117450195821876772914) (lf 57349)) (node (lf 1368103) (lf 810733700471226396) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 7379562422871689527354) (lf 118211393167559) (lf 118211393167559)) (node (lf 68726792478765) (lf 630578718649188360) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885787659) (lf 3293529) (lf 9003002007648207601732) (lf 2885787659)) (node (lf 11745452175) (lf 819754091852234792) (lf 11745452175) (lf 11745452175)) (node (lf 1071970524325265550) (lf 1080977167783460942) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443662515) (lf 8707754990291166740488) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422740499) (lf 837768491234181172) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 7896017206044386557996) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 1062954524816015372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056315) (lf 7453367388276404027404) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 9150395787665754980368) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 1080959575597416494) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 891817741928415288) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 9002902902068126203924) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3506487) (lf 1062950674377441336) (lf 1597579)) (node (lf 57728185999369) (lf 9150422815860589019164) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028805) (lf 7600959383852160712768) (lf 7047028805) (lf 7047028805)) (node (lf 1135037413930598572) (lf 7748299118475156291592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946296333) (lf 3211625) (lf 9003074078436385194076) (lf 1946296333)) (node (lf 131953073684624) (lf 1135007169977434152) (lf 131953073684624) (lf 131953073684624)) (node (lf 102158438002440724053245970) (lf 9298276023513268551766) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676543674628493180980) (lf 666609714691473420) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5704491029) (lf 1117002671837872200) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 7896071249239915102252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820175514) (lf 909832138022010900) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 70926889558125) (lf 8560280119092047478796) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 720662262378037388) (lf 900799095949033488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570745373) (lf 7600896326860307644468) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 891820491177246788) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 8707628905994274553894) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 9003074058645175894072) (lf 13221601413)) (node (lf 102815948431499) (lf 9298059818845317169180) (lf 102815948431499) (lf 102815948431499)) (node (lf 99740291233317385788735498) (lf 1135012667535818816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 9002776794681489833992) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3252619) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 927851479636181032) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 891817738707189768) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 6789167508031340363788) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 702640709391581200) (lf 5838921751) (lf 5838921751)) (node (lf 3825639465) (lf 981879282807242796) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 882810541465698342) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 8560054943508725055508) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319055) (lf 819740897712603164) (lf 1319055) (lf 1319055)) (node (lf 11806208975238779568160) (lf 7896107282434980642868) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807751488355205487820872) (lf 1044943978019749958) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277077) (lf 801734196187250730) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 1099005860212703292) (lf 13356032135)) (node (lf 1417387) (lf 783720896249823272) (lf 1417387) (lf 1417387)) (node (lf 6241689613) (lf 981894675970031688) (lf 6241689613) (lf 6241689613)) (node (lf 1974509) (lf 882780298319200264) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971784712) (lf 3539327) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524332597) (lf 1080981565829988392) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164759) (lf 860285394758287372) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121131065) (lf 828739301277106188) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107144219) (lf 1080943082922639376) (lf 6107144219) (lf 6107144219)) (node (lf 136352328261812) (lf 7084387489496965791790) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990885) (lf 860288695843356722) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 882786895388966932) (lf 2105583) (lf 2105583))) (node (node (lf 12953329821) (lf 7600833263271384809500) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 9298239976024551850036) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 1062964968028889170) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 8560181056392919564330) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155655) (lf 3440943) (lf 8707755013380910923826) (lf 155655)) (node (lf 100617059360903) (lf 9150395794262824747036) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489772093634) (lf 8855301948771138011194) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194605) (lf 7748263089678137262088) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 3490139) (lf 8707773038774536716358) (lf 9597722763)) (node (lf 16040452239) (lf 927840484519739432) (lf 16040452239) (lf 16040452239)) (node (lf 1974479) (lf 8855419053356566134862) (lf 1974479) (lf 1974479)) (node (lf 16846315699) (lf 9002920909869565952008) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 107214598209590) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7379517379178834346028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 860278798225293332) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 8707745985290935238668) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 7379535378184181071888) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064438813) (lf 9298276001523035996206) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676933) (lf 945857083193573432) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 8707773011286746021908) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 872488965) (lf 3178813) (lf 7748515317645549535288) (lf 872488965)) (node (lf 1333122668064743432) (lf 864776895999770652) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12101532526851584983048) (lf 8855337980866691924032) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7584210991) (lf 9002677715489687502856) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049483) (lf 3375473) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 102260219002920) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 630578720997998600) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576181) (lf 8559955859918876213260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626131) (lf 117660831105108) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 7600959372857044434988) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 990896931314827284) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329235005) (lf 9003056020057410568204) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990878240020267148) (lf 9150485859658302554128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 9150422829054728552500) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 945863686705791044) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 828753594928267302) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3162439) (lf 990899676335603772) (lf 1105927)) (node (lf 129205167055019) (lf 8855364982673246896156) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173398212802) (lf 8855419045659984740416) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657386792662171752) (lf 7748434226463977652232) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222795) (lf 3539321) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620331187) (lf 1080973869248479272) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7852433477) (lf 990866691188293640) (lf 7852433477) (lf 7852433477)) (node (lf 16712130791) (lf 8560054939110678544396) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 7084252365015470014480) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 8855401020266358947884) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 1062954526560845862) (lf 778327) (lf 778327)) (node (lf 1153060609204256988) (lf 801722101559345172) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564827) (lf 927827290380107804) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 9298059832039456702516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835915977) (lf 945866978798223434) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424537) (lf 828755793951522858) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751537159) (lf 3359055) (lf 8707755023276515573828) (lf 2751537159)) (node (lf 15906218155) (lf 900814488306286632) (lf 15906218155) (lf 15906218155)) (node (lf 1495254456089526284) (lf 8043744296414825070664) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2105585) (lf 990866690986704904) (lf 2105585) (lf 2105585))) (node (node (lf 9731956873) (lf 1116999919636250640) (lf 9731956873) (lf 9731956873)) (node (lf 11363716799950966136852) (lf 1135026961187029032) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135254360342678) (lf 105012756185100) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775554745) (lf 8117396131735627300876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361547) (lf 7379472327789397770256) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 864786791604420654) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 891817741525762098) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 1044916484390223892) (lf 2056383) (lf 2056383))) (node (node (lf 1581217) (lf 8855211860285916020764) (lf 1581217) (lf 1581217)) (node (lf 109964384813188) (lf 9297996782744185028662) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906726091) (lf 1062970465587028060) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 9003074050948594499626) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 8707854092572713254962) (lf 1106053)) (node (lf 100067236438150) (lf 7379517370382741323804) (lf 100067236438150) (lf 100067236438150)) (node (lf 8486466157489704943750) (lf 7896107285733515526202) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 9002641686692668473352) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3514795) (lf 8707809069770579001418) (lf 11476787339)) (node (lf 16174669997) (lf 1116991671687872552) (lf 16174669997) (lf 16174669997)) (node (lf 1974417) (lf 1117010363385823316) (lf 1974417) (lf 1974417)) (node (lf 68727597867061) (lf 9003001974662858768392) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 9150404810258172526636) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 860288693830090772) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 9002902897670079692812) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 7600923328666862616592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221977629) (lf 7600878312461798129716) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876165) (lf 1062950674377728056) (lf 1876165) (lf 1876165)) (node (lf 17248952513) (lf 9002956945263654748180) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 9002893914660080746552) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 9150449837458353291292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147913) (lf 8043708263219759530048) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194319) (lf 765686707470549000) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 3482023) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319406406334308386) (lf 1135009369000722472) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970752647314) (lf 860280996443275272) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664461493) (lf 6789149493632830849036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966516703378) (lf 138551552344148) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362543159) (lf 8855337969871575646252) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 1062930883168165908) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 747678906030800916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 963849490866536464) (lf 778273) (lf 778273)) (node (lf 516143) (lf 864790090139303988) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1044942872669577284) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 1044926379994873894) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 1044943972181000252) (lf 9597689991)) (node (lf 1053944578930204810) (lf 981870486714220572) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634058124478159274122) (lf 9298239982621621616704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107241) (lf 9002812823478508863496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 3416479) (lf 13892968591) (lf 13892968591)) (node (lf 1482805) (lf 1080977167783411752) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 1062924286098661384) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 801717703512834060) (lf 16577880247) (lf 16577880247))) (node (node (lf 172041) (lf 9150287701274697891856) (lf 172041) (lf 172041)) (node (lf 136901614297269) (lf 9298276000423524368428) (lf 136901614297269) (lf 136901614297269)) (node (lf 17181671584) (lf 882810541734133802) (lf 17181671584) (lf 17181671584)) (node (lf 1056863) (lf 8707664924895688933396) (lf 1056863) (lf 1056863))) (node (node (lf 855771900466610318) (lf 1116978477548240924) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 565315) (lf 9298086853637220974644) (lf 565315) (lf 565315)) (node (lf 9150666052579048063176) (lf 1062960575552520266) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391773) (lf 1044928579018129450) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4899282953) (lf 3539279) (lf 8560199085085080240196) (lf 4899282953)) (node (lf 15906218125) (lf 1135001672419213352) (lf 15906218125) (lf 15906218125)) (node (lf 12322920488879339945998) (lf 8855419050058031251528) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 7305793433487435923464) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 1116999920441557020) (lf 10805715085) (lf 10805715085)) (node (lf 12148170901) (lf 7084333445201925619756) (lf 12148170901) (lf 12148170901)) (node (lf 712777) (lf 891789698409218060) (lf 712777) (lf 712777)) (node (lf 136905641238713) (lf 882782497342455820) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 783705505637187600) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 900815588623450158) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 990889780932476978) (lf 1876069) (lf 1876069)) (node (lf 1153058960071049406) (lf 7453367392674450538516) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 12148121733) (lf 6862972507520915324956) (lf 12148121733) (lf 12148121733)) (node (lf 1630279) (lf 9150449851752004452406) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1099005865245966440) (lf 16846250187) (lf 16846250187)) (node (lf 3424553) (lf 9002839868166017318962) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 891813885987225656) (lf 1138823)) (node (lf 1035927981531652230) (lf 7379535384781250838556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 1080966172667183162) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399416036) (lf 666607515668217864) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3260771) (lf 9003074068540780544074) (lf 13624500363)) (node (lf 16174817453) (lf 900819985864507432) (lf 16174817453) (lf 16174817453)) (node (lf 63227757748243) (lf 1135026961187029076) (lf 63227757748243) (lf 63227757748243)) (node (lf 112434676557187077582389332) (lf 6124985642184786214924) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 1080971125838446656) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 8855274919476792344620) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 81370236289044) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 8707773006888699510796) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 8855301925681393827856) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311901) (lf 9150404814656219037748) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 111057050353724) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 9003056024455457079316) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122437) (lf 3506497) (lf 8117513249515194957880) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 7896107269240841109532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044945627757707400) (lf 963875879145603136) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911055) (lf 7748398197666958622728) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523460) (lf 3195253) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 100617462112403) (lf 981890277923356712) (lf 100617462112403) (lf 100617462112403)) (node (lf 7852433491) (lf 105012487749640) (lf 7852433491) (lf 7852433491)) (node (lf 1117027414004498612) (lf 8117315066942334484492) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237015) (lf 1135024766928781398) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 8043708252224643252268) (lf 8120639543) (lf 8120639543)) (node (lf 8389369885) (lf 860280998456541222) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719085) (lf 765693304540315668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 188431) (lf 9150548910053085855760) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 9150449850652492824628) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 1098986069003329604) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522833) (lf 8117450189224807006246) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 1098989367538040892) (lf 11208351879)) (node (lf 59927477723179) (lf 9150548916650155622428) (lf 59927477723179) (lf 59927477723179)) (node (lf 7315628107) (lf 8043708267617806041160) (lf 7315628107) (lf 7315628107)) (node (lf 1974511) (lf 7453313342881852227592) (lf 1974511) (lf 1974511))) (node (node (lf 18143082815497) (lf 3359103) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538661834773) (lf 119852807913512) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839151175) (lf 860278797688422412) (lf 5839151175) (lf 5839151175)) (node (lf 2039929) (lf 7748434228663000907788) (lf 2039929) (lf 2039929))) (node (node (lf 466953) (lf 837748699420753936) (lf 466953) (lf 466953)) (node (lf 1116998273120780468) (lf 810743596075876398) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942187) (lf 1044940128319766570) (lf 942187) (lf 942187)) (node (lf 974959) (lf 7453313349478921994260) (lf 974959) (lf 974959))) (node (node (lf 270353) (lf 6715389547731715719196) (lf 270353) (lf 270353)) (node (lf 1614019) (lf 1135006070466052148) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465800) (lf 990907373118521426) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522845) (lf 7748515309948968140842) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900799099506311300) (lf 3277139) (lf 8707809066472044118084) (lf 900799099506311300)) (node (lf 11142112669538808283150) (lf 900815587817930792) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893197967) (lf 9298239987019668127816) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 8560172030501967134728) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187977) (lf 1135001672419401772) (lf 1187977) (lf 1187977)) (node (lf 16443187381) (lf 7084360466799689891884) (lf 16443187381) (lf 16443187381)) (node (lf 991305) (lf 945832893937762316) (lf 991305) (lf 991305)) (node (lf 1153058410315284664) (lf 1044912086343712780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286173) (lf 7600869285471334072336) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 927837186387722286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 1098983324385181746) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 8707745989688981749780) (lf 8658067521) (lf 8658067521))) (node (node (lf 15302295724) (lf 6862999529118679597084) (lf 15302295724) (lf 15302295724)) (node (lf 98530627489893313900199942) (lf 9298059833138968330294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 6124949611188743929864) (lf 1941613) (lf 1941613)) (node (lf 3260715) (lf 1098976173398392882) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 8560172053591711318066) (lf 155653)) (node (lf 30239724216359) (lf 7896017197248293535772) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 7600923351756606799930) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742765) (lf 7231754255613330292744) (lf 7315742765) (lf 7315742765))) (node (node (lf 5033271307) (lf 3359067) (lf 8707908145663846449220) (lf 5033271307)) (node (lf 16040452267) (lf 837768490630152232) (lf 16040452267) (lf 16040452267)) (node (lf 1695945) (lf 1117005965339295822) (lf 1695945) (lf 1695945)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 1116991671687872547) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 8855247897879028072492) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 1062926485121916940) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 7748515293456293724172) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 9297969740255699828752) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504365) (lf 1116988373153251374) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241477) (lf 909832140437930040) (lf 15638241477) (lf 15638241477)) (node (lf 17249050865) (lf 7748542319452104507412) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1098979471933276216) (lf 1597587)) (node (lf 1333096278779019272) (lf 9297996768450533867548) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 4899512329) (lf 900825484228100160) (lf 4899512329) (lf 4899512329)) (node (lf 1135039063399366828) (lf 8117233999950018412552) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3020038157) (lf 3309929) (lf 9003074085033454960744) (lf 3020038157)) (node (lf 1080969475363537040) (lf 864793387331960872) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 102158438020455122562727954) (lf 9298276037806919712880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187076642734132) (lf 7231790286609372577804) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5704687637) (lf 113262784577614) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 8043645201829859950636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 909808494965243924) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 70926889558077) (lf 8707854071681992327180) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8117288054694580748428) (lf 7896107262643771342864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95507501207548606221221916) (lf 837768492375031860) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638257863) (lf 891820484734795844) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 801731997163995174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3260741) (lf 891820483057057852) (lf 1220741)) (node (lf 129205167038635) (lf 927827290783072284) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 8855401031261475225664) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 801715504489578504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 3277175) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 109956800512040) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241820741) (lf 891787499385962504) (lf 6241820741) (lf 6241820741)) (node (lf 7986667575) (lf 765688906493804556) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 6346382602065745772560) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 1080958476085788716) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353181) (lf 882796792805621798) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975708) (lf 8707628896098669903892) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564833) (lf 837755296490520604) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601592) (lf 8043681235024925491252) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 108807456308923179341512744) (lf 1044943972181205062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293461) (lf 7231925411090868355114) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 1099008059235991612) (lf 7305658333200028598407)) (node (lf 11611234445) (lf 819749693805658152) (lf 11611234445) (lf 11611234445)) (node (lf 7315431437) (lf 1080973869248577608) (lf 7315431437) (lf 7315431437)) (node (lf 17248952553) (lf 891787497708158984) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971768328) (lf 878307490117713936) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 1117010363385823272) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 801717705861644300) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121032761) (lf 7231952416195958210572) (lf 8121032761) (lf 8121032761))) (node (node (lf 3959644179) (lf 1116971880478474256) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 837765193840148526) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 882803388063408178) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 891794094777925652) (lf 2105535) (lf 2105535))) (node (node (lf 1319069) (lf 774704903452196892) (lf 1319069) (lf 1319069)) (node (lf 5704851525) (lf 9298276004821570879540) (lf 5704851525) (lf 5704851525)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 8707755008982864412714) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 8707773027779420438578) (lf 155659)) (node (lf 127005875364007) (lf 9297969746852769595420) (lf 127005875364007) (lf 127005875364007)) (node (lf 7896134315035445444742) (lf 9150449853951027707962) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 8117197971152999383048) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 3178845) (lf 8707854103567829532742) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 98961684070440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1695889) (lf 9298140911126400680014) (lf 1695889) (lf 1695889)) (node (lf 16309182643) (lf 8707809033486695284744) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 1116999922186387510) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 819749695819005996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 860280997248581652) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 9002893890470824935436) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 837748701165731856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 6863008549512073887796) (lf 68723570860077) (lf 68723570860077)) (node (lf 1941733) (lf 990896933730746424) (lf 1941733) (lf 1941733)) (node (lf 2105593) (lf 9002920916466635718676) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 8117450199120411656248) (lf 1409359877)) (node (lf 1400875) (lf 7896071240443822080028) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 9150485886046581620800) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 747672308961034248) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293082253) (lf 3408241) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439284441139) (lf 981886979388424232) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954113218) (lf 860268901815189512) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028069) (lf 8707529812508821061644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516339626117) (lf 119859854393428) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813353) (lf 900814489111822380) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294557) (lf 990873288258060308) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 9003074034455920082956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489035404) (lf 9298059812248247402512) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 532543) (lf 9297996781644673400884) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 945863680263340100) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 7231952430489609371686) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 1044942872669356092) (lf 2617319431)) (node (lf 837765199746654346) (lf 9150512887853136592924) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982089117834) (lf 9150566950839874437184) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723052) (lf 8117369107938839773192) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177462849682) (lf 1117002666804314152) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5704818709) (lf 1044940126038065160) (lf 5704818709) (lf 5704818709)) (node (lf 16712130775) (lf 8707628891700623392780) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 7379400270195359711248) (lf 14429905047) (lf 14429905047)) (node (lf 8120705081) (lf 8855419034664868462636) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 1098983323579875366) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 7231925398996240449556) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 85767544438812) (lf 1237135) (lf 1237135)) (node (lf 12953526433) (lf 927840484922605620) (lf 12953526433) (lf 12953526433)) (node (lf 136905372803301) (lf 990902975072010314) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473689) (lf 7231952432688632627242) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2751602697) (lf 3408207) (lf 9002902928456405270596) (lf 2751602697)) (node (lf 1417357) (lf 94563637493800) (lf 1417357) (lf 1417357)) (node (lf 1495254456089477132) (lf 8855401035659521736776) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1990771) (lf 1044909887320457224) (lf 1990771) (lf 1990771))) (node (node (lf 1187983) (lf 878307490923020316) (lf 1187983) (lf 1187983)) (node (lf 12416622771) (lf 1117024657037197352) (lf 12416622771) (lf 12416622771)) (node (lf 135254360244374) (lf 76972189777932) (lf 135254360244374) (lf 135254360244374)) (node (lf 136905775456441) (lf 8560117989505461846028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 774698306382430224) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 8855301942174068244526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 909832140035276850) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 1062930883168141332) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 9150359765465805717532) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 7379562420672666271798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 1098999268176199772) (lf 15906726059) (lf 15906726059)) (node (lf 3260711) (lf 828760191998033970) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 8707908135768241799218) (lf 1138821)) (node (lf 126456052433063) (lf 819740899725983772) (lf 126456052433063) (lf 126456052433063)) (node (lf 1646665) (lf 8855337977568157040698) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 6124985639985762959368) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 3162467) (lf 8560280153176907939914) (lf 13624270987)) (node (lf 12953444497) (lf 1135006070465789992) (lf 12953444497) (lf 12953444497)) (node (lf 131955221397648) (lf 1135024762163740756) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528305913909) (lf 8707908112678497615880) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 927848738507571264) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 7084387488397454164012) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139035) (lf 828743701672427540) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 7748542315054057996300) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 864770298930003984) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311925) (lf 819754093865517108) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 1098983324787834936) (lf 1892455) (lf 1892455)) (node (lf 2105537) (lf 8707854076080038838292) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 8560181064089500958776) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 9298023790048298139676) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15638012101) (lf 8855365002464456196160) (lf 15638012101) (lf 15638012101)) (node (lf 16175194287) (lf 7231889363602151653384) (lf 16175194287) (lf 16175194287))) (node (node (lf 774698310208405636) (lf 3506545) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 900825483422728232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 860285394489851912) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 747674507984289804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 98966046916740) (lf 981902379597906006) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023607) (lf 9150485875051465343020) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 1062954525352886292) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245805) (lf 7231871355800711905300) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221207) (lf 1080943082922999824) (lf 221207) (lf 221207)) (node (lf 1581247) (lf 7896071253637961613364) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 1062957277017636932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 1062940778772791334) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 1062958370958917692) (lf 10134560903)) (node (lf 1053944579064422538) (lf 1080949679992766492) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241738821) (lf 9298276011418640646208) (lf 6241738821) (lf 6241738821)) (node (lf 16175194349) (lf 828737102253850632) (lf 16175194349) (lf 16175194349))) (node (node (lf 7600842263877932630150) (lf 3473789) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286643) (lf 1117005965339246632) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045589) (lf 1098983321566609416) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 7231925394598193938444) (lf 16577781975) (lf 16577781975))) (node (node (lf 466965) (lf 9297861653864642740240) (lf 466965) (lf 466965)) (node (lf 136902151184567) (lf 7084360467899201519662) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 882798991828877354) (lf 843877) (lf 843877)) (node (lf 1056831) (lf 9002812830075578630164) (lf 1056831) (lf 1056831))) (node (node (lf 270365) (lf 1134992876326158364) (lf 270365) (lf 270365)) (node (lf 581699) (lf 981883680853753908) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 1062960569982378058) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440925) (lf 1098971775351881770) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605864921497911300) (lf 3162451) (lf 8707773037675025088580) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 819750793317302312) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339913230) (lf 9150566955237920948296) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 7453367386077380771848) (lf 7986896979) (lf 7986896979))) (node (node (lf 10805715085) (lf 107215269134376) (lf 10805715085) (lf 10805715085)) (node (lf 16443154611) (lf 7379481350381815316524) (lf 16443154611) (lf 16443154611)) (node (lf 991319) (lf 909804095509356556) (lf 991319) (lf 991319)) (node (lf 141303956185273) (lf 891789696731414540) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111115) (lf 9150368766067990708240) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078634) (lf 8855337970971087274030) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315726437) (lf 1044940128856637490) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 7748515297854340235284) (lf 2105473) (lf 2105473))) (node (node (lf 15369412781) (lf 7379481341585722294300) (lf 15369412781) (lf 15369412781)) (node (lf 47834058006599) (lf 9298023804341949300790) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 1099008064269221996) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 882803388063383602) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 909828284765143096) (lf 1204359)) (node (lf 31338833174537) (lf 837755298235498524) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047028807) (lf 1116994970223018042) (lf 7047028807) (lf 7047028807)) (node (lf 9298240007368016167084) (lf 7231790284410349322248) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 8707854110164899299410) (lf 7453250302387237781643)) (node (lf 16174653585) (lf 100061195714600) (lf 16174653585) (lf 16174653585)) (node (lf 63228026183699) (lf 1117024657037197396) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434676557187077582389300) (lf 6272559594774731063308) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7748434236364146507923) (lf 1135014321366990912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 9150422824656682041388) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241098) (lf 882810540257738772) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9298289549712696230074) (lf 9002920912068589207564) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682645) (lf 9150449830861283524624) (lf 121506840682645) (lf 121506840682645)) (node (lf 33538661785629) (lf 9297978767246163886132) (lf 33538661785629) (lf 33538661785629)) (node (lf 7986798631) (lf 127556167467068) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 9003074038853966594068) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 9002956965054864048184) (lf 13221568645)) (node (lf 102816082665643) (lf 8043681221830785957916) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 981890277923520576) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 8117333079141820743688) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 1080969471201902632) (lf 133602945179827) (lf 133602945179827)) (node (lf 5704933397) (lf 882780298319224840) (lf 5704933397) (lf 5704933397)) (node (lf 1135041812513980596) (lf 8560036924712169029644) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 450583) (lf 1117012567442522202) (lf 450583) (lf 450583)) (node (lf 35737953542185) (lf 8855364991469339918380) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839492372788973043740) (lf 860285396503117862) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 7231889370199221420052) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86441664369572614215221262) (lf 9298275985030361579536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 909835982755938374) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391763) (lf 8707745999584586399782) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 1098993765584617532) (lf 13355835527)) (node (lf 59926403964941) (lf 9150666010240467468316) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241738765) (lf 9150512912042392404040) (lf 6241738765) (lf 6241738765)) (node (lf 16175177961) (lf 8117396129536604045320) (lf 16175177961) (lf 16175177961))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524299827) (lf 131948912214056) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839151127) (lf 747674510333100044) (lf 5839151127) (lf 5839151127)) (node (lf 66528440393833) (lf 8560090967907697573900) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450144256008) (lf 864770297587630096) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1116998273120780468) (lf 8043591159733843034158) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 106994141370981130044981282) (lf 1044928579018416170) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 7748461254658811691028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 532513) (lf 6862963500321660567580) (lf 532513) (lf 532513)) (node (lf 1630403) (lf 9150548929844295155764) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449416) (lf 1044950575089516626) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3359007) (lf 8560172049193664806954) (lf 3359007) (lf 3359007)))) (node (node (node (lf 109960827576454) (lf 3178841) (lf 9002956971651933814852) (lf 109960827576454)) (node (lf 11142328850567594852366) (lf 95663149137960) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040714439) (lf 9298276015816687157320) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 8707745983091911983112) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 837765192699297838) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 7379508371979579588652) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549304248285167688) (lf 990868890211549196) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 1121531563521933496) (lf 1062926485121630220) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537051025421) (lf 810727103401459728) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026805) (lf 9150512897748741242926) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 105015708975160) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 9002893894868871446548) (lf 8658034801) (lf 8658034801))) (node (node (lf 15302230148) (lf 7084360458003596869660) (lf 15302230148) (lf 15302230148)) (node (lf 98531217785703672605851654) (lf 1080963973643927606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930667) (lf 6272523563778688778248) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309867) (lf 7305793456577180106802) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 8707746006181656166450) (lf 286725)) (node (lf 88859811084653856798556166) (lf 8043591149838238384156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 864793388674187322) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389533805) (lf 7305541231908302716936) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885902347) (lf 3391835) (lf 9003056050843736145988) (lf 2885902347)) (node (lf 11745419407) (lf 864790088797028392) (lf 11745419407) (lf 11745419407)) (node (lf 16174932169) (lf 1135020364117213262) (lf 16174932169) (lf 16174932169)) (node (lf 16577880243) (lf 8560199052099731406856) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 1116991671687995444) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508519) (lf 9150395803058917769260) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961242) (lf 1098983321835044876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 8117450174931155845132) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 819734302656217104) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 1135002771931168814) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908965) (lf 909828286174543928) (lf 1908965) (lf 1908965)) (node (lf 2105597) (lf 8117477200926966628372) (lf 2105597) (lf 2105597)))) (node (node (node (lf 873778601320824964) (lf 3440955) (lf 7305793459875714990136) (lf 873778601320824964)) (node (lf 1333122668064743462) (lf 7379562406379015110684) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 8559955857719852957704) (lf 1957999) (lf 1957999))) (node (node (lf 3020136461) (lf 3178861) (lf 3020136461) (lf 3020136461)) (node (lf 131954281660560) (lf 900822184887795752) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020456222074355730) (lf 107764958093380) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 7453151215494289850380) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46732801187861) (lf 963883583041880142) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8855301941074556616748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 945860935041040404) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 9003001976861882023948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990879889489084564) (lf 8043681215233716191248) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 95509714830349899919687724) (lf 7896044232040197341236) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15638257831) (lf 909834889686761540) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 7231925408891845099558) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 909834881834975292) (lf 13221666949)) (node (lf 129204227498123) (lf 7896134290838605381660) (lf 129204227498123) (lf 129204227498123)) (node (lf 120410416439435) (lf 9150548936441364922432) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 7231925392399170682888) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 3449251) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 963880277192015912) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852499029) (lf 909801897895477256) (lf 7852499029) (lf 7852499029)) (node (lf 113038991888536552793096246) (lf 7231889365801174908940) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14429642899) (lf 6641530507245635469328) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 1116987273641623596) (lf 8120639541) (lf 8120639541)) (node (lf 138553297944732) (lf 990883183862710310) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606910172) (lf 9002776801278559600660) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269911) (lf 864776894657396764) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 8855337974269622157364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751456828358694338600) (lf 1062958370959122502) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326229) (lf 8707664936990316838954) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3490125) (lf 7453376426261984362564) (lf 1122313)) (node (lf 15906218155) (lf 837764092583575592) (lf 15906218155) (lf 15906218155)) (node (lf 7315628045) (lf 1117002666804412488) (lf 7315628045) (lf 7315628045)) (node (lf 17248952553) (lf 909801896486076424) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 107212048072720) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299797) (lf 1080983764853276712) (lf 64325524299797) (lf 64325524299797)) (node (lf 135254360342726) (lf 860288693293219852) (lf 135254360342726) (lf 135254360342726)) (node (lf 113643749955258445950943288) (lf 7453313345080875483148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 1134986279256391696) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 9297996778346138517550) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 882810542271004722) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 909808493555843092) (lf 2056439) (lf 2056439))) (node (node (lf 12953329809) (lf 7895981168451274506268) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115941660810297348) (lf 7084387493895012302902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 1044956072647655516) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 8707773023381373927466) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3506479) (lf 9002920932959310135346) (lf 286739)) (node (lf 127005338427527) (lf 6863008536317934354460) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486430125394151096454) (lf 9298023806540972556346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 8559919828922833928200) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 3293533) (lf 8707908146763358076998) (lf 11476770955)) (node (lf 12953444525) (lf 981883680853491752) (lf 12953444525) (lf 12953444525)) (node (lf 1974473) (lf 981902372551442516) (lf 1974473) (lf 1974473)) (node (lf 2007157) (lf 9002956938666584981512) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 878307492936286266) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 7896026213243641315372) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 765693306889125908) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 7453376395475658784780) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 9297996761853464100880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 7084369478396991160372) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 1044940129259290680) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 8117513229723985657876) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3326269) (lf 8560172056890246201400) (lf 4630585349)) (node (lf 32438747504683) (lf 8043645193033766928412) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638012103) (lf 9298059838636526469184) (lf 15638012103) (lf 15638012103)) (node (lf 16175194347) (lf 7231871349203642138632) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049477) (lf 3441009) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439284424723) (lf 1080966172666970152) (lf 32439284424723) (lf 32439284424723)) (node (lf 981902380672499858) (lf 666607518017028104) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028021) (lf 9002677717688710758412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810733704834072708) (lf 131954482479188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 7896107278036934131756) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 1044940126843371540) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419772) (lf 6272640663966070390804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270363) (lf 927820693713305616) (lf 270363) (lf 270363)) (node (lf 516155) (lf 7379562419573154644020) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 990899676537126980) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 8707691956389057855526) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 1062957271447273532) (lf 4764803079)) (node (lf 1053944579064430763) (lf 9298086840443081441308) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053955576127045770) (lf 9298140903429819285568) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723048) (lf 8560090965708674318344) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376486105234) (lf 1135017065582231592) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 7852433429) (lf 1044909887320743944) (lf 7852433429) (lf 7852433429)) (node (lf 16712130743) (lf 9002776796880513089548) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 7600761199080276983824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639529) (lf 9150666019036560490540) (lf 8120639529) (lf 8120639529)) (node (lf 2105565) (lf 860285396771553322) (lf 2105565) (lf 2105565)) (node (lf 1056887) (lf 7453286327881157722132) (lf 1056887) (lf 1056887))) (node (node (lf 1564823) (lf 981870486713860124) (lf 1564823) (lf 1564823)) (node (lf 17248559289) (lf 8855364995867386429492) (lf 17248559289) (lf 17248559289)) (node (lf 136904835899593) (lf 1044946177043005514) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490073) (lf 8707691958588081111082) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899086345) (lf 3457359) (lf 7748542345840383574084) (lf 4899086345)) (node (lf 1941677) (lf 1080958476085461032) (lf 1941677) (lf 1941677)) (node (lf 1695823) (lf 9150548940839411433544) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 1062924286098374664) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940489) (lf 107212853379100) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 1135039055815114792) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 882810539720867852) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956283625) (lf 8707691942095406694412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 8855211853688846254096) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 9150449847353957941294) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 909824987639660594) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 1098959680723976212) (lf 2023615) (lf 2023615))) (node (node (lf 352291) (lf 9297933718055750565916) (lf 352291) (lf 352291)) (node (lf 1026930679425286276) (lf 864791189650931766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 1062977068226936936) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 7231952437086679138354) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 9003074055346641010738) (lf 1204357)) (node (lf 126455515504774) (lf 9297978754052024352796) (lf 126455515504774) (lf 126455515504774)) (node (lf 4899528773) (lf 9150485882748046737466) (lf 4899528773) (lf 4899528773)) (node (lf 139104396091565) (lf 6272559592575707807752) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476885643) (lf 3195235) (lf 8707854105766852788298) (lf 11476885643)) (node (lf 16174817455) (lf 837769590141796392) (lf 16174817455) (lf 16174817455)) (node (lf 1728595) (lf 1080983764853276756) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 9003056017858387312648) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013756563) (lf 107215269298240) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 7379535393577343860780) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 81368088805396) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 8117477196528920117260) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 7896071233846752313360) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 7896026217641687826484) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449944167) (lf 107764957872188) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 9003001981259928535060) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 8117477220718175928376) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 7600959364060951412764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 9150512907644345892928) (lf 13490495625) (lf 13490495625)) (node (lf 16040943823) (lf 7305676339897124077576) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523466) (lf 3539313) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 92487031319405306755432466) (lf 927847081589604392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241820755) (lf 860288693024784392) (lf 6241820755) (lf 6241820755)) (node (lf 9298276040563618513076) (lf 7231871351402665394188) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 810733704834072708) (lf 1080981571400237142) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655849) (lf 9298059827641410191404) (lf 3825655849) (lf 3825655849)) (node (lf 6241820701) (lf 1062930883168428052) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 8707610881700160389140) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 1116971880478834704) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 8043645206227906461748) (lf 1564859) (lf 1564859)) (node (lf 62129454243881) (lf 1062957271447494724) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457297) (lf 1098969576328626214) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 1098987168514752572) (lf 11208302727)) (node (lf 1417261) (lf 1116978477548601372) (lf 1417261) (lf 1417261)) (node (lf 7315480645) (lf 927851480038883400) (lf 7315480645) (lf 7315480645)) (node (lf 16175194345) (lf 7231952413996934955016) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 1135020364117164072) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 860268902083624972) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 7305712370893166362636) (lf 16577781943) (lf 16577781943))) (node (node (lf 270345) (lf 774698303698042896) (lf 270345) (lf 270345)) (node (lf 136902151184565) (lf 7379508373079091216430) (lf 136902151184565) (lf 136902151184565)) (node (lf 942181) (lf 891806191083634730) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 828743699323617300) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 6420241642551826022428) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 1080962874132299828) (lf 614467) (lf 614467)) (node (lf 1080992019110461640) (lf 1098989372571549770) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473693) (lf 7305793452179133595690) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79174032212100) (lf 3195219) (lf 9002920942854914785348) (lf 79174032212100)) (node (lf 25841409253391) (lf 837765192095219752) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893198023) (lf 9298140907827865796680) (lf 13893198023) (lf 13893198023)) (node (lf 7986896947) (lf 7748515291257270468616) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187981) (lf 109955995164712) (lf 1187981) (lf 1187981)) (node (lf 134702322573461) (lf 783720898799976492) (lf 134702322573461) (lf 134702322573461)) (node (lf 696393) (lf 909832137485139980) (lf 696393) (lf 696393)) (node (lf 1153058410315284712) (lf 909804095509331980) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698373275) (lf 7084360451406527102992) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998078618) (lf 9150485876150976970798) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 1062954527366152242) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 8117450179329202356244) (lf 8658067577) (lf 8658067577))) (node (node (lf 15369347205) (lf 783712102706954268) (lf 15369347205) (lf 15369347205)) (node (lf 56630687899719) (lf 8855337975369133785142) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772246187) (lf 1099008059235991647) (lf 15772246187) (lf 15772246187)) (node (lf 3195179) (lf 1044932977064640562) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 945857082320977976) (lf 1597575)) (node (lf 57728185999399) (lf 7896044218846057807900) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528713) (lf 1135009369000935482) (lf 4899528713) (lf 4899528713)) (node (lf 1080994218402152620) (lf 7305577260705321746440) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1155085) (lf 3342691) (lf 9003002015344788996178) (lf 1155085)) (node (lf 105564794618000) (lf 1080963973643681832) (lf 105564794618000) (lf 105564794618000)) (node (lf 102158438020456222141603906) (lf 1135039055815114836) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582258228) (lf 6567707499954620760076) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1220629) (lf 109964249694280) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 7379562415175108132908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 882786897200971796) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2072701) (lf 8117513225325939146764) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 9298023783451228373008) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 7084387492795500675124) (lf 68723570810925) (lf 68723570810925)) (node (lf 6912794663) (lf 129755190755388) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 765703200144965670) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 8707854095871248138296) (lf 10000375941)) (node (lf 96218878664843) (lf 8855337961075482624028) (lf 96218878664843) (lf 96218878664843)) (node (lf 6107553867) (lf 1080969471202066496) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 8560054936911655288840) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 3309941) (lf 1140973575) (lf 1140973575)) (node (lf 102816485367955) (lf 1116998268757737512) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158341) (lf 882810539452432392) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748852) (lf 8707610877302113878028) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 712727) (lf 1117024662070427760) (lf 712727) (lf 712727)) (node (lf 4362543157) (lf 9150512896649229615148) (lf 4362543157) (lf 4362543157)) (node (lf 16980353243) (lf 860288695038050342) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 7453250299084138692628) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 774704900767809564) (lf 1319067) (lf 1319067)) (node (lf 35738222010401) (lf 7600959377255090946100) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129453998121) (lf 945864779774967878) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178773) (lf 8707908129171172032550) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 1062970465587003452) (lf 11208417415)) (node (lf 59927477723149) (lf 9298239962830412316700) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315480589) (lf 9298086864632337252424) (lf 7315480589) (lf 7315480589)) (node (lf 16175177961) (lf 8560117987306438590472) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 3473791) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 136347495596072) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 860280996711710732) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131113) (lf 8707664920497642422284) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269787) (lf 79170474672144) (lf 1269787) (lf 1269787)) (node (lf 136351858475188) (lf 9150395804158429397038) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892581) (lf 1062954526829281322) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 8707691946493453205524) (lf 2105595) (lf 2105595))) (node (node (lf 4362346513) (lf 7084324429206577840156) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 9150566944242804670516) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1044950569250971730) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 8707746001783609655338) (lf 3408159) (lf 3408159)))) (node (node (node (lf 109960827576452) (lf 3211609) (lf 8560280149878373056580) (lf 109960827576452)) (node (lf 11142328850567594819598) (lf 1080959575597105192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893165199) (lf 963883575726997582) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 9002893888271801679880) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 878307492130979886) (lf 3422724115) (lf 3422724115)) (node (lf 16443154581) (lf 7600869300864496861228) (lf 16443154581) (lf 16443154581)) (node (lf 1794139) (lf 1044940126306500620) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 1098955282677465100) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537319477261) (lf 7896017190651223769104) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026797) (lf 963865983540953134) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 882810542673657912) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 8560181044298291658772) (lf 8658034753) (lf 8658034753))) (node (node (lf 15302295684) (lf 7379508363183486566428) (lf 15302295684) (lf 15302295684)) (node (lf 98531217821732469624815622) (lf 1116992771199762486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194667) (lf 6567671468958578475016) (lf 7584194667) (lf 7584194667)) (node (lf 3326251) (lf 7453367409167124955186) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 9002893911361545863218) (lf 548869)) (node (lf 88859811120682653817520134) (lf 8855247889082935050268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 7896071256936496496698) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 7453115184498247565320) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3473755) (lf 9003074065242245660740) (lf 5033517067)) (node (lf 16040452263) (lf 900818886352863272) (lf 16040452263) (lf 16040452263)) (node (lf 13893181585) (lf 8043744299713359953998) (lf 13893181585) (lf 13893181585)) (node (lf 16846315731) (lf 8707773004689676255240) (lf 16846315731) (lf 16846315731))) (node (node (lf 82814444134824463330082835) (lf 1116999922052169780) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93694038668630720082395158) (lf 7084369473998944649260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 1098955282677751820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 8560172032700990390284) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 7084387473004291375120) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 9150666020136072118318) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 945860937456959544) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 8560199058696801173524) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1089541) (lf 3506491) (lf 7453367412465659838520) (lf 1089541)) (node (lf 10920940896786378440712) (lf 7600923335263932383260) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7047028745) (lf 8043681241621995257920) (lf 7047028745) (lf 7047028745)) (node (lf 7584211023) (lf 8707529810309797806088) (lf 7584211023) (lf 7584211023))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131954281644176) (lf 927843783054671912) (lf 131954281644176) (lf 131954281644176)) (node (lf 133605361377491) (lf 860264503768612872) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 7748299120674179547148) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83418980840616371454885892) (lf 1117005970372755534) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 9150449846254446313516) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 945837291984273428) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366077) (lf 8707908114877520871436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990879889489084556) (lf 8855337954478412857360) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 95509714816837451367415836) (lf 8855274923874838855732) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911047) (lf 909834883244310596) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 8707664934791293583398) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3342661) (lf 945863679390810172) (lf 1613957)) (node (lf 102816082649227) (lf 8043708243428550230044) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314768011) (lf 9298122889031309770816) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242088) (lf 7453286321284087955464) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3473785) (lf 11745239183) (lf 11745239183)) (node (lf 837769598330101906) (lf 981894675969933352) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 6241820693) (lf 945830694914506760) (lf 6241820693) (lf 6241820693)) (node (lf 16712130803) (lf 7453250294686092181516) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 6862891436130552741904) (lf 12282159239) (lf 12282159239)) (node (lf 4362543145) (lf 1135001672419541036) (lf 4362543145) (lf 4362543145)) (node (lf 778331) (lf 1044940128051331110) (lf 778331) (lf 778331)) (node (lf 1139548161054703836) (lf 6789203541226405904404) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269903) (lf 900805692213231644) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 9150485879449511854132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803303) (lf 1098987173548294214) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375385) (lf 9002812842170206535722) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541129293831) (lf 3539277) (lf 8560181070686570725444) (lf 22541129293831)) (node (lf 11611234445) (lf 864785690750451752) (lf 11611234445) (lf 11611234445)) (node (lf 1495254456089526340) (lf 1135017065582329928) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1974505) (lf 945830694041911304) (lf 1974505) (lf 1974505))) (node (node (lf 9731956877) (lf 963877532305375248) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1117012562409111592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211594469526) (lf 828739303625916428) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905775554793) (lf 7748461250260765179916) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 7084324422609508073488) (lf 10537361555) (lf 10537361555)) (node (lf 33539064422427) (lf 7379562416274619760686) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 882803389875388466) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 990873288056471572) (lf 2056431) (lf 2056431))) (node (node (lf 1319057) (lf 8043555121041219354652) (lf 1319057) (lf 1319057)) (node (lf 125357748953282) (lf 837769591886659638) (lf 125357748953282) (lf 125357748953282)) (node (lf 16846266603) (lf 1044956066809110620) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 8707908131370195288106) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 8707809056576439468082) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 7084369465202851627036) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466154191170060422) (lf 900822185693216826) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824881924623630630956) (lf 8707493781512778776584) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 3318163) (lf 9003056051943247773766) (lf 13624254603)) (node (lf 11745468561) (lf 1080962874132037672) (lf 11745468561) (lf 11745468561)) (node (lf 1646737) (lf 1080981565829988436) (lf 1646737) (lf 1646737)) (node (lf 68727597867093) (lf 8707854069482969071624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 107214866645050) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 8855256905078282829868) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 860285395295158292) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 8560181039900245147660) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663780156267462668) (lf 7379562399781945344016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221977645) (lf 7379517383576880857140) (lf 35738221977645) (lf 35738221977645)) (node (lf 2007269) (lf 1062954527768805432) (lf 2007269) (lf 2007269)) (node (lf 2105585) (lf 8707809040083765051412) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 8707746009480191049784) (lf 1409392645)) (node (lf 32438747488267) (lf 8855301932278463594524) (lf 32438747488267) (lf 32438747488267)) (node (lf 13490512009) (lf 927847081992372288) (lf 13490512009) (lf 13490512009)) (node (lf 16175194343) (lf 8707610875103090622472) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 92484965266054652776169490) (lf 1116994970222805032) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089988771729391762) (lf 747672311309844488) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641205941) (lf 6272640659568023879692) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85771907383428) (lf 136352529055828) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558569) (lf 8043681230626878980140) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869853) (lf 1044916484390510612) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 6567788569145960087572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 7896134284241535614992) (lf 270351) (lf 270351)) (node (lf 516151) (lf 7600923348458071916596) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1044942878508122180) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 882796790993616934) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 1098986069003108412) (lf 4765048839)) (node (lf 1053937981860438154) (lf 963856087936303132) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053962173196812426) (lf 9150666030031676768320) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200706664) (lf 8707664918298619166728) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892706439) (lf 3391869) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322962) (lf 113255335444520) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045637) (lf 1062954524547579912) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 6789203536828359393292) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825377289) (lf 702640712344371216) (lf 3825377289) (lf 3825377289)) (node (lf 106115288719541) (lf 9298239971626505338924) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810593) (lf 860288695306485802) (lf 1810593) (lf 1810593)) (node (lf 1056879) (lf 8560090972305744085012) (lf 1056879) (lf 1056879))) (node (node (lf 1564815) (lf 1080949679992406044) (lf 1564815) (lf 1564815)) (node (lf 1153027620231119008) (lf 9150512901047276126260) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803273) (lf 1044946171204460618) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375389) (lf 882798990016872490) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926016521) (lf 3490127) (lf 8117477227315245695044) (lf 40134926016521)) (node (lf 15906218125) (lf 1116987273641295912) (lf 15906218125) (lf 15906218125)) (node (lf 12322848423038629232654) (lf 9298122893429356281928) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 1098953083654209544) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 963877533110681628) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 1135043453861691432) (lf 134702591025331) (lf 134702591025331)) (node (lf 712789) (lf 882782499154460684) (lf 712789) (lf 712789)) (node (lf 141303956283577) (lf 9002839847275296391180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 7379481334988652527632) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 7600959373956556062766) (lf 138001260109979) (lf 138001260109979)) (node (lf 1089999768121016514) (lf 945860937054306354) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1958079) (lf 7305793440084505690132) (lf 1958079) (lf 1958079))) (node (node (lf 417827) (lf 6641611578635998052380) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 8855301946572114755638) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 1062977062656868447) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 8707691962986127622194) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 882806686598266936) (lf 1597573)) (node (lf 126456052375686) (lf 7084387479601361141788) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259987013) (lf 9298059835337991585850) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590573) (lf 6567707497755597504520) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624369291) (lf 3228003) (lf 8707908148962381332554) (lf 13624369291)) (node (lf 12953428113) (lf 864791188308672552) (lf 12953428113) (lf 12953428113)) (node (lf 50033618231379) (lf 1117012562409111636) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 9003074032256896827400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 981891934036115520) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 837764094328520748) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 105013293056020) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 8560199054298754662412) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230797) (lf 8043645186436697161744) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 8043600170231632674868) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 107758515421244) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 8707908119275567382548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 8707773031077955321912) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 900805693018800156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15638012041) (lf 9298086860234290741312) (lf 15638012041) (lf 15638012041)) (node (lf 16040943791) (lf 7453250292487068925960) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907278172292) (lf 3178869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619602099) (lf 105558753935400) (lf 102816619602099) (lf 102816619602099)) (node (lf 5704933445) (lf 828737104602660872) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982863540) (lf 7453232280287582666764) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 98966516703364) (lf 1117010368419266646) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524279136297) (lf 927836086876094508) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556701) (lf 1098983322371915796) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 6567806583544469602324) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778267) (lf 1134986279256752144) (lf 778267) (lf 778267)) (node (lf 1564855) (lf 8855301945472603127860) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 1098986074036666436) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490065) (lf 7453367402570055188518) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 1062960569982206012) (lf 13355786375)) (node (lf 33538124898317) (lf 1134992876326518812) (lf 33538124898317) (lf 33538124898317)) (node (lf 5033730061) (lf 7896134315027861192776) (lf 5033730061) (lf 5033730061)) (node (lf 16175194345) (lf 7305739390291907379208) (lf 16175194345) (lf 16175194345))) (node (node (lf 9346855575561) (lf 3539325) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 117653516222504) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 666609717040283660) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7453286323483111211020) (lf 16577650871) (lf 16577650871))) (node (node (lf 466977) (lf 810727101253877776) (lf 466977) (lf 466977)) (node (lf 105565532897460) (lf 7600869301964008489006) (lf 105565532897460) (lf 105565532897460)) (node (lf 942183) (lf 909820589593149482) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 7231952420594004721684) (lf 1007711) (lf 1007711))) (node (node (lf 4362346525) (lf 6641602571436743295004) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 1116991671688134708) (lf 680003) (lf 680003)) (node (lf 1117020816129425608) (lf 1098989367538212938) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490077) (lf 7453367404769078444074) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900799099506311300) (lf 3227987) (lf 8117513256112264724548) (lf 900799099506311300)) (node (lf 61026049810471) (lf 864786790262095912) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714443) (lf 9150666034429723279432) (lf 16040714443) (lf 16040714443)) (node (lf 8255332403) (lf 8117450172732132589576) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715081) (lf 107213927120940) (lf 10805715081) (lf 10805715081)) (node (lf 12416622741) (lf 6862999537914772619308) (lf 12416622741) (lf 12416622741)) (node (lf 991317) (lf 909804096918732812) (lf 991317) (lf 991317)) (node (lf 9445854497302812360888) (lf 990868890009960460) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618171440365453450) (lf 7379508356586416799760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998013082) (lf 9298059828740921819182) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258181) (lf 1062947375842844722) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 8560172037099036901396) (lf 8658067569) (lf 8658067569))) (node (node (lf 12081004676) (lf 6715425576528734748700) (lf 12081004676) (lf 12081004676)) (node (lf 98531217821735768226848834) (lf 9150485880549023481910) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224444023324234301610) (lf 5460866824533992112136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244331) (lf 1062947375842558002) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1044936275599523896) (lf 1204363)) (node (lf 57727112241161) (lf 8855274910680699322396) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 9298276008120105762874) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399415980) (lf 7453151213295266594824) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 24740957921293) (lf 3178857) (lf 9003074072938827055186) (lf 24740957921293)) (node (lf 131954281660588) (lf 1116992771199516712) (lf 131954281660588) (lf 131954281660588)) (node (lf 102157552558725185994768402) (lf 1135043453861691476) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434528969722038816768052) (lf 6789068428839538032652) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3557007381) (lf 963880284506996808) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 864785692092792876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241050) (lf 891794096455729172) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727732084845) (lf 9002956940865608237068) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572181645) (lf 7600959357463881646096) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 7379535397975390371892) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 134153237332028) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 8560054953404329705510) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155205) (lf 3178821) (lf 8707908139066776682552) (lf 1155205)) (node (lf 129204361732267) (lf 9150485866255372320796) (lf 129204361732267) (lf 129204361732267)) (node (lf 7181393995) (lf 1116998268757901376) (lf 7181393995) (lf 7181393995)) (node (lf 8855513644349823500462) (lf 8707628889501600137224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3342709) (lf 3154255887) (lf 3154255887)) (node (lf 133603213615283) (lf 1135012667535654952) (lf 133603213615283) (lf 133603213615283)) (node (lf 46734814781461) (lf 882780300131205128) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 6567806579146423091212) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 1135043458626453624) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023605) (lf 963864884029325356) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 105014501015590) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 8117333085738890510356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 810733698323644444) (lf 1319063) (lf 1319063)) (node (lf 70922862567481) (lf 900818887158333492) (lf 70922862567481) (lf 70922862567481)) (node (lf 66527500509225) (lf 990900776048754758) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227925) (lf 9003074048749571244070) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 1062977062656868412) (lf 13355901063)) (node (lf 1351139265865949196) (lf 9298275991627431346204) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 7315628101) (lf 963880277192114248) (lf 7315628101) (lf 7315628101)) (node (lf 17248952557) (lf 8707691939896383438856) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784716) (lf 3506559) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538930286613) (lf 138546787287080) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 765688908842614796) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 9002812825677532119052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 981863889644093456) (lf 3959660571) (lf 3959660571)) (node (lf 136352328261814) (lf 6863008546213539004462) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925349) (lf 1098983323848310826) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 9002839851673342902292) (lf 2105591) (lf 2105591))) (node (node (lf 10805813393) (lf 7379472334386467536924) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 9150666023434607001652) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1062964973599031378) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 9002893906963499352106) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138699) (lf 3277145) (lf 8707854102468317904964) (lf 1138699)) (node (lf 11745452199) (lf 1116988373152940072) (lf 11745452199) (lf 11745452199)) (node (lf 16040714383) (lf 981897974504915022) (lf 16040714383) (lf 16040714383)) (node (lf 16443662547) (lf 8560181037701221892104) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 107214061338670) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 810742496564248620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033349713947) (lf 1044912086343999500) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410180968632) (lf 7305793435686459179020) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 33537050976269) (lf 8855247882485865283600) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 981880382318870574) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906709733) (lf 882806688410271800) (lf 15906709733) (lf 15906709733)) (node (lf 8657969217) (lf 8707754996888236507156) (lf 8657969217) (lf 8657969217))) (node (node (lf 125356406571140) (lf 7600869292068403839004) (lf 125356406571140) (lf 125356406571140)) (node (lf 98531217821735768159698950) (lf 1135007169977679926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389501035) (lf 6789032397843495747592) (lf 8389501035) (lf 8389501035)) (node (lf 3375405) (lf 7748515314347014651954) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p33914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32401243e587a20f928ffc0170ac607ea8fec4b9099a13247b951fba3f60d1c1988a98a3f72fac19a8ab2895f0f7c25751f9807247242ae81faa3ef169486e8011042d47d60eb837f02be062a8f9c57f0bad1f6641e87d8a3e31c3c1b951ef84920dca1f6c03b07d947b62d285d68c5b18bc316856ea3d70d341a58339152d47a605581a8a3c7478c61e51e79cd638340bf8e24a3c7310c24b8c489c47478c7118183030a37da711ce2302fe382a8f2c5a50ba5478e70c8e01030239a28f0c58b04da07ea78dc45508c63c6a8c8c5912321477e7bd84bb20f512be34584aea3bb470c5188a2106fa27aa8edc16901520682257c119095d476656e806b1369475e03589a8a3ab10e423a8410a387470c593837f163509c601f827103f50dd61da8374a3a700e402a807497e31784040855b046a22743fec82f0ff92a7e5f8834706622a7a5f8cabd066a2fc28e8c04707dd473e08784b0803b005c00e8074a39b00dc09791cb803601d2123c2cf004a091c0b88376a393015410b51c78b5a16a43b851c584760dca159c1ef0565470e1c48395181547061ef810f095d46fe3878374a2631e0c89843cf8f0e0f3a8dec3df095d46ee2c581fb0c2615ba3d2c8a3111e1e92878c5a50425201e8788806a37302fc13e4377876a0dda8dbc3b50e1e0dda8dac16b034d46ce2fa809904a146c62bb85c4a35f07b40408230a35b18ec31b856ea35707b40408236a34f05640a88e9e9e2b2f7c5ee918117c53c1678a91a71e0a115479151a79e2a469c2298f08a35310942bb83e4a34f116478a445188ee114278acf191e2a117c78050b9a172469c5c6834b1731469e1988339177104b6021812ca34b1d943ae86fca347116c22b907ea3430ed433e868106e5467e0f68087046d21164478844a33b164402381fca337163c35a47c3911e1f0a8ccc6650cae1dc28cbc03f03ed465601f81fea327211c3e2c82f0f89464602381faa31f117c2308e0ea31b15942b3871aa317157c2b0871aa17b16bc85e51898ed21d9c3b2820b064a072c145518787661e4c0f483cea30b1e1c3a251838c520ec405f827aa3031ddc38186050a5a1cc4325917f919e2344455517d8c52181c325517b8ef20f123a4c0ab01521d2402c8024a2f30bf48b6423383da19c41b282b1102608ca8bbc26b1de145d640887bca2e702e43c087708de71bac3798770a2e319c426680fd0d4243ac15a4811919620428b7c2f722db010c0fe516b8ade1a9430c4309875e0c228b4c3db00b60344208516780c20a1c10a5165861a42f2161c02521860b0c19051638b0a45861339138a2bf023c225515d82da05a4225515b91b6201a3e8c8d10fa144d63609134a2b319348abd0f110d102e638587090add02d605a801301714556047844ca2a717c422487110add45461d983cea29f160437885d2a29b1404282845d229706d406f51498e1a15043a2514782c2141a8a2c6290c99450e314820304f94506047844ea27f15fc2f4861ca27b161489dc26b227300fc0fd51378f1a1c243528740a26b0ebc101862904fa06e418551338e0e05941b451318c5a1dc2897c3b50e321dc21f5c04507d506ae3458119059506a60d481bd035544b616e84d501fa049a895c59d009e0ff2894c03501de02c2893c0f501651bfe38787708df71bfc3af86faa24b1e5c41f51238072448607c8074a23f03bc03a511d8c820a8288dc7270d41446607c8492a22300d4888479d8f3a22ec35051178dae052c190511581f201e2889c019002601e2888c0ef00ed443e26080ff024d443636b814b09d11f0645387c0a2171b9c3768770a21301041f551078e1a147a09bc58503f104c609b8015026101f604680ae80f701f4008807aa1ff0f7487f51058626440e02e8216a20343e409650ff8bea026422650fd9eda0be47aa50d584d6435287dc71706e543e6085810903a143ae40888cb116d1f9e87587e6a1ef162c0fd50a98c7a12023a4c193033202a40e8810921511d1e3a3875d0e9142a605880250326066485450f580be009285ac2f521691fbe44f85c48f471e8c3f750f38fda21464478850a1e3236c45448579196215a424c58f03f91e5e3cb8848a1c304340994005800a000c16d90e0a1df0f642c883eea1db2124875c8cb113d218e45888628fe7232c3f950e990962162873c5e10bbe3f5a43cc79d10f122862cb83fa8f371e6c45050e5821e04ba871c01f025d43861b28671056920563ce881490971e6c42543e987b20fa286fc2f703ed43762c281faa1b70f641f650d9885a175286bc3d907dd43561368f08a1a709b477d50d18eee1932866c5832199433e2c285910b16420a866c3d908660faa865c3d90b1a0fba864c6670ba9431e46587e69027204c3fbc8c10fed43162cc85c48f6b22c43da4623828a0524012461f8c46157c30f50c3828e050c01250c1817e038285fc60d014611a285ec061042d0f1e1d583c6a1770bb435ec10d05951ade35e85610d6d42e61a2833d065a2fc285bc4b5098640a285ac10d21671a041655035837e07140d35027a04e40ac22b9034a04f116c2309026a16305a40b6844ea06f42c481b8463204d42c622e8457205d41162319044a15f42bc77d846120b942be231845f1ded42b63b1875d02d60dd2855c059215301740e850a780820fba852c03d02693e3625b84c31f19) (ReplayFast.packedGroup 6 0x260450480a1160a02d430f83a11df54afe05f862922f94af60af837f031949e61cc9278a57702fc06f52b98ed60a2a95bc5eb04991b16362855aa56b1de4959c3c70e624ac64538832a55f21a4956c471087610f45ee870d24e94aae0ee80a325214956247848b178e49545e752a980da0382946c70f25194a9e02083e8a51b11c421d843d17ba14f494652a58f921eca951c1b525214a868ad87aea53f1c1c21e8506a53b430c191529b818611ca94cc7190a454a5e100830aa4bf189c92f5295817e4a42949c03d01614a461e3926301bd48b694888330eaa48b2948d269251f494432548d98c0a1ddc29c81610e0610f439888d90a0d4a360ba8520a5171f443ee52898e621f663ec88d6a50f063491ad23501bd4a160378bc6a50705942835281868e08a293fc055042949f62d28214a4f716241f352798ef20f1a93bc58b03f149d60b68520a4e7189c23852718b5e103a937c1610a6249b6381850691b320bc46a436b8e0a2364314822d1152456c411836b04f549ae0ba87190a41193e090818a8c93193c3a78648a4d3075c933c77f078d49963aa864aa4c71edc41c5261807207f292fc0c108e149763da80e0a4b722bc3265259811e02da92bc70d0a41495631383f308e5494e0ea853d17ba02840b0818d0faa1ed49158bc700de038a915c4832456037a928c83b1169493e29a8bd6a49b0294304825ea49700e48ef436b836a0daa924d1b900f1491e05080e2a48b12442458bdf179e490e2de92418c4e193291fd17101c148f643487aea47703e403d51458b7a451291cc62b04f948de07091710c9948d63da87d4a46721e442152318e061412917d17f0e6148b64538730a45703045e75219887a14028f7c7fd0fc547ae02191df8b0a07f28eac16d17b94716035809f01c546e6028805303a146a63cf87e0900b201446b51a38afe174a8a5d14b031922660dd8898a2fb037c8bdc64b22e31ee445a516b803201d28a9c57d2421453638188a0a28f03040705135807207da898c1190d160b32896c011003604d2860c54722991d2601e874897e30f748ea4a9f83da2fc2228c3dd08a10b0e1db82c291c3161c8b548df83de45c2119c2db0465237619b913491b747f48ef48d98eee45f2468c3b52431233e1dc91ee919b11748d148cb805a46a2462c70b22610fbe1ee83ee91870ec48dc48c18772471245dd1eb153d22c61d5917a9143151c8a3489187a62282447c3dd22a52226019912c855f07bc15743c987560f2213dc3b104f508de0f68236847307b411c423583da08d2220c3d5088120f60ee90c087ef0f4c1fb43fd87a60ff2185c3af0615081e0f58206840b07ac102427d876209f213cc3b104f10c1e1d78306846307b411842b583de0ad2158c1ef05610f161d583c487870eac1e143c187560f02250c3d709410fe61e983f887f70f4c1fd43ff87a60ffa24ec3d7093912961eb84a4893f0f5c24f45038a8e140a283c5470a0d11c62a584708a03151c28047db907a1f6a41dc83d1075203e41e880e900b20f440247b9907a1ee20ddc89103751f5e44887d690cb2244432486f912221ba417c89111111ede44887b68f9b22443e6400f905e003a416c82f10591eb641787ac8f4f20bc3d34819905e20623cfc88f0f3d2236447888c9103223c44048af916222ba436c8b110d9202e458880a9037231440d4855918a2152083c8d1020d229e46888ce910b2344442486191a2218244bc8db112d1e8646d87a09107236c441486991b621a2411c8db1045207646d881c8d8b229c362489d914e22ea43fc8a710fd20ae453882a90b7230442d47ab91821eaa43ec8cd10f91f9646587e48f2b232c3ca4873919621ca3adc8dd0eb5226e470875a9133237c3ad489791b21d6a362c8c30d89156e44c855a912b225c2ad4893912a156a3f2c8930ab51f8e44e855a8fc3226c2ad41bb8fc606ea3efc7e103751f6e3f281ba8f771f7c0dd47a18fb606ea083c7bb020d003e3d0800e8f3f1e7c00747998f32003a3cac795001d48a602290d686d30eb41b4436b875a0daa282c5470a0911be2a5846e88e7152c23944a387ae128a7c6c4cb1f1947c61da91f087db0f641f643cf87660f3a853c3d9214d47461ec91d0a37f0ed48df51cf87be473a8b2c5af22c9467e2f1919ea2bb0f748ae515f87ba457a8a0c3dd228144ce1d69132a2ab0f748aa512b87a644aa1f5c3d907d544261ec9108a1f70ed487d50df8086437a145c3b905150f9e1ec83e688970f74225444987ba112218fc3b7063d0c8e1db8322864b0edc19244ab87be12aa1bcc3b506f10dce1da837286e30ed41b844b387be12ca256c3df0959103e1ed840e863b0edc18e4321876e0c82208c3db082110361ed840c88130f6c204440b87b6102a226c3dd0899113e1ee844e89630f7c25850b187ba42c2901c3db240509c62c58270a2f3163c8bc5117876e445a913c0412199489602290ca8f9323143e45223a17a085c2d28438a2cf16bc8b347dd8fba06ea910c03307c9487e01980ff243b049c8c983e4a43716042e985670d691fc646287f0903f231440f50eba1d60aca90cc23b06e1485e0b581a0a42b08441099213802215740fe52118d3e483e1f2920d908a22f2905c091049d48263e188bca40f16b42d286f682e705cc883520580aa018421c520380c216bc2085201819a)) (q (ReplayFast.packedGroup 6 0x4b0617892c0a5af1c1c94152d582d646fa969c6810d714b0e0ea8777014219ca2edc89725a517662ec855d0bb5452e0ea87b70fae452a957c23b06ed4ab60a086c3037620841844305860a037a944c7bb0f92056a942c04b040d4a0608f81d3031549563818730904f209c0c552538eca1b4436b91c10a3d491601b8076a45b0aac899522b85560da28eac10d058d45260a584ea8a3b0f7c1ee851c9e2b027c8be47db8fb621c25f1d2a502b5209e3eb882697bf057c382928903192f760b0850497b71e6c4494bd78f861fea5e7c79f0ff52f1e3aa873090831e6c4204bb98e2e090c1bb4ba9a37201d201dc03b07d12e660b6853f034d2d762af85690d712c162c781f8952307dc0fc80130abe093a504c22b06ed26062c086b8920f22bc324490582420622481c1d900d6038245ac3c7031a21b63eb883890cf030406f46738c0a4afa137c26f092219ca3adc5850bad19ce433826f01ea2f7c3398bb90efe122c5e7862703ce21b458286090c9622d441d9267072a0e5c1be875b141121b65ef867317721dfc137848b179e189c2478bc7051e2d7454880c30b7a491445688a9116a1fc48ad883b04fa0f2410d928090cf19cc0ed8bb88ce709bc2458bcf091e2f1c0f38bdf07660a4c075829716ba2a4458283b1018616f43048649116622a4437915b24aa4b2c8a192c717b62f745cc822d02962ea40ba81d087e718a48a188070c950c5e0b38169004909be4c0922b04de19a43308659091a12245e38bcf01820c5c0ee8bb905320fcc5488b050f5e01bc05180dc862f030418b8673160a028c06f87af10d20fcc5dc90c117c61d14956870f0e9e2ea41be92aa87e721a48ad829516ba18ac963827d259611cc5ee83f3245a2f6a339c0c103c60a641488bb915222d74037883d0f5e21a4965867317ba02b42ffc16d034d0c5e0608317160a028c43680df0f72219a18bc54317c60a641488bb90bfe2d72137c98103b209bc3b9922b03c62f7c3bb8be30a861542137cbdf130209bc58280a30c120c5c0608bcf09062f1c21f8a908cdb19fc8e0443f8b7a01bc324917101c50c5e4c08bdf04de2c14051860925862a42137cbdf2456078c4c0826f16ba0a345488bb9062e10fc0608bcf09062f1c2de806f1206181432488b3116a1edc41d80e324ce0274929443f84de2d741468bb91522260421f8483178e01bc94280e0887f0c5c1378b5d051a2ee45ef922b03c626045e786270cda0274482431784de2d741468bb907722f7c91581e30a4a14fc2a18bdd17c6181438192b307022ea40b588d104760ddc3b38713087e02ec0e8828b02220c5c165443fa456150c5f1826f16ba0a345dc853f17ba1c0c2928bdf0c0a4acc1c08ba902d608ec1bb87130ece234454883b903c62604961809d03420434165843f179e034434ac1d1062e0a2a21fc627087a1a52137c25517be48ac4c092d7177210fc1378bd6860b1ed43ef426f8c5202fc1d88907013a02b4054826f22fa037c30287af0f6a2f8c8ad88370f0a45243a288c307922f743b2870104020c9c2a38897060a4a745cc4bd7a456078c5ef8bb9120b46d45d491d512072f8c3c285508d2b192c8ab84708cdb45f406f86050f5e4abc5f1459b910a21aa21fcbdf0c52260405f83b12456241448185250a7e150c96a8bdd17ae2f8c78a8bcf0a8e1814381838109064afc3258bc7116622a445583e310ca456c44b88a708ce460c461859b0e5610fc8d586950cda47ba96bcbdf0c52260405f922b03c61e4c54892d1178e120c5e7855125ab18a429f854317ba2f8c965860510d24b4e454864aa5a316f40379236a1831de41cb92aa90db149429f854317ba2f8c21e90be901f1e1438787448eb72ea45f1854323691b163bc8381252119ce0f1862b259611c45ee843b02da14740d2860b821e04ca2ffc7790c5603042a583ab120a240c292853f17ba2f5c38192cb087a0f8c435887110da218444287b9101e20ec3ad84672182230c1e483050b3619cc2ff860b092e1b12967c86908e147563bf86050e0a0e0495985250a5a4752966c6cf0ee14b2e21e92c98c5611c2342c6850ee14b1e315827aa58b07848da52c1808607fa946c71706ed494e8da8381175147568ea81a6a457260450480a1245619a43308659091a12245e38bcf24a62d7414a829117722a4458280b500de0e5489a8e00a4a7075405080c101be1ed441b87af10d2456c31588c304f611cc23883f3087a2f6c5ee922d177249e45f1924f8e1a14f43a2522d85322a445828203045a2e645d486d7225d48ae504924f17be260450480a1245a2f8c960925317721dfc0ea8a9124564a163da8837248f0d1c1e4522b83aa491c9159284a4a7260450480a103aa0a345488b05016a18249298ba9258a2f1c241922b179e1ebc31380c110d24a32962c1d50b7a01bc3249171248d4b0e06f917d0f6e189c4598bcf0c92120c2de8bc6a4a70e249298ef6a58348b45f18bdf1302282405081d516ba02fc06f87af0f62456c3e8918304564b045dc92bd175246dc0ae818902422f5a960cb5d17be2604504922d17c6461c19381d5014202fc06f87af0c521ec43e888690f661fc4548806b25822f1c2de8228a583120c5e78bd7251a04845d4815f031148b65ef8981141202840ea87770c0a4afc5ae92c1051a2ee41cc922d24f14b065ef86050e3a) (q (ReplayFast.packedGroup 6 0x22ec6ed8d0e845f0ed41dc82531b82329c1109353044200b40f783d1064e0ed43b183b70eda0ee41d9814f06720cc445d91b114ee2a8c37b889f055a0bf43ca822f1a154d4e19383b50ec60edc3b683b3152a2a5c45d86f70d5a053c17e8aa10702345a653c26b194e09b42318cce9bcb4c3465e83270ec60edc3b683b3029e22ec68d8ddba2f21bda6b9c3b7077235ca6e0c417084a33020ffc58f05fa07fa665c3b70772332c6b9d36d076e0ee41088d59802207ea665cccb04da37b2665cb8b1b5e4d4c6ac81ed26b237049868ccb083201341e883b707721784108821326fe00642b285931ae611546e6844d089e11b41fd884b112619e422f8ddb0a1237929a9c261076a0edc1dc824d26a6092a5c5d38f1b5e15f42bd8df11bda366c5c58d59256f09a495b4d9b876e0ee417c921497174e3c6d7857d1be24c346c6939126fa35cc5c58d9aa723363466582fd029e34b29c7d30d076e0ee42bb85751b6e32f490a917905f2346c0a78d7c97170b4c5c547bb903e1eea9c6c5650c314e2e27983fca713161c35985690c312ff61978bfca70f161c39f86b2a70b142425553838ec61db437e5321a6422a025c5c3b5076e0ecc1b28b9d06622e2a3d4c7a9014d4e06008801b02650d661db83b306b14de6428937908994dfe1da83b70772084400d82cf0ace084a9bec3b5076e0ee49bdc2c9058e159c00d8218a6730ed41db8db7267235929bcc46d07f54dde2368890a6eb0ed41dc93738bea026412953718f360ff49b7c4f30b894d6e2b883b707724d6c9b6c55d04254dae2f087e4a6d30edc1d988baa6cf0b441ab5365802a435a9b1c56508994d6e9ad8570a6bb15d416e935ca6c321e4427535f90961e629aec671267935be8de8d6ea6b70edc1dc90d7002208429acc3b7077216bc0308218a6af0edc1dc90f0a6ab173c37a53538aca006410c53518bd245029a7c077269b0064058534b88ea43fa9a4c59707ed4d1e2849140a68b015c207534386fe0e6460e53418cba187a99fc58d07db10d41f6533d8dba133434f531d8b1a429a6a5c43307cd352633f86b29a8f160c1f34d41876a0edc69fc1190d160b3a69ec5e90c3134ee32e829e9a7314242a24d0990161f7a2b8d33d0ae133662c781fa962303b414e4a15876a0ee498e49d98abe004c0fd457199b234ec69e8a150ae20ed40e181c9076e0ecc69f8d3916220bf468481a102fe27644ed89dd06660e048ee86ad13d92c4650a8cd91a7e34e469d8d3d038607241db83b3162234240d0817f13b2277419789bc9623352c50a8cd91a7234ec69e87630eda010c6a08d470dee1b7c5884d41942a437269cc25d04ae34e2588c3b707662c9c1988b109a7728542b882f905d60bdc69f8d4b1a76342499e8cd91a9246446a04d4982fe19c407e857105a222243de8811056a118c1b28d399a924adc69c533d942a0ee41d9933b81ea0a7295bc3b507724ada50ac57103e644ec99d8d0919b215c40f88769076a1d8c0e181c923c209846a48d3f034234e40bf933d142a34f417c82eb1a961d0469d872706ca288a99ecd3f1a9215c43b483b50ec60ecc50b83651a760bcc6a587410e4e28ca50acd3f0ae21da41da8763142a0cbc4e18365070234ec99e89d2942b34fc2b88769076a1d8c1db8a0d06ca0e0469d8a15267b0bcc3a0533b8ae207c43b483b50ec60edc1d982fd05ee0bc46a58d3d1a7634fc8f082611a921d0469c872706ca2fa4558832f181946561359194a6731a04164533786fe2eaa99ac3650bc246aa999c36505694cc633f8980a65727ec4fc838114154c76046824aa637107c2cb804d07f94c662d1840ea62f19e408284a0a62b2e3c1988bac8ae34c641da83b7262234ec2b8858f262e07e45c582611a7e0d9469c4571a62234ec8ce8d410ae24c641db83b31a964c6c684932b09aa4c745c686710566204445b869f06964c5298ed31105ba34ea98dcd4b076a0edc1d991d500864c7469d81fd05ae161469e8359a6360d622b8c571233a07e46a0857b04da352298cc3b707660d5c98c532f8ce21a7a996c0f905394cae1da83b701f603f41638d3aa653199c14f5319a6320ecc9908d3ca64f2a2c1978bb0a64b0ee41d980f90cce0a92991c67f239d4c8619a833115094c7e1db83b306ad4c766a583b70766010c0fe85851a8e4c6c13783590dbe34f298dc763076e1db41d983570ded4c669888d3b076e0ecc98b8d4b05ae4c5298bd3111a760edc1d991791a120b5498ac3571a794c4e01c8848a6230ed41db82c9058e1584987c01503f94c361db83b900aa0842985c6290c954c263bf929183ba4a4244dc83b11354c1e4fe8bc9071a2e7a254c567081a12a427646858d121a12982c7050e614c0e05081d5031944262c69108a60317ac30c52c981864b2297fc1b50a0d43d60e8811321e9147e0ba87190a3d4bf63c586f8a5f71e2c97952f9a4c60f2297bc15f0e0a0da297ac6d506494bce0f185508d871b0c0a0830aa5e314e45efc38d17bd4bbe313864aa5db0ce409d86c106154bae975903f0dc2428a975c6dd0dc64102974c5b915dd49062dd9240a5cf052c2764b0d827604f458652e582ce0682971cf05119a41bc23190948227045c08981d0a5c318243028b50807710d401d52df83b60e4c3bc833d07894b763bc87030a5a4aca96dc3b502d6074296cc16b06ed) (ReplayFast.packedGroup 6 0x41433c88188bf717ec2e053c58e4a1a629e1c69319394f0608282b4a77f03e401b91cb02654ef62da87e4840b1664025821f04094eee02190eea773010c8f053b78d020bd46bd47db8fb611c29dac681021a0bd416653b3a7660cd41a38beca7672adc1988a9aa21f19bc904910ea763320c2798c7ca75f157c128479d8f3a210a9d6c58924514eae34082cca75310ac86d5209a4121a829d3c6810d754b1e06192c683ff010c0ff525ba4b60f229d2c77f0785496e92d8836a7474ac439753a18022157486d539f80aa00dc890539d821a04b29cdc10f09594e662c5826d03f14e5e01c91e0a72b17a422452a38f0a150c97948b58a7202840ea877707324a8c45a53938e3205d41bb45538aa60f92959c7790e064aca938c06124e14e463c486fc8dff1e0c37f5175a2ea0ad29c7c6e3043a171299ec57526794df61b18250a6f3013c10253758b4a48429b6c2b510264a129adc5a308194d66172817f221d4d5e386851aa6a717ac30e534f8cc2187299cc5e908994cce34c86050b814c362fa844ea5cf165c20f804d07f54b4e1728d6b02fe22f43e1910ea50b178412d91aaa4230c3410b51ef8e1e1d028eac5992509470e2cb841f0b8946c69b0849ea2370c341654df18c0a318a6f5c7650ebe379635887409bc71b5c9734ddf8abe157423a840d00321132120c24102e20dc26edc2f525a5375633f8dc78a12473a6d0c2b511120e343504d9b803e02ca6c9c4551a01361e0eb88b49b0703d405a4d81820a19e42514d7b8e7e353e2c386ba8017002c15a48c99076232240cc2b510321f8a6a0c2b51a7720444144a0d941a080c4e14d378efa0f22696c475011e14242254d258abe34462b486b28d8b07743624cd581de35ca669c38d18092c463ca87bc8d3f4c4434f8d9f1b36350411781eb05a20bac5888cd31afa34446c38ce51af60f4401984d50cde03fc6e38d6b1a9e22dc45e85e110e61f9442284a10b2616741f284d71b021154209840908ea360a669cb1105a21a7c6cf8d9b1a8208bc0f58cd319da36a468d8d951b8e0f5c3378d6b1aa222dc2f087e50b3244f46d74cd385a208bc0f583d102a6349466a8d170cde12f46e387271a161a842f088b70fca44f42cc8d2c96230bac6558d9f07720ecc69b8d051b2609ac0a78b1119a51a7e655869f1a0a09c46f94cab876a0edc6d0469f9b3e366c6a083b50ec61db41d9868d195634ec6998d011bbe00cc26a80ff0cde37046c782e31b3a44f413586f70d3e37b26e3c267142934ee6cf82711a7633946e0c2eb2621367e1da83b705e2475269dc1c3039233a40d0826d064e1a341da87630eda0ecc69d8cfd0dee1b7c8ee4d3b87720ecc69d469f8dbe470c34f9209024d32ae6558cec9b37366c2ba857d1b5e44f46764d9b876a0edc6cd85771b3e368634082f30591367e682913d1be1366e154933905e636da6c5c019016535e62b385610bad35ce01a934e9adf005400f80b09ad71304337911a85370a6c2ea4d698c0a45f26afc42107c9353602b80769a53005400f8d2181ea02c2687c81f0f651e9603987a50b85332e2c8913a995709c46d94b8b8cfe46f22b8c3651aa108be2b89357045d094e2b48252855b02040418d5126ea3692117d35b0ae208bc6b98ccb17164c349ac83b707720844109921526fe012400c801b0aba15942b38593055a32f465a8cb31b8245bc6cd8cab19a600cc69042ad876a0ee41db82130aca084400c8253242a0b442c9855d00924dfc1178d7304aa332c5c59359055a36846be8d651aa20f4c20f916f1b3607bc68d8db71b2a03f43388365194e0ad46d29379102d0ab61da83b9076e084c2b282110032094c2c98567003601249bf9215045e35cc12a8ccb17164c349ac8dc1005a0ab46a68d211a52156433c8d5f1b02353c6888d871af60d946b488530f2e1ff441f91ab233e0f946728d8309a2343c8a04d5f876a0ee41db82130aca084400c82530b26159c00d804926b2366c69b8dc71abe367c6f183651ad2214c3cb87fd107e46ac8cf83e51a0a375426891410a1237aa6b4c3fd09ae46f2694c1ef07a20ed41dc83b704261594108801904a64854168859300924d6469483e5107e1e5c40887e51ad2366c69b8d5f1b3e03f49994d69876a0ee41298d811a9e0fec2f1846d089a360a694c1ef07a20ed41dc83b704261594108801904a6164c2b3801b00924d646948d811a9e344426884bf1b16361c8de84b10a12135c6c183fd0bc6358642887e09a5307bc1e883b507720edc10985650422006412985930ace006c6cd8d371abe367c26884bf06ca37ac6f18ca7096214246ea4d2184aa35340f783d1076a0ee412982d1076e0ecc3388d6106be1b6490884d5099e12f468b8d291a4a12c42848d211a160d946534d618d1a0bfa6a6c1ef07a20ed41dc825305a20bdc8bc8d811a9e364c6bd867106ca329c6c1844d089e11b444888530f2e206441f82b507ca04142678d871a1f14246c54ca78bc647bc8cf42ad805a4d649868ccb1b820f441da83b9076e084c2b282110032094c2c985670aba006c024937f045e2e2c6b48d611a9a45bc6cd81ed1a1e35e426a83e5107e1e5c1fd83fd08da135c2268d6b0bc6021c3f28795093235ba117cd7319964c349ac8763076e1db41dc83b3064e37941088213242a4dfc02480190aca164c1178cb3029e)))) (q (q (ReplayFast.packedGroup 6 0x10eca89464f8a6e193aa8dc94712920e344c355198c0a4c12a8bc1bf0aa154561c283871465544e29f9274aa23405c81084552035251e1c08399128d543e0ed81d3129154362f28618974f0dcc5d3550b8c2e15baa84c1190961541ea83833d068a266aa83c26f069625d2a67c2b7299e0dd2a30c04f28c101de01a8076aa0b54141c98399128954164a9839113054d36008934caa070e1c50c47a7a9921e9aa80c1bf06454f0633893c0a9ff04a40d054978a96525aa7ec45308c23c5aa7dc385180153e615b8240a9ef40fc775846320590c1e09d8306a9eb0e0450c54f38b4e1042a78c4571ef153bea778421084e3982a77d04b084639aaa76c4f709e6317aa75c4f109f213d464854e98b4e1022a73c1e70aa1537e2ae94dea9cb0b647f854e3a0463d5416e8feaa93b529ca4e54e186f60e441c98a22a96715fca5954df8abe18faa6ed1a1233529761c8839314b9536e2f6844ca9b3022c04481d0a9af004400980d2a9ab016c20654d3812a0742a68c2b7237e533e0e28320a99b052ca528324a997308c0908a24a993047c0918a12a98f0484545407d807e01f2a62c2bf2875530e4378838a983167c2ea54bf8ace15a431f54bd966e10f45a04d3b867a09ba0c3c18b030e116c96449db9a760e9a4ebc9db13ae0dfc57b49db87220dec4ed54bb86420c7c0a382148fb314dc3ec53c783de4f1aa5cc5e50c3552de15b8374a96b1d9c3b08740a5ef167c2e948278a6e4bdc1c6815f104d52ce2cf85d0a7ef179430e46398c724fdaa1bc9e907322d3a82bd057286e4132a58cf8f096e3de2a57d4af166613d45a254af89f213dc59554ad85f21d02a55c03d025d52a627484e502921032a53c3df07b61392a52c3df0d1615baa51c197016d528615d83208e0f44341ab41658e0e0594282549f8b7216fc536549d8c4613aaa4dc16d096152661c087050d1e1cba349c6930d222b7aa4bc43d0fb551de275947709c9525694f94938b364b2aa48c1231395523e091812113dd1f6639787d90315523634b826ea9171a443478a8aa8df0294a3754898b22163c84354878242063a2a0c54124e9521605089dea907007c00d80d2a9034b2c597547f856e445aa3ec14b064951eea3e947b140d51f608f812117a951ee0918a52a8f31d843b586f4a88351e4a2089d6a8f3047c0908afe8f4f27dc0908b9280e7013498d87a700e54de6a269378a7f7047c9fd4c77a8f231dc27a8c9aa8f313e427b8c62a8ef05142585475856e46fa184c13b061151ce1f1853508d5148629e8520a8e3207c185546f823e063aa36c4251c6151ae87c814ca8d3106c8345467a06e3bb477184551dc9519638f8896a8c73a4c742845d1c1951862ce83fea8bf05d40b784b0a8bb052c191508d9d26420c20c908ca6f316749bc545ba12e3c9c22b9082a8b322144195457822612c20d6c1ad1d02105473d41ad884610748344191823e056a0c7c18f035a06426f2c7670ec23792a2acabb06622a72a29d131064951460ba8378a89f018410a47e78b3208143f385c2a7871a449e14e839d063a5420b8e7ca89b1fb4428912aa8971174238544987e210e2a23c41f084a41a2a22c01f015d510e08984b2a883048c4f1543f8862015c9ad543d886e01eaa1dc16b06e950e61b290129deb3bd422a8ef0a86f115c77d5435811a02ca588cb11024d50ce843909908ae3caaa18c111059550be0ef81a0a85b29b43068aeca2ab11dc8aa542b80661354a14c67122a5509e02b840ca84b204415a54238ce203f415a5421957e0e844e2541f94e226f41cc8a66a83b006412753c787ae4f1a887c4c1221d329e1ea8ca6a55b152495651c583aa471254fc25b153d11462f68450858715b416153c58af24f126b5c2e51ad54b4e2bc92d286d70e2c1b5529583ba4a5246fc2dd11bd505e2649416a80f167ca0353e58aee4f92875c2dd21d51bfe1da86fea6b300bc9ac533584b24cd2965c0c325954a7e0b2929ea577077495d51438762450a11ac25b04690d6617b8358a8370e5493451d5843e475297bc38d25ed49e60eb92789733078c5cc48cf8e2e233a465c3d11195506601c90dc846b02042f08234a82f15f421183e4a82b14242275413806e04ca8a4c6d7229150462cf85a10ee1503e34082ef0d710c263608308a81b08ec9c9540b803e0054079819d0161502602f840a8953006c0a284a8a80f17942bf856ea80b169c20654038ede1dac0a484eb2803016c0e853ff818211ba1acd17922de16141ac53fd8d0a0b329fdc12314a94fe69fc8121023e2ec29fcc9fb024628a2501c37b06fe280a155c2ab05cd4fde31a856ea7eb181c3bb864aa7e703043138472a7e307a43c98550a7df025c288844ea7db023412853eb8f021bd29f4ca6b00d625aa95ec1e122a148d60eb809f018248d495e5365895a15849b253e78ce20aca9f2c41724414f8e26c93168d6b1a0435a53e18b1e0be40fc53db8b1e4f6a8cac58f05f246529efc58f22754c9e9938b92a7bb136462f400180020f92875c0fd0ce243ac9ae51d18b2247429edc2f903f94f6607c91d2a7af0be4930537d902207bc3f282b50bba4df29eac2f92625447e02a8035223d4f4e18682cb003648429e8c2f923394f3e0cf8130a79b163c1799260a797023412747a78f4e214a9b5c1ed0ae64daa9e4c10d05e20b342b081fca78f) (ReplayFast.packedGroup 6 0x1dc2b1dc1df0156069ab1cc5a30811441e29e9106abfb00d4afe5637a22e58d6a84910cac67161c30c563186a64af2b17c327230d58b61a79186ac5705d494c84af2c4d58a60ba96278e320dd2b12c8d710760f1ab11c07b197d232646486e4ac4316341f3561f8b021acab07c3dd0b0e583a6f8cdf118cd58462629610ac3b132426284b91b5a14246d5561b894e1b3ca5443c590da0f12b0cc1c70a454a660ba9298ac2f43946e447118e221c542b756018afa5802871c01321c558562d086cf0add584e02181faac231334695560f8bd215ba960d2c11a45583617890e0810f152c2a380870bc61102b05c5650c39582636586f4ac0f006c09756059bc2439469a5601897a5802b01d23307c958061f292332bff151c2a4866f093957f60478024abf721fc42753498a9615249a455f98a8e152407f849e810b1fcc042823702c61e52307c7270af2183aacbc0c32b2d57de01c805500f157d635286ab0c7157ce1db86cd0ee14c3604c930cabdb0184af645cb8b96171c2b74d9b802a366a10cd0ab04313f567ea8fdb083e38ca3e9c1d9023e02840c787d30faa1f243da815b0372036aa42c0a3290957c60368956abdf01ac4bb55ed8b5e1032af5c6d309d557a62af85d6a6f313649bc55e780d6271aaf2cf931ef2114c7c4548d8d1e5232341c6870d061dc233ec5a5042d19ee33e867b0ee1578e2c786baabc31c0c294872aabbf0e5c1e34f1583aa3c52aeec1290256480291cc0c32471576e10188c2abb315fc2e855d7831657563e888330781574e36486c70add542e309950aaba31e341aa92bca5f3077497c55cf8d9a052ca2e84e9064a0d4489855cd83ba01ac97cd2f901c1571e2e495c6ab971c34384876527d61aaca3b84030171572602181f6ab8f173405c55c58d4a4faaae1c6cb09d557062be88890ce24822968c629017e4b4286dc58321b556f62b285692b7956fe2ae8561295251dcadec4b100361032ad1d5a3158556ee20494e92b7316ac3b855b7a8221742349c69304de2b7434b8aeeab6b16e454752b9a5720c92ad9c05b081556c61c383931809201e0ee83c684fb18a4325880704f953b63bd94ecab2f18ac964959704f956be97c80de9a23161c688861aab5b19fc25555ab8c4e55baad4c627251d569e2ae85650c3556968c382a6ab472b742dc8adaab4301141f4559f8be21122a29c14b22924434a279452ab3b0d8488b559b8b96171c05c5599a58e4b24acbc86f10194a3e3bf928f078556562d184310ba9564e13293528a0f10f431387770c0a14b43818645116620bc43785072b2306d4238558f81fe03f47ff49c38702270aac6c9c5157e0e34551550f8b7a19226b5c5791ad54b4e01792d2a1cb067c87254b383b2543a9cec2f1273914863868520a9431944a5943398da25282184c339061152262c59488a53718ac94d44a98d9e12a2a0bc02d282d531638994c48a831c342a0545d8dae5172a27c5af289d45562f69154a1eb0f6c87a47db8a961f6a40cc1ef10310fce1d883f28d2b0ee434a4a999532563419b834917d556365fb832f1855501623d9404aaaf1944aab558b89be12caac4c03921ed561e2f68448a99b533488655858b3e18faa9ac1db2a691006200914891b7236c8fe84cb096e3e42ac1c0970a2e05daac0c851117955362608f02aa932d8c5b4837f13e9483e2be803309aa483c35154ad8cb252b2a6fc333153552b6a56828f091652fca6f87610ed6123ca7394c10a7a5534aa4947718d955fe0b0815f155516a62d48212aa6b54d4a9d4bef866a2fba54ccab315960ccc54c556995660d2c5655539aa7254eaaa9c2b723e154a6aa98abaa95b55a4a56956123fe54a2abec59f2af716142ea557989e213d459f4df99c1a08746fc55778a4a1d12abaca67069629baa94d529053d38beaba8e93043a38baabac22104363ef297bc58525ed52b63b38761295955ce7298fa9043e407aab8c5a708f618faa9ad2512a6955bea9c9266aadb2bac1a58aba9c0b381420b8e0ca11f109420c908eaad716fc2de8c9aaad3162c9fb5539a4a254e2ab3c4cd1c35559650f8b24aac72c7c4f1837f162d05ce0b99338aac307941e751a9809e46a2a14c02d2851557e0169152aabb19bc3388e48aab7556c70d8e21097a38a2aadd55b09aa12fc746555b9cfa130473a50e5807a4392aacc66f0d41555e2cf95558afe1752aa9caad06fe273aaa8c7670ec21d046f286a90c59553e56584f71585553635693eaa8071024a02953d2a921434a01554b896e1324746509fa13e421c25c9078a13f12dc264909eaa935014a9e801b0961551e01984d522a554263459508aa87550c5128b1d07123002636d4eb18d955163b387610e89550eaa1839506fe2c52aa1c9df06fa2862aa0c1db069654eaa9fc76f2a5b044c2564a1faa5a27a41be8a1ea9db16e43264c6da9da31942778c6caa7b1dac2d394a929d154ee3bf83c8aa731dfc325553790c222aa787c4191e1d24160e98904aa6b1dfc3234f5582a23d52a99c6ad0ded54c635686f8aa5f4944933552d872a0dfc58c552b84764b62a94c7670ec21d046f286a92359549ea93838107322882a93ca5f06fe307a155c81b05555496a8d899caa471d842a892e38a7a3c162f684770891233678292e3119a11942309072aa4326741cf8974aa3f013c103551d88e2)) (q (ReplayFast.packedGroup 6 0x43fc2258fc30a1207b40408a9f1ffe12643cf47998402117423191d11ffa119480087ad2b1e0854109927f0092006c72291b10f323f0c2fa93ef26e51e668e8846308ba3ff41fe8ffb06f24b9c4258029083e165c1e9857308ca40040f680810bc21e64449866b2cc65994258849b9ffe378c24c849b18d1599633583dd0a12110c7ff856f0cde163c8035663889614247ff8de30932315a8d8c45d08c647447fe846d2b2e43fc8d8558fa3a2118c139827f236308d47e1437988c64744801837926663e92413c45d08c647447fe8019013208547e1827304691eb62f8850f089d0ff623a95ec86f34744231845d1ffa0de423c87ad01d6124a1bcd1d108c60de47a58465200211747fe83fd1ff61674027882708da598c7e185f501324c34a0a84fd2b1e3ffc26c84bb23620ffa9b9c37526e5598e23191d108ca40041bc8f4b005e0ff47fd882708da020422e8ffd2cc6013c2ce83d303d61e6442583fb24761074722566388ee563c284958f01f604042a695e98d0612c2413d1d108c60de47a587ad092603e40a88e448f5b4744231866720050ff68e8846320060404232900108ba3ff423a935b0032017c22585110a9e07421bcc46323a2400c22e8ffd2cc60de42fd83fd1ff611d49ad8019089517ee049847908950ff68e8846308ca400422e8ffd1f4a0de4782930d05160ff404b93ef089615942af84890ba90ff6232846323a240042a7810121f211747fe854d06f23c14b328fff09b24c347e1808104b6209cacf95e902f217ec7228029083a44ac42987ad014e03541fe482788ca118c8e890010a9a122424588270b0a45bc95e82a486f3474423184652002153c2a6810108ba3ff4284850f0a2214f429f837908f243e4413c043025d0de623191d102023ffc08e845d1ffa43fc1bc96691ff61364af481cb09ce17ec722841d18be304451c8c6f03a6209aaf4c1012cd2504487c95e9025e438c636801129b657cc5b055e989ca1b2c87195e9089959a6a0895bb26b653540a481d0accf159c2b085d0accb1a0c6e3566388c647449999002acc3143cacf565f8cce1762999c5a50f37161486445fb81f20ff63338492801b13642cb83d30dba12e4337879b001a00241fe884f0f2e212c44e889f112617ec34c479b8cde165c2bc84d90dba128443a88730f3622dc999565d88ea1032b2dc67f2cb31424258469385a21a4ab2bc4970eaa2f72931d26301b91eee09d87bb061159560af838d0319352e2af85690d75160e2c18d4aa63b4c740d0532ba6565384a8a8a16aca71424b28c0fb096158fe2bf865b0c3158c62c282d103f954662b484b0a9a71a141674d698eee35a2a45c5610c31361e0528d86835f0a1410a40e389c6104206ec0dd035e038aa35c1c506e9515e3bc81610a62361a984c0c1261146163879184a87f1ddca8c541d8f1a4cee0f29150a65b1e34b1f53298aba159c35d52e1842608442b2941ca56f1e3495e4fd3a0c6096c7e951af8f1a58c28a7c6610c3d37060688db78d06515a6d9c24b0122534a6d7c203017e18a446192a101c136961a7945c856319c41b282b09b2b1d9c3b08d7da822453a6b2c3531aa31b3437e4be3868201ac0ec811f17c6471269dc50b0955346e2b28569059a52ea676d48b152532f61a58d3a994b17a42274b61a8d607425afc57b0aee15f48514a778d66159c2e94a758dba454a539c4b709923c7a530c347189d285627b84f319252836304860d193923ee9708b4d0c1a328a44cc5650abe174a2b8c56b0ac618621dfc5650abe17421ded10d21790ea68a4944f28b90cbe1dc878f0c661dc2169c6cd06410ab618b81a082030cbc6b282ad194a08bc1da83a9076e0ee41d988fb1afa0c0c4f88ced141a09b413085711b2a36cc6a88be505a64cd41de83bf04ee09d43fc8815055e0ac408181010cee19d444c4a0d87660cbc6b2822f11f635f418183b5076e2d8454a8a9714e6298a4f8c26b267523ee1978d6507720ecc1ac8d1b01fa4c7c16882f91b6e19c447d829d01ea0cbc6b283591a3603f498f82d105f236dc33888fb1b2a0ab40e181c919da06840bf89f106ca354495b8a151b6527c611783b5076e283247dc32f1aca09b4130826b0ae236cc6a8936d19d90cbe5af8dc11af90ab619782ad1b823592156c3b907660ab465e932d065e36541ac8d1b076a070c0e483b904d615c44f88cec855b0cbc1ac8d1b01fa08bc0f583b507720ecc025802b14c223ec53a821f1b5e44f467682ad0f3e1fec994825504c246bc6a84a61845e0ee41d98571053e199c6d7821f14ee2984539c37d1b290cbe11783b7077235f41978b5f1aca0c0c2b88a7316c308bc10d821d197a50646d7457184c215c46ca4b5f8d3e367c68d814f197a4e5c6d98da51b290cbe6be83b5076e0ee41d98b5f16c20cbc53a4da988ea50fa6d2c3b5076e34fc6558d9f1b5236dc9698d1a942b0ed48d98a151b4a117467649f1834205fc4f845c38b32170aa58d4b1099612ec83c564faa161d02159c599060608742e2889f218e204410380090565593602190dc8f2b07b40408794ac97011c1f451a983d646a2b24c0f90541128e07f84c10cde128a9bccffb1ffe10749bc5647939e047c547482583c20692155c2ab104959160b681e30a7e06925eec52b17b9590e05f8304ac831b2c272563f86aa4542b1ec3b90c76) (q (ReplayFast.packedGroup 6 0x5c1ee83df11d602c429c80a117be3c64486843d2cd1598e48c86050eee238c48980c111e6245c381843d0a5a49cc43588a7122a1324395505d87c62452479c53f20b9146e060845708c649cc8ab92ee803b598c48988e3003a146c479891912361ddc1ec83dd0ae2181473d8e8725de115cb37c8b32cdb1edc06e5305871a4c1228dc3dd07be59b448b870d0a7a146ab36c8e311e62464b318913018210f493988710f72076407056638c7a598ab35c90d0e0659a694c8916acc70f6c1ee80d1090123ce471806b11e5596e0e0828a860b13d4182505d82da1472182c8ed060a13fc3308305254615c427f48ff87b60f7431286270902248a27fc3d907ba2332182c0f511ca13fc0e3856b013a05b4495854702d6243c1d6815d21520764182456b87b60f7405f80c12cb513fe27f93f1122913fe28e892b2cd24a8cb3189310ef2076c1d590a9013a151c1ee83df0a5a15ac472963b125a181495f909b212a23fc27f843d060a248c31e905cacc715c4b1dc78f25e542a61ed83df027604f4b31505d87b60f7405d8481087a248a47bc0d1215115ae49885630ad658ec47b8621072e183482e566983c6069ab32c2b705a5598e4848de31251596e49190a911fd481e366831f240e52eaafbc16702520692a70c39926554cde99594e1266d51fe1a8947eab1f161c30e558b8e1a12c2a9ec73d0e6e1dc2a66c475267133f66f6846319f952161c093049ba3118c22b8dd08e37142c38d4a97867a0cb454b45e58bca179c3b8547d868a2a12a24c40327af1b5ca6653cb872a254a9c7cabd155e0e0457753798f021bf29b9c11922194dc62798c8e812719fc25840918122024c2fb536f8ed61d8437e52498d4a1aac2b74d658f1a35928f7d1ef1ec213247b651ef8996133482751b1873e30328b7c6cb0dae0d72879c78723dd400681484b920613fee7bd84c51ee93f0e26584c91f353e962c782fd0d75377e2d586cb0821358e2ac82b491eb1b2c27448279eee133484247f58ce20ad23f7c2672795002e1b2800b046d1eee39f96328f3344c488b46478e5645fc32342b38ce20b5c15945c58b8a01b403889548b8b29a4035896889371b5ca3e44998a1254221bcc2f905e6445a0b1c599271d01ce8e884630932391401c846323a204040b184991c8a01cc8dc912080e747442318073082612647228379200615cc2178ffb09363ffc006900709b2165c232900108ba3ff4288809727de4c3422585650abe3f0c23683f710a61e5c3fe889f046a09cc93f8fa5271e4f5c7f6449b88c647440b1810108ca400422e8ffd0a1217ec089849b2a324fba24dc46323a204040b184991c8a46e4891449986f2058c039846323a20404232900108ba3ff403284991ffe14242fd8113087211d42258449012e15a4ac581d089334744231849907ae125423191d106f2400c2b98073082611747fe866f09363fec9a584751f861b741de8fa50b32087c9b587ee877b0ef4901449b80ca47441bc944900e512660a88f4b22f2401a1bcc46323a201cc21b8e4502b205447f68f4b04ef16148b742758a2205da0b1c46323a211942a7900082ab0a9415382610515026601c807480e7118c8e884652002153c0394085a90a25a2039d1d108c611747fe81630126025c00c810108ca40040e880731ff611d4a0285c5081a138c2b284490a1e15343b84073a3a2118c24c8fa50f32391422e8ffd02c6025c049810103a204e404c8fc3003e0de46b1846520020fc404286dd200e596c7ff84d900e502161e9821f009600a42f0825b03da15cc8e18155113e1fcc3cb8085046a4b9c13a82770fb512668e8846306f21e64722842708ba3ff40b18097012604040e8801f002615cc232900107fa3fec24c82211fda4f6c88290070ace0034b2c8ffe8933474423187991c8a11747fe83fd1ff601341bc8427093215cc24d87fb0fea21449b8449b88c647441bc845d1ffa058c04c8fc30f3239141fe8ffb009a0f4c10084270052025c049810103a212642f081ed003e006403f85732362563c41392e7158208442b38853109611140a584b3001e126c4494799a3a2118c22e8ffd02c6025c080801301f249222e2c475281112662cc85971f4a0ff47fd416386f2474423184991f4a48ec722821f0b3215cc213816326de058c8e88463247639141bc842709323e9410f804b005211747fe846520021e647e185e104b607ac6b1889f0fe6431c11a91d504ea05640aa92ad11ea02120b1d1d108c648ec7228379084e12647d2821f08ba3ff42cc857302c6401c36e85c5113e1e5c98d8ffb02b205446ef8fed22de3d2a0b1c46323a20404232900108ba3ff42a781630a1217ec3d1c1132cb5058e232846323a240042a6923b1c8a11747fe837909323e943cc8fc30f5a04040398ddf08ea56eca9e844b259a1dc429e86cb0d6501ce23191d11ffe0f5c213821f009600a404081eb0ae6358c6b38ffb26f24c6c039827510a61e5c06c87fd0f46003c44f928523aa058c3dd91c28f331eb42fa90ff26964fbc2368ffb26e609cc3cc923b1c892a7e01c826119b11e6697390f3040912668e8846308ba3ff423290010f5a040424c854d238d12661bc91d108c611747fe83fd1ff608043cc87fb0932391407c95f6893321442cb83d30ae6119423191d1200211747fe8029009a4b9c98d846d2b2e) (ReplayFast.packedGroup 6 0x3c367ad84cb20513c063be92f89b5f0d4ca2e492192421bec36683569b0f1d943af967306e9348613f829e99e7067c49fc08f252524f6329865f0cf524ee3bc93a3078524e600b87130e2e172a49bd55d1ca219e4746459d8b3a46a249ac4c9097241da25ac4c5098612d483d492f871a2eea496c92d07260e4452b492d97b20e64500492b8efe496a494c57f0c3124964928e61083e412a492c419082e39aa491c57d07c924863c49354923f1cfc310491d8f0254ca487c1bf22a120f694d923d1079242e41e92a1118523fe2128fe091e71b3419148f1840223aa477d0271dd123b683e8f0708b641c2474c1610a5e0e546c348e7a8663c6c83a845d1e15239619392bc90d70dfc1e3457183b654ea2b6d0ed238515ae0e584808a4721cc45b95588a3b0e6ca3743df86820d3413743db8f224af21ecc86f105e10f4ac8926c8043080491c401787b60f7c00b84e7037e0084a53875f0aa1008e3c58550803b12ec83b40178042007400b92fb0a45005e00e88ef0042008c1ec801707be24a409781211f1a3dd41d6c4b51ee50076010856d10d6243c9f8878b091e1234241801d0aa2076c1d581bd03821474277813d11da24b449588e5124623fc2b58161292d00861d688e7004215b60bc890a8ac70e64a2b43ad875a15b42b183d907be598c010819f2546247c35988db0ae224ba010c0210759148e49b84f71251008601080171a410f7680084c9096e40ea1d6c3ad07ba598c47343dd87b60f741ef88e9125224bca5384e711e242a427c87650ed607140e583af123a123c291848d09022394495892d124607642b588ff087a15c43ed8161124123a627b893711e623a4246892492671de497c49318efe19321d6c3ad091a243a1d6c3ad121f13bc278891c875b123c241813d09de152429283dd07be24b448588e51246075405080c10c4e24cc49592991e1a243c49883ad02be4a2cb34493382c210f467987da90d713cc43545718ae20f6ca53876b07ba0f7c27381cb090207143b285232cc615b42b1892b124624b449886b3087a141c30286dd213124962b8856d0ac60f641ef84f70d6624fc6d7893c92434a8c47683db07be139c0e283dd294e1d9429188e90a89247eb31848d11e6247427c892e91e7598c27b84f51241239e49488e711de23cc24684f5123d23ce951893911e624cc381852507b20f741ef89350ae218143bb909f0d1a578446a882f1276140425b907291cf24a427a891f091a24d424788e71e02120c4924f0183aa028431380c11ad2037c49c87af1e1a21a4499843d24e536be302909e97bf416c25b904e927713d448f88f3090624cc21e8924924f07640358dae9237030492e490b87b60f741ef84ef09e223b448e88f3254624ac2468483126224b42b889230c0a10f484884d9211121ae277892e8a0712ec265904689b710f41d892cb0c56030c43587db110a136c2814909887a4532478c3db07be598c6f1890b09ee2422474c3db07be139c0e583dd294e1dac24081c50eca148cb318023002e13dc27a893b124e2484951848f025e23c44748121014210f4752418b83ae05840c549198e061de439749178d9a4bf248ac661054d244e366831e90270d9415a8813233d24460b58370894b15242a384a4921b198430c48fda9c24cda475c2b7063e0c743b2946a91c744941f248d98eca1d7437c46478f0254c22a0d50122a113fe0ed83472a750c162ce951e82af1d943a0401dacf20074152830502ae246c244967112250c16182866109fd0c160108017016202cc48a83dd02ae246c2a089170c2a05e42a1852702ae246c3c1801d11fa0c143a289110e1e2434242949512251916965843d10d62184234415782ae191447588f3122e236438e801d11fa0f641ed83df0a5a245447189190ae21ddc314860517be120c84f89110d1a191c1f1946897bf59dc5ef48e391c624520abc91502ae238e24691fe82af238c38e89190ae2181448a864511d61c742b6856307b20f741ef94b1213e067c35d82fb02ae519a471c64511d61c7478089190ae218144714f01a0ba122448948e389fe027432288eb11e6245c296801d11fa0f7484a843d1226122424584831232238c48887772616422cb3748d987ba0f7c382966a8c8b007447e83dd07be19141c6890d25322364489848912324b0c24588e291b3245c29c801d11fa10f4a49914c8c8b191448c801d11fa122448980c30a7205e401083d9002e0f6c1ee83df0922123447180b1122207540508f01087a245c94c890d122a59a41f187d51dfe1ed420e80da8c8b007447e92c311c6191424589128c8b007447e92c311c6181431487770a720f741ef88d9122e4a64486943f11aa234c43788af25361914247841b122159e648a9677891e47fe27a89109e1b14f4786401d803a0a3c8ff52378ef6030431385bb246d59d618a8216ace706f48a8401d803a0a348ff53578f6e0382837c355230d3c361ee83df26ad166e939859b11413c061ec83db07ba3c34780848d082a244282ec3d907ba23cc2468917122210f4296905d20dd59c6471802107b2005c1ee85430a7a123447580b1122e245448880a1087a0f8c780566981425952b31c6cb294d007600e829123fd422e1ec83db2116106483f4bdf922624641ec83dd123615c43bb860517be23ccb318917087a41ca5efc8e30042))))) (q (q (q (ReplayFast.packedGroup 6 0x107c7014d6183563582b74d2cd0da615bab73c56904a150d601f9434adcb1584310456d8dbe15b28d3d1a702a637dab71cf971ef210947134f1f897e135478f56e18d065b7e08991bcadbb3a8c75684bd1d4d5b6e8d38dfeadb31b7477554f1a9e23e22752cea31d5611547524f7d8996133426390809edf169c2064e1d9c3a3ddc71284191ef938767b78425082e38727b7ce1b083e3dbab6bc6d50da215bab6ac5f10ee15b4e86586faada3157c9f656cd8dd21bbc3b856bb8bd615ba3f7c7ef0abe44e2a5ccef92d763bc2a23c1592d994826a5694b8a11b28bc1c48c08a0a35b4437186e120c13f567ea904b0836410a7eac41508424142740d209024d38d684694471cf6105c74048ff9faa5b4c47f8e34ada7105c20c8e3cad7b0294051894a924b2494b5e9042ada3408c36e901e85671b7c2ba82b2ad9f1794a9e8620923b5b243b2891c815f022c05756bf8aba085ab3ac5ad2ce94f2e9e596bead9b054c70c4f559eaa394ab65c201045e1a1418c85e50add528e04594a2ad931ab4b63c7810e815b1610b831721860742b61c7650eba1bdab59d6c32d662892b61c397072a2902b60c19d032e07429e5c39727955afe4a483a113395086a108395072e274a123c68b0232091a48fc587123d5af682884251cc55aee2128e00858b0b142b756b9a8d645cab5bc7390cf55ad633d856ead670e8461656b1802a5a723d2c04b0b321e92a6cd4d901655abe04780b281e34e4437d858728d5039607880e503a15ab6b56812102462512b56c97b023e253a08dc1c70396046ab53d3ab0592050cb5356ab848617dab54c11102995a9e47983230b421742b52c2d105952e565d9833117295a8e31184e6abf757ec27d56a190fe13eab4fc6cb29515a7634282caad37195ca6045198a324ab2b4cc70d02ed24e61da89390ee105c60b8816f00495a5e9c99508ac33110c38a96190901243e15b890eab2b196c2bf9594ad2b1e1429e8550ad271374285850d2d231dc4a009404ad1f4804145568d85a24672862c57521895a2ea2e84aead1300e466c56878afa48828c9c4d51112464c4915685803e04cab41c1e1242d5a06b408b310c0a2cd2b40c6090c1a31e2b3fc6cb0df959f621784ea878b075c1bf83c523e9510e3419442acf751ac37c5679a8021032b04c78b2c1159de1019596ace7159c2b085d4ace319e415a566f8ac2174ab35c26b232d59a636e9546accb479419256638b0a197413688990c39251e4c789471355593e93e829123c9586e2b386b8ac2b00cc4715607883a1362afec2d1026d57d60088214a6c303e4a1e44d989b257349b09316abbb16942ea55d38cba468aae6c4d92255570616e95c0ab9716e42de89d09b0f361c52055c784da46425fec34917f9571600896069b170304313860722f901e601a8d8b00f156e62b485610c3956ae0088d8aab37098ca1a54f587d20f9ca67c0110aba10326e0c63d077237026c3d4f51449243e1a78d87299e0c843ae890ea2d7004c8b55591806a2ea2aaec6af0d4e15ba976d44f2291343e0ec92ed1a1e037aaa8c10d05ea04caa99c6710af21c9c2f086a1116e1fcc408800a8adb4c6c110856c9ac335840a284e68d6b160437886b4aa631ddc302930aaa3f1b2c37c55159f1a3dd2a85c6052a7154060ea85392cd153fe2c086ba9a9f353c37a85cb0afe186aa00c05f28014e962e685c90add4ac6050914a8e5b1ddc348833f0e5a4ac49d254b782ea1c64a5b52ab8182077405192ab087a4b3e06f874f259e1eba9a8d351089e17c43a254ed8c4e1824ab749218b9e2482155c2ab2459033e0678024a94f529c1218deb0add538605680a90c45513633f945f237d358627291490d9e0b2a1fdcd6107f5018e2d285a300c60092987c70d0e810f66296862707b149563bb860524a948fe0ec806d247e53b2182d44d060917ce2d285810dda442c33d85f30add4926179930f2755169e2d395b8802f005c92454a7802e542aa4cc0172bf9525e00b964e8e23005c3885493802e5852156c01705590c5e00b8316a90b005cae35471802e572aa37c0172b3551ae00b95d2a8d3005caee529d802e4a72a2bc0172be9172e00b85caa867005caa84639802e18e2a03c017280d46b600b91ac8c5b005c3164247802e091a8ddc01723751d2600b8748a2e7005c8b948e1802e238205cc0170171430e00b90c28c47005c3114025802e00922b7c0170add500e29686270c0a1ddc38183d911aa1caa9d1c53f27e14d56343850b09654cde3659390a55b07243b846738eee19ca49ac4c5126924262968908a5431de4a4249318c5224c247ec3bb11f90ac616d82b09b2b1dbc6ca528b8ace586a941c3512cc9038e2d580e29a771a1c69d525d807207ea92dc6c72b89480600b9200a49f169ca01464f83a6193a8ffc7792931329e0f68ca6a3870ebc95642c38da20b0a8d4c37b2a29059e0b394fea29b51c441a50eda00a01cc76950c18cc242a63c2924ea13320e41e0509588b239da2ffc1e10bfd42466ef86fca117030497c508983b60d1c4954f0181823c02483c1dd2a75231e48388c6a0f70d242dd892a9e2b1dec78a507783960a2a83ac7050a5a10f4941505d83ba56aa82dc0c1218140ee1a395cc8b3710f42cd50018e1a1d0a7f0c1d900d6056a7adc6670ba53c6e31b828a9e1b3c3425b84bb1ead) (ReplayFast.packedGroup 6 0x2a929a1c393072229024dad3432f0526c64d884f313695f0e9008f1aaf8300dc0cd81951751311662284f309de30fa622cc4509ee30e2bdfc4b91e05411e26484b9208d5e76a938a30ab170714ac557678bd24fbab7cc03522d602caab2c76b2df1487616694bf27f94236019921c82230444bb34a1f943e4234ab2578d89225e3430f4fbfa1f204ca7d3cfa71f7d40ce3c587850d6d35463c58d50a04f0d841ab878b1dcb1b3437a46f78eda1d8c37b48efa04e23bc81984531dc95dfebbf979caf7b29a459985bb16612a5e1a08a96af7706f42904ea59d4a53c6a78845d08c63dc29b5c5970ce24daabdcd6d508915edea0a85692cb1146628c8db6ae6b04540889735059156d613795b5150e16ec5e255b58b7e56d2bdad6d5089d5ece8a385f1a2e24bba2f6c5ed0be21bcc44c57b18f021bdabd7cbbf023e28dabd6c03923be49842c786faaf5752fc33d56d58bda5b52bd4c509095951f61ef8cbd28fa2af2bd3d6ef06ad5e9639a978aaf4757ccb7657a18f923f829c6c55d27195e7e67284631b1d40ce8138ee29f733ee4816841520653ee620d842120493edebc889289d6b3edc7dc845b1d695dfe2df977f189d5e76bbf8abaa56b1d5495a579ba8d6191abccd7912e095d2eba58b1ca6c711d49b19426af2f1e2c37a5795ac524c32bc9d4db089a112c38a96ccaf1b52b4a9e577da37a236a550caa117e555b628684b084a70db412982ce847f08fcbbe4a63af1a298a530d56d069a2982bc8c5650abe1752bc7c34718a55e361a38335160d2d265a484ef16855e2e3b2875d0de95e260bf9192acdf159cb37578795522adc1c08adeaf0b0e6460056fb8f025beabc1ca1b14ae0e0451457818386068252dd5cb14b616fc4e75569a08a55a2bbfc5bd0b722af2b05c55d2c155df6105856eae7f5b5c94e548ba21a542497651cb8ad2522a7c1c01523953a9e26584b71d4e115c7c156198ef2422aac5c1bf034154ce16d953293af1c24ac5400d883600321bec9d7071e0df2904c4912411464e0199192a4ab14b492a52438efe490aa38d48528e1570626a95c0a793010c9e442bf8e260afa03ec26700f950d613394348fdf099c3f746b58c6a5862177c2ef0d69038e344973e80bf017c07155d78a12157c227801f0ac212c249cc201127155d62d68770a8a70d1caeb400d8aea0032920c77b24815126a2491489ff71b5ca2947e7843e1f9a7cad74f164d299e5339574858b05bc1624f7d89863e525fecf7d1ff50cde5fe8bed066e30fa7cac4c91f294a060af9280aef7430c190577986962712bbbc56500320852bbacadd06962adabb9cc41073e28a2bb8c68b28be44c2bb7c345187d5db620e9024aed71a0c2745769867a4c52a6fcadd29be2ada162c2c506ed5d9e08a81d0857f0afc1b957658ce21672b58d6b103f9563672a84631cbd270e4e1958d07320dfc55849c393a6270c4e25763857a0dc28d8c2c709520b22162c243058a0dd2497c92f173946a68d491b0aec32eec4848bb4aebf0dfc60b546fa8de5c4a7d3cf3505ba3e9abaed75b1c0e1154707575b88c6115c7434bf796ea080c5fb575993fa2eb41cc8bc881ef57b42d1945d081103a607b80e903a15ba6b7487709ab3084c6ac8210adf751acb7d87330ee15d5e04b844aaeab42ac10a57538cf62602ba8c33b069209baba7c9eb07322d42ba6c12902560092ba5cb350732277aba4c3471639299e1a68347164d298e533833114c5471e1008213127308bc8e346eb8f12195c3758938a5db4bb424d57479f56087c72a5745838a026c8614317862e2d82ba1c38913f55d0625788daae7f0dbc08a82ce86fb0df41ca89f8ae7b0ddc0b7969d06e52fce55f833517e55cee87c812eae73080c91c46b38cf61acab9bd12f0a895b962b496e4ae6b0ed40e8542ba09641847fa942b1ed15cce7378e611c3250ac7215731802e1d02b97c58f2aba07e27cec21f1f391e9610f87a4abeb07e40fb855d2be95cb676082591dc15cae2ae85670d655ca62649428ae2b0d341a38a30a08b0d341a38c2a94475c545118a17071628ca2cec3d30b393bd68228ef4adef0ed41b696f6ae4f4574a174ec99e4e383c10f8ebc9d5f097412c8ec91bf6087c757504588ba4112b92d04d1cda109482f4ec984ba096476457238812102c6acc55d1ab13ece7d98e6d043e417a7e6d72304ba095c7e65723a042096c7e457219c0a23fc12d8e34ae3f07e40fb855f002611324ecc44913b2112ab8ed0211dc2118c80b571b9c0a38d412e8924a5eb57b4204940925e95c6624d95ed22914e8610993a104215c5e0a586d7056e0c92511c37d072e288ab8ac39507420e2460656dbadb630b41c58c00ae271e0c3a056db872e0df460b414d8d9605328d3d1a72db55c464a0806d138d5c3e4b1806d15955c36b6b8324ae1713743b85709812a0942b83c7170e264e92b82c57f0c395c0e2c291389f2b3df47ca57018ed61d8437c5373a6e6445ab7fc5a32bd55bf63b681cd09d55be63b296f8adf751ac37a56f98bee5b5ab7bc1d102225a72a28c71928a124f62c3893d0d755bd634191bc8f331e64886519b8cf6466ab79d401081d5bae00f80d29e1f42ac1084219a38e0862702d6eb1c0a109478756f1a8f24dbcaae8356addf1e04af956bf83ee07e400896be95430cc455056eda38e085ab75ceff1e0e)) (q (ReplayFast.packedGroup 6 0x2b1691c9597101a1174b36421b8cce086c07b829129d657ac5628c6ca9d71e249b791a52be6471a562c21b0cce03dc21c8291289d086e10d94eb0f12199c9b791a52be603dc14c93b3091a13d48fd421ba9d6199c10d86672cb61e2437e86cb091a2b142778ac2a9d7199c246972f091a03dc14c8291117655a41d494eaae5f596caa7821b81ee09ac10d56ed815a02a494e56db9cbe3eb410f903eacb7596c81684271ca9596e21084231cb95696817902b08ca3b8aa93c91314c553060589466a9275bfc2b794932ed54c8656b84f315b94536bba8347069a30fa87bc68309553e3612280b09caf395cbb68e5499b304a43a44245811e09142fb4b0d807e477a54bd74715662a1c19f8aca94c72e3454b9320919f549c7c640f781ee298c3c588cf19b107fe02190f681ef07fc07b8a630df65bb4b104a63adda596a0ffd7cb2b4a530407b81ff230e0a9cb6d878b1aa2469437e848b01ea298c35f86cb21ba56eca7b8fb914d22cc458e8b09043e2c348a68570adb75694b2dc1ff295d59362de8b4cab4b123cad294c181ee123424881ff0b8a461ca608d512722298c3658e5d1caa108459684ef165553060ff848d295d4376ac68dfe81ef5bb46a390dd0f1607fcb7691870cce5e4415394c10916539c07a964d28ce298c07b91492af25d24534564d8f165f2c87f844d08925f4c00c850f2f45584e536860514e14376b76965e97e713dc137440f8142469a0ffc40f03fe1e2c5f98cd98df6461c33082a729ce1cfc30f4bf3881e233e2bf865d230e0a9c24797910c39103eb7681ff21ba1becb1081ff0f16437437e86cb0d921bec6a896ed2fb63364582858f2c265cbc179918700225f5414e840f119e5c6cb6d91fb1ea92a865f98347154143768c396ed03fe1e2c09b970321ba59342c297d500265a6c33382a72f2217540f394e728d61694b2d8251242e5cdab76d1872f0558d605280a3129d5026951861ea7973f34aa7537392c613dc4ae4fcd89ea3f32828c0a31e55411627096de863313cc52741ff83fe461c247848b063222ecab48eef86f24524a754379abda502218cc1ff230e0a7406381e706f2122c24897cb1dde187cadc87850aa21cdc9c390f70b16004402181f9235a55ccb6782ff06325bb27e6c4f915b93bbe7e690ff20a10de607a81fe849b044416541ff83fe461cbe582a7053a1e3c246863325e6198429f824d06f222ec636910d26e657a21bccfcd261a4142126c1ff230e0a9c3c797cb053a18cc979853f1b3657a4246803f286a480463685ad051507febce824d230e41141bc80b503fe51f445d961300864e746f590e32ef51a8ea2e8c6c83ff46440ff95c9273a5f2416886a31ddd0de68c382a7049a1e148548489091a02d41bc87412b3e4144a3e88bb2ad20bfcb1a94ea86f342a48c38b0513b2414445d956906f253aa828d19128cd09361269045a30e2452126d79d230e0a9c24497e5049a50848288abd12c62bbc82d8ad2849b461c153979d016a122424697e3049a22ec8229191273a4f2abf2c1ff2fc75e748c382a7091a02d4bf297e323220934a3e88bb208a0bfc15b8a2329dd09368c3824cafcb461c153979d016a1234a10919129de55a4b8e57e3a30e0a9cbce80b5091212348c88b0505e6093445d90452797445ca7797232796028c702424d853a3f34be4827f04995e768c3979c9e733ce4750825b1ed50ca654d8ab706522a2a738c4271ce15306b80858129815d1eba88c2b06862eb210dd4f704365d1cac68463043e3eb2b94d7291eae13348185777a82215bab96d6d706455026a2e8409281216ac1915573a6a64fdc14552e18c7a243a75dc6cb081d37e624880b4921f0344145424dad6655ca10dd72d1bf2088410d8eba849709fc970829d121e0934bbb824aafc30f3c0de91b6a5c309fc97057dfadae0c7abeec58523c9596ebe9878d283a4544b2d82a0afb7163c89c57d98aee15ec81f57d7843e3ea2b94c4c909963d7aa14c5810ba53fbeb458d3e9ddf3bac7778dff1dc63b3c36e97288d471a8c7f7825d2046132480b46a3a8520974351572d9dd637fc10f8eb09f9b3f34b968eec808b011486d57d58c8e1e043568156afa70a9cbe9829ca853405c8118e5320a250a47f546a3a5d6397c81786a3208148de03581d9246d5f4e075828aad43210c36e96a09fdf4104264902e8d47557c3388fee8d3b1a8c2aa869ca54b4a947f057d1a5de455c9f956d9adb23bbabe7c8992e092e361a08347066a2e32be6d1ad0541346e93e801b1a35440e85e91032b8516b688690bd09ca139c2d691029caf108c20a8e56af970ecc1dc829cabd70ea4108944f04260524af557c9af92109c211919120595f2672e919108423952905c0c724155f1e08882ccaf3b199c153542d8c1250b260fc385073e307a14fc29f24765e0e2479773891a0a9aa8ac0ed2df10a7e07c829ea6875c1c1b94f8daf3a302c1c68c52925b24b4bb98bb09efb4d0c616839f14490a7e130803923a601d40298051053e0d7c1b082eb25720a94781c48d00f50a7e01c807500a2474c03d826127aa4d84a3c828b091a0a9214ec29d09220a7a13cc0bf040609e440587ca875b12ec836845d1e0500767c6801d098e0eb200ecf8d003a54525fecf7d17f91b1605086c499a730ac2dd8c28936b26d4bc18cd318815f165668ab30702) (q (ReplayFast.packedGroup 6 0x3ace700821f1d65034e04480d2a88b5114a554d119a2209b448a4d119a2254cc39f93f09a2309b43308d112a6556765ea923717954c86a288311225d26364c69320aaeb072c19c48d3802e51acb1e48638d4e4e9206dc1d901b51dd63ba872a8e63084c2d4918d2ae911ae235873110c6234a571cae304dd254e0358952ab13184cb5c55738f161bf2a99c6610591046e145811b2d1d301e32e80f0945728ac1c28c06aa4b4c1c04d4d8b8eee362aa4cd34d2931412687f904884a702541295363885e4d8aa71c2592a651c6e2f3871aa94b1e2cb3f54538ef2577a9cac6812d4d4a1e0ea928687f70f4c1fd535183ae514a988d3112d61479e04793508e5b0e4c39650778f025cc215dc2bb2dae0c8c8d69076a3b334fc2f594a4a3770e6c1cf8b46942f2bfc50083a117b11af61cd837d0706285a344c10d0d7a1a241634f1583c60ab2190d59706410b2613681ff0591243e986890e8dcb02844b542c984da187c65287852f9e0b24193939905a2582cadc84130bf2120c80083b3254602d42c582eb23764644ac4861d27ee005401385e52bd21afc46d91e72c6a3c549ca806b23b205444d986e50dba3aa29cace111c1a24dc53a8e02a3cf29ac4f18b4312d62d1403585bb23cd3c5656789cb12ba2b6c56e80c10c4e3c52271c4e303a10b269cc826d2c16187cadc82ff0b1646ec00a82a726a64fdcb05861f07661e1cbf083cf29a6070416482a085470ee4151435bab3a0d6a800c26d054d0b26b659572822b0b2c1648115236d2be61be8b9d2e862be2652c7850a7a4002487d395194a18f4a71890e8e9308041178748a9c7006410b42d585aa538aa8dc43909061042947c0c122f94406021910095c70d2c4fd498d89ee13bc5714953aa4a546c4c6837f12a545f60ea80a122f931363aa928e878b14ac1e24ba5989a2e9451957a18efe0f2481d883503725e8204dc16901353136297853918992e962968a2c94072e945018bb2919f233c463580f802a484688d8567242160361da82c6b017015c2179404b013422c51a580783c60682c02cc630b763192a4ccd6f2931233e27c88ceadff5bfcae195d880b7016c06958038e661ce4adb58018022477abffd469260d307e4e884f71395288660f8a5f070e288218bc12b062d5e1625588daaebf004c0fe504793a202844b14bdfa08e2f7ab75d12d22025bac09a570b8d065c2aa81c54d0bca1862118c36504614e768e5938d0b0e583ca868480a6f702a4056802499b308041178cd8a6570c349bd44d1973e2eb41bf89fc899f2ec4602838514510c9626884cf21f904b69ce812d02120c92983c1c703820682956c47d087109069c98241089d0dbe187831106de4ab40e851a9959a26ac62e923718f1361e9838d872a0629026c3c39f070a305a463cd872ebe46a4bc246e58ef616ec46386e4a3530d8c1c68d86925f30a463c8399147923f663d839f147d033e067932b11fa46a2067c8fd125e4caa031c371038a018a065c0cb019d5ff62f295710ee15fee1bd8a18aff30a5c1b057f78222534abfad4e7092505ce0b99394afe71cfc9c4572fa7de5cbab4cd69909d15fc680684571dbd5fbe1db828506265fb60cd819503a15fae24d974922195a1600996848e371cdc343871aaed31684a9e570ba39e142cb8597689983108c20a8cc0afd3443463657e79326253c1bf898aafcb0e0449d57e3ae3231b28d1d41123451a2634492d886df07441b797c6afab294c514894f20ba290abe4d0c306495e76500852f17a55e0e9768c6caeeb2b7c4e5839f15155db697082a4aed75a3c15257698d064702974d2e915d924d629a853313a512d625a8934aebf5d7c6165665adae59924a3c9c300e201ac4a355b185da04c260ed5b118820dec60e575985160a92928d2512a755d2e561806b134142763af974aa1034e4ca849758926b24d484084b721395d661b983710d0e517a9bfc5bb0c913c8683e8f2108ae424a071d37f01c55d2e3b2876b2dd15d26a8493932261038e1098f0f01c624e2ac1c1172b05590e1d89642ae6b028406e4d698c4e35a2928d2510c912956a84940d22610c6618c8a54adbb4e4c2a24be9aa9a0a7a5b2cb651562080c5f456998eca1dac3b696e8ad2f5cd4165554d852e01eaa6fc34f053d463e97090bd11ed34feb4b8d3ea12f115c23190969e2709bc1a58bae897f12fc22a84631e25423e10989390e1e0804117821304223c3c49c801900365a62835d18f1cf611947014e8387120e8460b441f9d06423c835841f210951b6a368fd099db1a4c676826ea0b72cac61189a118ce416c62a4f1fadba3c7caa68f0a866f0cdca6f57479e2e115478346e38dc21b8c7944f6d853a196414542d585aa0b8c16b8f4885ab3db416a8ff880c709041b881c700c5511600a9444866b0cd450757458d02244ab5ed6bd1c1a108470156bd8846109c78356b3ad665d2a042d6bd01095cde00d80d302213aee3648ebaa62b4c54bb4832d17d55cbe23c81d097cb0d1c19a8be4acdb25944ad838112b12c564ef838d1629596e2318e76ac1b067c9495521aa0a54844a44f7d9efa5d62af5c25d2b4b05fc4f6559783965d1281ed5a51dd33ba4230846320793ba6776845f1dd142be7e7825b2099412696c93932b3d3bc68578ef1209a119482454eb808658327a3c2db05ca3d1a10dc6610435) (ReplayFast.packedGroup 6 0x50f4b0989eb0f161b2c28089e92d16277c247848312862784060883d07721dc4a3889ed0eee26f430285f1120520f628089e92c2627acb4589df091e250c24189e10182275441e89dd0efe5a7241ed43d0906278424789430d961e2c1d993f10ee251c44f686050eee54c4be888b307e20f64272850b13cd171e1bc91488a03584c4f586cb0f1612444a181d9091a277c036848913c203042e3850127e215444ee81bf2b860fc48a387af10d211cc3a7969c8b8f12444a1943d0ee20cbc1d996fd13aa27741f8883c8a03124405a8489287a1234365878b0ed2598428094a90aba171cb6797972c42246e03d93268a031c042928491128612244f084950a16279c21e85011236221ab09c4f913be584c24689e8ad3b40ec4de550b8c4e542ab09c4f913be123c4a184832c262782a1ed43d13be5a2e27a89e2ac370a24a9f543da87a123c4a1543d89062784a1e848d13d2584e91b89bcaa6f03040ec834b2a82512ea9c88390f6e21bca2580dea87b12344f4943d13d227ac24794791286120c4f080c12c2654dc4f65613a4b61aacbe655378c4a1ddc302864b11661edc48189bca87b50f424189e0a87b26f4247894300d607642d886250182451c3d787b710d222cc2388649287a10cc05a84552d39119e30287770c9654dc233558f8bd2563aa93d5272c260d54247954eac270ecc02181e5026603ac87c552f808607941d98fbeaa4f010c0f283b301d643e409983551f995216216935aa16f0c7c340856e9ba35214b6342378bc208da6c9d52728f924c6a97893099eb37446c98cf4a073455c9644ed7a16e40ac25b90388b6716cc34d4ec79dae538c76355eb80f603daad4c5a3085a5972acfc53f25e5508eb458d3e84ff0b74a11424b84fe092c548426984d249dca5c84912859564e32d9798a85b09b44878661054e0d54bf993f09cff108c73f540989e22962875d2a32cfd243e1368661121d39fe20a8e7e921f243c48a835505913f4618a8212921f187cb058493122a0d3c1508ca5121e52e48c74fbda52658349794ec9a81202d2759ca732b523c2a50fca1f29dd06260ea80a103111cc651a80c313e5150ea169612849b09341b6c48b091e0bacbf1424d849a03d4983943703be0d7c1498b01079a50bc0b692170352124424785430e624644a57836d2795381644288aa962b3e747e8436d86da3b24b408fb293b3096c759424d8916123c07a824d2c363294acf964b2ff5093612680f505260d3c247848b286e1244b2582eb1ab23814b408fbd21d62c54b1489d92ff543ae82f8efb014a296a7decb09293e2bcc53482031f793816247964b09223814a7796bd04ba5b8c0bf8a5b2106108c7494e05891e52ba690c4f914dd093624781e706be03ac12694ad0f0a32946db97e8849b50dc07a835f0602123c24584912c960bac875824d09365c8c7028e1d1c6a107caf58924849b3484af6824d1c0a387471a841f2b262492875d6b32d023dac82f906321d63fdaa1bc48f052e0a3c175978306bd328e2de8ca29b67157c2264a1f943e47742dc88ec9627308c1ca8a3694bf297c62983a114612c06ac58db32b164b6a04ac30f012a074257dcafb09e22c0257cca3f09e628e235ed43716490df61be86bd16262be2c08c17f1e1160168ea8fbaaff74c9c0a88ea4840f166410357bf9bfa01cc727575d8bb25e442bf95571f6e51aca9e574397aa18145ec5725979218145e256e791ce3a9426a9742ad67550cb5996b18e1e586e3c28740ab5329ccbdf53798df64de435d54ffa9fe1cd488555a58f0a539aabfcc63184651b4abf44d189a253eea7d83912ff553f625c8e74a64f5d74b584f2198e616ec63848ed9e4253f44764bed86062a52195d32706760cac5f655a38e1e5b1a909c40b2426102252dca5b138e28fc2dd8a3caad7568cab59804aaff56a462a458daafe272a1f5c58d07d5564e39395a4a973162cac9436d9d920db2a36cb2b0c12318a857c55d2c350936126892486db5c94a5c825b28da42ba126c8ff04ae381204ac09506da5b9cbe3411182220932c06c2dd20c12d7e5af980d210a15e4841580d8ae615d484357bd9d2e0b947134e839d063de2a7dd4fb1449593687d98109d070b948434b15962a3a0c520838b14312c5658a8b34abd71c9caf5424d849a52fc75b549fb01a5ef4a4f964cae8f1444bab50cfa19e5d1c84bd09708ba41c2589cb13070a2772a74d27105164b84a7450579dea415a7cecf9d1c611e762be879cae9f417c7cb82e52145433e86790971e4d1af635e8af894bf5d3c1cb839514bd1a662ba8698b0271bcc2ec5811857e15ba669d77f19a56036537949f14d15f86564860515995d9607e97648d331b7434c425383a2044412954658c865192896c9610c0a25926efcddf225a0654a004ab187060e7455857cfa09e3fcc16e8f60ae870b7487657318cca5b52b21c1d92c853e8628b844a9d933abc7d082571d913e867f38fa1043e38fa759ceb31df15b5e7ee80811e115ae674b845f1d21392e727845f1c95425673d90951ce53e1622f84551f095ac673d8e732d3b11747014d61a2923582a6cc0b5033a5362151c3b305453adec06969c9d6b3ad422984611d6d3e8e79882dd1f455a9e16d82e51e5d59fe246861e9a2334449cc563dac16085aaefc6612a6709b430f4d118cc234441368355054d)))) (q (q (ReplayFast.packedGroup 6 0xd947205203a4060c7a4f8c26b288a59ac17b826b13e2064c0cc959101ed52468f288992fbd4076bbc89d09f533fac7298fa9203a581c80c49f187720ecc4f841099eda4af41ed876102113db67b682a69d8309841358ec0a7a346749e882eb121d51c62c38567300550fe0f384a929cd50f69f6970903411a260b5868906e14f4e83c908709823de2141c2832b09138e2718770a73315f4350475f862a1d7c149835ea6d75a640e696e89d8760447bc46859de63bf477c8ed126d63b0a18bc3172e750dbe342836ea6af4dbcb7d47a9810200bc07e817f0f2a1ea21d5c3af07562c1a945d28b292226fa945c11f298d498e1a3834d181548fe299943ea3631614aee4fd18d921b541ae475f8eca1d7c49c8fd086231d7c1888eb6a2af10f492f91572481444644d86170c265e6a44dc6ad1ba22472199c77f07560ccc360889b120d19162978644a13b427427250c984d60bac8cb501589aa5a1a806c4d508265a1a803c2f702613fc614780f69ea709ac07b4edf84da03da728c0f90862353202ac0552221243e4878ff11dbe4d5c89a8e512b92053c7a94ff9b00249f2161c5a3219108fe0f981f1047a0b0c11f4edf9dbe40548d880f51dbe40327e3d1d104353b7e136890f03fe0bfa487d2631ff20bdc7a9923f04e23b7c0bf928b26ae09a47e382570a0206a4803890f285e5d9cbf8535784da48fa945d5c7247d498e9cc923fa47e46c480a525b84c24642927c509261948fe07a900da02a09ac8c89007007e02cc047845520192096412829ea36301cc76f518bad060a7a848d0911d2a108473e50918846109c8425065a0ca0e7c1cc8a84a0cb26fc1c989c49f0b44c424d4f4da262378c8d8482ba15619f23fcd33506ca1fe441583a69e8f5ed400f95e89dff498c4834e8185aa353e7a394e51ebd33d6b769035064530c6618833d2edd30c6137834b17612c5e27489eda9c2562a167c209059d0cae131975882af1d7c0ab432986560ca24f5c1c92f0127a639d87350d5a50442e949e784c25daa4f2c73b0e6a19ecbbb49e3a8ee5e124f0d0af0b1e5ad24efd4e911ed24c63a38745215e163c05c491fabca3e147ba84591ee1246e7a684551e950426b4782a081cb042407247138c4e54da2e5c5cb2f151b163be98088cab46f425a465181f203da1b7c36f2d2d18d62b0855d27a5159e3c185810e66184432896b72eed142e07c80391a99101e91b8c3085475a2407b41c38cb65c120a6d5f3029903c61518d8301e1051627296fd09521dc2078c0f1080e0a8c20994af0f1655e4bfa854f03861dbc26f81452b8623d4b49924f0a16151226fd6210b0658220a2c6cb0f16104cbfa854f0ede1d9c0e2969109ca051424984df0a8a12c4285d67324b5137e2a796950a12187c07c8467835a4c9c20e842320ca117477f41c3aaf2104ca57840701e21e2cbfa854f0d96070c0e581cd0ee212a423384e48953142c6db4467829207340e2854f0f16104c26f9679290a424431a855d0ace12a20e1d579082652bc151840701e21e2cbfa854f0a02570ca7a81c307660ee41da810108420f8c58f956315ea2d0c0e989308387570ca7a88f50d965a4c2a2953d08cd03c620382a3082652bcabc8491016a03c43c581c30a7a196436586552b861394b7e81452bd1195636595bf07ce18d4ade8467123e196c9f5463591ea5a7c0e685a32f4a169a233c6cb2b7e137cade844908ce33d408044678d961dc4a4997a483871e2c3658551037e070cae188f5118a53d432c86830ee2172c38696092f721ccc46640f18546124405a8407082652bc3c595790d96119c2a881bf0386570c47a94f50c6a19640784635a9ea56fcbdc95bd0c422332078c78b0aa2070c3b886830922145438a88cd0b96353ca1680f088cf55e420994af0546101c280878b0d961514945846711ea1394b4f81490aba168c84884a9ac120be435d446789221e2c36584130a1619643b8912f07665bf4a7a810107c625ac59b8b47163e2c5c06086c4880f13d41518413295e55e424580b50a021e2c365896b03a601b423384890c6a2784365870d0e121c2ca3b840708ea005c25446358d96515c31a847709534facb828d471235119e280848b12d612245a380a11686181421f8a6a8547104ca57878b2af21b2c95181e325f6567c29284f5168e0a8c23384890916277c5a1861f12d618140ec806d09521c4c38b9477080e15bc32a858f2c1119564b584131a8e29ac03d843f013a4c9a254c4890ed21d9c3c584a90cf659ccb0444a98f16567c951918b231a122424585d52c121aecae882a688cf1da43b3878b2b3e078c95186cb0826119c8c694a90d0636dca6a947688cf1da4365878b2b3e104cadf8b3716824a8c5a381e302d61c4c38b94770ade50042d190912c120c9c34686bb280657445a18b1f14d612443bc8071211625aa151c4f516822d1c3c586cb05462cdc233877107720ed457a9495162d119e20986cb2b7e52f459b8b410c4a119c5a1862d0c5e195425494a901265822233c5070842119a151cb470f161b2c244848b168625ac302877703b201b415187710c4a18f43258af5116602fc9ab49e185461dc24efc7690ece17ec23a8db709c927768a389d5887a1ebc434925e937b10f492f49438ce203f4740483d817e18a491f45018a02279427789e28be31ddc30292ee8a03) (ReplayFast.packedGroup 6 0x9f489c855d2e0608942bc822d08be09cc79f860901ea109468587e71e5a441402c96c1016908b617b825523223cec13e9703044a10941e882f90ae60bac79b867103de15e4116821f0b320c1c06a82a10c82170c3018bda860f00b421286090f4909f62fc8f3904b2097474d422d85ee3cb414e834f1ab108967b482591e81088e73082591c6507fe7138e4f1d2e464c73d41e5876234248a141b3891e04460d98110830f4fd43038777245d04460c3941d01d654bc0f28111045a0a4c0c3848b01ea03e414b827d03fe582457d41e5852e04da088c36b045a0a4c1d981e5030e1e34248848b01d60d4c088832701ea03e414b9191026e49dc54895c92bea2d7c18383d507e6088c598822517890fce594822517790f565848225171d0c1e5798b55044b089418389d91d5e2c52183d74f1f66087cbde4225883e3e9a111c13b0186080cb3b914307aa202440687f1103e21bc112822306160c1c361929b0b6a1d3433a81ef26360fcc42585df1125107e4ec8eaf1f3a3e7a1b5c48b01ea03e414b9527232249dc0fb81f90026157c22697fa83ff464409b927703fd09f68c8813703ee07e4008855d081a249420f82e51c3908b614b93e083ff2a440fb81f9299e5c820d9ce85030f597c0c381b303fe08b407a80f91c7908b614b94ae83ff061c14b8d21030e3f6c0d984f901ea0a4c53f81ff0c12274432480a511662194a398adc8367061c7ed80f509160a4c14b8491293e16f42dc860915a629fc0ff81b32b9507fe3c992a31e2e2bbc1b58aae8367527c052864515ce06cc963880d10ca51ccab541b3845608b49c98aae830f553c253848b1fb607fc7908491052e527c13e82930b762dd40e9873104de0e6c08f924d1002200c3ff87c90fae21bc8ad8187247206cc10f815a8e6312440ff8fdb052e527c07a80f90c1209f42458f21014a0a4c2dd8b750c8a2b1c25387930e62187cab0853d0e1a0d3c65291c717ee563cb108eb51d711cc67768e0f069e087c6ac8ebc894f0a5c07c8389864e03da0ffcfdb0f26597c2458293052e0e240ff832726750e26084860908762ccc5948a6915e640e492041ff84fa3f6c07a80eb2cbe122c149829703ca0ecc32488ad116622a440f886f22b607fc5998b2914d22bcc27988dd25964a6c91c8b2d16122cbc1f882010296378c2538da509360744a2f8f4c83ff0a5c0528eeb1e4e3be41c4919124ee07fc2c593e105d63c1c7548f290c361354607427d9fb6122c149829711ca4a8c51a8501147e27cc4e387310c121dec9bf83f304fa22cc508820110de13cc96592c9253628e451d843b07e2378c6d2849b2ee21482472cfdb2cbe122c14982970922187cb408f5f11ca28d42808a3f14b627cc4e3873114820d341f9836b0a0e40fc5088a1914760d3c548939291cb3f6c7af8491052e03d407596810c3e1e4cb2f848b052607944728b011e42189c32588b310de400c5ba85bb14f1400e965959f158d3c8662d85bb15812b1e7908ac696030ecc324903f116621bc5cc8b01165252045794b01a0be3c9c12b8fe721be2c027edc49118ed3e8612b85009c7b01c47068fa11d2639ac82282571c793e8612e8e6a93b309644ec4f87a7c21bd278bd2bd2a4e5a0a742c3552839373616881309b37575c86b8013002a5eda085c08d04c602da072c0e529550426085845508b204248e8907c8213042c22e845523a23c1c0848f770bdf03d44f841098216115422e8f070bde3734a1a803f020209ac05a94d91b36072c7428e79223e0422742c14f2059373601f93db209650d47ed8259210a204c864900290270b9407e8671102535be17591308bdf115422e80f51e0d042e2fc810b1e2e474484b412f882a4f72085c0f5021609ac05a410b81ea4744838845f2126042c7c38dcd032e06740a895911d09042e6e6803d033e04bc072c10b01ca35ba28cc19f21c658320e4c1c90a310a0e2f782829f17076c92349df81a2277a714c1bf1f15142e3c2930e86231dac18842a3885e38a20d7d3e10545016602c81ae82df05bcbb14097812e3e82218c4310a15411624894b89f1b3e3405a4d1b9a3643c27cdc58127293e661da973c8a3306f428c4f918cba5bfa120d0fb04813e2e0e590448c371244a5c90fb23e2186a7c0c26d2cfd3dee0608161087a06243e78869110611c43aa88a09ebf1dec3bb8c7a9527419455f8a930722274a7a2d1a526de17da3f1d3470a1215a42fd84b12816044a2b9c57326be1f8c7cd8573298e3dea764c03f01ea09acb57424b84c2092a756c0ef1d9138a623a94268fc752842c5826d0ae63dec8de84570c3a17a47c545738ae610cc6a385738ae600ec71445738ae6571c7cd4573a3223e646658ead0ae605647af45738ae600a41938591008e467413093d105a243f47a281ef06ca020499a85e10ff61ff442893a91f020f4c026859726361e7c3f193c71f2146f6a6a8ead04d646f2a6ac6611f364744a7051bd8cc23e6c8e88f7b092200fca6a4f919f22135c07d866b237953a6b9885eca9cb162c30e54e188c63deaa6ac46308aa3ab4b578f8aa98f118c75654a184e23ab29afc03f04d603d4b578f8b04e23e6c22a8f7a9ae701349af931a8ba315fca5085d12ed24e3203bc0771ae6014402996c0a97b0804117934d00b20174b6054a9a22e5b2ca2e5493a4e24b84ad994e8a88b)) (q (ReplayFast.packedGroup 6 0x107e2308e6887ab38cc6fd84611c750c962808a2304ae1c747018dfd2b823842031c16f00c509a60a8800484731e744914059abce252a002c00500b209a42c591e104da00441aa829d06a250b433080eb241258f4145422d8b1609b403ec5e9269d01668e882f905ee15cc02c82eb1ea219c40028355053e389c03e86d905a23de4b7183d4820714247828f46800b0c94665832504d60c9401f81fb0aba08b417b805905f234cc03e8005049a5abc7c48f7907a2107c04e85731f2e15d41758f510ce207bc69a8f6b05a2129ca1a80b3027244147a1807f1e6a0d942f185991032225408187f72c8608e220fc22d05f20bdc02c8d3300fa00141268325007e15cc7cb8e27227609ac6658ec90aba107c10f8f35220a129ea6c891e883f1b744b14325a3a2016411682f71d560bac19285b329e10c9617b822d000a01f402c96e31ef2389c01482f90ae63e5c1758f511ed60b4420f8301064a20fc253441f8ae63de4014841f094f3f0c491441f86be3dac7a88f4306ca15cc41f881127823e3c12b87f3233e3e24423882d07760e8c1d28179030a1c7469c8f92864b204486391d505623cd41258f42845b162c13691e1008e107c688920905d6186c24897cb04d2004c138800500fa0be417b857305a20c9c24381b30c3e4ce4be9835f0e3a0c54bc681a9094e3d247b08f691ece19c42bb8325045a3862253d1dd0dba23b220fc26d2f9609a4138858b05ee107c0d485952859107e17b82eb00fa00142c5827104da47840088013008e09a420f82f9094d165624892092f1a1d7c0d997d2894f15cc168942d0cc206cc30d861f2a861c747a48e191ec23da48f786710aee08b220fd7cb08263874a16866103665014a66861b06be5f4c18a978d0352287a002c03b00fa016417c82f70ae60bac16893971ea23dac7cb8f7916be19c436e84211f864cbc8a988b7000600c440882b51d5600141b18f4307e7458413396d080fb01f4b31807d0cba16141aa835104da09a41f991f71a224824be943f38cba555c8d897d280fb016417c82f70ae60bac1688f510ce201f420f8f79094e1b641f9923b1c4d129e03e965e883f01f4b2543f388460f5203ec66708260be417b857300b20bac7a8867105a201f436c8355053e389c1ea84331ef10f567e1955e80fb0bdc02c807d26c2389a03ec05905ee16148f28f350ba6168c7bf804f0b26104c17c857305d63d4433882d108663de47e194172abe20fc3cb938a80b30164231807c816f03e4889936280fb0bdc17580b71d3a016417c857300fa0f541f98e9a87ab0bac2d983d480b30bdc02c80b723a23a8a02cc41f23a2129c1ea807d00b20be417b857305d60b442ca85b3a61a58a413091b28b2b04043938f3b08ca1fe41b294e31eea05e49b691fd01f61424b2c8f050a8a1e14341441f85ee0bac20f44a7816e0be417b857305d619c40398e9c883f47447a543d5816e0bdc2fc91d11d490e9e2c28f5a816f332c89e8ec9007e0be417b857300fa1c9c02c857905d60b44084891b03de19c41ea8267011a50d48b080b70922157c0bc93ed06c64b541d38a7111f22d3c41485fd27790f5633887270af20b4420f8f711e76439c1b283d5194e229445b85b30c1d107e22a8f3d07e71324a7143d58fe62044338800a844b00fc135925880fb0bdc03e822507873b247b2436b84ce17d4bca93ec844b01f413582f7232211547b0407d85ee01f4102d1d11ec101f617b830680b30be417b85730af20bac168825500b208147a481ef0ce2496c7b083d100fa3da4a0c85851c32199c8f794170846557c41f88430db222742e986a10b2618043f2407d85ee081417c85731a2e016412a82251c3249742af836b00fa4fb21b5c2f7040a016492d8f61060f118c7504111853e044403d422584963cc492d8f610af20c1c06a943501463a82102c05904aa0be417b857305d60b4412e91912f96092c1128f331d463d2c3f79703227219c41398f770abe15849f683632c5201f470d82050fd6205415a93c101f612c47b9422580b2092c12a97cb04ba0be417b85730af20bac112867106d5089602c824b04aa5f2c17c82f70ae609742bc82eb044a0dae74e8f2f0fde5c0c89c82731e9e157c9f6807d1c2e109430487e6845b1a8490688ca844b0be417b857309920bdc11282f90ae61c9c2bc82d10d4222f44229416844b097402c825505ee089411694192e0637da116d7cb05ee389475480ed22d644ec03e93ae844b0164125825523220be417b85730e4e097417582d1044a37dc74c803924ba16642af8561045a09f607c916a845b0954be582512c5208b478f945f095612c431180e91f0508b60f783d10af21a8445b86030fc908961e8805904960954be5919105f20bdc2b987270af20bac1689139011a157c2b0825106c658a403e8e130b32089411685df1d92387a116c3d12ca22062112c5732ab63884350810526fa22da03ec2f701da01f40b58825033a564202cc2f704fa027412a82f90ae615e417582d1064e4644b819139044a157411681ed04b2178468c8d151ec23d2468b83d10ce2545470c845f1ece47bc465883f10861f942cc85971e623d8c8828059217a5b041a7889d0b2a19c42bc86a1265e1c8438f86db0b6e225c3e78831031e0f0c4e2422d84aa0bdc13e822d2a2a3852116c2f905ee15cc12a91911e76) (q (ReplayFast.packedGroup 6 0x15e4393823906ea4744701817f04ba177c3fc84d31c6639dc2fed24f264d0dd616880050826170c2ad86710e4e08e402b837502f247442fe42398066135411c45fd821638cc1118813044a39ca1bac5c30e4e0ad4209855b00ae001416891931996040400383751c66088c2f1c365094d0dd601f82eb22c2099ca1a83f30216157ca518375033a42b490587670951001e39385790ab6015c192800505d60b4473b84d329c638cc8b1836b000d170e15a80050ab6015c17c85c3199600fc73e85e302f2060c74884551d12023c284844b090e02c2085c03f0215178e73e857b082603f416884cb2119170e70891d108c639f215ac4130b86474415a45df805e05fc4a142b585f2015c1758937000a156c07e832505ee0b445af955b056a1c9c73e803307ca423441f838d28490ad617c805705ee556c1758937000a156c07e82d10bbe39f4746803307ca20fc4088873056a36041b284fd1c8211549868e888bbf0be402b82f72ab60bac49b855b000a0b44a7186a111be22f41b18845202a39d471992d307e6380a2e1c2f900ae0bac49b84130ab6001417b82d123a2556c2ef87270b85177e002855b01fa015c17c82d11cfa00cc2bd83e5211a20fc0bf88111c220ad48b194448b8715e4a7186a1117a211480a8e751c664b4c8b18e028b331234b37455b85d6015c19280050ab60544727455ba3a20bac17c85990ab6015c192800505a209a4bdf80f5007e39140198cb3121e1c9c2bc84551c8e023c05881790fc6443c72445b584d6360a2d9c0f528691666002805705d60544721455b85d6001419280570ab609a466597be8ab705447258e4484a32044128815126ba39aa253c9db04fd094626a82508057134c25382d10e4a250c2328ed2800f07bcae089430ce2001c01586a11cf639cc73c889d29c6177c719855b0b32092c716459da5d22b32253c02f094d145e2d1858521b1129e01580331c050e8e69d88da834307840d0424f8af215f4826424184c20a9a0fdcd41074501ce0eb8d3680af47440fd81f32276093c0398039000a0be417b805701f2236c120829f00ea45ac7c183cb2372145ca8c844e8483132c080407384c207ea02bc24100ae01cc0fd917707a20bac869800505f22fa42db936108261a1441f901480e707ec19280570482001417582d1005e01cc33884a7209a2fa49b0841314ea417a253c2eb064a090402b8073094e118c7e744a78ce2001407e857901f2118c04085e1000a00bc25342758f2a0124891407380e63fda02bc24103f600e400282eb05a2015c393827529c601cc1688ed301f2167490786dd26c23b6a2cec413082a353476a42758e4e09d476285b51d7d09d63938579005e05fc4a1807280af090401c8325000a0bac13a8fc51fba3b2c0bf91930826105488a80571fc509d612081fb064a093c00282eb05a209d486a8edd01fa0d943fa8817108a40345f44275807205fc09390050afa118480880f904ea423480a800901fe20fc80787970b6e4d848b585092012404c9bb844a84eb104c20a8d4d2011049e0bf802f01fa19c41b29175024d09060fd824f05d6090419282550072001417c82d1121e03f42d982751fd23cac1b2802f02fe049c3de87f31022358c8d5427584ea3f7c2318ecc84eb03f412a83650b3a341478580330b86049c0bc8183053e3c9407c83cb22d63e0c13a8ba88b8715ec3de87c10fe6210c11b83e500fe10549b18f108b3b03f4017817f266a2f5c093424f83f607cc192800505f244ec127859d11cd16ce77e904f08c6418a2cec1fb04c207cc89d8255064a001417582d120ae16742d980fd0b6a1c9c2e1836510261fd478c881702fe1f0c44445c39d96115c7f245b58ce200cc11c841317d116ce2d9900b08ae3b722d9c46308aa3b1a2cec59d1da6401422e8ffc8b3b16547ee8fd708ba3b122cad4e3102641ca253c5b723a6410c2ce8fae84a315f407e86711b41093e26688e683f754542e1829f07960d541d985b5007207ec2af832505f2506400282eb05a2178c2d980f922d6093c128807b17520a541b1816b21e6104c8c884a711ce165436e817f014625422f1d23b0b860c9414f835529be47e400282eb05f20bdc246803901f201d40298f8322d650648c8841303f615842af82d105424b84b47844d0ed63794b3e977d1362028c2ca45c3853e0d5401c81fb0ac24644a6f91f905f20bdc91d80f900ea56ac2e1848d01f201d40298f8305424b84b47876b2cfa5df459b8b4314d62d1491b896a8b870a7c1e58355076616d401c81fb0abe4644a0c8325000a0bac17c82d10b6603e48b5824f04a201ec5d4829502d643cc209850102fe165647390cf0dba23ec2ca45b5807207ec2af919129be47e4a0c8325000a0bac17c82f705a216dc07c85b523de2d7c03a916b009256ac2e19061209e4154b0a85e28b87170c829904308c63bca2e1c5c320963fcc2f1958126b9170e8f78b5f00660f9441f87970bc650ac2e18fb08bc72244236844d20ad16d607c85b48b8713cc89545b78072015c89045b5882635347ea45959dba3c2479586712cd1129e5af84a704ba3b6c794872711bd129e793908321465e2480943d59cde39848c98e42864b09b4134858b000a0bac17c82f7285a124482292090c36571c8f08271272e5f2c0d980112fa659d4bc681a91c460f541928e611c02) (ReplayFast.packedGroup 6 0x5b5c761804902ba00bc0938a0513de282c50381bb0a4a1c8c9188e052615035e07480d68463465c7848ec31f4108961358ec284470c041869804830b42049e940e9800a04c40c2800522da522486f825522f2010c0838fdd03da41340bc80e9200a24441b28223033e3c24b6b8a83120219c43059079020a4f040fd881707760a7c73d802900d21e7a111d04d20fe1d1c3948baa81d300148b6856121be095402181071fba04040139083279218d485d816b1f760c0418780e8830b00148b694890ac2437c12a8043020e3f748268101004e420c16d9005279218d485d8fbb06020c3cad8816b01d304fc73d80e902fb0a7c1e58ba8827f0d8c8ea87ed0fd221443fb919f20e64124236847525ce41a2083c00504c244d486f80d79cf605447bc4027800a4674586817d01ae09dc01381a9020e049e83f904d210e1d1c74187291415041e002919d02fa2c3409b8277004e06a48268101249639ec08380d723be00442c286f12c9e5fe40c2900505b2012e4df806b1289009e0be8005233a040409f8005026e09840be8005233a09dc8268e83210e2c34784810701ae477c01380150022492c7ee96d700964014266812680973f740f6904d1d0639ec9088fbb00965d240f7d07927a606ee1eb80ff162105f608380d7000a04dc8ef801500262c348ce82770b0a492c0be8ccf1c1e098471f8e6d08c23a3c0dd8e972f7a15f426a81271c9e5d6c18887ad29d24664a0a81ef243e3a2a0ddc17d000a492c5868e0f08c23a3c6678238830b00148ef80150622161409b82610de208949d582ef2ff255148c291b70dfe071c0aa417d82a2041e002813704c200148ef801104ee041c79a8b0d233a3de49258e27026e16147558f43010249f413993751ea209547b582312c9e1fec3788845282e15ca09fc6670499041e002924b04ee2c348ce91df002a004c00881370b0a09a47558f790456199c0f794f108c256a47c982511efd035e00291df004e005409b8b0d233a09dc2c2924b0b62088c6998e271ef23aac1e88f6b02f606140be8f93049e035c13086671e8607bc12685731f86248c41f8797027e3cd40258795020e145c7bf413f84ee00148ce82231ef2492c2c28b0d1d56199c0f791df004e34cc7b581851f2609347e18573124620fc408813704c23d0c008867d26ea0c041588f50820f3d0c7b58d351a6244acae684d7027e3e3c9aa81bb0fba22cc083864905520d9416d8ba6849b161400286f10499093e13b8223000a04dc127826984c23d0a127c277044600145868eab1ed606147c9919d2496389c699817923be00540098011049e3cd41348f7f2b5253c2134c22b1ef21064128cd3329e21eb433385ed27de1134a0a837708ee3e3ca5886f309b259bc1668f50849f00148ef8011026e16142d2967524fa593c147828d050e45cca9042398b0a1bc411c824da436365444c89e484730014378931f0cae1994ba9422586221a04177873b0e6a1dc43168d7c84470014586924b044605fc0a88e0e8447001492581511cd907fe036807112b907be20985d501cf168c0d6405785321712015c72704b2178a003c25904ba3b32002c26900ae0bac0ff964b04a2001c730800508c638041b584551cc90016128800700ae38c42f081ff2c96398417c8e6f000a0b442ad867108be39a4192824f19720bac17b846308aa38047329155007e023c3d6802b1cce088c0f780e7016107be7378e6109aa0f443388cb903de05e40ce819707aa22243de88730fca4c5c2c984d707ea5bcc73142238db21bcca77954681cf12442ec824c8057015c00381ff2c963984128845f1cd232e43f1400784a207fcb2580050ab6015c17c8007005639f422a8e8908c63b24708402bac960b4433885790e4e00ac26a845f04725704a7185df273205e471d8cb11bf622dc01f881110e609fc22a83631c6e023c058849101ce03cc1118e3909e24c5a111c08f2b064d1c87a979111fd00ae393867101fa38cc111836510264db42538e731c0605e4112400784a207fcb2580050ab6015c19282eb05f20bdc15a83750af21c9c1f995c1000e00ac73b43f382f2042c7114375ad7239f215ac25103fe592c02b82f9056a39f41ba84631c210dd602b82f904a207fcb2582eb07e6099ca1a810b22c6124496a90912d010ad6128855b000a0b4433885790e4e0ad445b84cd0d410ad612881ff2c96156c02b8325000a2044439827f06c60fcc15a8e0325a617f473a42b588c61154703930d249e13f42518e0884a307fcb25855b00ae0c9400282f91d2e39b473d82511c7e0ad4ae088890e521ef4747881110e609fc1b183f3264e4c3492784fd09463a2a128c2f9064a015c74b800503fe592c73d84d50afa156c3388e6d05a20d94093827f1c1e205c408803f0f8622dc4449399265e05e41d086d910263a1c0479259286e02c20ffc55b00ae0c9400282f90826094474b8e6d03fe38fc1b2827f102e211480a91d11cf507fe192805704a239b4209800505d60be417b82b523a207fa15ac17902fe042c7074251a3a20be402b82b51cde15e42ad8671082607bc00282eb05ee0b44730973307a2135480a86d9107e211c42188730f8a2274128858509e64c5c73383751c6217843f2859309a712342e9437580ae398422f8e69064a458c2fe42b58826156c02b8325000a0b4415a85c30ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9460d9825091231ddc978486597aa4f0c64d425191222da444a886504a2095461f8c31092230f45d892a30d6e310434886070c3e0d84820425184a22ec244acbb1051e2c7c44a8251945204c49fc839b04a122561478b1f092230f45d8878b254631041ce848b185e189c8c0959f1875224e1c29280912306cc5b4828f01f2001407b4865851e2c7a422c483159d20ae33386f10bb120a627c8af886d3057c1b44825a2660da40af8a50903304e40e848178a02075c0ea8966878b2a5c1378bbf13fa2f0c5cf8bad0efa04841e2481592f62f545d893091795040e330849304ca461cbb640d981b2040a034c0d900d11f8e06c87e282fb03640be481381b250fa271c0d909c5203606c8fbe862f036418b480981b24d5a400c0d928e101de06c80768ba303642e847ff81b22782254c0d909511fee06c89e48acf03642b347f981b227a23fbc0d921391fd606c882a812b036404a436f81b20dba3d1c0d90f451fbe06c975c8fdb036488047eb81b253fa3f4c0d91bbd1f9e06c97548fcb0364c09425381b2094a3e1c0d92b111f0606c91a28f7f0364a8147bd81b25c2a3ddc0d92fd91eae06c96ea8f530364bfb47a581b25ff23cfc0d92e5d1e7606c90f68f2b0364714477181b25bd23b7c0d92f8d1db606c97c08ed30364bda45ed81b217b23b1c0d92dbd1d7e06c921c8e9b0364b6a473181b25ee2394c0d92f551c8e06c97928e430364bd1471f81b236da37bc0d912791bce06c96e88d67036435946e581b2466a36dc0d91edd086606c82188d870364b6646b181b23c3a350c0d92d251a7e06c90aa8d0b0364b67468381b25b1233dc0d9288519d606c96788c8b0364a00463581b22ea2311c0d92b2117ce06c85f28b4f03642d345e581b2179230dc0d92bd1183e06c953c8c0703645b0460181b2534a2fec0d92599178e06c952c8bbf03649fe45c381b256da2cdc0d90d05156e06c867a8a2f0364add450d81b25042089c0d9022513f606c88c489b3036437944a781b245ca250c0d922150fd606c90f887e703643b841d181b207421ebc0d92dc10f566bc961e87875724002915087730364a5f8682876f036490e801f2e6d0ed61378a8b2b3a25ea1d9c1d925510e3608a91f086eb077431380c12896241a1b5caa1071a2f944e1436786b2243c1728f4b1c2e10947a7435985b20b6c2b9432599a65dfc55943118bd62432072c0d901c90c3e098839b060f047c10242f98d521ac42b742c1802a0b04bbd42f78992132c2b942ef800a18d40fe42eb800a0bfa159c00524c108e611c841d082a398211cd0430846398a102c20504723dac22a846305650ad6002835c85670f0c75042b180ce03da13fc0d92ea5094611c8f6b23a23d84128826b060d09a6a4888ba84a308e47b580f51d42118c8c88f60849f036432d975c849b162c03e423984724e5c70c423980ca08c613681ef01ed08be2f494e4844b1b343234223853a06cc1504007800e3fa412b8f2a83f7273c04f8a6c83df001493b41cf8b06519a0e6d6350dca14020ddcc410c0a30f20c2c9b70c0a26ca0bbc52f0b3504fe32c9570824f0a3c2494107a292513cb8b40e9800a465a06cc10701b20fa40744107808e03a2080c4ef194103663b680e9085607342758433086a08bc06c938326d2363465a821f131903a6074826d2f9503a6be580e90202041c1358cfc820f041c0808cab01b20984135812704c209acbcf84631b3a35746ba8365045e0ed41db821d17d9049e11783b5076e33a46708cdd19ca0c0c1b2821d1529041e083869f0ec61da43a0822f076a0edc1dc826b04c233a46708d011a0a3374393836516c9041e0748101020e118c09386f726d2363a093c3b3053d041e08080e908c602743b187690e8208bc1da83b31bda37cc6678d9d084a087c4e189eb1b3e35d415983592f3d03a606c8101227a5f2c136822f04021dbc0e783b70766199c9928155091e55ec2d18cc123f65e7a06cc3b70766035e0028356817b17a43dd40a7863213bc27b8a5881331cd439d893880d3504437e4067800a04da025c0052339012601380052106041c074804b0092019c12a826b12223f74b41918b06ae39ec180830d027e3eea033c04b009205ac083891101d200148cb81f9260e5a0ca1786351ed901260838fdd209a001403391971e12095c024406784aa4354024c1071fba41341938005004e03a4025812700d24014898807501ae0d9c84390790cde3de407f93d302f207b48418081005e4d640f787bd0f7e012486388730f56128405380d5017a026473d806701b2088c8e18a8081af4f4c5d14069824e041c7ee904d000a0d944808a8301ae095482681071fba03a47bc90d502ee39ec03580690f5105de0748f7901fa41340838fdd06ca012c0bc93d5053e421c1dd867103f5035e8cb8af704ae3c22025c0d7024e012a03ac00500e9049e0748f79209a001416c8e83200a01d69ed80152755012e03a8e7b01ae001482681071fba03a41188027210608944fc89bf00960d9410f90051f760a3c995407581ae001482681071fba03a41188f7903da04049ea8039053e3a0c14b83cb04d601d47c1916b17524354b6b8ec3009205dc01781270a1a07ba06bc005209a041c7ee80e904623de40f681012726035c9ea8039053e421c7418185051a43cc14b8299079609ac03a8ba921aa) (ReplayFast.packedGroup 6 0x2cb2171c22d042209b41388cf724f6369c0e18d2308c2372c018858b0992093420a8dcf2c02196c9a085d11b9256e49fb87370e7a1364a8f91c0838749ec116826d04e208440e182e3005e0efc6d384d5049b152412643bf842209c4136822d24f60b8c22b83bf10ba021c38d8d52877f0b8c0e184570106152c2a3889d077e217c22085591b2e0b9499e43bf877e1c6e2c5844f8cc24d4a1dfc7fd08ae354c22d8dad0a8e21e42518dab1b2e05fc12b8501233e4a8c1b1861f0e36544c22742e3838633bc26a80330aea0b8c4218d5e85c7198444e84d50c3e1c7467582e50dba1a720e1c2e319fe15fc32d81c327ee179c1df84d902a6339a171c4cd05c6373c32d857f03864fdc2f383bf09b2054c6c242e388ae020c6d8865b0afe152c2a3934103864fdc38e85dd0bce0efc22086d909b221746bf889d05c61a72358c6dd084213ea227c54b0a8e122459c4419882e248c1efd1252691093621096a11245084e3c5951e842308446fa821304e2341a109c2131bae08446fa826d042209346fa43898cc252e2109c213042237d422b927b1b710a6e9a490e9010d084e24182111bea09c4683826d0a96151c7c092a304262ce40528a46842708446fa8ca51f0108461088d07042611547648dd684270844683803f21de36e2108c46323a236e20b4c54b0a92013420c83f8829f485414696be81cf03e40ef849101ea053c1c492a3051e039c87886b1042605a40b6856504224e849c6844f120108460a78389051e039c109855d042200440ef86b121e203d49518491090e45749c690d71201039e1c4814f052e4a8c55083df04da16142c1848f052e23b430291fb01ce0a6a1efc389029e0a5c47692a3154209b43028e2e829f06cc07a81df07be0e24147826d029e46747fc89010f3e07f42ae855f21621f9a3cfc28f03be0044021821523d2562cb9385650f3d053e1ef8491029e123c8d8414f8712098413692a3123e246c49b82f1127a3a4c0a78f96927b124453085bd091e55a249bc91124c624dc1108e6d1c9e0d9471f4937a0be50e47f3491f864e3542480d3270442237a1efc0f503be12441c483df064e1614480947d113252440f882f123b65cfa1efc389254603d4193826d1c5e246c479890103960f7a48dc49114c218141a6978e920323cc489958b11ff0bc48b643df84c2077c193856103e6163c6c983df2d864b643b748fb868e30b247cd2db0edd0cd61a3833491db12441a38bee91bf0424a2d4633a6ca12aa23fc5e30f3a11fc249863311bd23963b391552a25237ea9f94830959102620584090a2e05ac8c648dd99024b2c64a48c5920e530c9f9489591ce117423184b920d920ee0ee95ae8f9b461c152449b8936108473f449b8936107420d8e78893739c4833440b8c8a102a236d2a30d6d06e60dc849b08d9147641d8806893758bc0dc446d96d20d1c53d41b989362da444a80c712e207a40dc846d170a4cb49518b5913ea047c9f896950a4a3dec5bf446d89362da40dc80c712e203043e68b7107661ec43e88861112a031c4b893f10a4a11b4249829915ea42fc21e8b7f274627d428e906f16b11f360638971018212345c087770c0a4bbc45987b7120629ea0dccb79018e25c424d8b6909062dc4036848917021f345c281b909e22df23e6d3f10a4a07a444a80c712e24cb4951969516b227d45bf811f2e6a05843d887d1031106e624d8b6927e21494063897100da22543bb8605037227d4b9a87b7116649943e641b98c0a126c5b493f10a4a22549d18b7f0e061f3441781b88f9b1ddc45988d50c921cac2d886378d1a58220dcc8950d96031c4b8806d03b21f343db83b301ba06d40dc80a30a0a056c57a8495023a2c5a24dc0c712e2076444a849b078220e441987b7114e1e2c4628b7100da451c06e8b79014227d4951959f091218dc5c248c5890612345bc88dd170118de5bf92551701126e24d88390f6e20d43e483bb018e25c40ec88c5170218dc46f8b7100da038477f81b9013a056c08e817f13ea078c90b48df918a2e042418b7911bb031c1ba8970918b126c41c87b7018e25c40ec848d16e201b48a3848916f1126e1dd80c712e2076444a857107922e043bc8b852546126c31b89f515ea1c3c1c886152d922d6244ac8c5091a2252462cb81112a23142418b78918b031c4b88b83246e29ea44acb8309f22dc231dc64526b518de5b48b632a920e049518b8489370e5c1ca8b85254627d2128c43b24d5031e1288491018e126c1a38b810ae220dc457848f16e2122c9218b78818f0a3c063449b818e0a3c53d40c784a2031c0ed849115b6231424d8837115e18dc56f849115b6122c9fa8627159d18de0ed849115b64a8c4e5839529da137e2458ace8937514ca0d8adf2546272a063c48f118a09441dd829d068e122c06381db093654ec41b88af0b7a225224dcc550c4e1244a369538818f124463180c709e2323a063c49103b6237441a87c918c601c424580c703ce0eec24d8c77004645243c586cb2b86590426f80f901b2051409c863b0c6e056c07a96f12e0a0474bfd449b818e0eec24d48dd8782514c1ca8c9d2546294a24dd5ed0922079c63b80f901ee035c0a5849b221a0d44bb881d0918b09442488b430efe29ac7c58837115e123c595924309162cda452c33d06622e4a44bc3f30e1a1cc244ac6090c91)) (q (ReplayFast.packedGroup 6 0x1ac204bc211097a57fc43988b710f2210c00780011a0615e4393955905a20b8416d8ce719c609dc0868cff1196504c654407d801e025c03e8cf6812f14246e38f050a9a166a03ec00f00021154681400f80fa118c119807d077e025c2328dad07f6369c000800f0a160612007c3bf012e0fec6d3800f0a96151c2a48c61191a31fc23a964109f2325a0c2c54b0a9214fc2208489091607d40c280a1149d11066428a430c0a02846408491135907d629f850f0a9a11dc23a848b0d6a11149b581cd03ea5a8a04bc07d012e11946d6409787f6369c9278d53010201f42f085091e0a17ec1df82110af2003c2a6854f0b3619ec8e78d1d005e025c23a84891b460a6c6d884412362359cbb28d4288833584002951f0bb1025e04b873109c207421fdc45d00f90efe007821105620efc26496112b4236b21dfc07d001e08441df84c907f65684087845d1b4e14246e397a91e0a1a1c2a685fc87f71324266964b1a390efeb2584c9071312e46d542e38a961524a3042cd88ba118c6d342b1898a084214dc54908361b74afd934880fb000403e8db50467003cb25407d801e000410880310992020c22b8def1ba6085403e8dc4845f108cb004215800208442648415124620fc3cb81692476334203ec54b1b5211d4668842318a9003e000800f042a36d4018807d1b8a104c00082110992020c4918def107e10dc3cb822e842b00041088549085610cc21a8dc51bde33442ba856d00963642007d1d1001d01862a4887910fe57fc27d86dd1bb9003e10884130a9615240078437085a118c65f8da3009a0fe4429884f0ffa21fc22e8da700c212e4262961d1b5636b4a84924f1ace354c99a8d9680c3152427d86e102a235fc13b8d1c801f003c2318db0801f084400780310105003e10884130a92003c65f842f01f2368c9a486dd109e21fc27d84cd098a0e22007c029042215e414d84130a9615240308da307a64d242cb856d009a214c6bf87fd04c200146cb8d53266a07b42f08081250a359c1fd800f06c619ac07d82cc80c30844209829b00c205646bf40618dba0ac42a4800500c2350c0a890c51a3a228c021888109f612e43058daa80c345942d78061217a359c10a830104e608cc1308d52846709542f082331b2d0ac6014857904aa087c1108d431afe09840028d971aa607b42f080810562368c8b2944f217a359c139830104650ac62a483d32692165c6b988510fc203ec33586712236359a14dc29b00020ac48c88db485630a6c20982110a96152417183bf056210cc21a8dc3199a01341fc884f10f211746e783ed088212e426292291bba575c6f34441886657fc6ee8d9b08ca379a1f6c1511a5d0ac66d8843705610efe215842d1b610b8e14d821105c610ac2178cbf077e133468e815921be35fa1dfc2e30856084414d86dd0826152c2a3854909f621ec439845d2bfe369c6d584752696354c232825b1b5a142459c42e384220a6c17191d11b450b8e36e84130a924d24427887f09f6133426282e3086a03e41c4cd1d1b5a0c463b691cc85c716c48c884388537084401880830422132403e8031082600041088923107e1e5c2318def1b8a10dc117c16919a101f6000842d014a01f42318dee814b1324108407d842200c41264001842209c4136800100fa029411786610826123c6888ce70a92162ca5c861d19be132437085e909f633dc43d8857010d08be136800105361234117429b8cc2084403e80a50002104c22b803104da187c6cc829b124620fc3f9858b0c3a4d4c2ee8d5704ae46ac95183650a0235b40bf92c08537084403e84c90149020e264824c80fb1624000841304da09c4108842b0866020c03e829a810710cc21585890826152c2a3854905c633c46e180830dba0e2427d887b10fa215c45c8087088235542ac83110e3a1a621c4c4cd275a347a171c58907da152c2a482e326920fe40268ccc85c7213c426879710fe216c44f808705c60e246ad42e38b2e15d42c485490dba13ec2e084cd0c824eb49a98d0c853715246e78dbb0dba4d24427887f09f613349d68d22814b0004209826d0a9615242c580a5086e10b465f8da3009a0fe4426885b0cb64d4c89f81c39aa6021c6d340a584e233bc000826d0422152c6d886dd091e120c8758d110df62cf40528a4a80030b8c93d82710002070c22b845319f5070e677845b1b590006136821104e249ec171858b0386194c1df85d10d0a19bc0008cef1a3a15f422784b91b56166c8e087950da63e44b5d8db10536354a2bec41b083a36c4a0c8cbe889f152c2a4844f1aa6021c42e885910fe212c27d934907ee1b646d8859323e5113e82285eb010a4a8c31040018cde162c2be8457099210540008087089e337a000c54b0a92216442b884b107e00041fc466f9b46115c67843bf84da194c2c585d105c6070c93d8271042219bc3de83bf1b5612e4aff887710b6021c2278d52877f09b4329858b0ba20844138927b03860b8c33787bd0d0a16ac22b8cf914e657fc1df88770e3a216cb7280872d76337a337cd1d08ae335a329c65f0e7a187a2e8c65327ed0efe10884c904e219bcaff887910e6210c45b94170d3232a4aca8cfe85c749ec116826d04e208442a48cf71b4e00c42308dcb05c636ec2c584c9049a373c32d93412b2a17449fb94b90e6e1cf466284d91b32355ca8f842304ae) (q (ReplayFast.packedGroup 6 0x15340cb848b18aa048451a41978a96151c0ce80a1146a28ec0cb8a36833b152c2a389a51342267c0cbc4bb032e1a846d5418582fe365a0acc0ab23a234740c28158832f000425d8dab0cfe14241668db50b0e4e1c31c856b2b8506162a585470a7e316424581512c4505660ac91d11b5a02ac001854b0a8e078c0d1816d18b211d40b4c45b1b4d05668e88dad0156000c000854b0a8e4a8c0f181a3038e05b462c8489273a04be2328db482171fdcb208d2481e70bf4021854f10190296000868d0eae152c2a381b703621d4462c8c550a7e14f451a8c5d01421f644cf8399052e3082043c581058500d69b08cbe801f124c95184770de628e2001c001001e335c001922519dd000e0018cf1021633ec05280f319f2021c0078cd70002151c2a48035085a10bc67f8ca9119620fc421887310fe360427d8ce30db20bd435b810da54604c2085c087000633c40078cd70002152c2a3804305fa04c4099819b07ea11f429f8c7e81e7003c66b800105fa003c66b80430c15021e0078cd70002130c25b8cfb19f24c8c04380b18a7e04c2043c00f19ae0bf40004003801e335c00080b1109a216c00184c3096e33ec67c867f1b8e33dc22a80871a06337c2c3873f270e35ec2f5930105f6301a001c0b10f2e20fc4278879082a003c66b80010a8e152402182fd0c1633e424e849f0aaa000c1f240b1801e335c171816919b64e7c65440aba2f20002052c421084633fc2188ca8812f19e408284a4811b17a4400963e80fb10842bb83e480ef10842bb96032bf100d62a58076801f00d467d854b098e003c677809719fe108403e8cf102a232a4217807798aa114c23a8cf6806b00d48e88cee806b132c000800f19de00cc0a88ca9006a33c403b8d030e7e01fc67f8083882e01f203fc5870cb610dca86802c80fb0f7c9f240778af6115467b8077082610dc1f283df19fd01de2a58547082a315463085090a2212248838df0806b33bcc0580351a06115467b82a308ea16ac02ad6610a9a0fca01ac0010e7e577a016c65b07aa24a4015c5e70941003e000933f02a232a2000d1d1042200ac000800f098a36b2007c0a5000301dc015800f005a27c4015800f006a05440008d2b08be34d2007c0770056003c00082110a8e33bc6da8dad0e4a11646d3808f00aa222c03e4055801e33bc10880011b6a00ac6d684591b4e023c39280770a8e015403ec53b02f200fc0584055911a22f41088797000236d40158dad08b2369c39280350a96151c02a8da308ea31fc2858c8480ab152c2a4804d25ce0fe41ff8db10826164c2ab93c50db21d6a01ac0770056003c00082110a8e00d46778db51b5a32fc392805508b2369c04793632932368c0bc853b11161e5c17191d31a85015601a802b056236b201ac211099201f403b802b006a332402a89f11a550156000802b1bd201dc1088547006611546e5808f29324d8c0bc8dbf0832379c21b80551a8a0b8c429884f0f8a21e444484a31ae237642c294350566508a01ac07d000201fc019845f19a200d40418def086e08540c24083842200cc041407f80fa01dc000845f13e234d203ec02b005901de015800f00ee03d4677407781ea00b600780011a06117c67d402b80fa00b40558d1d005603bc0a88cbe8057084401680ab1a3a133403b802b000236d403e80b504aa00fc08580b11aa6365c03f808f011a165439382e510be21746b387fd113a08dc34e83630dc235bc6bf408d811e02340e140ab80ee439403e4077842200040168db50af201f46d583892bfe21cc45b80771a3a365c393955905a24f3a03bc211005a0e246d595ff10e622dc0008db51ad6365a015c02d042200046da857900fa151c0cf8d1d1b2e133439382e5005636ac29184a2805700b4108807d1b2e067c68e80011b6a0b940bc807704ce354c0158d67015a02a40558197033a1f8c08c8da7004a021ca5e864510b2350c6d1884b05c501de1088001005a36d403e8d970e4e067c68e84cd01e6096403b8d5281e74a8c5a340778b6601f2030c19f01c900b603b807d04221524264812f01e607d411990e5045e00b466395ff021a21d414d8ccd10fa13ec3708277196d00b6264802d282e108c421960102b2018413b8d88845f33146e4802d045d08ce0fa824d046633140a88d22849b00b40198cac846703cc248821109921524126829b2c02248c421887f09f61b84119815107da349c68985ed268d08ce1198cac8537104c2118415199a330c23a85a32e8e19d2097c211099201dc03e81f5025e33146798cad006609346668233082a330c23a95a92e8e153c322423384221324019824d199a152480a9601107e210c663879710fe14249a384fb22be157c36c86e108ea32dc66182e3195e47b424285ec825f084401694170846054441f96010f2e05a409782331a4634b4693423399e6585a0fac211000207d4016842302a21154b00960483eb000422a8cd0825f36ec6798d1e80ef01f4077812f082601da0c2ce511b8904be03e80ef13e206140008d35025e1154691412f8422132403e8035011e4d8c3f18d1f1a4e5a8c14d812f086e34ba0c2c211099201f40778001006658041268077086e37bc6ee84550fc6373a03ec00f042233bc03e8cd7006613541268cff012f05449b08ca880fb003c03e8cf9001e025c675410d897a57fc43a887d0a92) (ReplayFast.packedGroup 6 0x230c3ac830a85c71b9c3a68002859b445c20885ab24050b0e1a28c3485630d341a58abe85471b34531426785465ec4133815685471974a37429b8e6a1cec1f9427f85520da2133c611180d096611d82a6849b506407b4233846612ec2658e74846f048409189fc8467386c25b8e20845f09b432080d5045e0a9c6889186845f03540f795ea81330264994413580860bf47d292a3026908561988a9484231d8c46d41f58b3e1244abd41e5ac8219fca3b41b7950e2b341c98ab2808309ac8cb8005008209ac24896f90435010602092272da506c6333939083470d3c7fd4185830a108c2108e92830b420c2138e7a83073b8c2108eea83035424a2641739cc239dc0c18e1a82d31bc41b0414bac9203da097c5810a1a1752085c7330e72159c3e040018002079205bc001066502c6000964281570004a3240a58002176a046c0012511020e00087dc80ff00043ef407780021e8201ac4a104fd00b6a2b86c280571a7c10b40038b02156c2b7400180064f7c000400fa80e003c2b285a1271a04bc39983f2801f501c2c095d9005615ba001c03500ee00b4001800f0062152c2a38549096e105403f849f093a00242aa88e307f101fe0078077005a105401a84b7000600c42a5854910ea21e442588430aa60fda01ac077005a0004052808d0a9e025c01a800f1a4e132c0a88083082a331c6ee84370b0201fa03bc001014a11d404696610a9a153cba386450db612340558035001e000c0588001014a11d404696610a9a153cba386450db612342d380ab0546003c001815108c63342016c001014a02342a78097006a000c00780311a3e00b46de84cb00ee370a04bc5090bf61e8a016c00f006a347c265802d014a000c000858100fe123404b814a80ff151c630808d014a00042a4853d0a12042c62f402d814a02342a7800f000600042098421053602dc6e1802d0a7a01fc0a5c4631b8900b600780a5082602342a78421053602dc6e1800300023c14231802d1b8902c62318d34811b000c0078035011a1184695408d811a0294000848d012e06c2046c0b1014a003c2a5808d0296379c21080831b7e11d462a414b801e1184001408d814a00040d8865d011902c601a800f0996130c69540a5814a003c0018457001e000c05884631ba502c60b4814b0a7a003c000854b1f0205cc0588c5482e7052c29e84892a65052e00780030002152c2a3854902e6115c2318dd30b0e1cfc6468c7f02964e2436587be82e7000c007845702d300d400784cb1a45052e39f85870922197c318865d0dee1acca169336814b003c001845708c2372a01ac035014a123400780030002115c23184611ba602ac6e540a5806a003c001800108ae118c2308dd31b961cfc6cc80a5016310842118dcf00fe3312052c0010e7e00d48a793b71ada161c08e80030a920294244963326025fcc3df90fb1aae1b2c1b28c10806b00d40d880010bd204bc2c380b10cfe470499185150de618b413693f6825f161c39c865f0c3102c60008035016217a42c38173121902c60008489012f09b4ac74035800200d423c80f2806b00d40008dd5012e02c427381cb01e5025e05896612e8e153c2a680970bf63c142714097ae8e598400780030a9e153429e86450db63e04ad484630006003c0188de11aee37bc04b84b7246601f2058c00f0006152c2a38549190e31f429f83e30302315a01ac001216a0bd49da8185006a438400980b109065d1c22690ff251902c60008dd50a961524058910d18ad02c60008dd50a8e152423a8de3016231a201ac001216a4ed40c285470a9204bc0a5851f02d200d4634414b82960002097c001216a4ed4aa8801305ea1a040d191c10dae06dc09741c38e9a11320dbc001216a1a049da81a3080247020d8c00f0006118c2308de88347147c2418168830b0614000800f07c24ed417a8681216a55440088013006e068c36681b10d761c3c3c096ef0e9a11dc22641b18002161c2c08def084a33420d1c41305ea1a046ed8981215e161cb2e8e34830b003c231800282d3152c2a38549221a321a0a5c14b002655420a5c2f50d0242d48e086d7029604bc23a84ea825f1134819874c806b11d46f1400f806a003c00084132c4100d60078003006a36b40c28db102d236b43338001082604bc046c5810bd2023469e86ed11c21ccc28641978cb655520c2c00f0836368c21385b7197d00d600080351b6a1cfc0c29532805b1cfc0164185806a19846da4035801e104c001803509220b340cb8cbf2226061423b94da830b124420991130f5a02dc6d18001030a160433184a1033b14342eb4197884e199c6d84035801e000c01a8197197e104c88c4197832e109c6d84197882611746d397472cc2153c2a6841d0a1a19d46d14185883636c201ac003001e0b3423a8da30836107401a8db081571cfca99400f800602ac8e8800f030a152c2a38483091a4a8c7c08db502b232243028c8a830b3474241848f091a152c2a38185129a291c52480a30a0209b46da84650c0a36b429e8a4c8303152c2a4848f0906291405089ae801f02ac001854b0a8e15240078c6918ae122c4d180a11472056629f816d03c6068a007c0ab23a2347400180010a96151c2a48159032e36b40c08a351476122c244845b08ca369c6da84430b0e34f439c870d001d065e0ac80ab23a23474001854b0a9e)))) (q (q (ReplayFast.packedGroup 6 0x26fc2b58483091e4fc424689c9128227144e7856d867a0dd22b5c56702624a2c4e589c707c648ec2b595a52e2115ae2858e1a8acf1ab4652450bac4249ec285455989ee03522abc3cd053d155693c945924dd13f627e870f0dfe18bc83b4553994631ea2a5c00506c10b86170947c8a932264b324523a0d6148a2a3c4f7037114ee142944e8947552c25145239c16596c74742dd86b20b74102451d8a3a15cc10282db1e9d147628e8ff505ca243a28ec2d9301902ce397851d11ad0226b358005092200fc05980891bf20f6cacd8f6d223e03da28fd50905d50e3e1c8838f0a0112163c0848489d70d1c2754435870a10d2004c2d70011145638b96aa80d31b2403444a98eba12a2288c2df1a9d07260e381c88a1b123c0fa424d80ce0932160c01f058113ee002966a8507195c1414317862e2032195c32b054d05360a683f289d7076cbd044e9adee1ea2273c52f1ef512a63b384a8882f16043fd4293864e364a11fc005047d06263f5898081ab139c0c48a6f082e035453f829515d613a4577829312c6028c0ec8d8b09f513a620b81e92d2a105c06a8a7f052a2bac149896325460624537860913a22b9c27d8627018205dc3a5917c81ab0354247896281ab03542468aea81ab0354139911d0313105c0c4826f066700148c3418983122bbc20b8add0d26048c1998299051a2bac53f877709d22b9c302953122fe5782274c417052e258c0ec828d14fe0a64575818915de14fc2ff809d0ce5062695189d115ba048420b92a313a20a5c4b181d5208e0a3453f80bf01be1ec43e88add04da14d4854818902c22b9a20bc4eb157a105c27481db15d62bbc2728adc89d7105c27484e7157a076c5758aef0c0a1dfc9c7839304de120c569950b25de22ec45994b707b22b9a274c4e7091e4a8c4e88abd09d20e5453784e7082e2bac4b1826d21522b9c27587cf10d226f427dc48315a513ae95189d109d22af41ca8a6f04da42a4573816115ba0dfc557880f0a4a411c48244e9957a4a8c4e881d709ce105c575877f078e20e42478963256214d456e44e7959613d456e44e58c0a14cc271d2b52add105e55e841713a24a8c57784e314fe12444b184e5072609bc9c780bf091a1224b878ad3126618ac19388bb11e2242a272c49112c602fc9518aef0ef207741e388390f6e12341d98aca89c7105c4e892a315de2af4248896303ba0a4453780a328a620e43db848d2e1e037220bc41714de0a442718aef092205e48238abd07321de44b1929514fd138e55e841714de1224569849112c605e48238615052229fc95d87af10d24b2c8548ae6882f2af456e85350922138c5778963082e12245694417813e0e549558417246a2b9c21d8aaf0a7a49aa271c49112c60774a298839013e0e5429c914a89c35344aa986d50da2529a1fbc3f72bde2a1a26ad279073221b432740ad815a33640cc880c81571a343bb85b109aa02aa26ec16b056e234226ac6bf0de913160358f00898703e47f844bd88ea5d1cb30854f0a9a191436d44b18c0a2242252c4cb00f1058e2bb8162894753f473e449f867a28c224ec55d0aca082cbef421597ca085455144858d56234a232d4d70f5511867e18f79099a421a001c6570005116e07c8f82855b004c00c96850559116637d91a52c42126ca52878b0a2d114e32387810d5a1d942d09496889f1b3494e4445877212c2089d4830225110e248822288831de4b128918886b057c9154321800a44d2181d36f11750876ab28320840f054c10240099022431c181821d27ce0024103443191fa09ba09ac10f0cfe04d2210c07f101609ea0b1c42102c6210403e44258142028c28043c58c9245c4b9a42e191e6298a164c13100f2060e11b97ae824f09b40c181270e7e1bec95182c905c2021405a96d91dc22ccc51f8395230e30aa170d561208a0b24951873f03061bec330960b2b72049c39e927b18da3294245858b27ee52a417083dd23b242048e782eb1d020f12170c2e12afd0b2639f81830df6198432882c885c34a8c8c38b131655065e09893f900f1060e1ea873d0e6e14340cb41278e7a1cdc20982e1024e15fc0ce412783060b84209812724f63ee2093c7370e7e1cf42d39497084a185439e87370c1e1e9423d8126884b1b3c636418388261cf439b873f254649ec2c58fb90ba219842d3860f01ee3ee420993451d5a509c26e818309160f740e642e1884a104c39e87370afe143439f82e12e021f0a212c73f0df50b8639f95930df508fe104823e85bf0b8416f8572801f003cb3386a523950dae99a80fd179d0cd61b58335138510760f895e280ab120c02a441b88264c6472b441985a247aa20bc1dd01824b3c948441585a20d72048c88f2eae112cac3809103a11006a3d83ff826208121fdd18d0a190fe6414940915f10fde03895f081db03b431143f592d20a444b74117822e526a1f6d7a706c10f9628685a7087108c607c823083df09b40f743df94be3e521eac48f1a22123c13691872ee50efea10941e871300148ef436989d213940a4948486c7452488686a12a124bb46e0971881df02fc070923d259101e603c91d11ead01e603c8f5d272e3b7a03cc07908c63d4c74f407988c63a7c07785f906c609ac03c43639eba10d47ab84631d3e10d47ab8ec908aa3d62199c2d10d6e1a4c098857286171a5c2b942f58406) (ReplayFast.packedGroup 6 0x1ebc3db8855110622cc32481bb0c124a8c58f8a2901ca149429e8c3b02c205cc450850508aa10a427884f907e230e461f84952c8105ce3a587550c9903969518a290f0a17e42a88523037a098c07291b7215205cc6028c3b08aa117c96b430d99da4a2c2b940e3861a038a242d4572969000e3328002860f0e7c18342a182062364b634103854255542d2918702060a9a150c7810b260a8424285eb0bca17a436589df092512162c982a10df61ccc24245938c26185c404458b82625ab403c425984b24b82201c1ff2e95001e20180071df9095e7e282571db9161e32e800e8ab32404a334403800e3f4a174c58f05e64e9a155c1c7038218d20fdc26b054d063e5588a71070e2992059c58712c22b6c0ec81fb01662a3c201818f073e0e1c1c9839d139e2ab455d8a6d03c60a3453e84f515924fc4241853f15a22b9421e92cb2b3221c411587b90d12166c04e9216831f07ec56d8403153a02cc547832d0b0e048c27b80d50f161a5c1748abb031e273c2ac853f15ca13d41558ac9155a120c1ea8ad12092081421e96851f7a416491290568ab30ba49f88aba85d307ec56d80b305d22a3a201cadb03f602cc54784030ab22aec174c33d0d2e048c96f883510360ba22acc59509730d4c8c3440383f62b6c0598a8f073e0e4c4e78abb235e1562059c59301aa02cc2c3906f054d02ce56d85590166100c2c589cf03f6161c4b081d915b6574455d9455116220e4419882f114e077c3c584f52b3e2b2457284830e06246456884b9243102ce20181fb0b0e2584b168abb0ef2165c556870503be169c1938a610d9a4bf434680b28b4f07ec382962d15761de42c3896103b22b6c4588833114e1cbc8ff868d01aa0d4448b4597ac5a162c4e7858709ba0a92201c58b139e165c2c980d503f62aec1c08aad02d62ee4a628adb0f1613d4277959f15922b849d286cb2c1251dc201955c8b2f162c4e78adb2ba215622c5c18f15b607ec2c38abb0b162ab426a816115ca5034152458b83f62b6c2c58aba83f707ec55d8aed2546273c2cb8a8f0b3f0e44200459795da16543568adb0b2e084c2778ae08b2f2bb495189cf15b616543568ca515ca14ac19381fb15762b6c57692a3139e04842c3896103b24004b588aad2a5257548fa41fb95da4a8c4e7818f95b615640bc858712c2165c0fd850b03d207549968a8f15b60e6c0ef8125031e1f543da859b09ea2b222cdc58712c2120c4338ad08b2f05e42ca906f151e165c2ba8aec8b2f165483781792c8e2a3c8c3858712c209b420090a9070a2b9455684e70e1e5ac40168ad08b2b03542c9c4f715b5162e0af84d48b0f123c2c3458986c615422c3cac909ea2b6a2bec4f718cd15ee008801904124a722b5c28d16ed113e22793b2852f15ac14b857b009600e4159855f02fa09ac2be457f82665df22bed3f127de239a2bdc56b052e0a343e6456b8642461a2b3d4471ea90bbe00282ef0022603a293c7052fc9142e2858b488a2314e4958450b8a4e1e4c28886cb0a163e1cab9450b8a16149c3c98b4325462d3c28895d116061a5c2b393a309061b2c3988b4b167610f4216843703ca29b42bd8e888acf2cc427a8b428a4f2c945a185670a164a8c5a78b430a4e0e4c5818381163253143bc81db0d961e2ca3f959f161e2d2ca3b833107e20f2441c886f0ad6120c2478b3b12da10f49ff45278a164a8c5a7877903b60f1c41a88330f92229c29384f7169a1e2cacf8b4b12321a3434b821316060c9c1a88b0f14da04ec2bd84cd02b515ee038806b1662123c4b645278a164a8c2998b4e8a1714042858b4f0a4e2c9435e927910721f5c5a184f51662123c4b685370a021094a4345278a02142c5a78527160615d61cf84008a4f461c1aa85108a17142c58185270a221e043568575164a0d5437c457587762d0c153848f0ad713d4598456789ee2d32293c6cb0a232d3427b8b428a170b4420082d10262140408f838f164a142c1ea8483091e42a459d896d09ce2d2a285c1b3166225b405a807b00da10946fb41278e82049c3a142d58a220b52222ca0d0c0a2d1a089c1130889137e8ce9135043512c60ea80a109610d26a4781b8844b0d242dd907b07921d6446441df844a4a8c112852503be142c293853312ca137c27a8acc89bf078c2468aed00462afc06a82b10906137a293c50b044a077c2928ab712ba4bec06a914d09f22b0c2468adb06ea2112285c527044a149428545278ace2b7c2938ae88acf14cc2968ad88a1707840b685ff0bde069226fc37515a9077e24881b30a16077c2b3853315b62adc8a681db2a16137a2b3c491091e16720efc525044a077c011450b8a4a08940ef850b00460352285c1b309221b642378533018e2b6c55b914d0c521814a9a446f89ee2b7a112c0db126a272c29c8ade81b71494ad285670a5e14d456c90c101b6159c29a852f0ad62b644ae8ac30a160284112906f00f64a2c098806d1c3637dc22f80b504da389a112cadb1586257406a85d92ad601ec036883d1c1a06e414680b481b714942b385350a5e15ac06d895d158602847e68ab715b62b0c0368eff064e0cf49d982251515036e55b8ad912ba2b0c0509695037a06fc244806d24ae2b3c21d80c109e2036c56b87af10d211c4237874f07e2570c8a6883a8ad714bc29a8ad907aa42a22b3c5251396149c4e68c1f0ace)) (q (ReplayFast.packedGroup 6 0x6e401087b7116654c2039c07300421ddc01680010c3e111404680b109064e8c59b8b4101870f6445992ee816303c4595408d83b257440518d8b011a01ec201966b1c1d027e1ce8e6c811b574424193a3179631fc1ce825f100a4952039c02d2ba21e34010897b12d6181c1ce808d13164af40f780731342120c8249135009659ac86f97fa811b00b44b595d112f60004010861f0e0a0e7430380731342120c9f889ad0a4a189c0c34073882607fc03d8e6c805b41bc0008021005a5ab40398777011a027c51b84831486189c0608605139645ec481409f805a5ab40468021000201cc3bb81d913964b440dc8605087e0a34212408d8042000401680730eee5ab40ec811f1516023457f809f177e4b4414681b8813f00842418bcb2e86189c947408d9516027c3038d8b087e2f2c03bc483177d01ce52b811f17b100b68c3813100020084193802d040a5dd4102813b00e6295c5ec89b723763f8414687c70372456c31495da80e7081409d80731fc21f1c8ad881d05ea06e41468a17060e0e742804073929e0e7c4bd402d86a6284c5ff8307172500060f4878d00424a8c996813100e60c9c0f7835300ee023489b90a9051a06e484780cb040a02c40008a1301422612000c1ef0276059c4a7897b12ba074c0bd83850002262c061870f21e600b44d641678142249c4e540cbad5a4a2c49387a681630814058894f12f625744c283850406262c74c8263071902c60ec80bf01be1ebc8ad9183045604548f880cb0276249c2c680b08197284c5f38385172502360e6896b27d251045358b0b01ba04ec952407780e607bc95181e9265a04c401082552c6a182405a8eab2d5a4a2c03583211c1d01ce0f483ce804310a4046878d016601cc0108bd502ce26cc0658a5303aa0d04093806b03de0d4c03b8bfb193a4c3c09d870d0d860644a2b87cb0f6a07d2046c07300422f5405980cb19360d0c14e812703de42a2039c02117aa02cc0c68c9b068610a403980cb14a632540b0816713660754a3d812700d607bc1ae827f08020e1460c90f3051a06040dc83b1017e023409e910d191d09fe0108368831b032c5298c9502c210a40108bd50166059c4d981d528f60d04093806b06a62fec09d83af011a02fc0dc828d08020e6c285407780422f54065857514a501ce0658a5300422f542ba8c9c8043032c5298167136602840b380b300e630f403b8471193626cc010828d037202fc1018d0e8043032c5298021193a142c1d08167016601cc61e807708e2326c4d981d527e214948e2914b0f6220843e883092caa06341548c1902ba589c2a240778166059c5fd807304fd008623880b302ce01cc61e802117f604ec1d78167016601cc61e89b300d6032c52981d5230e07bcb9a90a90f5e32540b0807718ee03042418c8080430d3c01044718166059c039906f18790da628580cb14a62f541cd8400853b032c43286b7026251ec2b940cb8852032c14e850a8197032c63181671366461c14680b3064e06e405f83b30f661ebc40f915b06d246bc2388bfa86d331dc065c1670196059c4d981d9016601ac14e8b43051a06e405f80e10f5e21a49d183688197032c61e447182760bd2214cc3d02ce032a1b4c48311b90a76951829c869b5b1c3a38dd12f490a76059834d17aa059c4d980a3193a28341ce825f10061edc0b3829c869b0954951861f0166059c4d980a3193a28341a68efb07163064b4192c5062201ac707434d941a574464d8255227a5f6c00292ea81cf039c0594167891e041e63b8c63020e32740b381b3187a079c05981db0ef20f242788c8f1062456c063878b09163204a73973906c62fea0b3c32702e630f4059834d283a326a083c1b3187a076c9518a5302ce31dc3c094e7018e122c64080c30c560ec413985250a7a32540b0843d292a1f6c60c813b027a2fec0838c8e82cf06cc61e92a314a6167c5ea4127826251ec03c40cb816601ce0398a53136601ac1a381dd254632743bc83c910721edc06580dc80e726cc0508072819726cc1b4812719020d1c0ee8a53254632743bc83c9106a1f240f1809d00d62e6464a842907020e4c60c8bd5242e05ac0b3811d0256032c40c8fe0885307743bc83c9107220bc296870325ba117497f893286d302844d9412780d607748a34073868e26cc0ee829d0f6a20dc93c83c100e60f2464e837f0722326c3b98c1917aa1ab438796b103de049a14ec9b300d603720fac9b3228e3202010c02104e6031c0fa962d054d0086010827fac5a30f2010c3bb053a4a8c2708a5318320dfc1b4883122b6208c61e837f03720a94a56802119361e0435695f3240e1c0413f402181660d1c36c80210bb255ac80f4021a6e2121ca2e8021190107d60fa828d187907d62708c1902e609cc06389b32546294c1bf81f50166326c03584f31ca6323c9ec945c86d3076c0b983c083eb1ab488882a082e70d1c05940e58cce03944c980eb091e07d4611848b0bb21e2c2788c390d960da440983f281cb199c0b980e5184505ce61e85b1090630bc31380c102e64a8c51480a103aa037c3d7886908e226f421d8c3b2f765a520b9c0c1187a189c62081bb0eee141c868917d187622cc514959f10de1d74a8e40e58826199c2c1806d26c2039406e9735013a28a49518fb7037639ecbad8523097a06b2072c5830cce30f49b085b10f66) (q (ReplayFast.packedGroup 6 0x8b411a878b018a0ee40f38238818f079c2488c63046e031a00cd6612e8e112c78285fb03a2006400f814c818b079c11a80230f1607bc19380f5091e06cc24580f9092203140638107046e097c286858309b258e4b30846684bf097c134d64b0935097e28b840b2f4a144c2048544846f315461181db0ae2542c41c8c6710de5a549658c60818b079c11a848f036608dc0098019003e03141f4825f27b607fa12fc49101e259cc46d857f06a20c5a11bc1ef01ea123c2458491046e03c4bc88583089a093e7598895213d08de11a878b03de08b407a848f0366122c07c84912c960014909902709361ca439191792bc64a8c11b8ea4847303ac3b1423583660d841b6835e845b0a3c0d984c327c200140339026844f123cb1041ff800a409a0fac60509c5021eb1c8087042507960598605035904160829670839b1bac9a195dc838f02045e7823483230b0c789418d9d623eb42318faa816302c477184231bfd02c620981870162104c1278186816302c481b418791de08b481e418182460c2a0a5c23b28a100de01b95c52241046e8c381b30296120c03381ef030e052c2e682b30236160c14680030b9e06049d285ed2ff5050ebe783590285061e1aa8b0c83031e341dc817b91b600020a5c06703660d541a9811b0006160c0a581ab11b60a64000414b84aa06cc91d835503de046c00185830db20eec14c8261000211848f7814b07ee05ec0c082f71cf906062bc87270ce21a6c45f882d074a13340c8417b85ee39120a5d1ef06b20bdc0a1c90f05ca3d2a08dc277230d042e098830c811b02344fd833113ed023619e832d141d006e5718345093d000e046810b0cce006c97b8899082e000a085c0f1023610cc085913d20790236046801b28fa02341798667003603c42c08268825f13bc27b89b8821709b4085411b8036597a085c6670036574c08595a68037199c00d40e78262159a05ed457094d006e00d808d81e2461a00dc01b054a123c05e801b054a03e404686ed0b025a6c2ea812f2f22161c2d1811b0e1a050c8fd8aa12c4208e40d683350c0a039a0a1c6ed025e023400d82a5017a1604b4d85d52f22046c2d1858701f203c40a5962129ce143c07a814282371bb41fd841729cd02f63768581017a1754097870f02364ca20a5c0f10b06395a08dc01b0296098408d4143a3f6519a08dc581017a175400d82a501f2052c08d81f100c5046e2c080bd0dda5a6c046811a817b006c152808d029616042e49707058a128405e82f3216502f61b984870505023600d814b0dce1bb4078808d0b9252ec34093a5017a05ec152848702862ee40e28ff911e5050e3af8d1b02860c8a0bdc6e701e21bb40bd8540829703c40a5417b8dce1bb4078927f1a3603dc8a881bd177102f637380f1011a006c2e482f32975023607885812bba244c17980f10b0257742ea89130dda04bc7cd870f2651006e37380f10b02006c05e808d2476577407b8ff106460a340e58154811b44f404640bda35a0a1cba2408d80364d842e4808d01e203dc05e826d0b021a049d291ad0a2a492205ec0f101ee172404685810dce05ec376831f05a60a1c2f995970ab61072046c6e70dda03c42c082e30e9a0a1c85b401b8dda03c42c09179227a06bc1368261051e0a340c0801b2afa57742ea812f2f2205542d181c70382072c983811b06e202348fd82e103e21ab486d83350471023637680f1011a008c20b80bd0a1e0fea08dc2f3262102f64a38ee120361174810401b835e09841478181051a45e4078801b030e072c14480bd0b92160425087110dda156c37381af01e20b8417981f1023612ac21681e4803716042e481af04c20a3c0c0828d0dda03c433e82872206004400d84a10ab60b8c0168711096606320c8ce171c2a0d94102418da2f244f40d7826d04c216040fe818d05e606442198ea4832308549d984330976132c2818fd906ca3ffa0c6c0f10179061e078858105163c6c8d688630d020a4c05ec07902a202f20c0c07b27b24c4c01c8f832f86218a0bdc6a5235a129a0b3d2b12131059625d816481e320ac378858101e25cac26940f181e220ac378858102ce1ae49f8848d0ff105a6333889882cf20ac378859881e31bc44158581091a29dc415848d0de21604a07878502d20d7c3fc95170a91000e2c0972b1a4a000c2e940cb8182189c8ac9272817b03dc046826d1cbe160c72a958d08be11546ff8e5b1cb2455402a80f704da160cac68dff1cbe395422a8e5922aa117c72d808f0f5a12842d0821b285102362c38e5f0b06395422f84551cb6023472c40b1897a395a046c5831caa023472f80b108c637fa058c6670b02455404787ad0a9a12842e1408d8cb602f2039c655096a043c5fe4049851e0a82016d707234900060108001005a57440248bd9136e076403981b9051a2b7c1a0806b011a319c2de82290fe222b4222950e811b120c9d18c8513ba3262039c1d900e6319c24193a3190a326421e80ef00d62b7a039cadf0c5202fc1d987af22b6230c100892709e22ffc6d78c92809300b4010877700e6461c14691af03de06e4314808d0906181432588b311521edc8ad80b103b202fc95f89030096012428d8ace816325744c297391359023614681b9230e0c9c0108777080602344ae89851342080c2de82270fe222b48a2408d851a06e40ec80bf01c2) (ReplayFast.packedGroup 6 0x5e404383f721162ef20cfc087033d05e604392a302f20e4c0ee83c9106a206c244853302461a5c173852712760aa4380943b065e2a94118903a83034a8c2448093064e021c4d581db0ef20f2441a881b030206841a8897713420e4c34b85330246149c49d82e713121c04154943a83031b6404983bb0a95024e1dd8301010e060436c956903621224049899f03b634dc10081e512dd0806418915b010e48e410084f328ba268a049c48901261df41dd86d92ad24be4043883b014617140ee8d371062456c41c886f052240ec5608a79020f13cc083409387764a8c2448231052213dc04941e5852257aa0e7c23900d62b020d8c48903020eec36c9569010e52cc69b88390f6e57ac2e3829107f2079405081728303021c0c080f3135106060c08489254603cc0d0c3bb2ad2073a0c0c1dd03420eec0d89569147e12240c081cf0cb21ed437f8837182a0dfc1e041b1834206c20f2c4f31345073e04380d5135231ec8eb961918b5068636686d718d9067e62a8403211505e60bc89aa830328fc11c8c5a82f32b341dd88fb00d6422c2448c5c82e708c406f412789ee2682092c9690c1a26aa071c13103c9024e248848920b5003e63b800f01c6024c51e95d102e5024e04981790249038e04980e3024b04948c38c28824b06841528c7881c731dc00795d11852068463c80e3072e0954049861f2d024082007cc770f16024c0108bc502460494614833d09de049c03c8c6b2d0a5294365951f001e4becacf8769033e073a071cc770126038c5e2820f18524adc0c0420f834231e401080e3178a1a5c63b8093067a0e4c2778c6b204606ce00194a481c7142c0d08c790126461c6148c77004214cc15281e303661a3435386af04c6149c609816b177215bca3580b301c62fd447582c129f2083c9bd974d242d038e63b813b01c5098e049918702e506ce0498c77036600820d0cc77012600840d086ad0367084c2778c6a8343068461492a301262f1419e812683434a8c63b809320de2f140c0c127068202ca0b9c17318510496049918681c74a8c63c878b25e61494071409398ee049463c92a3147a07bc8548c7102c200842958121012641bc35696c7185202cc387935106fe304a092c093024a30a48378c76824b31dc1528327004214cc049835101662fd409d80e38f16076c3bc83c9107220bc41a87c90042567c0438c71134e3f8481d84bb036a48c2049c0e3147a2f140108093034230a49518c79030217bc0ed80210d2e0e4c09241a1812600845e280e3147a06cc4d381a12702491463b811b2f1651e43c680b307e601ac363916f2c96470425141a180420604170409381c628f45e282c3185206cc0f089a700f60b8c04985ef0342304c0b5931d04c62cc41ce82e084c7008413180b3210201ac11941a1870e0b82049c2c31852038c51e81e104f20684972958b02da024c162427981c628f41618c2905c64a8c0d989a700422f1409180e3147a0c9c63c86b7073a0e1c8d7850b18262fd4059828d0d1204ec5b9822b04f23f82171c021178a048c8bc8204858700845e2812301c628f417182050bde0b0a171c39305c34a8c63c42c383b61a340718a3d024b00845cc92a318e231e4294844081c72f14161839118520e6c28580b307960a345b981b3134e0e7c63c8787004204940bc82e101c656c4aa6806b1c26080c5fa835318ed0b865e282c3072230a41cf8c7903de0e1460990f3237e51340e282c5804231dc27788f518d50b0e0108bc5024a05e41ff41d783ae158c2aa839908ba4aca152ca3d03b61de438e83bb125e0f1c41c80870a22269a150c537290d0a4e0438492851f0ddc1b882f32d85081e103901f03de417c149828f040e012c80f42939df2081c27d901e840f0a4c103429d88260ff44924293810e27c477c93b920be4eec147c46320950a26043831085070544102427f89223c0a12fd7152039095e5ae87fe84730284433423783ae21aa11ac3b1084108c605f80c116dd08b607b849107b64732113c01f00265a3c11e82a68433021c152421585ee559c73e41e785ee209a0f2c183040906b6224844b0abe5d7a0a6c25d04ad041620984bd093503e63968393189903ae3028c52818f2a841c08214818b0d9408240b180961bea043c087045a110a043c0b1036605345318491091e03acb3980f9091603142ec8583010e031c0f3802308a61fbc55081ad03ca1814476414d8922123c07580c501e6176207ac5b90b7a0352075c0b1018e031424781b3091603e4075849b06f2116445d40eb8162031c062848f0366122c0758eef117503ae06280ea8163474407c80f5018a031c0588231084e4372058c0c501f203d406380b11cba108c81640b18b0602c2063c231018d03ce6a886cd00064bf2075c2270df5031e10c814d0a9a031406380eb0aba1594364967b00061bf2075c48f018a06cc248957b1aa247ea063c0eb043205342a6848f2c9606cc06280f503ce122c24894672cc2006403485092af6031c37d80f31e1908660a6854d091e592c0d9822d018a03d40f3848b01f2124411a8a9928ce4374b3097470bb20864a7b818d043e553a11ac48f018a122c1bc914918d905360d9848f01ea03140f380232c9655a40c34107a5360c1491c40d796ba1adcb4a8448818b08d406281e700461e2c24781b306c6035a062c4910916))))) (q (q (q (ReplayFast.packedGroup 6 0x862109c9ed09d9067e566806b045903fe84680fd01fd0626c038544817b4a8c8c3910919aa0bd43c2808f2152479c8a0915f0ed215945ae86cd017a0f3a0bdc36729dd005e042801702f61cd435586a50d8618e4149417b82ae44f49f54017a54633549538d29214a0bd429e8785010a005cad18213095a062437c86fb02f6236c3668329083506269519187033d005e8c387352546335495382f50f0a0214034801707aa0a4c05ec6a50d56121405e81891d76126a1ead2a31b060214071829309a2121428a43cfa62a0b221e4c28704310f069fc84cf0409067e26880e280b7016c0184087810e067a113c087044d05ee043817a8773021c1fb42ab810e0aaa000c08700010966043825883f7021c0fd43b7810e162a081c0870205044e0438112876b021c23243b3810e520a069c08701a50ec604388168743021c23f4387810e20521bcc08708050dde04383b486db021c1db4369810e52ca120c08704810556043815482fb021c0be4059810e0162195c08706550d0e04389e68683021c7de433f810e57aa19ec08712290cee0438952866b021c896432f810e5f52196c08723510c8e04397e6863f021c49f4317810e3e32188c0872b550c3e043966c861b021c9b9430b810e475a018c087006102be04380ae8613021cb564307810e4a4a182c0872a090c06043950685eb021c9a642e7810e25ea171c08713050b86043897485af021c4bb42c5810e25f2161c08712a90b060438956854f021c4a042a5810e256a14ec08712cd0a46043898684f3021c4c44271810e2562131c0871321093604389a08463021c4c7422d810e26aa110c087129d083e043895c8403021c4db41e5810e264a0ebc0871315073e0438998837b021c4bc41b3810e25fa0d8c08712e506be0438944834b021c4b241a3810e26ea0d0c0871291066e04389948323021c4cd4173810e26720b1c08712bd04e6043899681ff03fc80784631db104d6bf58410825f3c4c19e8190824b081c110800882032264bee972c81af113c8a640b5942a040464f40998366084a03ecc6d07aa021c05a8483006247448c3805b00fa19b476b85190cda3b5c2a7946705fa035a03ec0791e1a131c2528b8b2b5a19fc8158015003e14fc9c294c080b731142148375276100c609789b0801304e40b98e01001207bc0d040098062002417e8566801300c409a8e531cde00240928e42806305cc700841f026e081c0b98e01006204d403e883f10e6394c0b18e2b010e039c2b3804329d65a140cd860b101a390c7338009262e4f8c73784d71cc602648b4847d00b504d625b84cb0992399c10281351cdd002616b81731c0200c409b82070aee0f8436f8671265e454c45b80091c56115c14e8e6482e705cc7648e6508aa04e20b9c2711cd904de0b98b0d1c024674730813704da06862318e6c833f0984bb6417382e639b489e8e01049a07c423190cd1cc105ce136824c82cf021c1534139a3a23982092c2f10acd041e043897f09062b145e640db8536225c466409f813e0a640d7409f8532198487987830922027c06d943305d6055c08380f700723e0c8b593d9253a1802083c00501b70a6414a866121e65c4c384870b0b96137c1ae81a3016b1234636409f8532437c116408584d60212049c33b067e0352042d2a31bf101ee27c826e80af1224049918706a6015c62d84f718a9015e0499187069e021c03d866100ae036c14c897712d2027c4d592a3016a02144a5839b1c01027e306809e81b7461c1a989a9069e25dc33082990b8a036c95189ab024a0e7434893e120c5036e8c3834f12ee0a642e2830f00b1015e049918706a60a5424483010462076406d80d514f204e4083808702e6028c02b413983b20384083c7af22b621a408340db8126461c1a7806b230e021c03d84890cc20a640fb919109f607e40098db3264d024e043809300f612246108ab3131e01ac06081d901c21ebc8ad81390f621f44434878f0cb2036c6168167163a0a445b392cb258e309c115932118025404acf8a2482cf198412a80a30c1a022470740dba546036a09cc08700f6592c10d412783c605b429f812724a60692093c1a7034a57dc3a48cf481b728943308c230242139c8548c2681270eec04381392966024c1938489024e036c0b387b5106e0f0469b8f7d06a206820b3c087036201648a38a3481b7049c24483bb010e04e4a598093064e036c366835102ce067c1e088390f6e06c60e79734833f198427e84d082cf0eec04394b30cc2016451a89fd228e1ed441b83c109fa53ea06dc127091204e40498327010e036c51f80590d89036e04983270912049c33090a90272059c29780db18b21314639416781260eec1b08127010e04e4a598327033e059c1bf8c1509ee303a0cfc78f0cc251d440781bd03030d8c636412789120eec04381392966024c19386611296267c093818113521df469b883910de42a44d288e925960fd20c0c32707761b341a8897707220f0441c87d70cb20fb437f870d131226942978892824f252c3c789ab24f214e441c81d70fae269409386cd06a225dc44989890cb244ba093c127135105e60508a368273024c1dd854b01260c9c0c086cd06a20774951848902f21d3c3bc8acd18ba2f24633806b0182048c8a387b30f5e1f24434815b09de11cc09c8c6f07e2570a0bcc489033e) (ReplayFast.packedGroup 6 0x2a7c006d23b086e40b41ed842f204a09f4818902f001a40a4a3381870a12120c22540e78076038e07191d11ca9038e07183db1cbd038e1f08e5508c637fc72a8ec908aa396206fc03b0b2248a42b340db84d602240fd40bd959a271c45a8ab28173007437d409f876e237a041c2a325f901ee0508048808f01ec04f8bb705c22a1491b826f008e0b8404f8bb700f6030454289030f6e22cc2f8407b975e01ec2418bad013e2edc04185bd1509020e1708bad00da027c00b8083013e2edc1708017177618143c583c52b3e27ea03dcbaf090601ea04fc2e103b21e3c2468bad00da122432c8667175e13c48a38bb30f5e1ec444187d1013e005cb0480990d962eec2ad86c3017227ec05097610a72595438c8b9c81731e3cacf95bf0d75027e246807b80f62eb2041cbb717760b840418b53017e54c445987b712062a12041c083176e2eec30280b9013e2a1205cc083176e2eec30283db01724c3404e848305c22eb40368a85247616f4993858328c502e61708bb725c22a1404f809d233a4f640359327090611d45d691b11c69027e17081d9087e120c5d6408385c22edc5da8baf137a21a445480830be22eea041c2e1176a2edc5d789bd10e21ee4951823913f501de0608176809303046b440479776005e00e8017008e099c2008103123a046c0b380490431011e0028017803a005c1ed834c802f007465283f70e8e5b1c385801724761c2438794b5254604c446c978b0b96046c6a3821906ae46c4ae7822707461eb41bc9326802f450400b401d8d561ab40fe8043008e005404180770f020f6c3a289d70039020e35286ab0d5a1cd4041862d0d864c4c7e34083813e02e4041843727aa4dba041c09f0e6a1cfc3c0808320ee47441f240838d4a1aac05c91ad0ed6020c39f86ad25461e043a680bd01e208640988d65040a16a49458fb30096465477a40bd80064dba05cc0b90f021aac39a86c307e651ac250873f0a7a461c2a7801904823d1205cc483013f1cd414994570942588404186ad2546038c91d94ee811b066c09c40838d561a9404186390a7a561c04f86ad254604c431691ad0e7e01dc27780b9023635948c382930b5202f409080db011a0b1206dc29301b6037c073820300d6249c0838f3481cf2a342738a8881bf2d6c2738b5681b72e5c2738b90817b06bc50389ef13ee249c4df409f813e02e635286ab010618b41e7409f8106046c6b286a50d5646b4356876b26f24a8c098862d0c721cd439f80770f0207a429e8019052602e4089809f09f651dc753842b1d4a0b6487640b9822a0b2ca1883b304a5027e9ea804b07ca4f549ed804b0022546a046c76b0e7e13eca3b842b1d49020e39a86c3230e1cd43c083f30d96027c355946b0d5a57cc352838d0bea58acad6808d01061b0c03b80b909de2e5205cd1d11e19027e35687350f020fcc36580832546280c2778076811b1ab408640838d561cd43c083f30d9601dc35692a301060e3c1bd839101b613bc50e40838e6a1e041f986cb00ee1aac35692a30106036c2778a2a81071aac39a878107e651ac36586c32be601dc35286ad25460df41c6822b0bea0924b158083073602340cb40838a022bc41d5829d07622c1c5908b23017e05040b08083046a2214b2b4077837e1ab404f80b901be0fb4355878107e651ac36586c909421b0caf980772546075445280e7214e360c17a82452a2244a45f880bc81cf5c7401d80e683ab102c06d838e837f02e43c080df0d8657cc04f86ad25460ca40cb40df87b602e43c09577041606fc04f86a50d5646b43168021037218e411081e5185e075405f823701be4a1c3d7815f02c221a46028c3b24be14f41284237813e08840f280a1041508860df86ad2546088409883090409088610581bf0d4a1aac316802124d24ac441c420b837e027c35286ab0c5a008431c92a3044228a4521832f03ba1dfc1e39309107221bc22e925e837f1a94355862d004218e403b809f254606fc1108a290ada290a0dfc09f0d4a1aac31680210c720f6c03b8391185e079485481bf187501de05c809f0d4a1aac35692a30f0228041738bb100ee0e541bf8aff1746036c31c862d07b62f2c01090a917a606fe4ea823881b757cc1f98f99048651aa03bc6ad2546280404f80db1762008493488390f6e0b9c0509735070e01b403b40db8d5a4a8c09882e7140202e435286ab010a18b4361827f081d02e604f86ad25461c3c38680b914020b9c5d18bb101b600843bf823710721f5cbce837f02be4c0a05cc0b9104620c4387809f0d5a4a8c06d836907820084205926681731aac05c870b0e1a1c3c39a8701013e1ab4951878102620f04205820507ce0ed441282a901b653242a881bf04165c3206dc6ab0f02036a04fc09f00010f0609883c087cf047c50d40db810a1ccc3b38765091a12241f380da88170dec1c88a1a876b10d49168a50846f280411b8ba2838307041da423983aa08e2201c3db1ba110061ed889a87ff4a8c6a542dd8d1a0b72013c1ef004d0ff6330960a87f71984adc40918bd202421a1c34302cd0aee15d97de87470e8c5fe43f987ae0ecc3b843b7884e4c9a0cdc49703350c0618083b687ef19840f7810287db19841f643f583de461a105c20b04310fb6136816687d31b8cb6c43db84da19840f7918702cd0f56365949c879f46b410c43678516)) (q (ReplayFast.packedGroup 6 0x87462980eb281a2c9c8a780a3006214fc93a800d011e449c01e964480632c9c10e8c530eee064451883df0a72144445988d5178e4fd2006c53f1e4614cc61f400b88260f6c018805100b6057401c806527aa0034135803b04c24c4c001917905a25f640298079020e20fc42387f3102220b401980c50e3a1aa48f8800b02fe423407f94672ca63ba2005c02104d609547608eed1dd63b3c2f083650016190c07e82af1836075c1d28677016d031603c80032fb209ac2c7817702fe35247608ecf018a3b9a0bbcd4901fd00ce032800d00660f441358ee11fd63f2407e82748073016c028803127aa00e4032817705fa0aac083800104c2000c0f5936f27b20a2a0bbd313006105769e6803080b700c49ea91870062014401c93d5055621242c793d904c207ac00181551e360aec1814053801a5f6403c8107244100c601880518642461c0b34031807200c415581e727b20144000970102a9014601c827d0b6e00c49ec8261065e014417f94232d46079c8c380d7010e016a028c45b04fa4f64197803900620aac0f3826124c2158402882cb253a1dac8c3815480a3008416a817705ce2e4c54582e1124e4b840dc403183ce0084130832f04d600ec01c83db064e0acc1c480050abe15849ec829f0b6e09f4890855702fa0a3414b83cb0002014c028835d02ba06e4bf5832b2f921d943b5815706e633b40cb81a902da14949f7848105c214742dd80311922325c64181d909b5065e0008ced004201949f8852527de1204170851d0b7600c418c81970fa50cae1ed876f11f20dbc9c990f30a8a0b7e22888cc83cf0cbc01d803917fa236c0f382b30ac2116cab6817c83cf0984197803b11b6420401c83db03ce4f6413e8fef02ed079e01d91ef00ca041c16f88db1a7e0bac92597ad03ce09bc19590b8865f00e49ec845b051200dc9df8005230e0aa43b092f286571b7c14b42cd84aa059a14ac1090c0e003a116c109059a16fc1954165819a07aa091c27303d50426084832f2c5e04261a18acd021230b419a822d001e05941a88bc9024613aa0b2c22d001e04246168907033e2b3441a87c917f204ec0b28fe084af231c0044165823a1e2c116800f120e20e44178eff013a028452081e32b3e4bec90b8c6718ea14940b28c1682130cd4116800f04ae2b34084835317f2249c2b54109866a095c0cf923b159a07bc116800f18f60a54b2f84f30b7631bc749828d02122ddc23a892722922fe212bc33503de003c566923b033e0cf463d965f0b76095c749433d833e48ec5668b3503de08b41aa835317922fe409d8be3001229041c18c1709f60cf21a1c57d18f50cf69d181e92d0646d4ad082ad264e4c343d692d8866b067c01741238246319a197c8fb15990a5614a8c7a833b03d405940e78b020672020c04101cd0cb602083c882030104080400f8082003a02dc04100b5021e0208086844f0104113400180820002010c04100410966020825881670104059432b8082154a089c04102250a5e0208296864b0104285431d80825f8218dc04128f50bd60209724837701040dd42ed80825f72170c04106ed0b66020836c859b01042ce4241808209020aac04102a90b160209742856b010419542a980820d0a151c0410a850a76020832485370104a4f429980820cd214ac04106590a4e02095b484ff0104b39426780822972132c0412cdd095e020968084a70104abe425180824bda124c04118ed091602091e28487010431f42378082281a11ac04116d508ae0208bcc8447010461941cf8082073a0d9c041036508860208a2e843b0104627421b8082302210cc0411891082e0208b86840701045f041fd8082310a0fdc041052507560208c5080bf017c00281d480bf461c02092e300be14f42fd930d06cd07ae020821881230104111405f808200740ea873f25c60a6c6f591e50a9e025c02f84832c42001491d9187020a55a42d6807c80bf01042a7853d003a075439f92e3053637ac8f2873b0e6a24e417c829308960244009831b00be432c8e4843882cf01040b341d58e76153ca918056837f01040108c8503760dd410041af871e14045938385073e2c6c8798b5083370104abe87e4809f01040274197944209ba0bbd0c3063905860208a60821b11d410e4041821a00140204115aaca0a6a020c659008219a402bc55b04ae005caf1404182c20104086804b022a198433381772476027c02b4177821a24842a5405780ae04320b0c041021a012c33081150cd20f2c14c83c306425fea08ac4890229050603882a4822b0434002971f0532043400281ad022a004c226871529b60d841ab878909b21c8c7724115821a0014b8f93db23be0a641b083570f123b92086d1d104fe086a02bc05706ad041e252800c808309fc333804081a718041a785de810b3e1488640419ea6010415a8085052a1e447a98107091a0d3c02b849b0cb20a641e5831109120434069836e810b041c24680411ea60d7c02b849b010a53bc244836106be04343c782ed056e233c0f196452c760d8c204410dae324bd2083c04b1ea5040e16690bc81cf059ca06821881130fd412a833c8103099407b404f82360862017d23b01c50036006826b0112461c0fd400d81ce038c91d83db205e10bc81283d31dc64f647d581eb009e00340818fcb010245e49e6901700f23fb4017836a8207) (q (ReplayFast.packedGroup 6 0x23443b3835715121a5405d903a80d3015411581dd077609bc09792510b762a2202dc05b00cb006c10180550e260dd41378327066203cc5cd405b8776059c1c0877900aa030402d903b1505016e3bc80550182078c01780650f1600b4193807d00b500b60b58bb9005a54aca1d92d900d2090caf98eb7076613a203ec37500a9019602a8061197a0dd2030c77900aa030402dd03b016500be0178a8b09ea2a1c017c02f001e13d4010402f80aa006c0ee802f04de0a4cba8925109f20bd2017c0550036016c4838837115e0ee477f80a1005e0184505402f803600bc03282f4805f078c1dd805b005e0d5c02a8907106e22bc3c5950f177e16242778bc080cb13d4162406180aa22d4302950f13f9016e19383bb01e62e32017c3b9005d015602a8001008e06cc16084ff106e22bc1a381db00360b8c302950b2a1e06f424182d680ab09bc27b82e6807b469400188d88077002c071403984e607ac000c001230d00de3ce961b022500c61dc839f00b10076146813e8003014c0008355003a120c00d93291a961e4c02b8243051a2c12000c01d090607a43c9811b00020d54bcb960928f23f44363803123a2236c21c821122d20fe2018cfd127024744a8d401d89f64fc401891d1003900c625c83550002046c0f781e90f2656849c08131274606548bc96090742180c2fd824e803b07ec25c83550002046c0f78793003600746a586e900623a9401a80c50cfe045cc03403188ee4fbc1f9850f03110076000923b06aa07bc0f4879311b60854b04947903560f5c1dc84792dcd006e951801b200e47441ed801b007600c401e87850a7a007400b918700c245e401b9037049e453201bc3db003600ec018803d0f0a14f400e8017230e0184759914d28cd00c63c2803b0a7a006c1ed92a3003a005c01b80612b42597c8bc803107d25af47598c64806300ec00d95a10f0a14f41ed801d254600dc871806102ae1da404f824f006100768e793230e121d0200dc01b000a007201acea500aa52c200ec03b0a9e006c8c3801d23a214f495180350072236c886801705d60adc2da80530ace014c19191a70142029a01cd509222e178caba84aa806b00ec00d801d23a214f401a851f11b500d68c38017066e014c0328078803b474400e803900fa054c01a4055897e0eb201cd187007614f495180392c6e007445d403980be1cfc2da9466806b474401d92a300be1cfc05b401b80761e1402d8039010600d4346801d0e6a039c00d8204806b00d401c808300f2015401d805b0b060f6c3c288db0df20364752803b07b614f49518d29230e5ac42568799217100d602a80390076016c2c183db0a7a153c3c292a30eca1dac01a88db0e3e186c2fd8d291d49020e02a803b00b6160c29e878501e2236c041876b22de1e72041c03b0a7a016c2c1805501e2236c1ed854f0f0a160c3a094b50e1212a40e489e3085a11f431d4055807200ec02d858307b64a8c04180f1002e028ca5a965f00aa02de2da8ea4814703c40ab40838072028c03c4039816e00e404180c9230e03f404792fd0d9a0ca207ecc31011d0326001805a8107016c2c180830006236a041c05b0b0600e407e80c9230e020ca3e40fd9e1a5ca4064c01d266100e605b848325460c6c01d805b0b060f6c29e854f0f0a03c4064803908c21824a20828d0226236a01cc3090636000401c80fd246e4a2a064c05b01e20c9c05b842d09064a8c184831b0076160c2d8853d0a9e1e141b493f912560dd431286290692032446d80fd9796047c52140c9aa121e7438f861b06b6032400a83d48173046cb2f40b7a546060c00b84f90071028e8c380171861016e02d964b00b64a8c05b8183014613ec05c80c583060f6c088809e817300ec0888104816f00ec1ed805b014613ec0fd854f0f0a005c636964b1d4a017c25e92e308f2055c0a240a380b6028c03c80b9230e2a5c27a8c30814702e4951803909f2060a00dd2a3230e0c04241803b0a7a028c137803900f2006c097839109ce312a051d187014601e41a58345008d028e951918706d20c6c9fc877b044a4a2a047c00b00cb0544071405ba3a2005c1ed92a3007a16d41ed8ea511be0c6c01c85bb2515014e005923a80a311eca79403d8076017c971815700a900ee01e80170f0a24c40029187007607aa01ec03b07ea07aa01dc03d04da00ea01ec03b04d61d1c3c287450e16014417c803d230e005c8e882f3207a127445d4051802e1e14498403d802e1e140f78005126100ee9f8816680734fec13740338b7e0672018c179049900360068c0b043a06440188a310962314c01991dd04da42a2019c031146230fc0068c0b043a06442588c530a7a00cc0908204806728c461f85350322028487183071ded00c60c881d9043a4a8c0758c530a7e00346058c3f0a6600c45b6803b00720f6c019403b98a614cc382821d0eee03ac0c88b2701460e2c024846b186a0f8c2418c2a807305b429f81e3034e591466c88e528d20ad2019c6b7291a4282018c673013a2e62006c21d0062314c0ba8719032200345b68629017e54c4454915b141209ea018c1750e32441c3c2853d0a4200c440791bf236e184c30b868b023243fc3a186390de62e2a018c1750a4214f43c2871900620fec1fe960f0e8500c610e8191254628c40508d83164e182429e8f230a6a30fa006c7190322) (ReplayFast.packedGroup 6 0x34009802f003e597c14e80231cf2006c93d8e9309f203aa011c01b04620424302822f1d25007e00f800d2c95007e00f802f0026003400d804103d600d473c85bd021200dc0118c230466085404b803b0c0a39ea01dc1ef010235448c781fa806f16f470d81e3299500d6017801f00060854072401f8f16003401a827f006e008c0f5803b2382473c28486a1003d00ee01a802f0b06000c25180e4806f003401a8045005e153c0f1801b1cee577c835831f212900d601a81e3001a153c01b83eb016100de0178013001a006c0208e791cee16f40b381eb021228942988c27281a095a01ac78b005e004c00680412b4239e42de80350b12308c2778c24806b00340208013005e568473c85bd0462076400d8109197604743c58beb23f604ec071815b03de0d5c3e38e7b05f602ac73e402f801a48ea00fc8f703f5004e010800d09ea003a006c483003e004c006801b008200bc0e78223043207640b0806b00760d7c1b0843d03aa073c0b3914701de1ebc11a888309ba41d410d402f8026003400d8041005e022c00d800d002600bc020860526fe22cc01a826307b204e201ac01b001a004c0178041080e006c0068013005e0104302937f1156229c8ab87030a5a1dd43478c2e805f314c0758c4b186a1ddc061401f8026003400d8041090600d400f802f18a6312c0c88077186900be2dd802f0c0a4dfc459882f006e01ac1e2403784c6242409c4035839e08840ea82230432242444387b50471004e06d8012803f08845198a2700b628b2009c01b001a00d4009878b2bbe15142418037007e007c8e884b4803f12b4319879d003e0b7a01fc545174a1a34ad6803f009202847918f1d09de09143028c468093073c0b9808d0c0a426a01fc2211466289ca018a2c806f079451480a1009100d6009801b2bbe1e2c00681e325f6120c00c803701b600fc3468035004231046179403187500d68e89179006900fe006878b03c6120c97d80190036004c01f81ff0df500feaef85cd227600fa024c02103ca31040328c2e807f160c00180e511ce1334127939b1d49004e3c5816703d60264130800506ae4524bf5842d050e015cb04400d8036577c024848300fe004c006878b0d96014c8e8803f0086070cbfd408b83aa05cc91b8c3680ff120c045800d80fe0032045c049013200141c493db204d01fe0458040805f05cc0178c36809301240fe84ef0041012604f83690036010402481731466311c035813d2e6a1ebc3da87b710d222cc03f84ef037501fe00d817302ce07ac2418c3701824bbc92f8753087601fc0af8c0d029612bc94c4049813e0da4020816703d60124051848304c5028e0d085390c0a1ddc313864b1156229c982940d05210126302877700d60124bd98483144d012605084b10092120ca068c02813f14fc02092fb001a120c045c4f70042079491b8c2e8083010427b8ab680ef1c0c03b40418166028c55f82a500822a8c25889c503be03543c5808b2b3e120c55c8ab5253e38142f8408b81162ada020c041013d028e00b80d4813f2ae455b80b300362afc0458483156a016e02d85f0811713d4559408983821fb2041c4f7041d001e01681e10112095458281f92b92157c2b080a3260e50f43b78083000d019e0458067014e044436c965f04aa03a412a9191013d019e033801b0529019e033808b0db24f2a033c08b0db2597c0078089005616ec05b903f00ce006c08440b780a638ba057c4f7184500ce36c8032813f0224b5e94ef04ba061203ec2d500f9022e12a81672476029c1e683cb013e022c04482552322437c074800527c207e40fb80912e3600b42ae801102f61034a0280d106dd029e12a833e814701a4b41408b80a60b3400080a300360a54b2f808b01a9028e00d8109052a09540b3800101aa019e0298066813f095405c816680cf0224015825500ce0014016839d1f65022e044802b1c5e5b6a015c25502ce0fd412a816703d21e4c1e1824b0056461c9f082ef000a001c016808385ba020c0a68ff704b63f02041c2dd1da20b9474e402b84aa059c01581e11b0500ae12a8091050a059c034913b0ac215749ef966b007e17bc04f802b011602bcafb82eb059e1a0a015c2550bde59ac0488285050e44ec2ae93df0496020c015409f84aa02441428287227615749ef966b007e17bc12583112946085c041c69505d501f6175802c80d301a40b58d8280d313ec07b8d8303c203b2032c1d900910186241810880bb0014016405b87b222ca02ac1e302d6503446892af09ba08eca8482bd0eca1d9c02a92db0516017485e96a905e2084a02ac0cd26f65ffa023c39f040d00e6000801b0d6e042a017c23922e24902016c02f090600b4023800100720b82017c02f007300b4023800117e500be0168047000209bc27c8bbe805b00bc02d877f00aa00b41dd801b100e13fc549402f90721edc02a802d005e006c01c8a0b0472120c5e84039805e20dc457805b005a01842f8803880c3016c45a805480b700b402a801b040608dc1cc805b10721f5c05082a10041016e00d8203005a08dc1cc8779100e015201cc48313fd00b60178483003600b40328bd0805b00b402a81dd007208ac2728bca807300b402a80610c0a4172016c1e3005e0eec02a801b00b608ac5e8877f072e0e0457e8ba102d61814034878b007200b45ab952b0476)))) (q (q (ReplayFast.packedGroup 6 0xd4020801b00720114024800101aa13dcb1680b3000203543bd89cb15be2a6c9d183af0d822b6438180a50c4e2112024c0350082006c0e9800101aa11bc27b800101aa020c059848300f62b3a022c0350002035400d84f70166181456f4039806a00e4022828d274600048c3835d29162632022c0350072000400d8ced08da00b48c381ef01aa0a8c831818f09ee0c34034905114d5010601a8001279500d600681db00c201cc030804900ca1e2c00680b3070200d4acf848300822aac02d8aa6808301240b3800d00c20e4c020802c806b00340308393005a0e040248035008a01045524035801a01841c9802d009200d4059877f003601b40b3806f09ea4be4bc380bf00aa0062037c01b00ca00340308167072600b4024832703d603cc02a80c680c3019401a800d0036018419380f3154101860598adf06ea2b5427a8060809300d400681db003602cc0249267107201dc03789d280ef00340ed804900e702cc0ef81f4809307ac032800d03b6006c0598a9313860efc11d804900e60e644e08605066204eca9c953b2a161d6441a89c9103e4a5c12c407380ca006c54989c3077e07ac11d8049006a003405989d3154202841ba8eff15aa01b4241819e80df077c9584035859a0b0c00d81a5001a076c059820f03d600d49338833114e01bc91f827080df0694a06829925ba058a01ac01b001a00d40f582cd058606941c98073061d00d60f5800d0036069415381db059a0b0c10784d5006a057c037406580ca0c32039c055005901be0b1940d04e101960f5806f00e6019429280d502ce003405995411066229c1a58605254203e4016805509ee2aa2039c0b3001a0354037807302ce006c979875d090607aca9580770e262b5203bc00d0166550441988a703be1c4c30292a1154d01ce037816701aa02cc00684f900362b34aa08837115e076c3bf831d2616077c00c84e32f8a01540db406f8166035427c801b017a006c00680d5016601bc389848315a901be00680d500de22d4059406f816613e44e3871309062722032c0d5003611ba024c2b7250607141b8404580ce29a2020c05503d500fe1a380e2803300640f58001007e151c105806b03b2006c5c487770c0a5ecc5bd8483000a2dd201fc54703d600040d840378096022495687ec8067012c46d401983d600042a380d48027000c2e683db023607ac2168037007a5c04009878b2cf61c8400c8011062d004e08d80032e0200cc216811b03d6004c3c58341003100de01b80130236000cb80803b83d644f48f597ff02a900de009842d023607ac0b38285015a006601b843701ee00f4460828d086e03dc00182612e0200f41ed85cd0f1659ec2fb92fd0d8e160c24180f30026010c00b800d0076031c778854f2e8e371c00c87f517be111c06b403ba5fa1b1c3c580170b06061c2a797471b8e00643fa83dd0a7e26d47d440378026173447f4013800617341ed85830b6200dc08d801700fa059c00681eb048207c401e9701085a00ecba0878b01e6120cb3d85f70876076c010801327661814928403bac824524ae18149048d00de001807d2e0217343c580f3262100d693c8839105e1f5c1cc85370e0611040c584c117b900ce11381ea805f094c1309333051500962dd830a8047081c09297d6802700846208201190a1dfc0654005804a00141998022800b104c91d801301aa00341a380e3000a008a009c4132476006c0178327230e0024006801305620e6412f402f8046104c91d800501c5008e209923b0036597c0168025004600cc017800905ca0b6c71294eb1c99008e01284132476008c07183610036019c06a803716a208b40d1828d171202fc48180350f6500de209923b001200dc07a8248806f104c00d83db2476597c7498727005d00d63f88228805f1adc74a402580e23f32011c327230e51f200fcb4509e62cfa009c167001a024c0168013064e22ecab486a3003e445c88681272a11007e91d965f24e209a2009c00d012600b41668a671176007c094812b0026064c054819926f6430c0b281d080270034049802d003e453445d8013064e008c81a833922f247440394023801a024c016801f059a299c45d8013064e0a240f5812b025248043dd8147218608f404d94eb03e612747ad83ef17e1007e0068093005a0b34533802303e2007a011c2cd04d6299a00fc1eb11760c9c9838f15041215ec3b5815480270c9c1668a671176445c15c945d221a45241d4840526f653ac0f8823f0352009424c9524801b004c0068041003e01ac118401f808201bc0a040138082004c01785bd001a006c084860504621ddc01181d92f6630841668b1d0b62308c299801f144a0284b9a92c309621ec43db8b671802218445388b3047611a4325843b0eaa277c31b872a803f006c0068041002600bc2de8109184614cc30282310eee008c0ec97b3184216c400f83e10f16078c91d803511662354a98864b16ce1d5431280d10e561a34b0483d7094500d611881d9003604241f087b7105e037401b80e0805f00340098023003e0f8400d802f046204240ec8605006a192451288b30f6e20bc91d8c2301ba03842998037813a115c0da926d184e14fc1ed8522805f008c00f83e301ca003491d8023003e0f8c00d81bb07b63a4a011c00d005e30ac01183e3187d00d630283c4805f003427c80ae8047) (ReplayFast.packedGroup 5 0x62027c273009d020e147802c81030b44164407f85a206b203dd1ad0031018e031802c80f3524c00c407782de00b203ad64d005901ce00c82bb005901c600c97ff005901be00c82d114a901b616880ce80d30afc01640679e360062032d2010031018616895e280bf4ae400c405791820062025d1890031011e179802c80870bc4016404183e600b2018c20d003100960f8802c803f014c01a800d068e07c40f9826b000200d413080e3003e0094178802b29ee087c0c6402b88724814911810d00c100960008004803f07c40f990d6803b000406f400981260032002c08f00f100060038111003a0024000800480130074000801d00ba0b440038009079a0f2c1ae818125e5002600d801d0002001c084800f00ba007c13080350056081c0128008805700d400782d11b0e10c401886910b76537474a401f80ce140414d8046803b001c02e82d10a9607ac3c581fb204e18f402b4011a17a0552003c05309f601041e6801100ba0b440258439000e0ffc02b801d27c1001e16883cb009600ac0038439055a017c00f402b80865724099880d051a00aa00fc03508720f341e582d12d064c1c972806d0ede034c16380852e8215a4a3c813f051a007a02fc04b079a0f2c168814f289e48148b385af0a761a0c8d78313062a0a340e88043039200cc2d6801e80a3006c05a404189f6152c020804b0872004402e82d10036078c3c5848325f6567c02893810fd25e5c99493230e0e546a028c1e300ba0b4412093072b16485c0f58357204e01d495c4041809610e4008805d05a242f4a27836100825fbc97d4041802201741688361009610e429d832d03c61e2c24181590e3e0ef201bc2d1125900ae95683b2802301941e5801100ba0b4401b401180ca0004025843900ca0f34034802b00ba0b441ae804127c22124130801100be5fac028405f8b1e1b9402f811480830174015806900ca00d402582d1079a0f2c03680410122098403794b521e60dbc95682d880df5b74168848305b1010602e82d100ca0f2c1ae804b087200ac14681f903ee01042ae801125c204d2036c51d00da0d6448782e52d4e087c70b406d8012087c7d18fb4806f5724146803680d34fc4032c02b00ba0b44032836106ae1b34096406582ce0034015805d05a20c9c1b080170096021c21c83f1008a0e4c1c88267060a2314526402b80ba0b44098802b00ba0b4402582ef087242f4a27806506a60a3401a8b05064a14742dd81af008901960258439240a59d48b3805d05a2152cbcb86ef00ad0186902810280b701c401a4055804218140df4049867600fa022c28300110106140809480730994009827e806b)) (q (ReplayFast.packedGroup 4 0x1cc031803b0552168c45d810f003601241ee8fa88017001c004801305d9001600380090026098402082ed02d2048c03988bb0009002600480070236001c02e9631002a0bb4013858504ee09940b480f10b061054a24977d004218140284009800e10dc0038277000e03c42c185b100124a8c135805d0b0a152c983958b001a00d49b385c904c2048c005815500be019c31293d72e824224010400b80ba152c2c280f10b060bbc0e6814305ee30740224009800e03c4193800d00ba152c201802704c2013c00482ef00de021c0198054801303c42c1814326860bdc2058044800f001c8c38008800f09b40034009801209b4000800b22f21bea005c00904da09ac00f800b2b164c1c029801700021bec9b7843905d20b4c008400b80160984029800904da005c00086fb00c246840368566803f5a34005c123004a0104136800904c209ac005807123a2014c00086fb26de011c01581548017002c091800d006a0094020826104d6014c004826d002e000401e86fb008e015c015803f0092008a005c123001a00d4012804104da0004004826100a6005c00e804900d2020c03b807b02e20aa40188075008e1bea004c26d04d6007c00484831732000400580352d1a01fc2ac400984da007c004826d003e00046e68004803f007c0164019805e) (q (ReplayFast.packedGroup 3 0xc00380e300b60984135826d000a005c0088109001a048c04c807900123b848108fc9203200a40f683d3009a071c07d846300ca405c00c801c8013016c01a8399070201640058008800f001c008c003230d002e0f1891129d6485a004c06b04f1001e00683470069000e00281ef0002160c05c965f0006048c14f827704d601740cd879b04c2006400b93670b46012c0e593072b865d0401b8379026d00160028009230d00160038437000a001c20c800700060014004801300fa161417680392c62094400a81552d4a072c0804005800e00240098583000600140058041004a0984021800d02d209441d380350246) (ReplayFast.packedGroup 2 0x3800303de0014000400780ba000e029800301ed0016afe800380a6000c00380e304d609b4002805b0016005c0048109001a4adc040400dad1a00341c9971c8017014c071805b001e00d4b2f830b0b7640fc77584632c9640b2004c02500a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33914 : (runProg 6 (evenMask 217) (s33914,get4 s33914 0) p33914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h76 h82 h84 h88 h94 h102 h104 h106 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3530,Z7593,(R u1 Z3 1)⟩,⟨Z917,(R Z5108 u106 106),Z917,Z917⟩,⟨Z1796,Z5653,Z1796,Z1796⟩,⟨Z2762,(R Z6720 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),Z3730,Z7765,(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R Z5222 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2029 u111 111),(R Z5820 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2947 113),Z6854,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4375,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,Z5334,Z1341,Z1341⟩,⟨Z2316,Z6094,Z2316,Z2316⟩,⟨Z3124,Z6993,Z3124,Z3124⟩⟩,⟨⟨Z689,Z4824,Z689,Z689⟩,⟨Z1504,(R Z5491 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2569 113),Z6458,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),Z7144,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7641 u94 94),(R u65 Z30 65)⟩,⟨Z990,Z5136,Z990,Z990⟩,⟨(R u44 Z1832 44),Z5709,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2804 u102 102),Z6742,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u38 Z262 38),Z3794,Z7851,(R u38 Z262 38)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5246 u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2107,Z5862,Z2107,Z2107⟩,⟨Z2990,(R Z6890 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z472 12),Z4584,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1390,Z5367,Z1390,Z1390⟩,⟨(R Z2345 u111 111),Z6138,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3188,Z7031,Z3188,Z3188⟩⟩,⟨⟨(R Z718 u94 94),(R Z4861 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1520,Z5524,Z1520,Z1520⟩,⟨(R u113 Z2622 113),Z6534,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,Z7305,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7687,(R u65 Z68 65)⟩,⟨Z1057,Z5156,Z1057,Z1057⟩,⟨Z1897,(R Z5737 u106 106),Z1897,Z1897⟩,⟨Z2859,Z6792,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3854,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R Z5269 u84 84),Z1273,Z1273⟩,⟨Z2146,Z5994,Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z6934,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4751 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u12 Z1408 12),(R Z5398 u106 106),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2384,Z6254,Z2384,Z2384⟩,⟨(R Z3225 u94 94),Z7079,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5060 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),Z5545,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2668,Z6590,Z2668,Z2668⟩,⟨Z3417,(R Z7412 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R Z7731 u94 94),(R u65 Z130 65)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z5193 u84 84),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u38 Z1942 38),(R Z5769 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6829 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3886,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1301,(R Z5300 u84 84),Z1301,Z1301⟩,⟨Z2231,Z6050,Z2231,Z2231⟩,⟨(R u44 Z3087 44),(R Z6971 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4781 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5443,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),Z6402,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z7118 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z787 79),Z5080,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1712,Z5585,Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z6667,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,Z7458,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3539,Z7603,(R u1 Z9 1)⟩,⟨Z960,Z5113,Z960,Z960⟩,⟨Z1812,Z5660,Z1812,Z1812⟩,⟨(R u38 Z2769 38),Z6725,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7774,(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),(R Z5227 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5829,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u113 Z2956 113),Z6862,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4444 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,Z5342,Z1364,Z1364⟩,⟨Z2326,Z6106,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z6999,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,Z4839,Z693,Z693⟩,⟨Z1508,Z5508,Z1508,Z1508⟩,⟨(R u113 Z2573 113),Z6471,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3295 127),Z7150,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,Z7646,(R u1 Z36 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5141 u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z1841 u40 40),Z5714,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u63 Z2815 63),Z6747,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z281,Z3826,Z281,Z281⟩,⟨Z1235,(R (R Z5251 u84 84) u106 106),Z1235,Z1235⟩,⟨Z2125,Z5955,Z2125,Z2125⟩,⟨Z2998,Z6898,Z2998,Z2998⟩⟩,⟨⟨Z491,(R Z4652 u106 106),Z491,Z491⟩,⟨Z1395,Z5374,Z1395,Z1395⟩,⟨Z2354,Z6154,Z2354,Z2354⟩,⟨Z3196,Z7035,Z3196,Z3196⟩⟩,⟨⟨(R Z722 u94 94),Z4866,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z6546,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R Z7332 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7693 u94 94),Z88⟩,⟨Z1064,Z5169,Z1064,Z1064⟩,⟨(R Z1918 u102 102),Z5744,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6812,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u81 81),(R Z5274 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u44 Z2150 44),Z6015,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3049 127),Z6943,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4757,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,Z5405,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6286,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u94 94),(R Z7096 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5065 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),Z5550,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2681,Z6607,Z2681,Z2681⟩,⟨Z3434,(R Z7423 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3680,Z7739,(R u12 Z149 12)⟩,⟨(R u82 Z1109 82),(R Z5198 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5774,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6835 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 Z386 104),Z4044,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1314 u18 18),(R Z5306 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6058 u94 94),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3101,Z6978,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z646 79),Z4789,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R Z5457 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2534 113),Z6414,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),(R Z7125 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5085,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5597,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2732 113),Z6695,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,Z7488,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,Z7628,(R u65 Z19 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5117,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1817,Z5666,Z1817,Z1817⟩,⟨Z2781,Z6730,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7806,(R u65 Z232 65)⟩,⟨(R u88 Z1212 88),(R Z5233 u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z5841 u106 106),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z2978,Z6880,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4516,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5350,Z1371,Z1371⟩,⟨Z2330,Z6122,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z7008,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,Z4851,Z697,Z697⟩,⟨Z1512,Z5513,Z1512,Z1512⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6487,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3299 127),Z7162,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7651,(R u1 Z42 1)⟩,⟨Z1044,Z5146,Z1044,Z1044⟩,⟨Z1854,Z5727,Z1854,Z1854⟩,⟨(R u127 Z2840 127),(R Z6782 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3830,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1257,(R Z5257 u84 84),Z1257,Z1257⟩,⟨(R Z2134 u106 106),Z5970,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3009,Z6920,Z3009,Z3009⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4672 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u12 Z1400 12),Z5379,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2358,Z6161,Z2358,Z2358⟩,⟨Z3201,(R Z7057 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),(R Z4883 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5535 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6559,Z2647,Z2647⟩,⟨Z3393,(R Z7350 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7702 u94 94),(R u65 Z115 65)⟩,⟨(R Z1074 u81 81),(R Z5173 u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1923,Z5751,Z1923,Z1923⟩,⟨Z2886,Z6817,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1288,(R Z5289 u84 84),Z1288,Z1288⟩,⟨Z2154,Z6023,Z2154,Z2154⟩,⟨(R u127 Z3057 127),(R Z6960 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4766,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1424,Z5417,Z1424,Z1424⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6310,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3235 63),Z7105,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5071 u84 84),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5565,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2694,Z6622,Z2694,Z2694⟩,⟨Z3452,(R Z7441 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3688,Z7745,(R u12 Z161 12)⟩,⟨(R u82 Z1121 82),(R Z5207 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2001 u40 40),Z5780,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),Z6839,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4184,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u82 Z1322 82),Z5316,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6067,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3112,(R Z6982 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z658 79),(R Z4806 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1494 u94 94),(R Z5466 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2541,Z6435,Z2541,Z2541⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7129,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u82 Z907 82),Z5090,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6706,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3510,Z7577,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R Z7634 u94 94),(R u65 Z24 65)⟩,⟨(R Z969 u81 81),Z5128,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1822,(R Z5690 u106 106),Z1822,Z1822⟩,⟨(R Z2800 u102 102),(R Z6737 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,Z7817,(R u65 Z239 65)⟩,⟨(R u88 Z1223 88),(R Z5237 u84 84),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2099,(R Z5846 u106 106),Z2099,Z2099⟩,⟨Z2986,Z6885,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),Z4544,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5360,Z1382,Z1382⟩,⟨Z2340,(R Z6127 u94 94),Z2340,Z2340⟩,⟨(R u127 Z3166 127),Z7014,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,Z4856,Z708,Z708⟩,⟨Z1516,Z5519,Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z6503 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,Z7171,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3618,Z7674,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1049,Z5151,Z1049,Z1049⟩,⟨(R Z1868 u108 108),(R Z5732 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2849 127),Z6787,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3843,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1264,(R Z5263 u84 84),Z1264,Z1264⟩,⟨(R u44 Z2139 44),(R Z5986 u94 94),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3015 u106 106),Z6928,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z512,Z4692,Z512,Z512⟩,⟨(R u12 Z1404 12),Z5392,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u38 Z2368 38),Z6234,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3214,(R Z7071 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z735 15),Z4892,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5540,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,Z6567,Z2664,Z2664⟩,⟨Z3399,Z7358,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R Z7711 u94 94),(R u65 Z126 65)⟩,⟨Z1085,Z5181,Z1085,Z1085⟩,⟨(R u38 Z1932 38),Z5763,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6821,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z364,Z3880,Z364,Z364⟩,⟨Z1294,(R (R Z5293 u84 84) u106 106),Z1294,Z1294⟩,⟨(R u44 Z2191 44),Z6038,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3071,Z6965,Z3071,Z3071⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4772 u84 84),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1442 u84 84),(R Z5424 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2518 49),Z6338,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),Z7110,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5075,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5571 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2698 u84 84),Z6659,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3458,Z7447,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3703,Z7757,(R Z190 u84 84)⟩,⟨(R Z1150 u24 24),(R Z5212 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2007 104),Z5787,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),Z6845,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4311,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u82 Z1329 82),Z5329,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6079,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R Z3120 u108 108),(R Z6989 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z671,Z4818,Z671,Z671⟩,⟨Z1499,(R Z5481 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z6446,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),Z7135,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u84 84),Z5103,(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨Z1787,Z5616,Z1787,Z1787⟩,⟨Z2753,Z6715,Z2753,Z2753⟩,⟨Z3522,(R Z7587 u94 94),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,Z7594,(R u1 Z5 1)⟩,⟨Z922,Z5109,Z922,Z922⟩,⟨Z1799,Z5655,Z1799,Z1799⟩,⟨(R u38 Z2763 38),Z6721,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3733,Z7766,(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z5223 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z5821 u106 106),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u113 Z2952 113),Z6855,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4413,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,Z5337,Z1343,Z1343⟩,⟨Z2317,Z6095,Z2317,Z2317⟩,⟨(R u63 Z3127 63),Z6995,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,Z4825,Z690,Z690⟩,⟨Z1505,(R Z5492 u106 106),Z1505,Z1505⟩,⟨(R u113 Z2570 113),Z6462,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3292 127),Z7146,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z7642 u94 94),(R u65 Z32 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z5137,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u44 Z1833 44),(R Z5710 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2805 u102 102),Z6744,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),Z3799,Z7852,(R u38 Z263 38)⟩,⟨(R u88 Z1232 88),(R Z5247 u84 84),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2108,Z5872,Z2108,Z2108⟩,⟨Z2991,Z6891,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z475 12),(R Z4624 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1392,Z5368,Z1392,Z1392⟩,⟨(R Z2347 u111 111),Z6139,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3190,Z7032,Z3190,Z3190⟩⟩,⟨⟨Z719,Z4862,Z719,Z719⟩,⟨Z1521,(R Z5525 u106 106),Z1521,Z1521⟩,⟨(R u113 Z2623 113),Z6535,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,(R Z7321 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3637,(R Z7688 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1058,(R Z5165 u106 106),Z1058,Z1058⟩,⟨Z1911,Z5740,Z1911,Z1911⟩,⟨Z2860,(R Z6807 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z3855,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,(R (R Z5270 u84 84) u106 106),Z1277,Z1277⟩,⟨(R u44 Z2147 44),Z5995,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3037 63),(R Z6935 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4752,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,(R Z5400 u106 106),Z1409,Z1409⟩,⟨(R u112 Z2390 112),Z6255,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3226 u94 94),Z7080,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5061 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),Z5546,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2670,Z6591,Z2670,Z2670⟩,⟨Z3418,Z7413,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3675,(R Z7732 u94 94),Z139⟩,⟨(R u88 Z1105 88),(R Z5195 u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u38 Z1943 38),(R Z5771 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u104 Z2902 104),(R Z6830 u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4008,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,(R Z5301 u84 84),Z1304,Z1304⟩,⟨Z2235,Z6051,Z2235,Z2235⟩,⟨(R u44 Z3091 44),Z6972,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4782 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1447,(R Z5447 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6409,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R Z7119 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5081 u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u38 Z1723 38),Z5586,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,Z7459,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,Z7610,(R u1 Z12 1)⟩,⟨Z961,Z5114,Z961,Z961⟩,⟨Z1813,Z5661,Z1813,Z1813⟩,⟨(R u38 Z2770 38),Z6727,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3742,Z7792,(R u65 Z225 65)⟩,⟨Z1181,(R (R Z5228 u84 84) u106 106),Z1181,Z1181⟩,⟨(R u112 (R u104 Z2065 104) 112),Z5831,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u113 Z2958 113),Z6872,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4464,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R Z5345 u106 106),Z1366,Z1366⟩,⟨Z2327,Z6110,Z2327,Z2327⟩,⟨(R u127 Z3152 127),Z7000,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,(R Z4842 u106 106),Z694,Z694⟩,⟨Z1509,Z5509,Z1509,Z1509⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6478,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7151,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,Z7648,(R u1 Z37 1)⟩,⟨Z1023,Z5142,Z1023,Z1023⟩,⟨(R u104 Z1845 104),Z5715,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2826 63),(R Z6768 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z287,Z3827,Z287,Z287⟩,⟨Z1236,(R Z5253 u84 84),Z1236,Z1236⟩,⟨(R Z2130 u106 106),Z5958,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3002,Z6899,Z3002,Z3002⟩⟩,⟨⟨Z502,(R Z4656 u106 106),Z502,Z502⟩,⟨Z1396,(R Z5375 u106 106),Z1396,Z1396⟩,⟨Z2355,Z6155,Z2355,Z2355⟩,⟨Z3198,Z7036,Z3198,Z3198⟩⟩,⟨⟨(R Z723 u94 94),Z4867,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5531,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6547,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,Z7333,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7694 u94 94),(R u1 Z91 1)⟩,⟨(R Z1070 u81 81),Z5170,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1919 u102 102),Z5745,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6814,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u81 81),(R Z5275 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u44 Z2151 44),Z6018,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3050 127),Z6944,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4758,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u12 Z1413 12),Z5409,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6290,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z7097,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5066 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1649 88),(R Z5559 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2684,Z6615,Z2684,Z2684⟩,⟨Z3436,Z7424,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3682,Z7740,(R u12 Z158 12)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R Z5201 u84 84) u106 106),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5776,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2912,(R Z6836 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4148,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u82 Z1316 82),(R Z5310 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6059 u94 94),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3106,Z6979,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),(R Z4792 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,Z5461,Z1471,Z1471⟩,⟨(R u113 Z2535 113),Z6418,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),(R Z7126 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5086,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1761 u102 102),Z5598,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2733 113),Z6698,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3503,(R Z7567 u94 94),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,Z7630,(R u65 Z20 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5120 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1818,Z5669,Z1818,Z1818⟩,⟨Z2788,Z6732,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z7812,(R u65 Z233 65)⟩,⟨(R u88 Z1216 88),(R Z5234 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5842 u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2981,Z6881,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),Z4524,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5352,Z1375,Z1375⟩,⟨Z2331,Z6123,Z2331,Z2331⟩,⟨(R u127 Z3163 127),Z7010,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,(R Z4852 u106 106),Z702,Z702⟩,⟨Z1513,(R Z5514 u106 106),Z1513,Z1513⟩,⟨Z2594,Z6490,Z2594,Z2594⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7168,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7657,(R u1 Z44 1)⟩,⟨Z1045,Z5147,Z1045,Z1045⟩,⟨(R u104 Z1856 104),Z5729,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2841 127),Z6783,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3831,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1259,(R Z5258 u84 84),Z1259,Z1259⟩,⟨Z2135,Z5978,Z2135,Z2135⟩,⟨(R Z3012 u106 106),(R Z6921 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4676,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1401,Z5380,Z1401,Z1401⟩,⟨(R u38 Z2365 38),Z6162,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3208,Z7058,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z731 15),(R Z4886 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5536,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,Z6562,Z2652,Z2652⟩,⟨Z3394,(R Z7351 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7703 u94 94),(R u65 Z116 65)⟩,⟨(R Z1075 u81 81),(R Z5175 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u38 Z1929 38),Z5752,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u104 Z2888 104),(R Z6818 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z349,Z3877,Z349,Z349⟩,⟨Z1289,(R Z5290 u84 84),Z1289,Z1289⟩,⟨Z2155,Z6026,Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z6961,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4767,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1427,Z5420,Z1427,Z1427⟩,⟨(R u49 Z2509 49),Z6311,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3236 63),Z7106,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5072 u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u84 84),Z6623,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3454,(R Z7443 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z164,Z3697,Z7746,Z164⟩,⟨Z1129,(R Z5209 u84 84),Z1129,Z1129⟩,⟨(R Z2002 u40 40),Z5781,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2926 49),Z6840,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4212 u84 84),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u82 Z1323 82),Z5317,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6069,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3115,(R Z6983 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z659 79),Z4811,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1495 u94 94),Z5470,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2542 49),Z6438,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,Z7131,Z3264,Z3264⟩⟩,⟨⟨(R u82 Z908 82),Z5092,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1770,Z5607,Z1770,Z1770⟩,⟨(R u113 Z2744 113),Z6710,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,(R Z7578 u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7635 u94 94),(R u65 Z25 65)⟩,⟨Z978,(R Z5131 u106 106),Z978,Z978⟩,⟨(R u44 Z1826 44),(R Z5691 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2801,Z6738,Z2801,Z2801⟩⟩,⟨⟨Z244,Z3773,Z7838,Z244⟩,⟨(R u88 Z1224 88),(R (R Z5240 u84 84) u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2102,(R Z5850 u106 106),Z2102,Z2102⟩,⟨Z2987,Z6886,Z2987,Z2987⟩⟩,⟨⟨Z455,Z4552,Z455,Z455⟩,⟨Z1387,Z5361,Z1387,Z1387⟩,⟨(R Z2342 u111 111),Z6130,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3175,Z7015,Z3175,Z3175⟩⟩,⟨⟨Z710,Z4857,Z710,Z710⟩,⟨Z1517,Z5520,Z1517,Z1517⟩,⟨(R u49 Z2609 49),(R Z6522 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,Z7172,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,Z7677,(R u65 Z65 65)⟩,⟨Z1051,Z5152,Z1051,Z1051⟩,⟨Z1871,(R Z5733 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6789,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨Z1265,(R Z5265 u84 84),Z1265,Z1265⟩,⟨(R u44 Z2140 44),Z5989,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3016 u106 106),Z6929,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4704,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1405,Z5394,Z1405,Z1405⟩,⟨(R Z2371 u48 48),Z6242,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3215,Z7072,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z741 15),Z4903,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,⟨Z2665,Z6571,Z2665,Z2665⟩,⟨Z3403,Z7360,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7722 u94 94),(R u65 Z127 65)⟩,⟨Z1086,Z5190,Z1086,Z1086⟩,⟨(R u38 Z1933 38),Z5766,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u104 Z2897 104),Z6825,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3881,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1295,(R (R Z5295 u84 84) u106 106),Z1295,Z1295⟩,⟨(R u44 Z2193 44),Z6039,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3073,Z6968,Z3073,Z3073⟩⟩,⟨⟨(R u12 Z586 12),(R Z4773 u84 84),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R Z1443 u76 76),Z5426,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2524 49),Z6339,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),Z7112,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5076,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2699 u84 84),Z6662,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3460,Z7450,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3725,Z7758,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),(R (R Z5215 u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2009 104),Z5788,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),Z6846,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z4323,Z406,Z406⟩,⟨Z1330,Z5330,Z1330,Z1330⟩,⟨(R (R u44 Z2263 44) u48 48),Z6087,(R (R u44 Z2263 44) u48 48),(R (R u44 Z2263 44) u48 48)⟩,⟨(R Z3121 u108 108),(R Z6990 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z679,(R Z4819 u106 106),Z679,Z679⟩,⟨Z1501,Z5486,Z1501,Z1501⟩,⟨(R u49 Z2547 49),(R Z6450 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z7136,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z5104,(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1788,(R Z5635 u106 106),Z1788,Z1788⟩,⟨Z2755,Z6716,Z2755,Z2755⟩,⟨Z3524,Z7588,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,Z7595,(R u1 Z6 1)⟩,⟨Z940,Z5110,Z940,Z940⟩,⟨Z1800,(R Z5656 u106 106),Z1800,Z1800⟩,⟨(R u38 Z2767 38),Z6722,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,Z7767,(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),(R Z5224 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2062 104),(R Z5822 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2953 113),Z6860,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4415,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1350,Z5338,Z1350,Z1350⟩,⟨Z2318,Z6098,Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z6997,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R Z4831 u106 106),Z691,Z691⟩,⟨Z1506,(R Z5493 u106 106),Z1506,Z1506⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6463,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7148,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3593,Z7643,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z992 u18 18) u24 24),Z5138,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨Z2806,Z6745,Z2806,Z2806⟩⟩,⟨⟨(R u38 Z267 38),Z3810,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5248 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2109,Z5915,Z2109,Z2109⟩,⟨Z2992,Z6893,Z2992,Z2992⟩⟩,⟨⟨Z478,Z4628,Z478,Z478⟩,⟨Z1393,Z5370,Z1393,Z1393⟩,⟨Z2348,Z6146,Z2348,Z2348⟩,⟨Z3194,Z7033,Z3194,Z3194⟩⟩,⟨⟨(R Z720 u94 94),Z4863,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1522,Z5526,Z1522,Z1522⟩,⟨(R u113 Z2624 113),Z6538,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,Z7322,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z7689 u94 94),(R u65 Z70 65)⟩,⟨Z1059,Z5166,Z1059,Z1059⟩,⟨Z1912,Z5741,Z1912,Z1912⟩,⟨(R Z2880 u40 40),Z6808,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R Z5271 u84 84),Z1280,Z1280⟩,⟨(R u44 Z2148 44),Z5999,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3042,Z6936,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z551 79),Z4754,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u12 Z1410 12),(R Z5401 u106 106),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6279,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3227 u94 94),Z7081,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5062 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,Z5548,Z1629,Z1629⟩,⟨Z2671,Z6595,Z2671,Z2671⟩,⟨Z3420,Z7421,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3677,Z7733,Z141⟩,⟨(R u88 Z1106 88),(R Z5196 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u38 Z1944 38),(R Z5772 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u88 Z2903 88),(R Z6831 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4024 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1307,(R Z5304 u84 84),Z1307,Z1307⟩,⟨(R (R Z2236 u108 108) u111 111),Z6054,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3093,Z6974,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),(R Z4783 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,Z5453,Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6410,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),(R Z7120 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z792 79),Z5082,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1736,Z5587,Z1736,Z1736⟩,⟨(R u113 Z2727 113),Z6690,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,Z7466,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3542,Z7611,(R u1 Z15 1)⟩,⟨Z962,Z5115,Z962,Z962⟩,⟨Z1814,Z5662,Z1814,Z1814⟩,⟨(R u38 Z2773 38),Z6728,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3747,Z7794,(R u65 Z226 65)⟩,⟨(R u88 Z1210 88),(R Z5230 u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z5838 u106 106),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z2965,Z6873,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5346,Z1369,Z1369⟩,⟨Z2328,Z6111,Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z7001,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4848,Z695,Z695⟩,⟨Z1510,Z5510,Z1510,Z1510⟩,⟨(R u113 Z2575 113),Z6482,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3297 127),Z7159,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3604,Z7649,(R u1 Z39 1)⟩,⟨Z1025,Z5143,Z1025,Z1025⟩,⟨(R u104 Z1850 104),Z5716,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2834 127),Z6769,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z290,Z3828,Z290,Z290⟩,⟨Z1247,(R Z5255 u84 84),Z1247,Z1247⟩,⟨(R Z2131 u106 106),Z5959,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3004,Z6900,Z3004,Z3004⟩⟩,⟨⟨(R Z506 u76 76),(R Z4664 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1397 12),Z5376,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u38 Z2356 38),Z6158,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3199,Z7053,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z726 15),(R Z4876 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5532,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6555,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,Z7341,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7695 u94 94),(R u1 Z92 1)⟩,⟨(R Z1071 u81 81),Z5171,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z1920 u102 102),Z5746,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6815,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u81 81),(R Z5276 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u44 Z2152 44),Z6019,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3051 127),Z6945,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4760,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1414 12),Z5415,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6298,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R u63 Z3233 63),Z7099,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z5068 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1650 88),Z5563,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2687,Z6618,Z2687,Z2687⟩,⟨Z3437,Z7432,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3684,Z7742,(R u12 Z159 12)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z5205 u84 84),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨(R u49 Z2914 49),(R Z6837 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4164 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1317,(R Z5311 u84 84),Z1317,Z1317⟩,⟨(R Z2241 u111 111),Z6062,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3108,Z6980,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),Z4796,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,Z5462,Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6419,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),(R Z7127 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5087,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1762 u106 106),(R Z5601 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2738 113),Z6702,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,Z7568,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,Z7632,(R u65 Z21 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5126,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u44 Z1820 44),Z5670,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2794,Z6733,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z237 65),Z3767,Z7813,(R u65 Z237 65)⟩,⟨(R u88 Z1217 88),(R Z5235 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2083,(R Z5844 u106 106),Z2083,Z2083⟩,⟨Z2982,Z6882,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z449 65),(R Z4528 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,Z5353,Z1376,Z1376⟩,⟨Z2338,(R Z6125 u94 94),Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z7012,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,Z4853,Z704,Z704⟩,⟨Z1514,Z5515,Z1514,Z1514⟩,⟨(R u49 Z2595 49),(R Z6494 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,Z7169,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,Z7663,(R u65 Z62 65)⟩,⟨Z1046,Z5149,Z1046,Z1046⟩,⟨(R u104 Z1857 104),Z5730,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2846 127),Z6784,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3832,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1260,(R Z5260 u84 84),Z1260,Z1260⟩,⟨(R u44 Z2137 44),Z5982,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3013,Z6922,Z3013,Z3013⟩⟩,⟨⟨(R Z510 u106 106),Z4684,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u12 Z1402 12),Z5381,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u38 Z2366 38),Z6163,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3209,Z7066,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),(R Z4887 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5537,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2654,Z6563,Z2654,Z2654⟩,⟨Z3395,(R Z7352 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R Z7704 u94 94),(R u65 Z117 65)⟩,⟨Z1076,(R Z5176 u106 106),Z1076,Z1076⟩,⟨(R u38 Z1930 38),(R Z5761 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u104 Z2891 104),Z6819,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z353,Z3878,Z353,Z353⟩,⟨Z1291,(R Z5291 u84 84),Z1291,Z1291⟩,⟨Z2156,Z6030,Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6962,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R Z4768 u84 84),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1433,Z5421,Z1433,Z1433⟩,⟨(R u49 Z2511 49),Z6315,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),(R Z7107 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),Z5073,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5569 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2696 u84 84),Z6626,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3455,Z7444,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3699,Z7747,(R (R Z188 u76 76) u84 84)⟩,⟨Z1141,(R Z5210 u84 84),Z1141,Z1141⟩,⟨(R u104 Z2004 104),Z5782,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2927 49),Z6842,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4215 u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1324,(R Z5320 u106 106),Z1324,Z1324⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6070,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R Z3118 u108 108),(R Z6984 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4815,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1496 u94 94),Z5471,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),Z6442,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),Z7133,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u82 Z909 82),(R Z5095 u106 106),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1773,Z5614,Z1773,Z1773⟩,⟨(R u113 Z2745 113),Z6711,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3519,(R Z7585 u94 94),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R Z7637 u94 94),(R u65 Z27 65)⟩,⟨Z979,Z5132,Z979,Z979⟩,⟨(R u44 Z1827 44),(R Z5692 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2802 u102 102),Z6739,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z247,Z3774,Z7839,Z247⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5244 u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2104,(R Z5851 u106 106),Z2104,Z2104⟩,⟨Z2988,Z6888,Z2988,Z2988⟩⟩,⟨⟨Z459,(R Z4564 u106 106),Z459,Z459⟩,⟨Z1388,Z5363,Z1388,Z1388⟩,⟨(R Z2343 u111 111),Z6131,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3177,Z7023,Z3177,Z3177⟩⟩,⟨⟨Z712,Z4858,Z712,Z712⟩,⟨Z1518,Z5521,Z1518,Z1518⟩,⟨(R u49 Z2610 49),(R Z6526 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,(R Z7296 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7683,(R u65 Z66 65)⟩,⟨Z1052,Z5154,Z1052,Z1052⟩,⟨(R u38 Z1873 38),(R Z5735 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2852 127),Z6790,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3848,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1267,(R Z5266 u84 84),Z1267,Z1267⟩,⟨Z2144,Z5990,Z2144,Z2144⟩,⟨(R Z3017 u106 106),Z6930,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4724,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1406 12),Z5395,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u112 Z2377 112),Z6246,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3217,Z7074,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),(R Z5057 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1618,Z5543,Z1618,Z1618⟩,⟨Z2666,Z6579,Z2666,Z2666⟩,⟨Z3412,Z7395,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R Z7728 u94 94),(R u65 Z128 65)⟩,⟨Z1096,Z5191,Z1096,Z1096⟩,⟨(R u38 Z1934 38),Z5767,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u88 Z2898 88),Z6826,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3884,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1298,(R (R Z5296 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2229,Z6042,Z2229,Z2229⟩,⟨(R u44 Z3085 44),Z6969,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z618,(R (R Z4777 u84 84) u106 106),Z618,Z618⟩,⟨(R (R Z1444 u76 76) u84 84),Z5429,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2525 113),Z6342,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),Z7116,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5077,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5579,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6663,Z2700,Z2700⟩,⟨Z3462,Z7451,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3726,Z7763,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R Z5219 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2010 104),(R Z5817 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),Z6847,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4328,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u82 Z1334 82),Z5332,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨(R Z3122 u108 108),(R Z6991 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z685,Z4820,Z685,Z685⟩,⟨Z1502,(R Z5488 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z6454,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z7142,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5105,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1789,(R Z5636 u106 106),Z1789,Z1789⟩,⟨(R u38 Z2756 38),Z6718,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3525,Z7589,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,Z7596,(R u1 Z7 1)⟩,⟨Z941,Z5112,Z941,Z941⟩,⟨Z1808,Z5657,Z1808,Z1808⟩,⟨Z2768,Z6723,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3738,Z7768,(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z5225 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2063 104),Z5823,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2955 113),Z6861,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z429,Z4416,Z429,Z429⟩,⟨Z1362,Z5341,Z1362,Z1362⟩,⟨Z2319,Z6099,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z6998,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,Z4838,Z692,Z692⟩,⟨Z1507,Z5506,Z1507,Z1507⟩,⟨(R u113 Z2572 113),Z6470,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3294 127),Z7149,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7644,Z35⟩,⟨(R Z995 u24 24),Z5140,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u44 Z1838 44),Z5712,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u63 Z2814 63),Z6746,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z268,Z3823,Z268,Z268⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5250 u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2121,Z5954,Z2121,Z2121⟩,⟨Z2995,Z6895,Z2995,Z2995⟩⟩,⟨⟨Z484,Z4644,Z484,Z484⟩,⟨Z1394,Z5371,Z1394,Z1394⟩,⟨(R u38 Z2353 38),Z6147,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3195,Z7034,Z3195,Z3195⟩⟩,⟨⟨(R Z721 u94 94),Z4865,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1525,Z5529,Z1525,Z1525⟩,⟨(R u113 Z2632 113),Z6539,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,Z7330,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3641,(R Z7691 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1063,Z5167,Z1063,Z1063⟩,⟨Z1917,Z5742,Z1917,Z1917⟩,⟨(R Z2881 u24 24),Z6810,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3862,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1282 u81 81),(R Z5272 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u44 Z2149 44),Z6007,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3045 127),Z6938,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4756,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u12 Z1411 12),(R Z5402 u106 106),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6282,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u94 94),Z7095,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5063 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),Z5549,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2678,Z6598,Z2678,Z2678⟩,⟨Z3432,Z7422,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z147,Z3679,Z7738,Z147⟩,⟨(R u82 Z1108 82),(R Z5197 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5773 u106 106),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6833 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z383 104),Z4028,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1311,(R Z5305 u84 84),Z1311,Z1311⟩,⟨(R (R Z2237 u108 108) u111 111),Z6055,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3099,Z6976,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),Z4788,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1455,Z5454,Z1455,Z1455⟩,⟨(R u113 Z2531 113),Z6411,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),(R Z7124 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5083,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5591 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2731 113),Z6691,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,Z7486,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,Z7621,(R u1 Z18 1)⟩,⟨Z963,Z5116,Z963,Z963⟩,⟨Z1815,(R Z5665 u106 106),Z1815,Z1815⟩,⟨Z2775,Z6729,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z7795,(R u65 Z227 65)⟩,⟨(R u88 Z1211 88),(R Z5232 u84 84),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z5840 u106 106),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z2977,Z6879,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z441 65),(R Z4488 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5349,Z1370,Z1370⟩,⟨Z2329,Z6118,Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z7006,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z696,Z4849,Z696,Z696⟩,⟨Z1511,Z5511,Z1511,Z1511⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6486,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7161,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7650,(R u1 Z40 1)⟩,⟨Z1037,Z5145,Z1037,Z1037⟩,⟨(R u104 Z1851 104),(R Z5725 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2837 127),Z6777,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z294,Z3829,Z294,Z294⟩,⟨Z1256,(R Z5256 u84 84),Z1256,Z1256⟩,⟨(R Z2133 u106 106),Z5967,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3006,Z6917,Z3006,Z3006⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4668 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1399,Z5377,Z1399,Z1399⟩,⟨(R u38 Z2357 38),Z6159,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3200,Z7055,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),Z4877,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5534,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6558,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R Z7343 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R Z7696 u94 94),(R u1 Z104 1)⟩,⟨(R Z1072 u81 81),(R Z5172 u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z1922 u102 102),Z5750,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6816,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1287 u81 81),(R (R Z5285 u84 84) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2153,Z6022,Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z6959,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4761 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1421,Z5416,Z1421,Z1421⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6302,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u63 Z3234 63),Z7104,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5070 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1655 u94 94),Z5564,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2690,Z6619,Z2690,Z2690⟩,⟨Z3451,(R Z7434 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z160,Z3686,Z7744,Z160⟩,⟨(R u88 Z1118 88),(R Z5206 u84 84),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z1999 u40 40),Z5778,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6838 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4168,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1318,(R Z5312 u84 84),Z1318,Z1318⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6063,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3110,Z6981,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),Z4803,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,Z5465,Z1492,Z1492⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6426,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3261 127),Z7128,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5088,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5605,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2739 113),Z6703,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,Z7576,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R Z7633 u94 94),(R u65 Z23 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5127,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1821,Z5671,Z1821,Z1821⟩,⟨Z2797,Z6735,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z238 65),Z3769,Z7815,(R u65 Z238 65)⟩,⟨(R u88 Z1222 88),(R Z5236 u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2084,(R Z5845 u106 106),Z2084,Z2084⟩,⟨Z2984,Z6883,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z4536,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R Z5356 u106 106),Z1381,Z1381⟩,⟨Z2339,(R Z6126 u94 94),Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z7013,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z706,Z4854,Z706,Z706⟩,⟨Z1515,Z5516,Z1515,Z1515⟩,⟨(R u49 Z2597 49),(R Z6495 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,Z7170,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z7665,(R u65 Z63 65)⟩,⟨Z1048,(R Z5150 u106 106),Z1048,Z1048⟩,⟨(R u104 Z1863 104),Z5731,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2847 127),Z6785,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3842,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1262,(R (R Z5261 u84 84) u106 106),Z1262,Z1262⟩,⟨(R u44 Z2138 44),Z5983,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3014 u106 106),Z6924,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4688,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1403,(R Z5390 u106 106),Z1403,Z1403⟩,⟨Z2367,Z6166,Z2367,Z2367⟩,⟨Z3211,Z7069,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z734 15),(R Z4888 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5539,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,Z6566,Z2656,Z2656⟩,⟨Z3397,Z7354,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R Z7710 u94 94),(R u65 Z118 65)⟩,⟨Z1084,(R Z5177 u106 106),Z1084,Z1084⟩,⟨(R u38 Z1931 38),Z5762,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u88 Z2892 88),Z6820,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z354,Z3879,Z354,Z354⟩,⟨Z1292,(R (R Z5292 u84 84) u106 106),Z1292,Z1292⟩,⟨Z2189,Z6031,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6963,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),(R Z4770 u84 84),(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5423,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),Z6319,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),Z7108,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z761 15),Z5074,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5570 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2697 u84 84),Z6627,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3456,Z7445,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3701,Z7755,(R Z189 u76 76)⟩,⟨Z1142,(R Z5211 u84 84),Z1142,Z1142⟩,⟨(R u104 Z2006 104),Z5786,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2930 49),Z6844,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4288 u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u82 Z1328 82),Z5328,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6071,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3119,(R Z6988 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z669,Z4816,Z669,Z669⟩,⟨(R Z1497 u94 94),Z5472,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2544 49),Z6443,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),Z7134,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u84 84),Z5102,(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1786,Z5615,Z1786,Z1786⟩,⟨Z2750,Z6713,Z2750,Z2750⟩,⟨Z3521,(R Z7586 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7640 u94 94),(R u65 Z28 65)⟩,⟨Z980,Z5135,Z980,Z980⟩,⟨Z1828,Z5707,Z1828,Z1828⟩,⟨(R Z2803 u102 102),Z6740,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z261,Z3793,Z7842,Z261⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5245 u84 84),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2105,(R Z5852 u106 106),Z2105,Z2105⟩,⟨Z2989,Z6889,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z471 12),Z4568,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1389,(R Z5366 u106 106),Z1389,Z1389⟩,⟨(R Z2344 u111 111),Z6135,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3182,Z7026,Z3182,Z3182⟩⟩,⟨⟨Z715,Z4860,Z715,Z715⟩,⟨Z1519,Z5522,Z1519,Z1519⟩,⟨(R u113 Z2621 113),(R Z6530 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3325,Z7304,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3632,Z7685,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1053,Z5155,Z1053,Z1053⟩,⟨(R u38 Z1879 38),(R Z5736 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2855,Z6791,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3849,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1268,(R Z5267 u84 84),Z1268,Z1268⟩,⟨Z2145,Z5991,Z2145,Z2145⟩,⟨Z3018,Z6933,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),Z4732,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1407,(R Z5397 u106 106),Z1407,Z1407⟩,⟨(R u112 Z2378 112),(R Z6250 u94 94),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3220,Z7078,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),(R Z5059 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1619,(R Z5544 u106 106),Z1619,Z1619⟩,⟨Z2667,Z6587,Z2667,Z2667⟩,⟨Z3415,Z7397,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R Z7730 u94 94),(R u65 Z129 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5192,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u38 Z1941 38),(R Z5768 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u104 Z2899 104),Z6827,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3885,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1300,(R (R Z5297 u84 84) u106 106),Z1300,Z1300⟩,⟨Z2230,Z6043,Z2230,Z2230⟩,⟨Z3086,Z6970,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),(R Z4779 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5431,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),Z6346,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),Z7117,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z786 79),Z5078,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5584,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6666,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,Z7452,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z194,Z3729,Z7764,Z194⟩,⟨(R u88 Z1156 88),(R Z5220 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2013 104),(R Z5818 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2946 113),Z6853,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4344 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1337 u94 94),(R Z5333 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2313,Z6091,Z2313,Z2313⟩,⟨(R Z3123 u108 108),Z6992,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z688,Z4823,Z688,Z688⟩,⟨Z1503,(R Z5489 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2568 113),Z6455,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3273 63),Z7143,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u82 (R Z915 u81 81) 82),Z5107,(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨Z1791,(R Z5637 u106 106),Z1791,Z1791⟩,⟨(R u38 Z2761 38),Z6719,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3527,Z7591,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33914 ok33914)
