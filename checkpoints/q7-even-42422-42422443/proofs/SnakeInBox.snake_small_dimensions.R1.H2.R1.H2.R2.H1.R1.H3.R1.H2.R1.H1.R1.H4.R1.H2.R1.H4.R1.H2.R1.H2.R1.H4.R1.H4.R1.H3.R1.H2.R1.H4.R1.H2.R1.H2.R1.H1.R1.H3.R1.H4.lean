import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105535) (lf 9002857859474782650376) (lf 57349)) (node (lf 4362346513) (lf 981891931620196380) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 7896017197248293535772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008067021611204) (lf 972852292678778888) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 2885804043) (lf 3473695) (lf 9002983962463372509196) (lf 2885804043)) (node (lf 25841409253391) (lf 109964250529850) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 117653516058668) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 1062940778773078054) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570256915) (lf 3162451) (lf 9002983978956046925866) (lf 5570256915)) (node (lf 101717107859607) (lf 1135039060579942512) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 981884780365217846) (lf 1777753) (lf 1777753)) (node (lf 13724918087124272316468) (lf 1044957721713770556) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6107144219) (lf 3383707) (lf 7969876248729490063420) (lf 6107144219)) (node (lf 68723839311931) (lf 7896017195049270280216) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 1135026966287581274) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854496202495295672) (lf 1044957723592818776) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1204363) (lf 8658067521) (lf 9003074032256896827400) (lf 1204363)) (node (lf 3557138437) (lf 113260637044780) (lf 3557138437) (lf 3557138437)) (node (lf 128106595147913) (lf 981870486714056732) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 765688908842614796) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652990688889487364) (lf 3440943) (lf 8560118003799113007142) (lf 9887652990688889487364)) (node (lf 16107552912) (lf 119859854393408) (lf 16107552912) (lf 16107552912)) (node (lf 1974417) (lf 1008923970718318636) (lf 1974417) (lf 1974417)) (node (lf 16040714415) (lf 1044940128319766570) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147990681) (lf 3342685) (lf 7305793456577180106802) (lf 12147990681)) (node (lf 35737953558553) (lf 900818891184701456) (lf 35737953558553) (lf 35737953558553)) (node (lf 136903762043033) (lf 1080966172667019322) (lf 136903762043033) (lf 136903762043033)) (node (lf 9298276040563618513076) (lf 1044942872669577284) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10478020867438799962124) (lf 927848735286345744) (lf 8707836083671761879100) (lf 10478020867438799962124)) (node (lf 68723570745373) (lf 981868287690801176) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555800609) (lf 8265123247394833252438) (lf 53332555800609) (lf 53332555800609)) (node (lf 9298289549712696230074) (lf 1099005867393450088) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1105927) (lf 3227907) (lf 8560054939110678544396) (lf 1105927)) (node (lf 860199) (lf 963877534318641198) (lf 860199) (lf 860199)) (node (lf 99740291233317385788735498) (lf 8265105201110486532124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621449416) (lf 1044940126306500620) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5301985295) (lf 3440955) (lf 8707854085975643488294) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 131954818703472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14698569875) (lf 6863008549512073887796) (lf 14698569875) (lf 14698569875)) (node (lf 16175177961) (lf 1044940128856637490) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268893319) (lf 3244397) (lf 7453331383668640809016) (lf 10268893319)) (node (lf 136901614297269) (lf 9150566924451595370512) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133398212635) (lf 136352864600128) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577650871) (lf 1044957722384859206) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832607389) (lf 878301993096364056) (lf 9002983993249698086980) (lf 14832607389)) (node (lf 1564855) (lf 9298086838244058185752) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 105014501302310) (lf 1925349) (lf 1925349)) (node (lf 114852675792886373586534460) (lf 7969741112153366380552) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1140924423) (lf 3490065) (lf 8707691942095406694412) (lf 1140924423)) (node (lf 1053944579064422562) (lf 1135014320561684532) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1941725) (lf 1080962874132037676) (lf 1941725) (lf 1941725)) (node (lf 15772246187) (lf 882810541465698342) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224996691971784712) (lf 3293509) (lf 7453331375972059414570) (lf 1224996691971784712)) (node (lf 134702859460787) (lf 1080981571400237142) (lf 134702859460787) (lf 134702859460787)) (node (lf 1098999269854691524) (lf 981894682009878580) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577896691) (lf 1044940129259290680) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893321) (lf 3309941) (lf 7748542339243313807416) (lf 10268893321)) (node (lf 138001394393267) (lf 819738698689380376) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567320846489067610) (lf 1117024657037197376) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 136905775325369) (lf 1098989367538212938) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269911) (lf 1134990677303123992) (lf 8707854113463434182744) (lf 1269911)) (node (lf 1613893) (lf 783712100156801052) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 860288693024784392) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513899808129212) (lf 7231952413996934955016) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 155655) (lf 2056383) (lf 8707754990291166740488) (lf 155655)) (node (lf 10805813393) (lf 1080971123422527516) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 819740898383806492) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 1044940126038065160) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3227941) (lf 6789167522324991524902) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1008908582051905594) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1974479) (lf 138546787123244) (lf 1974479) (lf 1974479)) (node (lf 7584211023) (lf 1099000915765919782) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269907) (lf 3359063) (lf 7305739413381651562546) (lf 1269907)) (node (lf 135801968418967) (lf 684626312492679184) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769369) (lf 1135007169977516086) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114419) (lf 891820484734795844) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550643867) (lf 3539327) (lf 7453376421863937851452) (lf 12550643867)) (node (lf 33539064438813) (lf 9150395792063801491480) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353181) (lf 1117024662405972080) (lf 16980353181) (lf 16980353181)) (node (lf 8255332411) (lf 1099000919121363032) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 7158066364012550996100) (lf 8657969249) (lf 7969741114352389636108) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 119859854393388) (lf 3691372583) (lf 3691372583)) (node (lf 128106595131529) (lf 1134992876326354972) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121098345) (lf 1004406080392364044) (lf 8121098345) (lf 8121098345))) (node (node (lf 86321394720907) (lf 3162419) (lf 7969840207837843128358) (lf 86321394720907)) (node (lf 32439284441139) (lf 131954482479168) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080987069697294480) (lf 1008926169741606956) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 70926084186217) (lf 1099000916034355242) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1482905) (lf 3440993) (lf 9002902918560800620594) (lf 1482905)) (node (lf 66524279136281) (lf 963849490866372624) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885001) (lf 1117002671233892410) (lf 16711885001) (lf 16711885001)) (node (lf 8121147479) (lf 1098986069003329604) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020038606860) (lf 1008913528579162128) (lf 9003002003250161090620) (lf 10478164998020038606860)) (node (lf 103916332548252) (lf 1134990677303099416) (lf 103916332548252) (lf 103916332548252)) (node (lf 12987084341976450695200) (lf 8855446079352376918102) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084797) (lf 6272523563778688778248) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4765048839) (lf 3293443) (lf 7231925394598193938444) (lf 4765048839)) (node (lf 860169) (lf 819754099167117364) (lf 860169) (lf 860169)) (node (lf 15772246155) (lf 8265123215508996046876) (lf 15772246155) (lf 15772246155)) (node (lf 7449960523) (lf 1062926485121916940) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892722831) (lf 3350935) (lf 7453286339975785627690) (lf 13892722831)) (node (lf 3825639475) (lf 981897981551394894) (lf 3825639475) (lf 3825639475)) (node (lf 16443482323) (lf 9150404814656219037748) (lf 16443482323) (lf 16443482323)) (node (lf 1974505) (lf 1099000916571226162) (lf 1974505) (lf 1974505))) (node (node (lf 14429642899) (lf 3285391) (lf 8560136028093227171896) (lf 14429642899)) (node (lf 136351858475188) (lf 6641530511643681980440) (lf 136351858475188) (lf 136351858475188)) (node (lf 104576584825608357357895706) (lf 1117005965339246656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077785) (lf 1099000917913403462) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270359) (lf 107212584779800) (lf 9002920943954426413126) (lf 270359)) (node (lf 96718788228421268288241696) (lf 9150548914451132366872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 122610042732607) (lf 1925351) (lf 1925351)) (node (lf 139105067180221) (lf 9002758780282980319240) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 84122371432583) (lf 3408153) (lf 7969840193544191967244) (lf 84122371432583)) (node (lf 4094009387) (lf 109964250497078) (lf 4094009387) (lf 4094009387)) (node (lf 15906611341) (lf 1008906378532012076) (lf 15906611341) (lf 15906611341)) (node (lf 68727060930661) (lf 909832139229970470) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187983) (lf 3227975) (lf 8707709972986590625834) (lf 1187983)) (node (lf 16443187381) (lf 1008926174237950042) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587159) (lf 1135017069340753972) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 1098979471933562936) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805780617) (lf 3424633) (lf 8707809059874974351416) (lf 10805780617)) (node (lf 102816351084699) (lf 963853888912719896) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 981897981886939214) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238745) (lf 1004423677276291154) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1237135) (lf 878300893853155356) (lf 8707908158857985982556) (lf 1237135)) (node (lf 1459221259480481796) (lf 85766202294300) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852630117) (lf 860290892048072712) (lf 7852630117) (lf 7852630117)) (node (lf 1056879) (lf 8117396129536604045320) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1138821) (lf 1958111) (lf 8707809033486695284744) (lf 1138821)) (node (lf 15100813457) (lf 98966985670700) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 7600896313666168111132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 1062924286098661384) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3162407) (lf 6789203551122010554406) (lf 11476885643)) (node (lf 11745419407) (lf 1116994973108994106) (lf 11745419407) (lf 11745419407)) (node (lf 13893181585) (lf 123158724870188) (lf 13893181585) (lf 13893181585)) (node (lf 16175194347) (lf 1004410480452206634) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 3277145) (lf 8707691962986127622194) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9150269686876188377104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248956297240) (lf 1135017069474971702) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16980582645) (lf 945863679390810175) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627467) (lf 89619861700624) (lf 7969903270327254335548) (lf 12550627467)) (node (lf 35738221977629) (lf 7896026202248525037592) (lf 35738221977629) (lf 35738221977629)) (node (lf 778327) (lf 8265105228598277226574) (lf 778327) (lf 778327)) (node (lf 16980599019) (lf 1062970465587028060) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 106501) (lf 17249050865) (lf 9002758782482003574796) (lf 106501)) (node (lf 127005338427527) (lf 136350381572140) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906121) (lf 1008916278163537948) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 909804096918732812) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537279629) (lf 3424565) (lf 9002857875967457067046) (lf 10537279629)) (node (lf 11289920815357227327506) (lf 138551552344128) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 12470512453668972421186) (lf 1117015860944044076) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1657395039200723052) (lf 882803389875388466) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 810733705035399300) (lf 3539297) (lf 9002956961756329164850) (lf 810733705035399300)) (node (lf 3825639449) (lf 981894679593959440) (lf 3825639449) (lf 3825639449)) (node (lf 136904298930329) (lf 9150548933142830039098) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130803) (lf 945864779774967878) (lf 16712130803) (lf 16712130803))) (node (node (lf 14832345243) (lf 1134996725959720976) (lf 7748524331441874059332) (lf 14832345243)) (node (lf 1135011022429913244) (lf 1008916277895102488) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876645) (lf 9298239994716249522262) (lf 876645) (lf 876645)) (node (lf 70926889492541) (lf 7969624018563054534664) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 6936804511016068513804) (lf 13355786375)) (node (lf 10994736881380318609451) (lf 109964250480692) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1941707) (lf 9298167905236374257692) (lf 1941707) (lf 1941707)) (node (lf 16040960235) (lf 860280998456541222) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706439) (lf 3473729) (lf 7305739408983605051434) (lf 13892706439)) (node (lf 4094107701) (lf 1080977173353726030) (lf 4094107701) (lf 4094107701)) (node (lf 2007251) (lf 109963242897460) (lf 2007251) (lf 2007251)) (node (lf 8255348851) (lf 1004411580903374904) (lf 8255348851) (lf 8255348851))) (node (node (lf 7896026202252887867526) (lf 3457393) (lf 7748515317645549535288) (lf 7896026202252887867526)) (node (lf 136351858458776) (lf 7600761203478323494936) (lf 136351858458776) (lf 136351858458776)) (node (lf 9224371956933029675162) (lf 1117010363385823296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 1004421477716131914) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 221199) (lf 963877532842246168) (lf 8117540281008563880010) (lf 221199)) (node (lf 565315) (lf 9150566928849641881624) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1004379691844468744) (lf 1990891) (lf 1990891)) (node (lf 141304224653501) (lf 8560054936911655288840) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7379382255801213173892) (lf 3375389) (lf 9002857861673805905932) (lf 7379382255801213173892)) (node (lf 59927477723179) (lf 1008906383028650038) (lf 59927477723179) (lf 59927477723179)) (node (lf 43435743043599) (lf 109963645501484) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314407980) (lf 1004418176765280294) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10805715085) (lf 3195211) (lf 9002902914162754109482) (lf 10805715085)) (node (lf 31339772796967) (lf 1135026965952036954) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 8043744285419708792884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 891816085010505788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563877001) (lf 3187075) (lf 9002983986652628320312) (lf 14563877001)) (node (lf 9224227824150620029098) (lf 1116976278525018136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 981902379933450326) (lf 14832853149) (lf 14832853149)) (node (lf 141303956185273) (lf 1062964968028889170) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140627507527822) (lf 878304192388087836) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613957) (lf 981870486713892892) (lf 1613957) (lf 1613957)) (node (lf 958565) (lf 1004410478170505224) (lf 958565) (lf 958565)) (node (lf 1007679) (lf 7231970428395444469768) (lf 1007679) (lf 1007679))))) (node (node (node (node (lf 1138823) (lf 2105473) (lf 8560280116893024223240) (lf 1138823)) (node (lf 1466531) (lf 102265520603180) (lf 1466531) (lf 1466531)) (node (lf 14564270279) (lf 9297996768450533867548) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 1099000913752653832) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3326251) (lf 7231952430489609371686) (lf 1155085)) (node (lf 16174669969) (lf 13423108160) (lf 16174669969) (lf 16174669969)) (node (lf 1974473) (lf 963883575726948396) (lf 1974473) (lf 1974473)) (node (lf 16040943823) (lf 1004418177033715754) (lf 16040943823) (lf 16040943823))) (node (node (lf 12147957907) (lf 3178845) (lf 8117414167024857743410) (lf 12147957907)) (node (lf 3825655861) (lf 900805697044971536) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 9150548930943806783542) (lf 14564384921) (lf 14564384921)) (node (lf 16980549861) (lf 1004421477313478724) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 89619861864464) (lf 8707809062073997606972) (lf 1286173)) (node (lf 68723839311901) (lf 7896044216647034552344) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 9150566958536455831630) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 1062977062656868447) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122437) (lf 17248952545) (lf 7453250294686092181516) (lf 1122437)) (node (lf 1035927981061849222) (lf 878300895061114926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328519692063694914) (lf 7896134290838605381660) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465828) (lf 972854491702034444) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3154255887) (lf 3506487) (lf 8560262118987189125158) (lf 3154255887)) (node (lf 102816619585683) (lf 117661167542358) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698602707) (lf 6715425586424339398702) (lf 14698602707) (lf 14698602707)) (node (lf 16175194345) (lf 1004418177570586674) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838675991) (lf 3342691) (lf 8707908135768241799218) (lf 5838675991)) (node (lf 8120705081) (lf 7896134284241535614992) (lf 8120705081) (lf 8120705081)) (node (lf 51133398278219) (lf 117661166649408) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 990900776048754758) (lf 16577880279) (lf 16577880279))) (node (node (lf 14832378013) (lf 107212584615960) (lf 7969903274725300846660) (lf 14832378013)) (node (lf 516155) (lf 7896134288639582126104) (lf 516155) (lf 516155)) (node (lf 942187) (lf 9298167939321234718810) (lf 942187) (lf 942187)) (node (lf 68726792364093) (lf 9002641686692668473352) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355901063) (lf 3375377) (lf 7748461250260765179916) (lf 13355901063)) (node (lf 102816082649227) (lf 1008913530995081268) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906463885) (lf 109963242799148) (lf 15906463885) (lf 15906463885)) (node (lf 16040943819) (lf 860288695038050342) (lf 16040943819) (lf 16040943819))) (node (node (lf 18143082815497) (lf 3178821) (lf 8117396148228301717546) (lf 18143082815497)) (node (lf 103916265447603) (lf 981902379597906006) (lf 103916265447603) (lf 103916265447603)) (node (lf 2007257) (lf 1116991671687970868) (lf 2007257) (lf 2007257)) (node (lf 7986896947) (lf 972882535221231672) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330573028833030774806) (lf 3178869) (lf 8707746009480191049784) (lf 10330573028833030774806)) (node (lf 94905178124558541550665754) (lf 8855139800492854706200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 1135026961187029056) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554777) (lf 1044946171204460618) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319067) (lf 1080953530968047640) (lf 8117540285406610391122) (lf 1319067)) (node (lf 1614019) (lf 9298167903037351002136) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1004396184519131144) (lf 1990819) (lf 1990819)) (node (lf 139104127525053) (lf 7748434226463977652232) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 900803498022609028) (lf 3490077) (lf 9002902897670079692812) (lf 900803498022609028)) (node (lf 7315234829) (lf 1135007172595253302) (lf 7315234829) (lf 7315234829)) (node (lf 12322920488879339945998) (lf 1116994970222805036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177963) (lf 1004423674323501094) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187977) (lf 3342667) (lf 8707773023381373927466) (lf 1187977)) (node (lf 93696104730989123407757334) (lf 1117015865977405536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 8265123228703135580212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329300533) (lf 1004421476776607804) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7969822190145161576584) (lf 3416479) (lf 9003056044246666379320) (lf 7969822190145161576584)) (node (lf 1548349) (lf 6862999526919656341528) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 1135024767264325718) (lf 1843421) (lf 1843421)) (node (lf 9445854497302812360888) (lf 990910671653404760) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6509830173) (lf 927831143905607708) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 1134992876326191132) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241477) (lf 909801897895477256) (lf 15638241477) (lf 15638241477)) (node (lf 2105595) (lf 7969840191345168711688) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 90117) (lf 2056439) (lf 7969876220142187741192) (lf 90117)) (node (lf 6509830161) (lf 1008895937198424092) (lf 6509830161) (lf 6509830161)) (node (lf 118211393167559) (lf 8043591149838238384156) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 1004421473286946824) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3490079) (lf 8560280119092047478796) (lf 5033517067)) (node (lf 61026049810471) (lf 927843788759089210) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 123151745286188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 1062972118746890278) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570453523) (lf 3195219) (lf 8707908131370195288106) (lf 5570453523)) (node (lf 135802102669479) (lf 1135043458626453624) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 1008906378532094006) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936101522781798452) (lf 1062952873400983612) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6107389979) (lf 3441023) (lf 8117450201319434911804) (lf 6107389979)) (node (lf 33539064504365) (lf 8043591147639215128600) (lf 33539064504365) (lf 33539064504365)) (node (lf 2072797) (lf 1080987069293920352) (lf 2072797) (lf 2072797)) (node (lf 2056315) (lf 1062968266563772504) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335435) (lf 8658034801) (lf 6272640659568023879692) (lf 1335435)) (node (lf 6778429485) (lf 117658683621420) (lf 6778429485) (lf 6778429485)) (node (lf 14564270277) (lf 1008892084880932892) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 1004396184787566604) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997286160605194) (lf 3457327) (lf 8707691956389057855526) (lf 9887652997286160605194)) (node (lf 16107552912) (lf 123156241842240) (lf 16107552912) (lf 16107552912)) (node (lf 16175079625) (lf 1080981565829988396) (lf 16175079625) (lf 16175079625)) (node (lf 8855513644349823500462) (lf 1044957720505810986) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286297) (lf 3318163) (lf 7748515314347014651954) (lf 1286297)) (node (lf 66524816023607) (lf 7896017190651223769104) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272265) (lf 1116994970222854202) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 1044957722250641476) (lf 2023543) (lf 2023543))) (node (node (lf 10478164982626875817996) (lf 963877532305375248) (lf 9002983988851651575868) (lf 10478164982626875817996)) (node (lf 139100906021045) (lf 1008889885857677336) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450695256) (lf 8855419057754612645974) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2072701) (lf 1099008059235991647) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 8707628891700623392780) (lf 2617319431)) (node (lf 7046750217) (lf 1008913530592428078) (lf 7046750217) (lf 7046750217)) (node (lf 14698537163) (lf 8855401011470265925660) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 1044912086343999500) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3473723) (lf 8707908129171172032550) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 136352865214584) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 819754092523339828) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974509) (lf 1044932977064927282) (lf 1974509) (lf 1974509))) (node (node (lf 12282175639) (lf 3260781) (lf 7748479288848530505784) (lf 12282175639)) (node (lf 136901614297241) (lf 8855446040869469945872) (lf 136901614297241) (lf 136901614297241)) (node (lf 50033349713947) (lf 138551887888448) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 1062958370959122502) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730829) (lf 837759151089598488) (lf 8707908145663846449220) (lf 121508719730829)) (node (lf 1564847) (lf 8043744270026546003992) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 122607895044152) (lf 1990885) (lf 1990885)) (node (lf 139105067245805) (lf 8117315064743311228936) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1677795333) (lf 3522833) (lf 9002839847275296391180) (lf 1677795333)) (node (lf 1053937981793255562) (lf 878304194132918326) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1810573) (lf 1135006070465789996) (lf 1810573) (lf 1810573)) (node (lf 9224444023324234301610) (lf 882796792805621798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224996691971768328) (lf 3342661) (lf 7969840210036866383914) (lf 1224996691971768328)) (node (lf 16443154611) (lf 1117010366271782998) (lf 16443154611) (lf 16443154611)) (node (lf 1761367) (lf 1008916279774150708) (lf 1761367) (lf 1761367)) (node (lf 16846332147) (lf 1044957721445335096) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416393367) (lf 3342709) (lf 7969903268128231079992) (lf 12416393367)) (node (lf 103916399583387) (lf 83567179038744) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567305453124927516) (lf 1135039055815114816) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141303956283625) (lf 1099000918181838922) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269903) (lf 1135014318682636312) (lf 9003002018643323879512) (lf 1269903)) (node (lf 178127595151426) (lf 810733698323677212) (lf 178127595151426) (lf 178127595151426)) (node (lf 7852597349) (lf 828737104602660872) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 7453313342881852227592) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 2023663) (lf 7969903241739952013320) (lf 155659)) (node (lf 15100813469) (lf 1116999920441557020) (lf 15100813469) (lf 15100813469)) (node (lf 7896134315035445444742) (lf 900819991501651996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 1044909887320743944) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3260709) (lf 6936741474914936373286) (lf 13624254603)) (node (lf 11745452199) (lf 1008913531397734458) (lf 11745452199) (lf 11745452199)) (node (lf 1695889) (lf 113263120072748) (lf 1695889) (lf 1695889)) (node (lf 7584210991) (lf 1004400584847409194) (lf 7584210991) (lf 7584210991))) (node (node (lf 1466515) (lf 3424599) (lf 7748461271151486107698) (lf 1466515)) (node (lf 7010591510958326464662) (lf 900803498021683216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956297302) (lf 963880283634581558) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980549875) (lf 1004411581708681284) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698127515) (lf 878285499884830736) (lf 8560181066288524214332) (lf 14698127515)) (node (lf 68723570860077) (lf 9297969744653746339864) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 1135039060915486832) (lf 1826911) (lf 1826911)) (node (lf 8255266907) (lf 1044956072647655516) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 872488965) (lf 8657969217) (lf 8117315066942334484492) (lf 872488965)) (node (lf 10847144912193109417990) (lf 123156241842220) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15638143177) (lf 927851484870721564) (lf 15638143177) (lf 15638143177)) (node (lf 13282196226605860044900) (lf 882782499154460684) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731940491) (lf 3277107) (lf 8117414160427787976742) (lf 9731940491)) (node (lf 32439150206995) (lf 136350381572160) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728595) (lf 1117012562409111596) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 860288695843356722) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1286277) (lf 3473761) (lf 7969903264829696196658) (lf 1286277)) (node (lf 4362543157) (lf 1008885487811166224) (lf 4362543157) (lf 4362543157)) (node (lf 14564270233) (lf 1135017069743407162) (lf 14564270233) (lf 14564270233)) (node (lf 8121147447) (lf 1099000917779185732) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020239958028) (lf 1080953530431176720) (lf 8707908141265799938108) (lf 10478164998020239958028)) (node (lf 138551150198964) (lf 927851484602286104) (lf 138551150198964) (lf 138551150198964)) (node (lf 12987084341976450662432) (lf 9150593984532266614870) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 68727732019261) (lf 6789032397843495747592) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 7305712370893166362636) (lf 9597689991)) (node (lf 7046897673) (lf 837768497676632116) (lf 7046897673) (lf 7046897673)) (node (lf 8634058124478159274122) (lf 9150566931048665137180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 1062972117002059788) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222795) (lf 3375425) (lf 7748434245155675324458) (lf 11745222795)) (node (lf 64325255864371) (lf 1008919577168183374) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 837768491032854580) (lf 1810643) (lf 1810643)) (node (lf 2105585) (lf 1004406083345154104) (lf 2105585) (lf 2105585))) (node (node (lf 12282159239) (lf 3375473) (lf 8707709980683172020280) (lf 12282159239)) (node (lf 1116994424628740248) (lf 6862891440528599253016) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 120410684874907) (lf 981902372551442496) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528306077753) (lf 945866978798223434) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270351) (lf 109964250251288) (lf 9002956972751445442630) (lf 270351)) (node (lf 11806492703664705601568) (lf 9298122867041077215256) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 127558314950719) (lf 1990887) (lf 1990887)) (node (lf 141304224719085) (lf 6789167505832317108232) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 110510650499207) (lf 3424537) (lf 8117414146134136815628) (lf 110510650499207)) (node (lf 3020251149) (lf 963877534855512118) (lf 3020251149) (lf 3020251149)) (node (lf 1062970471896088716) (lf 1080963973643681836) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727060930605) (lf 909818390569893926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88520417976457) (lf 3260743) (lf 9002857878166480322602) (lf 88520417976457)) (node (lf 16443220149) (lf 1008926176385433690) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254343) (lf 7896134304032744914996) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315731) (lf 1099000916973879352) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416458905) (lf 3449251) (lf 8117540271112959230008) (lf 12416458905)) (node (lf 138001260109995) (lf 981868287690637336) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218715) (lf 1008919579651211342) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238713) (lf 1044950575089516626) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1564823) (lf 819744752848519196) (lf 9003074085033454960744) (lf 1564823)) (node (lf 1646789) (lf 109961632120860) (lf 1646789) (lf 1646789)) (node (lf 7315693637) (lf 1004406080123928584) (lf 7315693637) (lf 7315693637)) (node (lf 1056863) (lf 8560117987306438590472) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1204357) (lf 1958079) (lf 8117540244724680163336) (lf 1204357)) (node (lf 1008894837687255184) (lf 107214463729708) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13490512069) (lf 8264979100320919928860) (lf 13490512069) (lf 13490512069)) (node (lf 15638257863) (lf 1062972116733624328) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624369291) (lf 3162411) (lf 6936777503711955402790) (lf 13624369291)) (node (lf 16040452263) (lf 1116999922454822970) (lf 16040452263) (lf 16040452263)) (node (lf 16175079631) (lf 131954818023468) (lf 16175079631) (lf 16175079631)) (node (lf 16175194343) (lf 1004411579963850794) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 3293529) (lf 9002839868166017318962) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9297843639466133225488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 8043708257722201391158) (lf 15101272279) (lf 15101272279)) (node (lf 139104933028021) (lf 945863680263340100) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14698111115) (lf 878300893047848976) (lf 8560199080687033729084) (lf 14698111115)) (node (lf 68723839311925) (lf 8264961083723387158552) (lf 68723839311925) (lf 68723839311925)) (node (lf 778319) (lf 9150548944137946316878) (lf 778319) (lf 778319)) (node (lf 16980599003) (lf 1062972122370768988) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630618117) (lf 17249050849) (lf 6789167508031340363788) (lf 4630618117)) (node (lf 819750800901554310) (lf 136352529055788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262138234951729288) (lf 1080973872201596956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 1004413776973873164) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10537246853) (lf 3359031) (lf 7969876236634862157862) (lf 10537246853)) (node (lf 102816619602099) (lf 113263120769102) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470404365078690807826) (lf 1135030259721961516) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1657395039200723048) (lf 1004410480989077554) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1237015) (lf 3162467) (lf 8117540267814424346674) (lf 1237015)) (node (lf 8120639541) (lf 1008916277358231568) (lf 8120639541) (lf 8120639541)) (node (lf 136903761928345) (lf 9298140900131284402234) (lf 136903761928345) (lf 136903761928345)) (node (lf 16712130791) (lf 1004418178912763974) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386186381) (lf 1135014318145765392) (lf 7969885260326791331908) (lf 103914386186381)) (node (lf 138551150149788) (lf 1080973871933161496) (lf 138551150149788) (lf 138551150149788)) (node (lf 942181) (lf 9298276023513268551766) (lf 942181) (lf 942181)) (node (lf 68727329366109) (lf 8117197971152999383048) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 7231952416195958210572) (lf 11208351879)) (node (lf 10994736874783114616842) (lf 927848737702264884) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1663117) (lf 819754091852234796) (lf 1663117) (lf 1663117)) (node (lf 16846266603) (lf 1004396186532397094) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892968591) (lf 3506497) (lf 7453313361573549899818) (lf 13892968591)) (node (lf 7852204085) (lf 1117005970372755534) (lf 7852204085) (lf 7852204085)) (node (lf 16443482329) (lf 963869282075672628) (lf 16443482329) (lf 16443482329)) (node (lf 7852679251) (lf 909828286174543928) (lf 7852679251) (lf 7852679251))) (node (node (lf 1253401) (lf 3482023) (lf 7969876246530466807864) (lf 1253401)) (node (lf 1531963) (lf 7895909108658213191704) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1135024762163740736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950812216) (lf 990902975072010314) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 188431) (lf 981891931351760920) (lf 8560262138778398425162) (lf 188431)) (node (lf 581699) (lf 9298140881439586730008) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 860278797419986952) (lf 1925315) (lf 1925315)) (node (lf 141304224522429) (lf 8707628889501600137224) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 900799099506311300) (lf 3391773) (lf 7305793435686459179020) (lf 900799099506311300)) (node (lf 59926403964941) (lf 1008913531129298998) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 927843783054671916) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788191944845590572) (lf 972882534013272102) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187981) (lf 3244363) (lf 7748542331546732412970) (lf 1187981)) (node (lf 65424767508531) (lf 1080987066810892384) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441649815) (lf 8265105214304626065460) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 1004411581171810364) (lf 2007157) (lf 2007157))) (node (node (lf 14564139161) (lf 3219847) (lf 8560280143281303289912) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 1134990677302935576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 1008923977697722454) (lf 16980353243) (lf 16980353243)) (node (lf 141303956054201) (lf 1062972121699680338) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214830105) (lf 89620667170844) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 1008892084880769052) (lf 1630279) (lf 1630279)) (node (lf 827461) (lf 891787499385962504) (lf 827461) (lf 827461)) (node (lf 909407) (lf 7305757404690416893960) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1204359) (lf 8658067577) (lf 8707854069482969071624) (lf 1204359)) (node (lf 434221) (lf 10939269164) (lf 434221) (lf 434221)) (node (lf 15638012103) (lf 109961632284700) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 860278797688422412) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3375405) (lf 7453313359374526644262) (lf 24740957921293)) (node (lf 1425552) (lf 13423370304) (lf 1425552) (lf 1425552)) (node (lf 1646737) (lf 1008919572671741996) (lf 1646737) (lf 1646737)) (node (lf 16040943791) (lf 1004421475568648234) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253523) (lf 3244381) (lf 8560136024794692288562) (lf 1253523)) (node (lf 31339772813337) (lf 810727101253910544) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 109963645550650) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664461493) (lf 990899676537126980) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 33537051025421) (lf 107212047908880) (lf 9002956967253887303740) (lf 33537051025421)) (node (lf 33538661785629) (lf 8264979098121896673304) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 8855446074954330406990) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 1062977070374420584) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 7748398199865981878284) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 109962841055278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 8265069172313467502620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1080992019110461640) (lf 1004421473555382284) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301739535) (lf 3522871) (lf 8707836071577133973542) (lf 5301739535)) (node (lf 133603213631667) (lf 119860190797914) (lf 133603213631667) (lf 133603213631667)) (node (lf 16309215443) (lf 837765192497971246) (lf 16309215443) (lf 16309215443)) (node (lf 16175194345) (lf 1004421476105519154) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838659603) (lf 3211625) (lf 9003056040948131495986) (lf 5838659603)) (node (lf 66524816023577) (lf 8265069165716397735952) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978131) (lf 119860189937728) (lf 67626206978131) (lf 67626206978131)) (node (lf 16577880247) (lf 1004423676470984774) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914654638221) (lf 878297595049787416) (lf 7969939303522319876164) (lf 103914654638221)) (node (lf 516151) (lf 8043708241229526974488) (lf 516151) (lf 516151)) (node (lf 942147) (lf 9298276025712291807322) (lf 942147) (lf 942147)) (node (lf 114852675792889672658419772) (lf 6272640657369000624136) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13356032135) (lf 3408145) (lf 7969822179145682452492) (lf 13356032135)) (node (lf 129205167055019) (lf 1080962877555081268) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810629) (lf 927840484519739436) (lf 1810629) (lf 1810629)) (node (lf 16040943787) (lf 1004403883113906214) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035172900632860393480) (lf 3195205) (lf 8560118005998136262698) (lf 10035172900632860393480)) (node (lf 12416622771) (lf 1008923975214694486) (lf 12416622771) (lf 12416622771)) (node (lf 1810629) (lf 1135006070465888308) (lf 1810629) (lf 1810629)) (node (lf 8255332435) (lf 972878680957845560) (lf 8255332435) (lf 8255332435))) (node (node (lf 10330573028832560988168) (lf 3195253) (lf 7453376419664914595896) (lf 10330573028832560988168)) (node (lf 94905178124558541550600218) (lf 9150287705672744402968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 1080987063388209216) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775554745) (lf 1044957722653294666) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319063) (lf 1080971123154092056) (lf 8560262143176444936274) (lf 1319063)) (node (lf 1630403) (lf 9150666008041444212760) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 860285394489851912) (lf 1597603) (lf 1597603)) (node (lf 9445872513900345131228) (lf 8707664918298619166728) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1138699) (lf 3522845) (lf 9002956940865608237068) (lf 1138699)) (node (lf 59927477723149) (lf 1135014320695902262) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920488879339913230) (lf 1135009369000722476) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980484331) (lf 1044940128051331110) (lf 16980484331) (lf 16980484331))) (node (node (lf 1319057) (lf 3359055) (lf 9002920928561263624234) (lf 1319057)) (node (lf 101717107957927) (lf 1135030264486920288) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 8855446060660679245876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172250681444) (lf 990895278490615868) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269787) (lf 3506557) (lf 9003074058645175894072) (lf 1269787)) (node (lf 35738222026805) (lf 810731500105793560) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980386013) (lf 1008926176720978010) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302812229816) (lf 1004423677678944344) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214797329) (lf 927848736091652124) (lf 2214797329) (lf 2214797329)) (node (lf 12027664488512300269574) (lf 6862999529118679597084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443613413) (lf 1004413776705437704) (lf 16443613413) (lf 16443613413)) (node (lf 2105591) (lf 8117414143935113560072) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 155653) (lf 2056431) (lf 8707745983091911983112) (lf 155653)) (node (lf 6510092321) (lf 1008913529384468508) (lf 6510092321) (lf 6510092321)) (node (lf 127008023060679) (lf 8264952078723155656732) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 990896930509520904) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3522847) (lf 8707908114877520871436) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 963877535123947578) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695945) (lf 131948912050220) (lf 1695945) (lf 1695945)) (node (lf 1135039063399416036) (lf 1098983323579875366) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10109185075051814371347) (lf 3227987) (lf 6936804531906789441586) (lf 10109185075051814371347)) (node (lf 100617327796375) (lf 5756068777307456864272) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 1080963973643763766) (lf 53332287348761) (lf 53332287348761)) (node (lf 13724936103172250566708) (lf 1062972120223285308) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537361555) (lf 3473791) (lf 8560172059089269456956) (lf 10537361555)) (node (lf 33539064504349) (lf 8264952076524132401176) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810589) (lf 1117015866312949856) (lf 1810589) (lf 1810589)) (node (lf 8389615707) (lf 1062972122102333528) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597579) (lf 8658034785) (lf 6789149493632830849036) (lf 1597579)) (node (lf 1315106070263595012) (lf 117660831105068) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 15638012101) (lf 1080949679992602652) (lf 15638012101) (lf 15638012101)) (node (lf 7584161895) (lf 1004400582834143244) (lf 7584161895) (lf 7584161895))) (node (node (lf 9887652997285959254020) (lf 3506479) (lf 9002839861568947552294) (lf 9887652997285959254020)) (node (lf 1966224) (lf 123158389325888) (lf 1966224) (lf 1966224)) (node (lf 15101141137) (lf 1117010363385823276) (lf 15101141137) (lf 15101141137)) (node (lf 1974385) (lf 1062954526829281322) (lf 1974385) (lf 1974385))) (node (node (lf 12147957893) (lf 3375457) (lf 8707746006181656166450) (lf 12147957893)) (node (lf 3825655833) (lf 900819990696345616) (lf 3825655833) (lf 3825655833)) (node (lf 16711950553) (lf 1135009369000771642) (lf 16711950553) (lf 16711950553)) (node (lf 8121147507) (lf 1062957271447494724) (lf 8121147507) (lf 8121147507))) (node (node (lf 10478164998020239958042) (lf 981891930814890000) (lf 8560280145480326545468) (lf 10478164998020239958042)) (node (lf 139100906021021) (lf 1080947480969347096) (lf 139100906021021) (lf 139100906021021)) (node (lf 12986944728738600517664) (lf 9150566962934502342742) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68727732084845) (lf 1099008066416705644) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4764803079) (lf 3260675) (lf 6789203536828359393292) (lf 4764803079)) (node (lf 466953) (lf 1080971124630487086) (lf 466953) (lf 466953)) (node (lf 15772377291) (lf 9150548916650155622428) (lf 15772377291) (lf 15772377291)) (node (lf 7315742795) (lf 1044957718492545036) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 3506491) (lf 9003056034351061729318) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 138551888470140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443449555) (lf 8264961099116549947444) (lf 16443449555) (lf 16443449555)) (node (lf 17248952553) (lf 1044957721042681906) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429659287) (lf 3309933) (lf 7969840217733447778360) (lf 14429659287)) (node (lf 136901614280857) (lf 9150593946049359642640) (lf 136901614280857) (lf 136901614280857)) (node (lf 67626072629275) (lf 963883575726948416) (lf 67626072629275) (lf 67626072629275)) (node (lf 66528440393817) (lf 1062972120894373958) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8117414157133615939724) (lf 878304192119652376) (lf 9003056050843736145988) (lf 8117414157133615939724)) (node (lf 11806208975238779568160) (lf 8265105198911463276568) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 122608163479612) (lf 1876163) (lf 1876163)) (node (lf 139105067245757) (lf 8560036922513145774088) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1677860873) (lf 3391763) (lf 7305757406889440149516) (lf 1677860873)) (node (lf 1053944578863022218) (lf 100066497396790) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1941645) (lf 100059853537324) (lf 1941645) (lf 1941645)) (node (lf 1941613) (lf 1004410480183771174) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 3162439) (lf 8117414162626811232298) (lf 9731956877)) (node (lf 12685090997) (lf 1117010368419266646) (lf 12685090997) (lf 12685090997)) (node (lf 48934106587207) (lf 1080973873812209716) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 1062950674377728056) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563877015) (lf 3252619) (lf 8560199078488010473528) (lf 14563877015)) (node (lf 138001394393259) (lf 109961363685400) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861148) (lf 1135043453861691456) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283609) (lf 1004421478253002834) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1564827) (lf 89620667007004) (lf 8707908156658962727000) (lf 1564827)) (node (lf 178125514752004) (lf 819740897712635932) (lf 178125514752004) (lf 178125514752004)) (node (lf 7047258181) (lf 1004403881100640264) (lf 7047258181) (lf 7047258181)) (node (lf 9445872510601273245884) (lf 7748461248061741924360) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 9518817189505810874372) (lf 2023647) (lf 8707773004689676255240) (lf 9518817189505810874372)) (node (lf 10805780625) (lf 1134996726765027356) (lf 10805780625) (lf 10805780625)) (node (lf 8486430125394151096454) (lf 837755296893321244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 1044957718224109576) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3309861) (lf 7453250308979743342630) (lf 11476787339)) (node (lf 11745452175) (lf 1080966176089964602) (lf 11745452175) (lf 11745452175)) (node (lf 15101190345) (lf 117661166649388) (lf 15101190345) (lf 15101190345)) (node (lf 7449960527) (lf 1004403883382341674) (lf 7449960527) (lf 7449960527))) (node (node (lf 1728659) (lf 3178841) (lf 7969822200036403380274) (lf 1728659)) (node (lf 9076653869361651925158) (lf 7895891089861657165840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054346977304) (lf 1008916279908368438) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 139104664576181) (lf 909834883244310596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12550627475) (lf 734172510832263184) (lf 9002902924058358759484) (lf 12550627475)) (node (lf 68723570860061) (lf 819738699360550936) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 1135043458961997944) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 1044956066809110620) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 73733) (lf 8657838145) (lf 8560036924712169029644) (lf 73733)) (node (lf 100617059360903) (lf 123158389325868) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270217) (lf 963880281889751068) (lf 14564270217) (lf 14564270217)) (node (lf 136905372803303) (lf 1004410478438940684) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537246859) (lf 3375413) (lf 8560136018197622521894) (lf 10537246859)) (node (lf 11289920813158069854226) (lf 136352529055808) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 63228026216531) (lf 1135026961187029036) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242088) (lf 1004403883919212594) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1482909) (lf 3490145) (lf 7969939293626715226162) (lf 1482909)) (node (lf 35737953542169) (lf 1116971880478670864) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711884953) (lf 8265069188806141919290) (lf 16711884953) (lf 16711884953)) (node (lf 7986896983) (lf 909835982755938374) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537361549) (lf 1080971122617221136) (lf 9003056046445689634876) (lf 10537361549)) (node (lf 1135011022429913244) (lf 963880281621315608) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9445746397716005191840) (lf 9298167937122211463254) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 70926889558109) (lf 6936606350433440595976) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 10134560903) (lf 3326211) (lf 7748434228663000907788) (lf 10134560903)) (node (lf 1400875) (lf 98966985769012) (lf 1400875) (lf 1400875)) (node (lf 1663173) (lf 8855446047466539712540) (lf 1663173) (lf 1663173)) (node (lf 7181262891) (lf 1098955282677751820) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3408193) (lf 6936804527508742930474) (lf 13892706443)) (node (lf 4094074931) (lf 1008919579315667022) (lf 4094074931) (lf 4094074931)) (node (lf 16443400389) (lf 900822192135553076) (lf 16443400389) (lf 16443400389)) (node (lf 1990771) (lf 1004410481391730744) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 3408241) (lf 9002857885863061717048) (lf 14429642887)) (node (lf 1116994424628740248) (lf 702645109048705048) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224371956933029675210) (lf 1008923970718318656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528305946681) (lf 1004418179181199434) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 778273) (lf 927848735823216664) (lf 9002983994349209714758) (lf 778273)) (node (lf 11806492703664705568800) (lf 8265123213309972791320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 860264503768612872) (lf 1892547) (lf 1892547)) (node (lf 141304224719037) (lf 6936741458422261956616) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 110511187435657) (lf 3473689) (lf 8560136003903971360780) (lf 110511187435657)) (node (lf 7315234859) (lf 981884785264377910) (lf 7315234859) (lf 7315234859)) (node (lf 1695823) (lf 1116992771199516716) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 1004413778718703654) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940489) (lf 3342663) (lf 7453367404769078444074) (lf 9731940489)) (node (lf 1098981675520925874) (lf 1080983770423492698) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106488855) (lf 8265069185507607035956) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315699) (lf 882808887433527356) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563942553) (lf 3506553) (lf 8560262128882793775160) (lf 14563942553)) (node (lf 138001260044443) (lf 1008889885857513496) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810651) (lf 1117005970708299854) (lf 1810651) (lf 1810651)) (node (lf 136905641107641) (lf 1044950569250971730) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1826967) (lf 878301993364799516) (lf 1826967) (lf 1826967)) (node (lf 15369576645) (lf 927827290380140572) (lf 15369576645) (lf 15369576645)) (node (lf 893029) (lf 882810539452432392) (lf 893029) (lf 893029)) (node (lf 1007735) (lf 8707691939896383438856) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335429) (lf 1827007) (lf 8560262102494514708488) (lf 1335429)) (node (lf 1368227) (lf 100066497314860) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 8855274910680699322396) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1098983321566609416) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3244331) (lf 7748434242956652068902) (lf 13624500363)) (node (lf 131403384971407) (lf 1135009371618508858) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174932113) (lf 136352864600108) (lf 16174932113) (lf 16174932113)) (node (lf 16175194319) (lf 909832139498405930) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 3359067) (lf 7231970451485188653106) (lf 14161240211)) (node (lf 1515577) (lf 702640709660016656) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 8265069186607118663734) (lf 14564384969) (lf 14564384969)) (node (lf 16712114405) (lf 1004418178778546244) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698373275) (lf 878301992559493136) (lf 7969939299124273365052) (lf 14698373275)) (node (lf 35738221912093) (lf 8855256894083166552088) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843423) (lf 8265123242996786741326) (lf 1843423) (lf 1843423)) (node (lf 16980598971) (lf 1099000919389798492) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 565253) (lf 17249018097) (lf 6936741460621285212172) (lf 565253)) (node (lf 1035927981531652258) (lf 138549404860460) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 1117002669220626460) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 945832893937762316) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 702640716170477700) (lf 3408183) (lf 8560172046994641551398) (lf 702640716170477700)) (node (lf 100617462112403) (lf 113263121031246) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512451469747699730) (lf 1117024657037197356) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1657395039200706664) (lf 1004411580500721714) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1677910035) (lf 3260771) (lf 9002983983354093436978) (lf 1677910035)) (node (lf 66524279119897) (lf 1117002668415320080) (lf 66524279119897) (lf 66524279119897)) (node (lf 9150593986187843141784) (lf 9298167921729048674362) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130775) (lf 972886377539240006) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805813389) (lf 878287699444989976) (lf 9002902928456405270596) (lf 10805813389)) (node (lf 1564735) (lf 1117002668952191000) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 8855446081551400173658) (lf 876647) (lf 876647)) (node (lf 68727329366077) (lf 8559919828922833928200) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355835527) (lf 3293453) (lf 7305739392490930634764) (lf 13355835527)) (node (lf 10994736881380184383498) (lf 963877534721294388) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 13624713357) (lf 837768490630152236) (lf 13624713357) (lf 13624713357)) (node (lf 15906726091) (lf 860285396503117862) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842263877932630150) (lf 3522881) (lf 7748461266753439596586) (lf 7600842263877932630150)) (node (lf 7852236853) (lf 1135020368882270286) (lf 7852236853) (lf 7852236853)) (node (lf 1810649) (lf 1008905279020466228) (lf 1810649) (lf 1810649)) (node (lf 7852679219) (lf 1004413779926663224) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092846089) (lf 3506545) (lf 8117450199120411656248) (lf 48932092846089)) (node (lf 33539064487979) (lf 8043483061248158040088) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 1080983764853276736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445145505848) (lf 1004423676739420234) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 778255) (lf 1008895936929988632) (lf 9002983996548232970314) (lf 778255)) (node (lf 614467) (lf 8855446045267516456984) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1004393985495842824) (lf 1925283) (lf 1925283)) (node (lf 139104664527037) (lf 6789203534629336137736) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 900803497552822404) (lf 3440925) (lf 7748515293456293724172) (lf 900803497552822404)) (node (lf 4094009357) (lf 1080971125167358006) (lf 4094009357) (lf 4094009357)) (node (lf 12322920488879339946054) (lf 1008908577555300396) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13429788193594314358828) (lf 1004421475300212774) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10805715081) (lf 3260747) (lf 8117477213021594533930) (lf 10805715081)) (node (lf 30239992635415) (lf 1080987068958376032) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 8855401024664405458996) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415221) (lf 1004413780195098684) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101715631349897) (lf 3375485) (lf 8707854095871248138296) (lf 101715631349897)) (node (lf 9224227824150619963546) (lf 900815593186639896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 1080981571735781462) (lf 14832853149) (lf 14832853149)) (node (lf 136904835801273) (lf 1098993765584617535) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214830097) (lf 107212853215260) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 1080949679992438812) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709733) (lf 1004411577682149384) (lf 15906709733) (lf 15906709733)) (node (lf 909375) (lf 7453331357280361742344) (lf 909375) (lf 909375))))) (node (node (node (node (lf 1335431) (lf 8658067569) (lf 8707908112678497615880) (lf 1335431)) (node (lf 368645) (lf 13423108140) (lf 368645) (lf 368645)) (node (lf 13490512009) (lf 927827290380304412) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 1004393985764278284) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3457325) (lf 7969822193439333613606) (lf 80999653353768227677749252)) (node (lf 1966254) (lf 113260637044800) (lf 1966254) (lf 1966254)) (node (lf 1974497) (lf 1117005965339246636) (lf 1974497) (lf 1974497)) (node (lf 16040911055) (lf 990885382885965866) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286291) (lf 3277149) (lf 8707709977384637136946) (lf 1286291)) (node (lf 66524279136309) (lf 109960826814480) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043081) (lf 927843783054721082) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549813) (lf 1004423676336767044) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069837) (lf 109962102702096) (lf 8117540273311982485564) (lf 51129237069837)) (node (lf 68723570810925) (lf 109961363849240) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 9150593980134220103758) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 1099005865245966440) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1155205) (lf 3187075) (lf 7969759128750899150860) (lf 1155205)) (node (lf 466983) (lf 109964250431534) (lf 466983) (lf 466983)) (node (lf 12175328513094792527882) (lf 9150512887853136592924) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117020816129425608) (lf 990868890211549196) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5301723147) (lf 3359035) (lf 9002983976757023670310) (lf 5301723147)) (node (lf 6863008549520194945170) (lf 123158725419104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 1008916279371497518) (lf 14430134419) (lf 14430134419)) (node (lf 1974511) (lf 990889780932476978) (lf 1974511) (lf 1974511))) (node (node (lf 5838921751) (lf 3506539) (lf 9003074055346641010738) (lf 5838921751)) (node (lf 8120639513) (lf 8265105194513416765456) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278171) (lf 123158724870208) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781975) (lf 1044943978019749958) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684861581) (lf 878300893584719896) (lf 9002956971651933814852) (lf 12684861581)) (node (lf 516143) (lf 8265069170114444247064) (lf 516143) (lf 516143)) (node (lf 13060808272824844976194) (lf 9150666047623862812768) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 114852675792889672658288700) (lf 6789149491433807593480) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7305658333200028598407) (lf 3440913) (lf 8117396131735627300876) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 1080971125033140276) (lf 129205167022219) (lf 129205167022219)) (node (lf 1941701) (lf 963869282075574316) (lf 1941701) (lf 1941701)) (node (lf 16846250187) (lf 860290894061338662) (lf 16846250187) (lf 16846250187))) (node (node (lf 1224988445433233416) (lf 3227973) (lf 8707691958588081111082) (lf 1224988445433233416)) (node (lf 134702591025331) (lf 1008923977362178134) (lf 134702591025331) (lf 134702591025331)) (node (lf 2007261) (lf 927851486481334324) (lf 2007261) (lf 2007261)) (node (lf 8255332403) (lf 1004421476508172344) (lf 8255332403) (lf 8255332403))) (node (node (lf 84628054252200188107210760) (lf 3228021) (lf 7969885253729721565240) (lf 84628054252200188107210760)) (node (lf 103916399648939) (lf 9297861658262689251352) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 1117015860944044096) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775456473) (lf 1062960569982378058) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319055) (lf 1116982327987077144) (lf 9002984000946279481426) (lf 1319055)) (node (lf 1663171) (lf 9298239960631389061144) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 801715506838388744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131196) (lf 9002812823478508863496) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2885787659) (lf 3359007) (lf 8560262104693537964044) (lf 2885787659)) (node (lf 11068532865973856059404) (lf 102265520652346) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13893198023) (lf 13422297132) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091621) (lf 1044957720237375526) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3457359) (lf 9002956957358282653738) (lf 1204243)) (node (lf 101717107957911) (lf 1117024662070427760) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 837769590544482358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 112434676557187077582389300) (lf 1004423675799896124) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1946378259) (lf 3539325) (lf 7305793462074738245692) (lf 1946378259)) (node (lf 35738222026797) (lf 900818891721572376) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101304989) (lf 1080983770759037018) (lf 15101304989) (lf 15101304989)) (node (lf 9187586568371679461560) (lf 1044953873624399960) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4362346521) (lf 963877533110681628) (lf 4362346521) (lf 4362346521)) (node (lf 12027736546106338197510) (lf 810733699129049116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 945830694914506760) (lf 15906676933) (lf 15906676933)) (node (lf 2105583) (lf 8560136001704948105224) (lf 2105583) (lf 2105583)))))) (node (node (node (node (node (lf 90119) (lf 2056415) (lf 7969885227341442498568) (lf 90119)) (node (lf 10805813401) (lf 1080953531236483100) (lf 10805813401) (lf 10805813401)) (node (lf 118210990497927) (lf 9297969746852769595420) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 1004423672310235144) (lf 7986815079) (lf 7986815079))) (node (node (lf 10403029131) (lf 3178789) (lf 9003056020057410568204) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 981886984287633466) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1843407) (lf 136347495432236) (lf 1843407) (lf 1843407)) (node (lf 1957999) (lf 1098969576328912934) (lf 1957999) (lf 1957999))) (node (node (lf 1237139) (lf 3277139) (lf 7231952437086679138354) (lf 1237139)) (node (lf 135801968418983) (lf 684626311150501904) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882073) (lf 1116992771199598646) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104933028083) (lf 1099000917242314812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 3506559) (lf 9002893916859104002108) (lf 10537361547)) (node (lf 68723570860085) (lf 8855247886883911794712) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353181) (lf 1135030264822464608) (lf 16980353181) (lf 16980353181)) (node (lf 8389615675) (lf 1098997064119607384) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 8658034753) (lf 6936723446222775697420) (lf 1597587)) (node (lf 1368103) (lf 119857706909740) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1116978477548437532) (lf 13490495625) (lf 13490495625)) (node (lf 8121032807) (lf 1004403881369075724) (lf 8121032807) (lf 8121032807))) (node (node (lf 9887652997286160605188) (lf 3522863) (lf 7231970444888118886438) (lf 9887652997286160605188)) (node (lf 1466419) (lf 131952334995520) (lf 1466419) (lf 1466419)) (node (lf 16175079569) (lf 1135024762163740716) (lf 16175079569) (lf 16175079569)) (node (lf 62129856946281) (lf 1062972119015325738) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253509) (lf 3408225) (lf 9002893911361545863218) (lf 1253509)) (node (lf 8120639543) (lf 109960826978320) (lf 8120639543) (lf 8120639543)) (node (lf 15101272217) (lf 981894682412531770) (lf 15101272217) (lf 15101272217)) (node (lf 8121147495) (lf 1062972120760156228) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 1008895936393117712) (lf 8707854098070271393852) (lf 85837127663781805736280076)) (node (lf 139100905971869) (lf 1116976278525181976) (lf 139100905971869) (lf 139100905971869)) (node (lf 106390194929471084095537184) (lf 9298140915524447191126) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68727732084829) (lf 6124949611188743929864) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 6936777489418304241676) (lf 4764852231)) (node (lf 860217) (lf 1116999921649516590) (lf 860217) (lf 860217)) (node (lf 14698504331) (lf 9298122869240100470812) (lf 14698504331) (lf 14698504331)) (node (lf 7315742763) (lf 1062954524816015372) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745239183) (lf 3522875) (lf 6789203553321033809962) (lf 11745239183)) (node (lf 1482805) (lf 963883583041880142) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 8855256909476329340980) (lf 1777875) (lf 1777875)) (node (lf 17248952553) (lf 1062972119552196658) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282159251) (lf 3342701) (lf 8117414170323392626744) (lf 12282159251)) (node (lf 101717040857240) (lf 702645107706527768) (lf 101717040857240) (lf 101717040857240)) (node (lf 104576584825608357357961242) (lf 981897974504865856) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393785) (lf 1098987168514957382) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 270363) (lf 89620398735384) (lf 9003074065242245660740) (lf 270363)) (node (lf 11806492703664705601592) (lf 8855401009271242670104) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 122608700391487) (lf 1876131) (lf 1876131)) (node (lf 139105067180253) (lf 8707610875103090622472) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9739988966106397196292) (lf 3375385) (lf 7748479264659274694668) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 107214598045750) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906414733) (lf 109963377033260) (lf 15906414733) (lf 15906414733)) (node (lf 68726792478765) (lf 1004411579695415334) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956873) (lf 3211591) (lf 8560136020396645777450) (lf 9731956873)) (node (lf 134702859493557) (lf 1135024766928781398) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254355) (lf 1117002670831239220) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880275) (lf 1062972119954849848) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462601) (lf 3408249) (lf 7969939296925250109496) (lf 101715094462601)) (node (lf 138001394393243) (lf 927825091356885016) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567320846489067548) (lf 963883583377424462) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141303956283577) (lf 990907373118521426) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1826971) (lf 107212853051420) (lf 9003074076237361938520) (lf 1826971)) (node (lf 1459221259480481796) (lf 837755296490553372) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 860261) (lf 846751500964691976) (lf 860261) (lf 860261)) (node (lf 1056891) (lf 7969822176946659196936) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1106053) (lf 2023615) (lf 7969939270536971042824) (lf 1106053)) (node (lf 15100813465) (lf 1135014318951071772) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 900822190524940316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1062954524547579912) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3326245) (lf 8560054953404329705510) (lf 13624270987)) (node (lf 16040452267) (lf 1080971125435793466) (lf 16040452267) (lf 16040452267)) (node (lf 16174932169) (lf 119860189937708) (lf 16174932169) (lf 16174932169)) (node (lf 7449731119) (lf 882798991828877354) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 3211609) (lf 8560118010396182773810) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8264825971336519286800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248486510616) (lf 1117002670965456950) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 139104933028069) (lf 1004413780731969604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111123) (lf 878287698908119056) (lf 7748542341442337062972) (lf 14698111123)) (node (lf 35738221977645) (lf 900819991233216536) (lf 35738221977645) (lf 35738221977645)) (node (lf 778331) (lf 8043744299713359953998) (lf 778331) (lf 778331)) (node (lf 16980599027) (lf 1044957723861254236) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630585349) (lf 17249050873) (lf 8707610877302113878028) (lf 4630585349)) (node (lf 127005875364007) (lf 131952334995500) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012041) (lf 981894680399265820) (lf 15638012041) (lf 15638012041)) (node (lf 136904835915977) (lf 1004411577950584844) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86321394720901) (lf 3391797) (lf 8707709970787567370278) (lf 86321394720901)) (node (lf 11289920815357093109778) (lf 138549404860480) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 50033618214931) (lf 1080987063388209196) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657386792662171752) (lf 1004406082942500914) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1482885) (lf 3514795) (lf 8707809056576439468082) (lf 1482885)) (node (lf 66524816023605) (lf 963880281084444688) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709622395033) (lf 8265105217603160948794) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986667575) (lf 1004413780866187334) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684861595) (lf 1116999919636250640) (lf 7453376426261984362564) (lf 12684861595)) (node (lf 138551150198940) (lf 981894680130830360) (lf 138551150198940) (lf 138551150198940)) (node (lf 843877) (lf 9150666042126304673878) (lf 843877) (lf 843877)) (node (lf 70926889492573) (lf 7231754255613330292744) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11208302727) (lf 3211529) (lf 9002812825677532119052) (lf 11208302727)) (node (lf 32438747504683) (lf 107214463828020) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810635) (lf 9150593952646429409308) (lf 1810635) (lf 1810635)) (node (lf 109412288176133265261412394) (lf 1099000914021089292) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11745222791) (lf 3440961) (lf 7231952432688632627242) (lf 11745222791)) (node (lf 7852171315) (lf 1080977171206242382) (lf 7852171315) (lf 7852171315)) (node (lf 1728709) (lf 9297996781644673400884) (lf 1728709) (lf 1728709)) (node (lf 7986913395) (lf 891813887665029176) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905047) (lf 3441009) (lf 7305793459875714990136) (lf 14429905047)) (node (lf 136351858475160) (lf 900805697581842456) (lf 136351858475160) (lf 136351858475160)) (node (lf 8191345281055680184474) (lf 1080981565829988416) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66527500640313) (lf 972888576562495562) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 221207) (lf 963859940656201752) (lf 9002956974950468698186) (lf 221207)) (node (lf 1597507) (lf 8855419023669752184856) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 630578720997998600) (lf 1892515) (lf 1892515)) (node (lf 141304224653533) (lf 7453250292487068925960) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 684626317392527492) (lf 3490073) (lf 8707709956493916209164) (lf 684626317392527492)) (node (lf 33538124898317) (lf 981891933365026870) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556295) (lf 102258876825644) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749317144620) (lf 945860936248999974) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731940489) (lf 3162443) (lf 7969876238833885413418) (lf 9731940489)) (node (lf 1499191) (lf 1117012567442522202) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 9150512901047276126260) (lf 47834326425623) (lf 47834326425623)) (node (lf 16309182643) (lf 1004410481660166204) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416393353) (lf 3539321) (lf 8707836081472738623544) (lf 12416393353)) (node (lf 7010609527555859234970) (lf 1080947480969183256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 1135020369217814606) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185305) (lf 1044957723190165586) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1826959) (lf 837759151358033948) (lf 1826959) (lf 1826959)) (node (lf 1876165) (lf 963856087935975452) (lf 1876165) (lf 1876165)) (node (lf 7852564549) (lf 882780300131205128) (lf 7852564549) (lf 7852564549)) (node (lf 1007727) (lf 9002839845076273135624) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1597573) (lf 9445859000902036996286) (lf 8707836055084459556872) (lf 1597573)) (node (lf 1400995) (lf 107214597963820) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 9150422815860589019164) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1098953083654496264) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3309867) (lf 6936804525309719674918) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1135014320964337722) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843401) (lf 138551887888428) (lf 1843401) (lf 1843401)) (node (lf 16175194287) (lf 1004413778987139114) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161436819) (lf 3391835) (lf 7969840214434912895026) (lf 14161436819)) (node (lf 35737953558581) (lf 702640711002193936) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885015) (lf 8265105215404137693238) (lf 16711885015) (lf 16711885015)) (node (lf 16712114357) (lf 972885278027612228) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618171440365453450) (lf 837759150552727568) (lf 8560235109484052758588) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 9150404799263056248856) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827035) (lf 8855419053356566134862) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 1062977068226936936) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 9463472261) (lf 17249018081) (lf 7305676342096147333132) (lf 9463472261)) (node (lf 1035923583015338118) (lf 138551552344108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 1135017067730141212) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063176) (lf 1004418175020449804) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3424567) (lf 8117540261217354580006) (lf 1171471)) (node (lf 133602945179827) (lf 117661167280214) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512453668770955282) (lf 1135039055815114796) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 132507192107241) (lf 1004413779524010034) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691192343) (lf 3309923) (lf 9003001997752602951730) (lf 3691192343)) (node (lf 4362543129) (lf 1135017066924834832) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 113263120072768) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 1004421477447696454) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684894365) (lf 89620398571544) (lf 7748542345840383574084) (lf 12684894365)) (node (lf 532543) (lf 1135017067461705752) (lf 532543) (lf 532543)) (node (lf 942183) (lf 9150593986731289870426) (lf 942183) (lf 942183)) (node (lf 68727329235005) (lf 8707493781512778776584) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208417415) (lf 3326221) (lf 7453313345080875483148) (lf 11208417415)) (node (lf 10994736881380318601226) (lf 981891933230809140) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14832722061) (lf 98960341893164) (lf 14832722061) (lf 14832722061)) (node (lf 15906726059) (lf 1004400584578973734) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3547567) (lf 7969822195638356869162) (lf 1187857)) (node (lf 11363716799950966136882) (lf 981902372551442499) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1777861) (lf 1080962874132135988) (lf 1777861) (lf 1777861)) (node (lf 7986896979) (lf 1004418177973239864) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330428900450345598984) (lf 3539313) (lf 8560172056890246201400) (lf 10330428900450345598984)) (node (lf 94905178124558541550665770) (lf 8264843990133075312664) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 1117012562409111616) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 1044946177043005514) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572614215221262) (lf 1008913529116033048) (lf 8707908148962381332554) (lf 86441664369572614215221262)) (node (lf 680003) (lf 9150593950447406153752) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 860280996443275272) (lf 1990851) (lf 1990851)) (node (lf 139104664395965) (lf 6936777487219280986120) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 900803498022609030) (lf 3473693) (lf 7748524300655548481548) (lf 900803498022609030)) (node (lf 7315365933) (lf 1116999922186387510) (lf 7315365933) (lf 7315365933)) (node (lf 12322848423038629232654) (lf 1080966172666970156) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091627) (lf 990896932522786854) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805715081) (lf 3293515) (lf 8560199070791429079082) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 1117015863829921888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 9298122882434240004148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867061) (lf 1004418178241675324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119309428007049) (lf 3391869) (lf 8707908139066776682552) (lf 119309428007049)) (node (lf 9224227823600260169882) (lf 6715425574329711493144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 1117010368754810966) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445854497302812360920) (lf 1099000918718709842) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4362346525) (lf 109964250284060) (lf 4362346525) (lf 4362346525)) (node (lf 47834057990151) (lf 1116978477548273692) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 909832137216704520) (lf 16443580645) (lf 16443580645)) (node (lf 115457138689183988937637950) (lf 7748479262460251439112) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1597575) (lf 8658067553) (lf 9003056017858387312648) (lf 1597575)) (node (lf 827437) (lf 13423370284) (lf 827437) (lf 827437)) (node (lf 119310502125705) (lf 963856087936139292) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 860280996711710732) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3359023) (lf 8117396146029278461990) (lf 9887580933094851559428)) (node (lf 16107552912) (lf 113262784528448) (lf 16107552912) (lf 16107552912)) (node (lf 1843345) (lf 1135020364117164076) (lf 1843345) (lf 1843345)) (node (lf 16040911023) (lf 1004423674591936554) (lf 16040911023) (lf 16040911023))) (node (node (lf 1482899) (lf 3293533) (lf 9002857882564526833714) (lf 1482899)) (node (lf 4362543159) (lf 1116971880478507024) (lf 4362543159) (lf 4362543159)) (node (lf 119311441666201) (lf 1008908577555349562) (lf 119311441666201) (lf 119311441666201)) (node (lf 16443547829) (lf 1044942878508122180) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569869) (lf 109964250185744) (lf 8560262131081817030716) (lf 51131384569869)) (node (lf 68723570810909) (lf 963853888912883736) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313305) (lf 9298167932724164952142) (lf 70925010313305) (lf 70925010313305)) (node (lf 16846119099) (lf 1099005860212703327) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1613957) (lf 3219847) (lf 8117333081340843999244) (lf 1613957)) (node (lf 319497) (lf 927848737299611694) (lf 319497) (lf 319497)) (node (lf 12175328519691862294538) (lf 8043744272225569259548) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1117024664621465800) (lf 1004423672578670604) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5301723143) (lf 3391803) (lf 8560280133385698639910) (lf 5301723143)) (node (lf 8929061901273753084066) (lf 123158725681248) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16309248211) (lf 1135017068938100782) (lf 16309248211) (lf 16309248211)) (node (lf 16175177961) (lf 1004423675128807474) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268893331) (lf 3178861) (lf 7231970454783723536440) (lf 10268893331)) (node (lf 101717107974297) (lf 9150548910053085855760) (lf 101717107974297) (lf 101717107974297)) (node (lf 67626206978123) (lf 131954818023488) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577781943) (lf 1044943972181205062) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345229) (lf 819744752580083736) (lf 8117540277710028996676) (lf 14832345229)) (node (lf 1564859) (lf 9150512885654113337368) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 9298240000213807661152) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672121417788) (lf 6936723444023752441864) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1122313) (lf 3457297) (lf 8560117989505461846028) (lf 1122313)) (node (lf 837765199679471754) (lf 1135006070465912884) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1613965) (lf 1008905279020367916) (lf 1613965) (lf 1613965)) (node (lf 16846250155) (lf 1004406082137194534) (lf 16846250155) (lf 16846250155))) (node (node (lf 1224996691971784716) (lf 3260741) (lf 9002839863767970807850) (lf 1224996691971784716)) (node (lf 12685058227) (lf 1080981569252753494) (lf 12685058227) (lf 12685058227)) (node (lf 2007237) (lf 963880283500363828) (lf 2007237) (lf 2007237)) (node (lf 7718199347) (lf 1004423675531460664) (lf 7718199347) (lf 7718199347))) (node (node (lf 10330573028833030774792) (lf 3277173) (lf 8560181064089500958776) (lf 10330573028833030774792)) (node (lf 103916399648923) (lf 810731499300421656) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 1135030259721961536) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775456441) (lf 1062972121162809418) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1826977) (lf 1116999920173121560) (lf 8560280160873489334360) (lf 1826977)) (node (lf 1728707) (lf 9298275989428408090648) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1004400582565707784) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 6936804508817045258248) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 5033271307) (lf 3408159) (lf 8707836057283482812428) (lf 5033271307)) (node (lf 1433647) (lf 107214866481210) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 113254932676652) (lf 16040714439) (lf 16040714439)) (node (lf 16175177957) (lf 1062954526560845862) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570224147) (lf 3490127) (lf 8707836073776157229098) (lf 5570224147)) (node (lf 135802102669491) (lf 1135039058432458864) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 109963377115190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250681396) (lf 1044940129527726140) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3959660571) (lf 3359103) (lf 7748515319844572790844) (lf 3959660571)) (node (lf 35738222026781) (lf 7600869289869380583448) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304989) (lf 1117012567778066522) (lf 15101304989) (lf 15101304989)) (node (lf 9445854497302006923448) (lf 1044953867785855064) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6509830169) (lf 981874339434151964) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504384708614) (lf 900818891990007836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 1004418174752014344) (lf 16443547845) (lf 16443547845)) (node (lf 2105567) (lf 8707709954294892953608) (lf 2105567) (lf 2105567)))))))
set_option maxRecDepth 524288 in
private def p35618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e493887392f221ca93fc14502f149ee359921f11f549d63c8878f0bb949ce32c86a2a4db085411b5207842a481a935c5f70ed618e2933c7930aee1f8292ec68b0d6549562c68205248e16a4929c8d3125b24bc496524d87760c7c923c2050799491601e81070051490e3c6818306b145761df879d12831a4440b48ef8b2a15f42d648938b2e0efc3cf8816909f1c443ef484b8dde045c16048438b7a49fc339483d8c1a01241ff45df92e6213a075c0ef085e01ca047c5c30b8e177c047916d0bea17e42fb916f22a645c401a925320b6212c913914501d6089493982c7059e457488688d911ba0b0c41e884306a60d74449894121ae191c12a867301061ecc8b1845722d503ae2ef808f22da17d48b785f722e217e48a980351096489c8a2925320b6171c2e285c11db23b74136924511de497486b909d04c60d8c11f828d1fce00dc075926701da07c4905806ea44f0b5413b82249097223442588e122bb023c8b685f9249923be2e385c104da491491390d6811f023c920478184fe1df606b829e8b771e5440b43ed8f021fec3be43e390621f6a182d261111103d63d98672811f49548b880f522ba1b54886808f22a617f48b7924507c6458c045905b00620c14443883d112649ec92d43e381ea023c8a983ed2485023e92a917122ba1b5488686d322ce16ec2dc80f500f6008400885df0b8a170c76c8edd07c20f8c46c88e1107a212c477888d011e416c0458087010a02248b190d7087e49b429b926b098649d48a281bd05be491c084527d91ca2362936d2550c461802047c3e124aa188c0478600a2bb49f48b785fd22a60f4407a807b003200442ef85c50b7e3b6476e928111b220f44778933011e416c0458087010a02248b190d70c9a16f421e846d0c12457420880ed00de491e0a29282811f177c07a85fd22a64a04470884b111a2374421885324d600640479163248e236441e889300f600642e385bf04d61934120825324da4272047c07b0042004476c8edd012a024c04790d704d602941128199058e48f4098528382d207c2940c3d107c549f633280f524aa188c300927d084e490a93fc93f12e224ca93ec6230cca495430080f5248a45c42ef91630116416c0188241213a49ec449883d110e0c1493c82cf221949ee07a9163012a435c323924500f600642e385bf04a649b613f8236a4bb171c2e0826d24d903d692e85c70b7e3b6476e824101ea427293cc03104f2089293bc6450cdd491e92390d6a4e708941679272a4eb0b541348224a4e7042c886527187a20fa2937c64704e619ba936c26521ad49ae2fe803522a549a605a81ad036a07c2933c04d0096003c075836303e149961f3867324c72374930c9651281497e352829e81d706ec07580b4a4bb013c92d5255a4aa171c2df8ed91dba0904124909d1fce013c07ac237052203d2924d249112503d62e385c5007200a4083816901ea01ba92dc2412139491e2e385bf0482491a92ac5ff22a600d41e885df07ce17ec8b7924500f600642e385bf11b220f44498241213a08dc145827f242e435a926d153006a4932423c84712be1c0a182c5f922da177c2e385c50b8616fc76c8edd044a092412082c705aa00fc0858fe7213a0b0c1609145009e0c1411b835f0052032c0f881b702d204c2929c2790cca00c48b885df0b8e170c1e883e10c0249549298225221a0b1c16a810b058645141a9835d21ae01f4323925984aa224c41e925791b20fa292ac3d10bbe223442588e107d1494e2ef85f722e209e41678224a4a31d040a7830ea49f03e4039523f810e48fa926c3d10bbe0fa2925c8ef249325c446c5247a13a0a2c11b524584da09e486b808920b5490e2fe916f00f6490c82d82790bfa45bc32283d50bfe45c42ef84db099e45ac8b387b30a7248ac90a843ea48717e48b68ed91dba021c91f924184923f9a91fc019002202140778071247b05a40b081f0a4771bb43cf82c2a4731d040a784faa46f02ec339866f103a1ef4070897712f2216a91ac7570ec6205a919c43100ed48c63c9855080f3022405a407780f2003c03b522f8eba1dbc40b46758c2a0c0402b82388ce319d42d88670a45b041c0f88163026148ae3228672a44b001491252298112489e1458262821304c4010810701e202d2083c109020e07c23f2c59b0d42120a3f1c7e30ff21f928fdc21905c647ea912c6d50559488e145829ea4431fdc359897f243f26044a5521d92e223ba472c83d11c9486e4b88892a433000c90bc64704a5241e4238906927718241fe483f907e24ea455c8471155239e41f88e6a42b23bc4b8893ea427207435952118d9218ea47bc84b11ed22464b88890912b259444a520f9256217e4a9885ea41b05240a68028828f052c0a38028a417050409f8028a41302e4070520780b608e2902c8bd130225d21e5c3b70795480e16d810b0581480619583330632341a8ffd1ff24020cd418e8b8ca40347fc683831b174d47fe1978317065a2e5a8fec40f090a10428fdc10b0dca0b028fcc1db03c20712103c207028605e28fac189030e47d28fbc8010ffe06c40dc81f0a3e307740f181c4a23f47cc88f91f0a08f411c1679070a23f0b4c164911ea3e70b448f951f1a3e647c28fac10b0052175c16151f385aa0b3488951f1a20a0b3c8a651ef865a0cbc4ef43e587a20f928f6c2050791) (ReplayFast.packedGroup 6 0x8549724977877a4b1a4b9d2ed172d25c610a92a692d70edc94e43e987a20fa24b2c2792529257e1e8928a92a719348e3493b87a624ea497c82d249903ae01b80ea909f20bc4274923842e48a21e6c3b707990a1e1de828688830f5422048ff840248222d4c58d0b510fe61e983f887ff0f4c1ff42f987760be2144c3bd051110f61ea843c86af0ee41ab4285877a0a1246bc3b723d90f261db83c8878f0edc1e343c5876e0f1225ac3d709690fee1e983fa87fb0f4c1fe440187a61002258c3d7096112ce1eb84b28a93163c2a444798b2611e2432c8d710c9235646b88d4918f235c46348bb91ae22ea453c8d7114d218e46b886283af24bc0eb4879925e21e2464c92f11fd2186497886090df24bc437400d91920032447c8c9111d215e46488569093248c424491f9246247a489c92312252156491885492a3254c4a848fd92a623f2451c953114522764a9889c916325ac458490b92d6242a082c979020925264bc8976922f25e448b48bf92f222fa457c979115d24ce4c08932909b2604426491593022452484c981121123ee4c088fa917b260445e48b3930222ca49ec94912bd24764a4891c92232524488491b92ca246a479c96511e5214e4b28852921f25cc487488592e2221241dc971107524064b889008fef26143fb493993121fda49bc9870fed24d64c187f6926725fc3fb464f927a193a2dec9350b79221649985bc910724e42de4881926e16f20ebc88303ad21f644081d690cb22140eb484d90fa075a082c86502090036426800c909321240064845908a0032420c841001920ee41d800ca44f17a4913435987720d621adc3b906b5151e2c7854689e3164427844778b2611da23ac59308e911ee2c9847a88770f5421d443f87aa10fa21cc3d5087112de1eb84b68b4f16342d345a38b1a168a2d2c58d0b494c2e10b930aa5ff081497f52f7877e4bda918c59724614b4e10a92d2a567166495952cf877e4b3a962c0b125894a2630f9288a63b080c94d5307905a491a957c64d255d4a8e06792a287cf1bbc1f352798bda49e2477c20b11dd48ee10c923aa4870ee4921483d87a620f214bc3c3052d120e2cd848284bf085c12f4263842e098a130c21704c115362cb854c88970f7422552038432480a186c3c106190c461e0831086270f041894377877e0dda1b8c3bf06e10dbe1df836e8473085411c4235842a08d211dc2150475099610b8264857b086415e42c184320b02261c3df098508ce10a8232881f0f6c20744ff8b3213fa27ec59909f913ee2cc84fa86170f04185430f87820c3a162c21905890afe10c82be858708641614267842e099a208c3db082110361ed840c88130f6c204440b87b6102a27bc59909ed13e62cc84f88b5b16542d645558b2e15522a8c5970aa1153e2cb854e8aa7165c2a9530187b64c1a96dc34326014afe10b92be8bb7176c96d52398b3248e2425c219109549461e092508ceb085433a531b8bee1c8298cc159262f24a4435c96b10d54c5690382390c2a10ca11bc61f046d21fe43f81d6a627172c39048b792d622da988c701261f49c4986c8e112c14c2e146808d04c514be107852f02f14c26027805b08654c1e02d861f08214c1606780cb00514c0e2e6801f24d94c061e0873702860c3a97fc58d105a169a97ec1f706fe05fc0d252fb8326030c0f852f983f224c40d2887b91ae21ea0d1c1a504f6068a96fc20525bd4bde3ca8370a5eb096c1b845ab8b1a16aa979c6150c794bc634986910bb94bbe1e08143061525a64b58968a5db0cf4193833917194bae19e833913914ba630a8638a5cf013c01c806ea5cb0a2c1304d0785261aec14e4c798ff6200c3ed4b979a0e2e5a60bcc79184e305c1be8bf6a5c72ed40328b34a5c32ab419b89dea5bf163441685a71a47494c1e54c799a46321c1bf8c78a5bb00f403c52db8b9a007c11c4373877e0dca96cc64700fa16f412989391133232444c4d07866e0c946834b97972e0c7c5d352d7802e007c03752d5a5a24b4e0278238a5a3187430c88169a470e241ca8d22a59f1e541b9494190622502966c20d02f14b2e01c817100e94b2610a86150469487e359889fa43e227a963c0b905114b1610483a50b124b021bac3bf06e94b0e1df879506e94b060c481c4a57f198404a8264a57b206c37b87bca5771a7c34d85dca5731394287525980fa09528fec27324b132ae8fe8432968332ac625809b168147fe28385051b09336690d8850999347fc95c8cd919860cec6644cd986420ca466c52b9a3fe2e245bb832316f54ade40187f90efd4ad640e87bca567051427d52b180660fa2957c08304a90fa62f583e8a4b317ac32383d100fa00cc92c48e192462382956c1d903c205e2955c5fb0faa1c82954c5c90b961e82903c61f240d4a9e2fa861524e94a964048805100608bc18981e9052d4a8e404880504620a5a950c68b077a02e4143529f8d1619ac358529d90420f2294dc58d105216a294cc5e9005a489a94bc5e90f6a19ca94ac5ed0c8e01f493c82532527486c4435291a4ea20bc40b528f87b6166c2cc8410a51b1d7c3b88816a38f020c12948a992e222a22efc5f10bda471a1f3c11709850bde1dd82f680cf00bc1f380670bbe236a923c3b7248d4a2e01783e6846f085402d8293046d4a2617d9206a50f16649068029030a07c2942c981113d)) (q (ReplayFast.packedGroup 6 0x1d0ca2e83bf0786374c01693eb1caa092473d876b1d0a17c436a870112c6223c112829d0d8239fc13b8e5d02460ea2a33c52d0ef5519672c8247048a39ec6e983c301f21b241515463a8ba0f046738349064e3962a30c8010782203c3bc877728bf05cc1a3545da8b639541df83c105920b3c1668e591d0a39741a3834902461c441d6545b877e0f049f5545984920b3c73d876b1d09515e1e083c3009e08caa2ac39312d50ee61dc87871265514e45988caa6df08049b746e98dda1ba23dfc7870f7d5146385871925754f5e31193d708654e9606093a4a89f02c410481c4a89b04e4a25c825289307fca23c15910d624a42d55445832a1e7c2a85443905e1c443bd53e5903e4f92a20c57d287f20dc105534ba6960f32a1ec51727a150ee0bf878706b150e639f8312a86f207c2ac85a88417082c2d653b584064ed2a1ac2030b5550ce397813d05f14e561d0824f272950c62af81a68fef1aac4a887f6a5db4bb43e042b5828e00a415a830ea85f1a2435852458112085c922534183f206042ad93410b4d50b619481370e560be2a15d42b22ee1d348f5542b8e921d3c8bd51ff976247fc6b95429a84e32b42ad8bf8a84f15642af8bf0a66318a499854258d1224caa11c14f09fd4c5e0ff931696bb15645ae542183fe0572a0fd41d1aee14245d6541d8a0614145da541b8e521d4a088c115022207c25efcbdf0a062f2aa0cc4b909ed505e0e292c1030e0992a0ac42f0c7d504e41281ff0a124c5aa08c55d087d503e0fe839310420cb41e4540d877e06240f8540b83120dd2a04c18b088a154aa03cbdf0ab22f429efc13d27bd501616393eb223d22fe1ad88bf11994ebe04493498cae098a44ec3a5275d226e102934884fb093c1be827d1136227494288d1050e1fa41e5464183124b3a31fc63f0b7e1902a01c0bb03ea4e669cc920f01bd500608d8127005121f643e80dea7ff00dc05a53fd897213ea963c58d0a0a04e496385aaa7e74fcc0c782bca7e7212c9f982bea7f7197c13253f983e606929fbc1f927314fd63c287be90eb21d40d553d5a7aa06929f9c6ed0aa14fc601c807091fb23f449553ef8272075a9f6c2a906b14fae08582bca7d3053c27e53e7828a13f29f2c5a725da1ef297ac81f25e94f8e97685a8a7bb4f7425c88030aa14f861ef83dd0a9d4f7e39782f6a7bb12e42a784fb088e48329edc4470326154a434c01b0261068643481a0a7b320740fa866b2517026c94553d780be0382991c0e1264606929eac879118925f64be81a48497092c35953d3807a02d292ac14524a94f4625c9238a79f02849e6c85711c54f2e41f88daa6f74dec1e653c980724a7c01453c782de00e49e2d29f00dd4f0e97685a6a1573fec11f90aaa783233c1e653bf9ffe08fc85753bd90e6069a9ddc917124d21260818848a7730f2c0d393b790f2234a9dac0bb01bd4ece9c29270a76308b415c8028a50f02bc943539382fe4e4a44fc89f0d6106160c2818700514e4e1c6939290fb217c43e53af83124b0a9d6d24b24e14eae26f846aa7531fec40187e0a74f1ce440b53a58d1e11e2374c6e9102d4e8e3478286a743234c49685aaa73f1e741ba456b8f2615ac3f0535b87324d6a9cec0b901bd4e6e4058296a733157c40f85a8a4bb24ac4a8885f124a4a1405c868b24ba25dc12180e0a72f0e649bb539582fe4e4e3c3835aa723195c130538f90424e361e5938b8f7e4e264a488cc921724d448584f0a5c308149705339a6721ac29c3c66508d54c5e2d5931702b94db6345882b26d94e1644788e2a707483c2d55381a50a21629bfc20f0b594df61e4937ba66e05729bcc14706214dde0fb855f25c14dd63cf855482fb05f40d2537382860c3a9b8c0b926df0f2c9a580dea6db4d3c9b5d33b0d6121d643a936990d605624bec87310fd21ee43d897ca6cf060c3c6835aa6cb40f413c90fea6c71c2c3ed536182860c4297ad2f50b514d7e30a926ca6bb05dc03b535b90420f2a9acc18b0aa54d5e3448478a6ab187c207535381761a2407082490d654d462f68279268f49e41828672a68707e49a15335a68e11e24c4c78713121a2c127894b250a22f499a82868d6b06543cf85528d5f1ad43f486aea69f07dc9a6c82b0795339e6738499054a126c673534b90c2234a9a4c82d07954d1e21a846aa68b1a0c38c87daa6874c749a0d283034d4b8641692e0a67f217c070463d8bee18f299ec9510d654cce4169332a67723544ab486990e621a299cd32d0b554cde43788d2a66b07441ad5333866e235a998c6890d654cbe2d4932d925a2552995c0f900ed4ca629385ac85131a3c14453278c2a4b4a992c0e110c7218c359532390be21da990c90711bd4c7e3c28546a62b02ec42652fb8d4a0a9297ac7bf25db252449352eba63a483c07052e1a5c20f2a972c3c925c3234c49685a8a5ab226444152c7909a2492953c0650136038a94fc04b009a07c2424c84911014a762fa8638a52b075c49b528b81be1ac4431c86312ad49a601b80b524cb006403752578bde4c4292ac40309f9493605d80e0918f231c4985229822e1bbc16152098bde495a084c03d021147d601e9268a3db0f4493251c7842a4c525cbc21525a9019e1e880669313207494f40f58bd203d24c3c3b724a9261610c91f49307165c97d498187864bd24a0c791128125fe97592e092f3) (q (ReplayFast.packedGroup 6 0x38146fb922b0c8a32e2233c46703d6070ca2b82491c1d119e22e8266850b099c0e1828508ce3594135827908ba3a926b2c1c3050a387c136845d1c8d119e22f82678386386c1338e0908ce070c142826b1cfd099e0f582491c3621240f585e703860efc1e083c31c8208946b282c7059a08cc11a945708ce37a400c85c91bda099c9388dd711c62374323807d10ae4984a384e41909207ac2f3888d11c249c494c81c29c37070c70d8e092531386e0f582491c3621240f585e703860efc7208225058e0b34a2b948b1bd139060f585e7276535960f585e71aca070c1128eab1d09386e0e1945703860a147048dd704da11947074e09849207aa424c1c328ae00b401880351bda117c6e64467a8ae37320f5c1c328ae35940f5846708ca3e5a233cd650386119c1368e7a88cf359470481eb08ce212478f895f11ba4984a4a83c30cde1a9414e484988be07aa233cd6528da17b42338f9683d735940f58f971c36359472088491aca070c1358e7b850a3a8270dcd6508ba51b2424cd6503d63e5c704802d038621241128245058e519476082cf059a3bfc7ce48499aca2234470895f08ba3c7a0f5cd651c82382401685ed04f252540f58f5700fe2124443888d1112487442a88e124c210fc05286730aba3e2c22d92711e3d21266b294950bda070c70d8f3d008a00b41e983c1078649e411a94650c063b041678f9d09a23dac36f884883d735947208e7b1d4211346b28f1f0386382401682790bda525490f94651d820f041228ee124f20b1c1a38e1b1e7a07ac407946102e613f42198f7d09a23dac8fe84e50552342a90fc07d110e2234444921b10aa498412980a10cde19cc345881d243e25daa4ac6470c8a3a8473d8f56a92733fc1948d40a91f1da431b548d91ca521e46c9270a90b193496a92aea8eb49249385473a4360952142c3bf07820f0c130828504bd51b62f385f31e3d51ae08582c4a8c703bc01c8171085a01c2a08c7170ef13aae1638eab28220b3416494571dfe3e741248e149dff0efc1e094631dfe3b843ea9475068d518e1df824928c637a2a08d4111d820924a2b8dda9d570b1ca0886f3059e0b4c755946187825182a32c3bf07820f0c119801b058a172c11a5411877e0f041e1823b857e0af42e5801b04754d1e03e80a0a533515c6f64e85a8ae383a73fd4571bad39ee1df83c31cef198404a82669acb35940e14e738a123682737c3ff096a39a648388ea9cc314146db4b458a0e142459e4b3f967e2c442828b449cbb164c06081d69cb31b7c4424e1b87820f0c30f805b047535961e083c325910a8e31a8776850b172400c823a83870a1473081c31cee359470d80310546221c4468889243a2154930845d089a39fc73485ed290e09e49158cb980fe504405242a39aca386c1428e6119720b1c93c946a850b00d42f9828519720b1c93888e311be223c49e8225291a397417282eb1cb23a1419c82a29cab4edc0d241c3838632e416384db1cc239462f98dc09ba7179c6e0c03519fb4ecc1124cbb8c120fe25d4c051081d229e041864d087d0bce03f80a483870efca4682f31cba3944136826b1cfe386c3ec81c3075d1ec61c68c6e850b0a1473d824928ca374a3d5c0f900e10a8e151870085e751fc684947285471b5472a83bf07821b3436982c5022e39ba142c2f31cfe32e414282eb1d0a17c43d887ab1c3609e415147b199720bac74283bf0f461ecc1d781c11ced1eae1798e7f19720a1416f8e5505d63a1436a85f105ca396416383bf10020f0440781bd28fe0ebc72887a304da319419386fd190e258c3bd888f09ae089401a8e6085e70f0c360829c850b32e416383bf07823974a4682851caa0b6c171810b1cb23a1416285f10d9a0bcc4538225111624f43d587b10e01229e01880351c36119c73047b18f6e39dc3a684d51ce51eae1df83c102160b143668cb905c63a142f882c70e050bce1428e55077e0f0408582c50d9a32e41718e850be20b6c72e82c71cfe1ed417983b5908e222a179ce7f1d0a397494c8ba91ba50a8ea438cb9058e4d1a142ce5d291a32e41638dc1077e0ed41e083c328da39fc2f6948f1c3600c493c88871112486c93094870ce6521433792970f561ec472886a51d0a0a8c17480d71cb2229c67e8cbb05e60a12a43c647290e3942a47ce5d291a523aa36d46d1cb95246a4180a0a8db52341df8c6f1a1251b2a46c27704d25232453ccb9058e17b493c9487111a222442a9261014e0e3433942858d160a144538938a91f0efc637946d28ff0efc1e1947ea91b39fc6848e509acb0f0c079829a9a130efc1e193909753397472c8e85101220041e0880f1cfe1f743da8d09064a0c9c5d48d6502e21deaa45c1bd0751522603e80a4a90f0efc1e186430c8a099c04a8e68a90b0d543239258a907214c444548197fa2fec1c08c06a8ff022412f547d808a0ffaa3dc03507c951e6309840ea8ef1b7c08184b4a8eb048c1d6545b970a2e0c2ac8b8a997332e4a2d8e54a8bb0894a2cc701198324f44454cb9878232e41648e59068e0d240b794591ba532e61e083c328ba32e41df8cc118a6093c728826104be195c04494739cfe09e470d5471877e19cc05287a328df06641d6546d86aa3942a30d461069151ae22e8e7ea8d31b54380545da8ba51961e180f90535518e3ea83aaa8bb0f04a32834728c6) (ReplayFast.packedGroup 6 0x77c0f385970fbe1f845bf81c508b23d6c2688f6f0e22136429c8f81179a2e2e2818bd096ff1fdc40387ff0fbe1aac0d181ed0b3220342cd84d91f021c442688f6f09ca3d049808b5902160c4c1a64b598b3616649808b519cfa04c401c823f1c192d2e008844a8fef1aac40387ff05ca1d1e38e87de8d573e3c40387ff101a165c77186ab0ef22e2c3ef8b7f074e30fc3a38bd10ab62d6a3a3cf8f1dc61ffc40686ab0ef22e2c40387db16fe1f7c1d38c3f07463e846e58597104a1d1c3fb833917411fde332858b0b36156c5a88b4b0f1a1a043fb8b58987f16545c4cbd706722e8a5bfc6ab100e1ffc5c587df0fb620343bc8fa11dc63e3c6e5859505a62e243a38b85104a19942c585970b362e0c5bf855b16920e943408b79170e1e343fbc6890fed2e2e3ff880d0d561de47d08f8f0b2a165c61f8c43280e2e2c2ac86f717052e2e77183331715310e5ec8b850dee2f5a61fcf8f0b2a165c60fc12d16a91aae7c785950b2e1aac59e8c1f0e3a2d565aa8c3f179a157c5e94c3f8ab615745ec4c1f8d5604b459ecf8f034616542cb8b85170615645c587111712140c594c4d91f011aae77181a303da1664406859b05923b1426c91fb1f02134418893011ede13947a041a38b2a16642cb86ab1dc6068c5e18bc516523e3c2ad855916a62f2c60f87110e3a2cf45e44c1f900e1ffc2cc880d0ef21f7c5e483a7167b2e041978b9e965313542cc81a30d563b8c3ff880d1f021dfc5e4874d09ba3e820d1c12303452b5e0f681df0a5601b40bc41a395ae118456b845b1e4630fc722803307a2160c2ab85950b32166c7cd92b111c6237c42b8911089e3d6c03f8b29167a068c6d68da90cd6028406b84a90a5614347c041a38c8a0f4495888d9243a01fc21f81811d56238c42b80330b3207e460f8db126aa50dc49388730345307e03f8689248d2cf662380a50cd6310a594c0330b321a94250935504f62cf49708c1f01362ca2678c0c127452cf62ca85991882026c59e4c3f88c62b5e3558f8f1dc616642cb8123025252a456b8c3f05a63e843888cf10ab60ccc6d24cf18666311261fc5990b2e33c42ad8c0095af30fc2cc859715ad52a60948ee30b2a166467994a909b20b4c7d054a98ffe16542cc880d0efe0ccc6d5441f883e5182923cc991052027c5d6c1f9128b32042d446ab8d562eb42cc8597248e2514230868102463e3c61f8ad79b4e156c6234945a48e1aac3528bad1f3652a47c7894508be114c7918f5b0bd6191401a83e911ba49843368123187d25167c787ff1f361a9440385990b2e39140918279187e19c44a288e12956156c56b8da725621f6c26f8f22a95716645f74c3f8b32165c2ac855f187d52a6227845b08c63d6c7918e45006609e49aa5247a48e1aac3528bad0b2a166459e94ab1f3652a4227845b08c616147ad8f231c8a3104019809b26a952a65d692470b2a166459e94ab1f1e52a404c94ad02463102a56c59b0b2a16646c880bb0b2e368418a88070ffe07d42ae80df1b5a217c3f088d106f20f146a654a98b2a1664a5454ab8b2a166423294a999423914091809b1881529e286932d921e236a923c4a10d55368e41586890402328e99e83cc993320a498e8c81a65a1aca420c85310811aae18a85950b32166c3558ca31942326441486890d66255c46a930719011aae5d686ab1f3609e47228c3981e60a92355c3150b2a16642cb866508ca11847c786ab06f230e46d48da30ab6048c6214c398b2a1664357895711aa30e46a68d4b90560f1a61cc5990b2e4c1c6a5855b0246307a355cf8f1c8a16542cc81df03ce166c78081c5033e310461c8c1f188620b4923868926761aaa5d6c3150b2a16642cd8bb9178a2eb45e3868910521acc4ab88d5260e2e7a5d6c59909322eb299ed33d11a15296102882d0f0a15641c9945529474e243de54a19c8a091c7138241049238746e8949f809e527601c816f293703e40375499806a4c42a4bc10d0985525631586a50d09522e2838cf2a8e30f7c1f3546d81f24b9aa32ce2f26023872a30c05108151f0640f87c08b0320cc2c0820aa84701b415253b98f3e06541ba53b38b5e49c2912c5ef12b2258445488e1244a49c29c6c8210f0a4e329aac6451baf17ac6eb529980b64d525aec3a3259d2d565aa8b5d16ad3ebe41a877e8b7720c42dd4b45968a2cfa7cec6151d413e5e145926c83d701fc0f54f8b84d63f4a7bec61308193dae2e882649eaf12d400483fe9e7b0b5413a82249e3f1e4c2a64eff85164d22770c7490c553b0603f80a09d5701fc322843c9d4b191c13992589d430bec11c4e8585f60b0238dc8030ff61c6c3ee4e7f8e82508a73dc07d04d609549498e47806a0892720c031005a3eba70ac103059a0abc70a82249c3f4c849384e1b92de1d4a70ac8a9110d383e0fb93b89c13040c36f84b69c0b0e0462b496f91aa25ba699cd331a6a156c60c4df783fa0f326f6c96f11aa0f326f4c827079937861cc8c7a9bb7191c3374dd7a4e2498c3374dcda4e2359699084b49973164425a4849838608f411f8de088cf1b2431b42858026006c3d542678c8e03d20f5c539087d070e13381eb03860924a2b94651bb5099e133845f0386515c233828504ce21240f585e70492373465c8225059e137c70a4cb9911249844468855110e4874133845b089a0a1442481eb0bce)))) (q (q (ReplayFast.packedGroup 6 0x1b4c7048ec50962237c49e81a30b2a165c23987030e021edc78082df19f20cf4a2644738a0217bc93888d912021b4c25b81010016068c258813911be238c42b8dcb0b2a162c2cb859b05a611cc3d687b70dee3c0425685291b6e36640ff855f02b2312c43381bd109a391405d809e895b068c2ca8597289235ea239c501123a24f42f78561289a1bea0d1cb131eb61fdc3228ba11e46068c7c784731ede14e45e984ad1f421b4c25b800b000a10fc61fd24b07d112b62398f6f03463e3c5898f5b0a722e8479187f717a6382476282e309592f4e3228905120e23cc46f843f00060fa2256cba11e46068c7c784731ede2c4c7ad85390fee17ac322803507d2236446e921d1202498421f8e0901063b1475186e502160b0c1ae8f010f7209dc33944738b32165c1ef83e71d8a068c7c787f717423c8c2f58473023613442618fa10d9a1ecc94088df127a0b3c38141a396263d6c0d1807f08c639120d1cb131eb61fdc3228ba11e4630fc46c921d087e17ac1ea847303461ffc40681290996135426e8f6f1f021ddc7d084af095a13945e98f41005e22147068603188701449474c3f8fee2e847918bdf8bd64a025d0c4d7099e3dbc26f8fa10fee19945898f5b0346201c3ff8595101a165c7c0877709b63e3c3ed85390f6636ec2818db896b716642cd8bde8fef2d6c3fb8e44908f211c46f4b5b9f362d6c5d08c1f89a23dba5d0c47309ba048c26f8f2300662c4c7ad8f8f034607b42cc880d0b3614e409484d91f0213947a0930107ca23644808e091d8a47ec372831106864aac5d0819f1e012f7e028841708152d6e7cd8b5b17bb11847c74bd38b3616640d184e51e824c0473e89010da62c4c7ad83d508e612dc41d804100864a3c706860302de221477184370e9a0b4c6774b5b9f362f745e985571f4211cc22e8f230bde49c4471888f16b6089416984e102e63b8a5eec03308ba3c8a5e9cfa108e616642cb845d1e4617bc93888df127a2f4c7b783df07ce3b1409481230daa09d41678f010e061e8c1d94bd396263d6c2ab84730b2e12ac29c812909c205cc295852d1dc635fc1998ce097830fac6bd4ba18b2a165c624850318952e2e06b829a96b716642cb83df07ce3b142678f23006617bc1678cfc962716642cb859b16fe3a8c5ad8f6f099e043426584d11e46130c7c78fa10ba217bc225808b1c8a00cc93888dd24c22c4c133c27304cd2e0e2e884c296b72d6c2298e4496b711cc2288b5b1e023e6c13c88070ffe04a40918b8309ba3e3c3f087b9033e2fe25c1cf011f36201c3ff8fa10fba0b543da8c6296b711cc0918b7f16b63a8a5bfc5970b362dce04a866108952d6e2288f9b0d560f5c32382790bda4ac48fe88e311ba0d4c447926124f219cc16387a307592d6637282c2962711447cd46ab889a3c8a239c6ab08e6278626a8f80908311c423792948a93006405a44738d56136c35585850a022c4c2ab81a31b961ffc2c5880d1e4627847d088410eee17bc3c280bf16b2207c2818b5b13be4a040c081f911be24f45b98701073e132c7b784e909ce06944388915109a24cc239854896e716642cb84ad0daa3dbc1f38ec496b33c8c4f08fa10bde203428087ff0eee1aac2c28b130f4616546218b5717ae1d349408ee311c6223c59ec2c705ca3c041d08e4693c3137435540bf8b2a166c4f040bd817a02fc41d4b138d561ffc2ca8599101a160c26a84dd17b23e043bb8bde93c32ef42818bbe908316542cb8bcd03461ffc4068f810eee2e2a3fbc4651f351aae35587f71f1e16545ec859717a6166c5e088410346372c2c584d909a23e047b784e909ce16842cf853d0a762edc24c849b17ba2c4c34480bb25291aae7c789e110821aac5ac8f01073a0ba459e4b599f1e16542cb87f716aa2d647cd81bd04f239125acc7f7108217ec5ac8e4504d63a8c32b8b6b8d861a125accf8f0b2a165c3fb81bd16a921067c785950b2e1fdc5aa8fa116b22d245bf81bd1c8a0b3c762884104d63a8c1ae83aa90833e3c42089e18b2a27842ac8b6c93c3165c5b548419f1e16542cb87f716aa2dfc0de8e4516b22d247d081990346166c5e989e11782047416780311d8a22fc7b784af0a723d6c5b982c30b961744225807b003202549478ea31e8209aca4483f710812dce7c787f716b22d247d082cf1d8a16542cb8b5516fe06f4722835d16e609ac7514b7f9f1e1fdc5ac8b491f420b547804b599f1e16542cb87f7183d2d262ca859728b522fe2cc859728e11fde5bf87f71f1e068c2cb859b117e2d243ea84d909a2137c7cd8f811ede3c8c2f684e5006a49c47a088d916b224045bcc0210036042c9478ec50b92382422585391eb52d263fb88bf1f1e201c3ff85971f421f6c5a48e45007a11640988f5b021a042c7b78ec50a720b3c5c14b498fee2dfc45f8f8f0b2a2d245bc855b170a086c5b64b798b2e2e0c10d8b6a96932d245a382cf04d63b14751835d075122fe61f8ec516fe06f472283a506f21fdc3558315117e0b3c5d08fa0917f16542cb8b8517062de45bd8b5f03061e34416820504d622fc1e44ba1837a39140d185950faa3e6c13c8b6d0e2213645d08b70987f2dfc0de8e45074a1fdc3d187ff101a042c16186cd0dca3e842f88031187e1d0c3bb86fb12c2238493884d71e4530fe1a886aa9743140c7c04b7f9f1e068c40387ff0b2a) (ReplayFast.packedGroup 6 0x2de42ca859b17421a945eec0f909512e864be862a96a303fc59e84ab09c2011c5a88b798492381a5a8c5950b3205c45a5c42d0a692cf60238f950ffe203426784d71ed21ddc7bd87490b32166c59e84e51e764c045ad8e790486381a59ec59907d635da594c97d00020014019802b1e3a381c26784d716b63da47bd8f3b0da61394737497d8b32166c3058609121339e49808f3a91f3195c342464f88f2232432748458bce00c411246ab8a5212a20d1c5391c1103fe26f86ab008e137c26884d90346211403e80ff1ef63da47aa8f1d07ae19342f2803324e22364471921b120225f44f08ebf02061b7c25a800d110a13940208603251e3cea07fc04709be134426c81a3108a01f40f388070ffe203407f8f4d1ea23c3c2f2803324e22364471890111f216e45948eb70dca0b8c4f0837525561dfc18a824112112ca62688f4d07ae13647a885990b36040c25a800d09ca0104797840b260239b4021841d1bf523e6480921b07ae01f44be89e11d6e040c36f84b5001a221427280410c064a3c79740ff8c9a03fc78a853903d623e447a8899120e3824759897d13c103fe326807d0bca00cc93888d911c6486c42b897d04d603fc05287d505d651ba4f0c6e502160b8c161497d86a609ac92c48458b32166c7488e971d323a6c74f85e5006614e493888d9243a24040f585b90962139474993010482394a0d1c4df0132068c23546ab813211aa0d1c6570bf6011c35584df09a213640d1809903be079c2cb81c5108a3c547878f1d1dde14e40cf8bf0908b00c42f3927101ff00c42f388d911c648744808857111e391c1238241049225f403f80a50142035c4228efd1dee14e407f497d9dea0b3448440ff8de6382407f89099cda3b5475b845985f647ea07fce0900fe10ec052843f014216e406b81f5017612dc07f810108b221160cf8e071dbe39e40b792e688b3162c6e282d7115e21fa0d1c0310bce16642cd8275108a3bbc77e8ef91dee3bd429c927111b2487448081eb0b7212c42728ef32602090472f404783461164722804704ea09ac13c8f011d463e6c422c6570bf61aae3ea8b6a834721143558f2308b2391401980470346054c2f989090332134426e8f6f1f1e067c9388f0111b2238c1758901111e38247238ec5066247ec0858ee305f62d42484c8450d563c8c22c8e450066011c0d184d109ba13647b78f8f1f020f9446c88e311be240442b891d014a158c0058505096522462f98e46908b011c4488845008e14e460f48459eb6011c422889189ba3e3a422c4591c8a2dfc751807d0d563c8c01983e511c6215c4228f9b0bd609cc32380a50aba47b2422c4591c8a2dfc751807d0d563c8c01980470346054c2cb859b0caa09ac22580a5002200840cc819f02620bac780456784e611cea4493cd07d111660238b2908b2118c7c74459808e068c0a985970b36211446c890108e61164268803d1ede13944848f4116f204c222cc1a308e6141442288df123a06642b18567008e13440de8f6f1e0214e43dc8f5b08b23e6a239c84511b2240490e80470346054c268803d1ede11cc4848131037a224422c8f5b0a7212cc258800b0b7210fa484c0470346054c0f6880d05c60ba438b8ee3061e25ca239c04709a23dbc07e810b08e522467cd8557100e1ffc2cc8f010fc21ee413b8ca6908b1aaca3d8f228fef03bc03746ab89be011a29ec0490c1a0ff2239cec50dbe12d2115c5091b25011e1158f5b008e1aaa115c0471e4608ac7c784d708e513c6483884488e71fdc29c84cf1edd08ae02384db1e45011e01a8fa113c21b4c23985ef24e2237c49e88e3111e215c0d185950b3225f4023870317423e3c26a8f810e9a141c2848ee319e6161459e8c40808f25f47d089e10da612ac23985ef24e2237c48e88d91202224447283e107a2068c0a98dcb100e1ffc2ca85990b16165c2cd82c7066a1bdc5ee8f8f0a7214f47ad8b7f1d4608ac2b3819903e613842808047096a36b407e87db0cf62d2c098404782721ca4257815910ce242442684f10102011c41d422b83461424a2685990346142441281ff1b96162c2cd84b5001203fc0ac886710de21344b687550e4e1cac1ff8f41260239f4140822a97bb3e8437b81a30b2a166426a8f810a0e14242c18dac92fb3e844f086d308e617bc93888df127a238c42b88d912020f440d18dcb0ffe16542c5880d0b361bec3808ba11f1e2f747cd87b51e02070426a8f810eee312c07e84b5027214146ce8c4f017a07cc0c0897c98970b4c77182c70346054c09880391c1a0b3c762823f069a0bec73e4ba18b2e166c29c855d0f663d6c7cd8b7f08b219542258ea31c8a01ec13580a493c311cc7d085ef24e2237c49e85990b2e3dbc1ef83e71d8a1b5426384cb1f022784589c2cf0e0127867c78fa10daa068c2838509059e16542cc870319e615740968c4088e711cc7b784c70fef068c3ff85950b3220342cb8f810eee1fdc7308da48fef16542cc85970a0e39ca239cfa10bde49c446f893d11b224040d186d31c1212c476284731f1e2c4c3fb86fb0a0e2782589cfa103461ffc40683150ef22c4c28289e0962716542cb8db709aa1d347c047f79f1e3e840d187ff0b2a20342cb8ee305b612b467c84d50dee1ddc6db44ad827207fc282881f2632169a239cfa10956155c1f084e10a0217bc93888d91202)) (q (ReplayFast.packedGroup 6 0xd567af835511b2011c26d8f270bca49c21aac03906aa01fc1ea84cb1ee6242c440801b009e20ec0818ec70f5a05bc2c281308f5b07b4406831123f61eb2485c0411103011ca4e8ee70072132c7b9888102a605c47c2874f01f201cc213841d1e4e3d142f2927111ef237c48892b8910300e4a4d435580fe0f542658f73008e0b1c1aa82db1d8e00c44228103110e20ec0208881293a384a440c5990b36011402184f19e8a4c047414355858e132c7b9804703da2034773888105d60b8c782830f1d8e179c018884502061b7c70a888710760d5445480411d4e0ab417884f11d05220677382c709963dcc0238fa50bc61b4c3a594591089193e2cf80bd04f2193c13a8f048c9f132c01881c109ba136c7b98fa50da60de40238f270bce09ac753927111be24f444082e50c9d22067d287ad0f160ea43d1835d0e060b3c76347ad9dce011c3ff880d1f4a1de43a582d319cd1e9e1dd872b12651e2e17283b28d1b135477c464f83da2034123824104923a347658e5b1bca0b7c027828b061e08ca2cfc4610179107e32b82648277193444240ff986a156c6c240bd81fe2ca405e841f0b3e135c26780470ffe20343bb83e70b1637247c48f650d1a04ea2cfcb2901fe02f420f84cf008e135c32785e30e923d9436980470f162f34305859e8f1718242cfc59f0d1b191422e8f848c9f16542cb8f891eee14e45e085990b2e140c1f58d708b4316843a587491db916867c4874f1dd5107e0238f630c9e16843a4841e8c9f1ffc40684d70eed16861f3841f89ae3d421f3c3eb017f16542cc85971afe36146bb941d0ab6048c61a40bd965203fc02380bf098e0f9c1e885e5006602f420f8f4d1ec61b4c93888d9110a16642cd860b0c1239b49808f2e883f011c2f285a10492107a2d0c033275a07aa20fc4c71bfe05c4216932a817b2ca407f80bf07ce00cc02385e507a2131c05e927111b2238c46f8857127a24741248dff083e3ccc2d08049110239c22d0c4c7083e3ccc4728f4d00fe3ddc2dc883b127603f421b87ac817b011c3d380bd095f09246fd40bd81fe1e9c7b18b29017e0f9c01980470bca49c446c890111ca16e41e880990b421e2c20f8f2f11ee2c4c257890b017a01f4346846b0cca193a589c5b90b6a3d5a485c4af07ee20ea47bc41f1e5e14f47368881885a05c43ff85950b32203429a8c4f0ef1107e2cc859b083d168601985e524e2237c48e893d11c6215c46c89010b2e166c25b800b01fa16842168d688f4f03fc05f80470ffe16542cc880d0f4e092470c8171085a14d43bc8c4f04823a223d3c5b901fe2ca405f83e70066011c2f2927111b2240429c84b7096203f490e807f0876068c32688df123a24f447188570c8614043d688810df61edc47b82491bbe37ac6ec87a706ba004413248f78ffe20342cb81730a561de46bf48818e9622040b982491bc922063a587430a0216542cc85970a6a126444086291b6922062cb944d0c522f3a3d6c07f0b4314042ca859900be00e40b885a10f4f1bec38087ad058e04c40cc809f0ac6181e05d82030c0b4e0c07045a18e862d2a1f3c0470b2a16647878f2b07ce1d0c3a58ecd02e614d4216853e8b3f0f540f588f7110115062cc859b0c16182473293011e1514fe02382491be10f9e79584c71e2a011c2f18dc70a02162c1f38eb30276193474882410492091c7328df11d9a013c17d84f1851608ca09dc5390da6178c1ea81eb11ea23dc49e890711021bec25884b70c0a181c30487a70f5a04ec48543e78da6068c480854084870f540d1810309e102fe59480ff008e1ffc406877716823c3c12180bf0482399205fcf2b1e321d242f183d50b32165c2cd93011e16182429f85391e2a0f7c1f38bf11d6602fc36688850a832564589453f83da16542cc880d0b2e36946db8aef09c214141f38bf117a2172c0b7830f25a5090e0238f2b1e321d246e3880d0ffe1ddc2ca85990b16165c2cd8df1048639949808f0b086635b46c28d7f1aee11c423785a10b3e150429f84ed09d64a525a0c80d01fe1ffc3bb8b29008e2e845a0874b0e923b7412080470b32166c73a9301189639d462782491c052d0601985e524e2236c41f8c1f16812f362cc859b1cea4c0479b4ba1808e2e84305860916f12e860238f890066179493888d9243a3d8c5d088db107e23941e8880d0ffe1ddc5a0874f1dd613845f885cb187a0fcc4428bcd1d12312c6278cef84923862627c03902de013c03a4c4ba93e10ca5e6c3f30b2a165c41e853d0a06141c21b8bcd1af605bc2194c3d808e16642cd8b791e92102420e82431c31307e2f285b70c1618245bc84e1006616642cb859b07be0f9c93888df127a1c0460f9301059e3ad260fc2cf1cad2de62cc859b1d124c047a44b41806617941e885950b32165c5bc8f631f1249c446c921d1742221405f8da51b6e35fc2828bd10936048c5a040bf8b2a16642cd84371b3a364c2ad8505187a048c05f4bf18b32165ca4b4ba18b32165c2dc86cd03d6525c7bb4b798066179493888df127a2cf42704b5182160b0a59ec5e50b32165c1ef83e7021a130c36685d10b861bec38087a30f660b3ca4a8ec6965303fc02385990b2e3e542f18b29167a3c745a88f6907be0f9c2638ebf1ef61b543a482cf26212d4607f80471f2a2ca459e8f1d0bc649c446d883f095613845a887430a52) (q (ReplayFast.packedGroup 6 0x389610194369c4707e40d34dcd904a506a6bbcf6316fe3aa205fc5950b2e35ec617855f1b01022e26f84d90c120f4c1f386231c46179405e8c3d09a235dc05f8e3b1f0a3d9475d80350dbe022c44294868117190c322808b1ea102fe6bb862309a202f471185e50c1202fc7128e370dbe040c27280351b9902fe6bb862309a213643048c3d1c46179446d83d307e60f9c05f843308a600d493888d9183e091c76b8ed51d5a3b9c3228e58817f188c05e860911b602fc6278e469acb139436f81031ac912d648084b49c8f179401a927111b224041248dff1bbe391627294769c6716542cd80f3095135de31180bd11b647ec17d8d77048e389a6bbc60909b2388c3118c3d11b647ec17d84d11aee17941f38453048e3b5c7738ed5006a1394322927111b2239490e83ff000e10fc29c84dd1dbd02fe40686230ffe1dfc05f8d77848e3b7205fc5990b2e02fc3a78ed71c4e139422984631ae23b5429c8ede817f16646bb84e51c6e02fc2318f688fe3151c3f8884c9c47136478c860911b60fcc31180bd1c5a134478a84e509ba3c747198e23086538ce2cc85971ae214e42298f0e9c472f440b782471d9938760de92dc99fb09ac4a94cfb8bf6310e32b8b4896f320949a04b1385ce0d4246dc8db1cea188c05e8e1d098e39c42f3860907a60f9c5898e890da6135c732803524e223644428b79187a3a0a589c8db09b239d246dc62311b6399405e845f1c39236e46d86090a020f9c3ff880d0c46179401a80bd1c3a2c4c73884cb09a239e43bb8c43017d2c4e1e9859909ca2adc55c927111b223944808b1307fe221402080450da61b7c6ea8e891cae0b8c67e4b3d8e2e338a46dc50107d639942f28cfb006a49c446f88db127a20fc59e4e158042004c05a4b3d87ce132c2688e791d12310c59e4cfb87d639942f2860907ce39c42728cfb1206241c47388df07fe3666000927099f739c43118cfb0c120fac2728e650bca366473683e725022364472921d07fe2c4c003843f0a72118c73c4d998c46114c67dc0bd1c39310e74487491ce92f3614583748c1318241248e3296f3190c322808b1cd925f617d83488c1325f43044b498faa1a124bec41d1b31182e0de93d28c13188c05e8e151cce091c4be4541861e08e2278c03701da01ca1f3c6230c06182c30482491c66310c73380bd1c2a13c42a083e712fb307c71144f18c06182c30482491c66394c62184f08c4f1c443c543e785920f9a2a0c5990b36391a1f3c6090c160f9c5e6862709ae1502313c6090c160f9c5e685af0b6e136401a8b790c4e4c42278ce67009e3a821f3c60b0c12203428086230ffe13c43bb8b790e922d242a084db07ce25f25a4c7490b5e16dca4c44f18c12182c27884d11c8919b638883b289e3137c26e85411cc2182430585af0b6e16d42ca862312fa0ba461e84f1006a4ecc12486250c4e236446e8e3319ce2404930816f0e2219b45a48e6f19c6126467d4e6f8ab214142584e618c161824729c2471c45391e75a93011cad39162cc859b1ce24c047994e338b32166c6fa93011ba9388e2cc859b1da24c0472d4e158b32166ca324e0d85f60b6c1a34e09848209246ea4dcb8482011a6e4c703006a4c3a6e3c6c3053d371604482629b77195c4914db1837a1e2a6ccc5990b36518267ec03d100e07b40f3880d021627848fd8029062202240b78375037a04c25c0cb8129162e125c0c5030a122e02625c4e51b4930f605e84652941307e0b78bd181da4b9a045c5970b36022c2254bcf89360a925e0ce2316fe38ca5d0c64511092d067d28f950f723c1a594c32d02b24cdc1e448819ebe14e47b947ad8f661bea257c3d104ce498c95840bd817a011c4408b29095e1eb2278c5990b36182c30484f08f5b1eb45bf890b0062179c12382411dce3a0c0b78c4f25ce035c9a3885711c649c41f58f26928f008409844af965202f45bf8881121600c402385e7128e06642574947965202f45bf8881121600c402385e7128e12bea44885711c60924123824124e211342574947817a22045948b4116fe242c0238bc1089e191c5bf890b0bce251c33987a317421e2c1238ede928f24fc4a3921b111e3a9493c8353058e0ea25e0c8070ffe16542cb844f0fc23bf45d08cb30ab632b25d0c5950b2e1574a138ca89683191c5bf890b008e179c40387ff03ce0de41ba844d089e1f845d0819f16823c74339839f071a39ea5d0c03129122f9c5fc8855070e223493c4b41927e251c90d888f1d4a0e1493c4b29817a2dfc02382471d1a09241208dd9293e394a485c27904d63a9a440c45101791bd60b781308c9f0a9434083b28bc3042c098459f82060aba1dad3cb24e10d560fa9322817b02f42cf864f076a220426d84d5101a1ffc3bb83550c8a00c402385e1099616642cd890b04921bd41208dff1c32375470193010e9237d421984e51aed242e1ea8887111a23849388f151e56150436988848deb017c1aa864500fe0f5401880470bc2155c93c8247048212bc938935511b2238c46e8625243a221442b926123da3aac21f8ec1014a1e1437a81f5073e48da440c4dd017912be6f88ecd293e39921dac03106aa13740238f63076a3bd444084ae876b132c7a686d30bc21ed491382d50769220644087ff101a0b940b784d50eee0d42440c047048e3b521aac031008e0d543d6c2491c25) (ReplayFast.packedGroup 6 0x83c99a4b1783fa07cc58b4c218ab2308292ac2050b55036e06d85a88a3f147c92a440180921002201c80b08063a5a5a2c1531689043608684e0a6c720143fe9362aa8713540e2554194ce0c8c4e054b39036357aa2ccaad064229da408c8131022202c18981f129665162386c3851a350ade38682b705d952ce4098811021e52caa9fc82b079154f641383c89b5f308c68f838d1abd36a61c08c0e978f36bc6d48bc717a936a628485071b512f1e2818bc6aa7720944138d5aa8df209ca375539818a017225ec4bd09f554de10281f903fe2d32a9acce919c6156467055339ede47faa4ed49d19ad54a630b8408a9db03140a5805ca83f16fca944d599852156c6ac51ffa83e47fa8f7d4f729d9293e52791ef19ce0cec4de4a4f949e2ab419a89c8aa630dec1c88393183154be5d181f3184554b65618abf0a062ae2a95c5031a7154a62e086a2aa4f1c647375525810e02140f8552382260d7c15e55218cb6098aa8fc09103e1547628f93e682330464014551b87be0f6427055198ada153243dc7850aba060443d54fd8ae253f2533c9c90652299aa8bca1f143a1772a8ac7fd101614a415155138c1e18eaa88c1f707220f22a77c33f29dd52c619794b0a57b172c2e886a290f7069443d92bcaa1f0cb467354cd8e3a53325f3cbe717c60dfc62a4be787220dec5f3550b8e16542aa86c19104c5542e40287fd0d0254262c187da9c370ceca0786f71c3512ee25d84faaa0f07849185505807a04c2a81c6510d09540610a8219061953a63078638a7ab487c1c6817f27a9100e20194e89d2f1a7474b54eb8a3253aa65bcbf5073232daa7fc39f17d153f625f8f22942f0f7c1ed8a251cfe285aa7dc12919cd53e627d84f7029a1032a7bc3df07b613daa7ac21907be1bbc2ee54f3936e26e42ee4a33946228cc2ee4a2d945628b42ee54f182860d0c96654ef856e4dcaa76d20d09f953ae25d92b2a9d3145425d84f6a9cf0caca2a54e583f22c5aa71c5730aa553860a2851927f9388e71185a4a9bf0e943ee54dd811a098aa6dc78503021ef443d81a486af1e1c1ab4969872e0cec4b5475392d2252437b8752a9b322dc17b54d7a9ae0cec1978b5ea9af2d8c19a8c56a9ab0e645f945778aee4d62a69c35d04c1534641285aaa787053c18947c1a7861f02976c55f27ee0e7c97652f9a5f216a2711d2831c451d4e3dd87ed0ea5533e0ec8550a8af515c6c153b18abe0e649d854cd8b0e1f7aa65c2b316b953261598b5d298f078418954c5826e3d5aa61c38f27454b9641692e492cf25244b354c1905216aa0d0c1f303420562a5fc527297b15ec2d654bb87363092a5cc10702a152de2848d40a96b100c351537d90424df238fc71f07de1802a59c11303e11e963d28932a9630e449d844018c1a1002a57c14f062152b601680311f6d4cd62bc9328a41f0e943f040dba41e036a650cca11949168e49688c90b4616ac2ab81cb266952ae0899458a95307dc1cc896a922f245c46641c98eea18fa0d5d4650aa506a60d481c70355057e25c944482b7057c0e4815a9b7b157c9fb9283035536be6de8bdb0a0a36baa50c58508d552765d283351ac1525602b8238a6fb07f49be5431810e50c2a45c5730fb5521e0ca8376a90b016c936542780ae509aa03c82703fa501aa37c3c912de1d52a32c19503160ec2a2dc05909e6103aa2cc35f0585515e2848d88a88f07fc2848137104a511aa29c56d09721382a26c81b0dee1d4aa20c72b026e4a52a1dc82503fe14242d54549801e15229e6d3cd18da0c5c6434b6996da140c5b44ca18a12141c6504ca596e232c42828ca4a86306cc05a4875807a21d2a16d26307d1509e1808238a74708149d1541d919e502645b9432a68b00449a25407a85a514c1e453e986c60992477c52711dd4f3618e832f18c94f2e08582c0a767041c09853b1a5fe494c46b53a3905a4e8446b46ab8a4a1aaa8f3c74b23cd21d60de8131004202d2088c1f310e9029e08884c28147029c00180a2884310840288f7ca70710bc03b537192d2253a9adc49b192d31ee9ad839306f631ea9adcc6f070e32229a2c01900e14d0636a9256a6471edc80d53198032098a904c3d124114c461ea9484a58f07fc963530f84324ec2953c1f5254d4b6613992d8a3db17ac8f647ad8bd21eb295cc1f9286126261c58988a56308049b84b97a8ae2e5a77ac60f1de927460fc89d0a55703b49ff4b498bf62d222ddc3bf0b754a3e0199270a4b317ac9154e5d877a3972923c58326893e061398f80a46f0e549a74e41806a390290fc38d2875485e2ba94089f4307dc9ad49818f3a26027cdc3d12561235e41688d69f2f1494a204e7d91b639f27c7c3ab076606241bb4f8180fa485a7bdc5ef24e13dbe3a093e89ebf183c30888169eb718547cb4f418ae23d027abc72b05ed23f62d488fd08f53d0625c8f2383161542780c05908153bd632885f50bb93b8e30b840c9d8b01540f84477817611da754c34104693a9e323921e9d471ba41614ea183fa05624e8c55b0b4d273e4e789d10bb92c160fb820103fa2c126e6c5031b992bde48d890495c72b8c2828af69d330aa416b4e978d3217724c3c82d130d39ee05d868908f539ce04482649cdf1ff440287da9cdb20bc3bb430b8f2a0acc1d1837303c20c2a730c5291cb31c5c1f64e538d123262723c1f90349))))) (q (q (q (ReplayFast.packedGroup 6 0x584ab11c4cb1c6958860df93d2ac3f09fc14f5321a4e24c84b0ec6d30b1e16442584af78b1e1644369961b15ee12c2b0dc58f0b1a586ab0cc58f0b221b4cb0c83e8ac371ecc2b05619a64212c2b0bc91111d558562c9858f0c8a10e265dc5930b2232eab09c07f0875246690e8918ac23076c27c560f808a0feab06c6df055901a603492ccac17191421f56098a425782972c20525c9581e1e08737102d580602d9600ac0b0e9c3f156038c6218b42ee56018c3e1032949d293044957fe39e84fca7f70d949fd545d8dd20afa902c5f128b91bae0328b4e8dcf1bac37388168dc748141ad46e18dc61b8440b541b8402209ca0d83cc834f07d41d0809b034d57f63ca8376abf70e5c1e5528b83ea4a2a76ec52d28850a2606082889db33b7476c81f0abf320b49d055f78bea18daafac873119a0f129d0c205274157ce39987310bb91eee3f787baa69708049a55325840202ec4158689264957c61a19360abdf1cd428b8776abdb18d47d755eb840201949a5d34b01c157a631795e89bdb20a4a1a4dcd904a0cbc6f68dccabd318cc93a55e7905e1f6aae3c41d2b8d579619d9306abc71c1c73655e18e6a13f2aefc4092a52577630d8816abb73d7c31b55d9906e14c42d655d7842a0a5a9cdd39b0625575624e95d3893e0a92ae8c2010795573e9a580de92df25bc1e355cdab92572e62c8c7d0726325aae4d5c919a20e5c67455c9871e0e746a1554d8b7e17243425371a6e21aca702c219027e050caa64c5598aa381463155c780a201caae2c3931042528ca0755c38ca61a12ae0c71d0fc556fe3888e6cab7b18c43169274ab77050c1a855b98116011a9b5c82b26d60f1aadbc5f50b92194c9468638975b20a45d6548f8c1e523aadac3db2b6936be19b831f172534d669a8daeaae720a440f8d628bbf19942ef54b3904a52ca58bc1fb162d12ee39c84baaa77208ca9d54c586525312a5fc20f297d558e0178f7aa9df1ceca7754fd8f2e53f22bbc7930aed53ae39c94eaa95f1d04a5754858c3e521290bc79b242d19061d286409d4f09cc75353dda7c24f72655d54f1955496e3508695053942e6ab194c09dc7496c8b6447f88fe3b8a35bc6b72ae532966c18d7d0ab630ca650c247047a42e25b4cca519422da2adac6170bb94e169c29278a14b09048524ae3a13e09048b94adb95b62b8c4ee4adbab6a27542838adaab6b142428189cea0df40d483755b38c1e17e431d55b18bba53cc5168505144540d613b9034a6cb4d94842503584f209b481a46a38c1e1a8aad7d06d04d6439aad6ccc10e0956ae2ad8d3aa66f4cdc1e2557d809e55f2ad4c1e10aa1347e07c8d1eab4f246c46e55a58126152c0cb52738bde4a0268fc6bd1a3d43fe93990feab4707dcac54fc39f86092411f90beab435574ac546198c3208d2356c6ad2a81567e2828d4eab3b340c1928ba2ab3742a411f8ff8ab33425c11f8fdea5ab193496a8952a65f20a499786b0ab17562caa0559785664bdaab4c26d21b55586ab4956a9a3f347cab0559598fa261c648559384ea410aac7d58f048a08f47e3558f9fda08fc851558da0c209ac86e556984f255a2ab6d01504823f02ab5c2792ad555a611f9568a1ff43fc135907ea99b5334861823f2039533612482411f8d347e68f849b2ae655b47de4d1fa99a126cac6958f2a5d304e6098d1eab2308fc85c558f85ca0a7414782db25ed5636172849b2ae655b4aba46ada6761ab29a6d58b26994d063a49340ab174cecaaa5589982a3212811c27504d2408a871d06904d6438a7d4c2691f513f0e7e182412031561e11f902cab0b091411f90a4ab073ed41358fba9f6b3e9c1208fb4ab030ce41938c64aaff24f47e2c8df28f53ef68508fbd048e08f47e24fbd9f7a3faa850c245049208fc85051c38bce17b42f991c2aafb18649364fbd84823ef2abdc6d324ad55e602280669fa31b543814fbb9fa209047dd55778da61c0aabad5751ffa09047df5575847e09248564e2383f2388aab9c60f2ae317d431d509d9fce08fc84e555f86fe557a4a2c829128955be1a782d9278555b6149829ca11f092411f908eaad709b47d4556984da408a9b2c26b22053e2e7c58fb6a4e709b49b24481890249ca2efc5eb0bbd347e68f8c22aacf09b47e5556584da433aab0c8050ffa542638e9508aa5f558460d8c7d0712346a9c9d3932a5d558e4148c80a67b20ac99e934e9a3f347c1c48c82aac355841ca837f18e155865f5837d181d557e0bf8e0eaa6f09e48bb4d27830205fc693552faa6e54baa37c27920d941be837826b21d131de394946e982b31dc5fa837d1829557610281fd1761516610281fd13a9299e5339458aab706042ad8e46aa8320ac1e64a67aa820cec53354cd874e20143fe94cca7434e84983533990524ce2aacc5091a79494e1028c75905a16ac929889a982731d4609837d17e51ab641586acaaaf1c4c3bc550d8e261dea63bc39506fe31da63ac39506fe31d2967d2f72a1a4b3aaaac82b0d61554e6188509169d5546648850916c9553e1ed83d908654e4ea9b81fd03ee2d5a69acd3507020e646094d359a6a0dfc62848c7a7ee231c9c95459a8b2277aa5ac6172969553616085d72415552e7ab81cf06b14b1e0c092c6aa9348a473f52958b221ca494a554783b616b2aa2c385070e30a2a59c8272965506e4b7941aa66b) (ReplayFast.packedGroup 6 0x53da334c6691393126454d499b825a1c82463c4e10e3a04c2367c20f2bb119a6b3a8a9f1552266c5568ab10cd23894b3c46699536125c4e4899b15362ab45588aa92cea2a7c05d827f07b20f6c55282030cd22a84a1b85590a5624ac729885f27ad19a6101868907b20f74334938113ea500c2af8099270e4cba334c3df07ba4dd453f8787040620743448593079e155c2ba85a9265e394c4fa8925124e19a43129403071a231c1dc894925b21b3c95a4aadacee2aa44cd9675153e0f641ed8aad13922a6cb408aa50a5610cc3118edf1ca6155cb3f5681906652fa556caa92cea2a7c34480bb155a59e65528497153559de554899b2cea2a7c34480bb003e005c02f80732cf22ac4b3b8aad840620a4070885f10c224ac4aa8ded263a1acc28085570c522ab4b3fc7112a3559f61ee83df0f2615cc2a6567b8aea4e02b3cc05f155259d4b3c8a9eaceb1a84b3a56799c4a59de24b8aa49c4b02ec10180e110be24ac98e8e2527ee155c550938113e959d61ed83dd01a6120a4e4c99b00ca2722b39c3db07ba1a54241538183164f82918d3b5270233c23f2c0d30fc91f3e5ac9229022648c23e3c7cf0f8e205ab38cce30a122df2b37d46506ce4aa2b36c1f90ab64be2b35c3810f7d59a628c92b2a5eb157c0fc92f4accf024c2254ba98c361cd45d453dd8ada4f72b32c6510ca6205aacfc2d305a2468a66bc7372885331e417877e974b2e94acf8d5a972b2e5466383210636335a25ec7350979598e40587fd0efd5986383870f0bb9479e8f391e4998f2e1c18b8ba481970f0c065809303e12e566638b95065a3412b2fc1bd2a094f3e7cd8033279d597639b8312acb748a49285655828a1cd429084faaca707e42ad85a8ac9f49f4a3d564d811e18e48b64327864e330ab06d6472bdd534610194d0abe3050ca4a55d7963a01945b253c38e824f0aaa4c57b106616b2aa2d2d30286526a43fc6c90c7d0416082887eaa631b4c902551f8032004492754b988fa1032a42c7372be1520e15992daa903552492853bb83f2156c94d93bb0a8d4e9e38887daa6335204a989545181913062cc93a6858b1ba4162418f831e13042a74f3d8be23cf2071c5f3251d037606e81cb01c521961dd813710c947b641081810aba383a821d54d25390e1e11a82330b924c6218ec38706393e5612f808d2a3d3e4e19c93069ed3040cb064f55a97207c279dc26920853c762f985e722ad027601882252906027277ec5c90b8218e276fc5cd0b8a18e275fc2172bad3a9e7b79485295d3a7e19783930dee0b5a73cc737061d38fe1e18e07853a128414d4ddb86422dba60fc3bf07820b6c15e463d8ed218f2484c1fd04022c3a339c6470ce519be03e883a80cf026c03340d98b32166c20a964280870364021845f1e39010e06c8f690be6242470380430d4a307c4af88dd047e498473c86c11f26376c3378e9f0c86248a021c9091c0e010c2f980d91ed2257c4718c1f047e09144478e791dbe224430a82c724d63e5416a82cf1dfa3afc01e81bd054a042c06b813102a6019a484cc1f01b2193e2ca859b01de10bcb2740d981b2381c60f842f1ed2307c3278f1d01b2381c2f980f912112f765f884e0921316542cd84a90d4a3c7471f86bf1f2611ac7cd8b7f11ba3a7c9308dda8c9f307c3648c1f0b36036470384290b2a2f7206cce3f2ca63e543278f5501b2113478e40d996fe3a7c03e85f100623da406c8473a79e257a06cc59b0b3208fc73c93011e760f4c12480311ed22dfc74f807d0be2010c06c845112be3e4c46c86471d4e47b490d883b04aa224423982ab27a9193eb298f950be238fc0188f69086a01fc60f823f1cf218544848f1d12be238c42b888f0142029444880d703320b1c16a8efd0c9e11aa484c5f9084a4842021c5990b36010c02289089ed359347038f692ca708fc12295b91cf23b7c30a86c924d559367b4964d1b97372cadc564d885e16542cd964d1c7e03bcb27c6c9095159367b485f704f209ac13a8f931d3e3bf43ea86bf11f13da67b48e9f04da09acb264f699f2a593cb2a80472ca617d432b85f10d82552c3d184651c7e117478e8f69058e0b3c75f835d16a20a94b2cc5cb2caf126c31d4f699ed2211c947530da51e4c34abb5653ac9e3e4c13c9652acab188c05e96539c7e594604481bd01e64f4ab27cefd04ea09dcb26ce3f08ca3e4aaa5c5f50d821a1260fc047048e09241208edf1c0e236c05e8c1f1c7d3da636a86d31d7e22fc7b447bb904219ac3dd936a8ea72084197896b119e1d4c46647c1903e1f02456c6d3096d0c7618e82a90f0e1bdcaa588ad1d31552e45988bd2a954f962af81f927c952f629294bcac971cd427b56498d921dfab23c7150e121772b22c3c30d3e205ab21c613081158fe0c9963ea7131ef49c4953cac8306543cf8372ac7f063c0145519888a5462b1ec6952a254e2e9c583c8ac774edc1e45375832a4dd23cbc7970f361772b1cc5f10f6e0b54abb56378bde4a3ab1ac5ef264158c62c9858f0b1a58c2b19c6110e721772b18c5131b2958be14594848007164c2c78002a75b00cc9d69612ac5b164c2c780830c9a110248cd6151232586ab15c8350e6a1dda038c03902e201c2b14d61f12c9589eb0e8f12ac4b5894938520999762394904400391d2239447988d90876000c9385625a65a142ab09c5930b1e)) (q (ReplayFast.packedGroup 6 0x1d34abd413b804a0f7c826813b2215294e110904a930b0f641ed83df2246139489044ad87b60f7c53f42af8136383a110c09b1ca104ee728823d04d609e484a90cb1dfe44ba075c0350be6387a006c3d901d60884006813b055e454c2f9803516250abe27782e919ce27d43888a5502de298495a89bd27023e5c52b84ad14b104eea8d800d87be1374529822109de00942e983cf07b217341ed83dd001a46cc8dc91bb2382040c2f8870112b222a47b482af05de0d4c9698265216643bc306813a801b17cc01a83df14a6088427780250ba60f3c1ec85cd07b60f744c291b3237246ec8e081030e0225644b188a91ed20abc177835325a60994859800d21dd26161ef8a5324e2236447188a91309294e36f86d523b9261611084ef004a174c1e785cd07b60f741ef925723aa47748e681031ed20abc177835325a6099485e9101001b0124041800c8447294c277422181d60a9c2ed8221059a088c1679181130a137416384ef004e005c8df96a8930b176c111822101d60f641ef8b13130a1382589c3d907ba0f7c8a9916722c6387c8b54985858e176c11082cd04460b3c8c084ef02de2c4c4c28346a3030f641ee83df230246548d1919109ba467470fce1f034546fe0b7897f838204c2075d1bf194225fc27785c50b9a03ac360842f0c7503ae2ed80250ba6098c277801f01d643fa4bfd1bf19420a9c334831f12fe13bc2178a6892ff0c54977912b12fd46fe00f85cd04720c5415384ef002e46fc98182910516007c2e68239062a176c27780251c7e25fcaf89373101a474487f80f923b31b0c15251d181da47d28dfd5451cf144ce17583b2a2571cdc1864bd383120dba529c0f925ad28a6168889093cf214490e81ea8f830a6498146f581765a94529967514711b6e1ec83df0afa13822edc6f506f25a7c2eb80270b8a174c2e683dd0bb61b6c2c083a50aee16241618a13145a28a44e4912b05924e8a36dc3d907ba16140de846b0b8a174c5b545db8dea5a7c277802507b20f741ef85db0b0613843ea92ab08d5176e2eb85c507b20f7c2ed84e10de61c8478f8a370bae17142e985cd145a0de44f381f907b20f741ef855f103e4f943e091bf23b24744a6d85a70db62f4c25b892710e605f22edc37909de175c01385c5002e15b42bc93430e4204c40b785db13d2298452b8a59103e556c94189d08bb7175c01383d907ba44cc16982c9226a47548e082c328f60d4c1ae88d90bb64402899c5d7004e0f641ee96a922a60b0ca3d835306ba236490d9132a68715e42b6855706f25ab426e83df07b246ec1ee91b90e8613bc013801723821b4c098816f22a60fb41698a5113d2295c52c920500da18d42a1803113264d0c52e56ad89de175c013801707ba51ec72888d924361374098816f2d5a0b0c160835306ba52148999303065619a2b56c01f0b9a4b6c11c96a9047a0b4c85e56a9a21a0b3c8b85133a2c64abc86b4985803e005c1a1807509364b5a37ad69f0bae17141ec9133230251ec46c88e31202223c37a89852d521c8478f84dd07be46541ee9191004e46740d18a9f222e5aae91d854cad530f7c8ca83dd232259f42c196a9233926161ef919507ba4644277801f002e16148ce81a30246445c96b8985289d1bd61ec83df23461bd42c284e08deb0f648c0889109de009c00b82d30dea4512b52c0b90182264c2488a52a2675a7c50996a513ce44b61c889c8a2570f741ef9133225a14e489556a5ad3e13bc00f83d9002e0f74b5696a5237251ec471888f11220b4416a82cd22c64754b55912aad5b13bc00f83d9002e0f7c8dd947b11c6223c44882d105aa0b348b391dd225a5aae0b7898525ae1374a2756a5ad3e16149c096a52d5314e451456a589de007c1ec8017237e51ec471888f11220b44166916b226626140b7944f25ad5a7e27780f902524b5ab49c0f909dd401e33482628bb7486c95744efad2617142e684ef0bb6401c908959184925642803d0072ad913beb5284ef200e091c80a5007ad2617142e6921089df0f6c803969307be39fc55c900f09de5a7c7f3833f068227244e58ac303fa209c9bd56a5ad260f6c1ef8e7f15725a7c12296a5067e0d044e489cb158607f409c8827079a5a9e467886b1d415a96b4982450b8a1734124921122d95a8e0de80b4895b156425656a1906e4dfab4fd693143f294410d8a1ead3b1374235569b8d161a245699699acea291ab4bc8030ff21deaa86c82f2a195a564fd8fa115a932064148ded0d123202b49c3db07b210ccb48c6c9179d5a3e29c88a6953729ec73f8ae6913b00942e982631139272654d866913920a8278fc8370a4a15e499a92b4953f2a7c78f8a0e8cd319a454dc49b15355a363358689265d4ce6284850515a64ce4563568b87b60f7c2c685910b262b344e68ac70a3629fa98bc1390a0a4c5aac3c2492b0d5a264149687830259b2b42c3db07be04dc09c968394e659e673f8adcacef19ac3df5403a8062be44148afca807208c4128af4a673145c4fa52d9a99a3f0c3dc95749337175c2e283d907be266c2704f1f9e3e2bea95ac02707b2005c1ef84e10e2e04c27d4c7f90a993c7e2ad8af09c4b3ea47d64ab18a0a26d2556c3dd07be3c7a554c78725e92a96344933895432bac545838d29b52a7e54f855d0abe2baa54fca050ab2280253fc14509f1147628e89f58e6a) (q (ReplayFast.packedGroup 6 0x2b64082822195ce07e40cc812910f6088225bc92d2ca50fde3348a40820b0e8451241018af21be42ab83dd07be2c4c0808add15b207e49ba856f150a4f5457341019626019c1ed83df1fb2040472a810507ee139416a84dd20f10fde16a84dd20f5041601285d307b20f7c08284e520ea39441ca82690cd2098c81d4105804a174c1ec83db20e639441348395200e40da080c3d907b60f741ef8101020a0fdc0cd91b709ca46ba1fbc3dd07be0fdc27282d509ba473a1fbc3db07ba0b5426e91c8820b041426e84e507b20f6c1fb91b505aa09d4018953087ef01fc01983e511b2487421f85b104ea44b46e0410587b20f6c1ef84dd020a472c8d881a585aa066e13a8e50820b066c0fc859109d613b4082881f073e0e84728807f07b20f7c78891bd00621ea479e9205110e16e490e8841088104161ec83df020a46f416a80310be256b479e410580fe16441e783df00660f9446c88df243a24f421f843b0b6216e41fb84710df620ec7ba810482030f6c1ef881900fe3da401983e511b2237c90e8901127a10fcb0585b10b721924325810108c24662080c1f90b22155c27284e7096e3bc408081a510e21374499918d103e1bea7b4c3d907b60f7c7b44fd98ada2baa7b4d17f09ca45f272ac3db07be419427290669c3f3954ae84b138df2155c2c18b131c3e272276fc4992a59387e70f8ae71d3f0e6441681f903024be270fc50525c20e641c889e31c0b04a45304b1383022bec4e481f707322c4c43c81a49bd323640714b1391a63e8240cc3db07ba0f7c8c484e5231d1be628083db07ba0f7c73f94f709f227d425687231006202c09981e103d215542418a670a5e0bdc45c88b311961be44ef8aef15a6206450581f30302397452386692952160c58148198a0227d41ed83df09f20f74a7b81e11006155457784ad13be1c8c099852f05ee22e449688190afe2be240cc1ff0b0e50dc58146f987b60f7c73f850113ea12b453386f90a122064531c5851369206628084ad0a120f6c1ef84f903d20f74a7b880b090627340f088030aaa274c39181330a5e0bdc45988cb117207e40c08e5d0dea26ea37cc5790a0253dc39183db07be39fc4fa84ad09f2299c099852f05ee22cc46588b903d20f74405848303c2200c2aa89d715d62b342c28a0503e6060437a8e5d14851bd66f486688a5f14041ed83df095a27d473f89c114ee14242bc8a72879354f41ca8a2c80cf140403382c7079212b429743c98df207041e489fd0a061bd21e4c06707921be23e9d0df04d6418a1e4c2c7002e0704013813106f2155c4e4832f104e07dc1e488cf11a622c443c8e9f19ae29bc28187d30ae22bc237cc067058e0de42ab8027002e0f741ef86f9062a070409889c914c60d0c505881911a621e497e8cd715264dd4577481991ae52a4a888af916062064a5f4a63858e005c0e080270262272418a83790aae298c4fe81f72bea29be1ee83df25fa335c542937515b1298e4e483790aae0f741ef8b1327be27b40fb83c511a621e497e8cd714c64dd45374b1393920de42ab88b9116621e446588d70fa62c4c66b8a0f10420f1a3e9c3790aae1f4ca5f856f140a2bac66bc1f703020692589c379139215c456c8af114de4f7c45988cb11ae52a4575857d140128e63c288210f7926164e9850515d515c61ee83df26ea15c41d6497f8bae17142e985cd139e2b6457387852b891be603382c70a02175c01385850df20b044bf8ae519ae0eca4bfc2c712fe1f5c1d9497f8bae0b1c01382c306ba0d4c1ec83dd07be25fc4c284e5239e41ec87e8255237926161ec83db07ba472483c91b504aa43c24bfc3d907b60f744bf85f105a6456c82a90d1229e01fc947826b0c9a51cc46c497f89ca0b4c1ec83dd07be458482c90d522a2095603f826b0c9a095447bd24928f51be603383db07be1be426e88f705a6261247bc3db07be44c427291288df3160c0338ae50ba617344bf85c50bae273c26e92db14d60f641ed83df15ce272418b9113220e4114884910b0df223dc947499381f24ab24c2d10909ca442a4bfc067058e054c297c027002e25fa09dc58513f9019e2ab85010bae17142e983d90b9a13740e0806704420b7c17281290a5e273c3f88ae507da04ec82791271ca209e42c1954b227904ee26e85010382155c033822105ca14bc2e985cd025217142eb89cf0fe22b941f682df07b20f7c09d9049224600c4369920504f2449425ac7d92a9504ee2f7813b0da61c0492b8959000a12d23f8c5090af22b72297c4dd038214042ab8067044204a417282df0a5d1bd62bc8a048a5f14044fa83db07be39fc2e9852f0276299c88990450bde1b4c0198e51261a495c13c87a30e924444aa5910e8a5f14044fa83db07be39fc1ec8a67220d08860138017026212b452a406786f2175c0138025002e0f741ef806705be17844f482c1058638149ba8a57147206042c883d907b60f7c52889850a5e01b44c981f50dea069443887f1109a13a411091b094730edc1de8669147108861ed83df044241da3f8c9150b22139427687f08a5f06042978a5914a72724416966c930b14041ec83db02de0d0c2198ce71dbe140c2518a5880cf009c00b83df130a2c4c172813113d2054c0b78a5309ca41347ec85f31ca201140334a5394a20f6c529849b13252c4e4c283db027613948849129006a) (ReplayFast.packedGroup 6 0x3814273435980ce14041ec83df06b2192c27086f30df22b141ac806707be0f6428084e10de61be42ad81811c8e21cc493864b03f24a6c24c8b008df3156c0fc881f29b5192e03385012cfd0d663258359105a2722325c0670a02546a1acc64b0e220d62325c12909cd0d66379854509ce019c1ee83df0df24dd49f0854d0c9627840bd87830abe4b6c5308a9714f60aa409e872f06b20c64a6c88c08df307e403383d907ba2bc452b8dbd25da1bd604c93868c971bcc1ee83df26ea4f842a689e102f61e0c96d8e4710e221e445e897b0f7a298454b93ed14f5151627584e700ce14041ec83dd07be27f427086f3025229542978add03f215143888ae70abe207c1cf94db15b24dd454289e127aa4b6c1548a6a8a8b13ac4fe84e70a5e2b740fc83df0a02019c1ec812914aa13842eb85c515ca1c844128aad15b206042ad92f907362892297c3df0a02019c1ec812909c2175c2e2820f2bb2552439044eb8246139e033850109ce13ac56e852f0b0250fc4cd452f80ce140427384eb1392174c2e685c50bae273c01383d9002e0f741ef89fd09c24ad40988ae50e3a0ba417582e306762b9c1cc913f228244148a380eb228513ae03385010a5e4ad427585450a0e192624b8ac28a8b125c4e5452f80ce140429784eb0b02266a297c9c900ce14041ec83df09c23e5c096871113ae296457d813903fa503c1968abf119e21ac0ab805f2a9e126c24c84850c4626a457a8da30595139e033850107b20f7c2ce84e10de614bc28284e7256a1c4438b938113c626f44c28559103e2724102839327c628e2297c06707be0f6428084e10de6175c2e285d30b9a273c2848ae5256a1c4438b938115ce295456c855912fe2722275c9d70a0e2be2273c5030a0a277a165cacd26722732110c39923d9019e231806681930324241413b8c524882082c8212695019e082849902760b2c28281050af216442718067054e54b44e592db0b0616142b68a69158a27dc55d83bb027a207c0c081f909121284b298ab50442267a165c579157e1264082c57909d6041416584e7157d13a61cc89c889cf15e427581050596126c24289a9159a15142bc84e7017615f42eb85c50ba617349ec8a2c896f0edc1de866914850b2e2bc813b00ce0a9c2ab850107b20f6c16584330936121402f84b704064c74495893110be235407080bb017214bc2c185852d2a19a2165c8290a0a1644271952d13964b6c2c185850ada29a456289f715760eec39793f703f21e1449282cb09d224ca275c5790276164403382a715ea140c2828afd13b62b042c185850ada4b6c5808a0915da29d40c083bb027a07e424d848527ee26b45688221a62a2492082c5790c460884275864b129a252423086490af2290c03382a70bae171401285d30b9a28b413186f520de1be457d8105259e0e2454546f9874226245028bd315151bd62ab83dd07be0de42c18afb0cd64fd43df8aeb26ea2a2a325c57d0d66192640e85458b062bea275c579044204ec2e285cd09d6595c4d444eb8cd220ac1db9675159a15f431185910a020f741ef80d70402368c05d84a90d664c9418a842f12aa252c0aa88c913ae39ec9ab92ad09d613b4910884d0f0615142aa8aea8afb1a243458571959a59d452142218c4604ec03382a70aae088425b8203263a249464c868b1ca615c429796750b0a27ea2b8c557175a1a2c274852f2cea15b4564452f947e121451e44e98d161a1c3fa87ef0b22155c1ed83dd03024eec274884d016e120c2c18ad5147e3a7c33444b78a0a140c2c8898b133e26bc96d85830b0a15b44ca89b3131e26941dd872f0f0a0b2c24289a0859720a434484b6844317142e696568277140409d89f5095a08842bc82cb14c61424273c58514090b2e2c28a0a84430f6c28094f710160f741ef84f903d2120c0f088030aaa14bc1dd8723095a27d42c1857904420b2c24c940309ce2be45778b0315fa5a6c2c68785096f12dc49b44e783e60f6c1ee8483077614241948aeb159a2bd457d858f03021a243c294411266030446586f514850b2e55f8509158508864eb89df13a62734b4589e3139620943c284992ca6276ca128924827714042eb85c50ba6173409d83790b060b2c572857915ba14244e78221038227f2165c2cb15ba15f478f42cb80ce04ec2c183790aae175c2e285d30b9a2724165812d13fa04a453789cf10e6233499942cb939208145738379054e155c52a857115b2139c16594550382234c4fe88792ab5139e56c8ae712fe529496d831714d504ee4e484e715ca04ec4fe85010bae17142e985cd0b062b9c1cc87f1139e15e4110c56d15ba088456c44e7827627f403385571392139c2c18ae689cf0a9c2eb85c50ba617341cc84e714aa192453592db139e503c9db8a6e8c930e641ee83df05520c5c54294a926ea234c56c887919ad139e1cc871705da0c5453793b7295104ee2ab85870afa2b9c56e812d14aa27241c992e080cf1be4033813b00ce139c2c28583141d139e03385790c92139c2c281008c9316145588a0489cf155c2c28a0525c22722082c589140904064e48393025227a2033c5790202041403385030a0e275c1ed83df0b062bec27384dd0252296437b919b09ca4632273c5030bae17142e985cd074228b2082c1010df214042eb85c50ba617342bc8add0a12273c2c1856d15ce)))) (q (q (ReplayFast.packedGroup 6 0x40417b8135004a0f641ee858302464f4c8ec846a85ef040415881352d022afc080813502520ac4b3e806714a22aec09189f70ab652c44e442d7840a3732158c0670a5601b4277410189c604d415882d7020226f438e835913ae0bdc09a83d907be160c270849b0a690bde4da898b09ce175c2e285d30b9a0bda273c98b00ce59f44e989b50b7a24ac42f81f90bae17142e985cd16f253cc9ce839509cd0d6608082b1137a04d438e83d907be15ec1ac84e08b7b20944e843cf940a12dc4d481810a8a2132080c3cf10d6233c08089c9104e37da1e7c0670272040475089c886b7127c29a42d7856204b44de8a4f026a04b41ad8a5905ae16021adc13900ce512a158c2c705620d6c4eb8a4f1392019c2eb85c50ba61734a6194f286b70d6c158813506b216021adc2c7004e005c09843598a46272a17bc09b29e50ac609c833500ce272441381fd05624f02165c8310f2a1a043f042b1866a4da20e7c1fd104e019c5944135826a28dc1ac813514c22c0c0e789e305ee019c4e4882703fa0e3c59441cf86b204d45818a6100ce272419781cf09de176c0b7838f02460ecc8a241cf8a562b1209ac5d70b8a0d643908027002e192c4e48a4f059604d467389bd03fa25a446788d310d624b41588a59039e04c216bc52314a1073e03386db0a26073c52a42b180ce4bfc2ac93b114ae59ec4f4413586b2192c4e482cb149e1be42e285d70e42019c09a89df281e233c469886b125a0b5c50582b12cf62be4577855925fd0b5e0138017033204c2158c06714161b6c2898ae5039f04e475041359042019c09a81cf12de51320e7c5d70b8a174c2e683db07be1ca439589cf1cfe270209ac6f71042019c1e783d9281e07f470d88cf11961d4c3f687250e4e1cac43588b1117a199c2ef8ea105ae073c09a826d0b7a0d6c45582b08597208403385d70b8a174c2e68a13137228cc1658e1a8ea30cc419e8ce68c970d6432586f993920e4c1cb8a128c9727241ac85d70b8a1c84325802707ba0f7c37c93752cf60b0c1d68751223e15b41ec83df02e613823a8c06714b227a42af92de8df30d6437c8123153d1be603392df15f2296457584eb065e1bdc51c89672899192e1ec83df0a4e15e4270435982520d62256c519095913ae1ed83df0e521cacb41435986b2192c275812d1409192e24f80670c96148c96b84ee8c9713ac09689f68ae326bc56980b92d3113ae1ac84eb15f6125c56244eb86b213ac4eb8af90c9626a437c8a4309162b34060868f0ae11be6b4280670cd20cecb5385a68c9715142b8857d15ea126455f45a7867652a22b8c81b03e65a1425b83db07ba0f7c2b88aeb0ada4f842a6817b03c2200c3c184ff252a2b722b8c81b03e65a1425b83db07be163c3c2818103ae510449b8a730e5259e22a2c0bb017215c2275c199004a005c275849f016913ae2e285d309d6127434244eb87b20f742bc846a86b30d6427580670abe207c0fc85a7126223547d089c889d713ac09689b489d713ac297c12d141513ae275886b125250ea275c3db07be13ac73f833d025a07fc03389fd02720562275c33d03fe019c0968159026e27b21acc9e305ee2c0c0ff8067287624a4435833d02b10bde1ed83df027204dc54d42cb8e521cac50b410186762722033c02707b2005c1ed83dd07be140403381011cfe53dc27c89f5095a1fec40181db0b5a153427082cb02620b1c38e82eb05d22a7c17b8a67228e45542f989c9072e370217bc3590a02040425689f513c6142458142cb8a02019c08089f5025a266c2808101095a27d41ed83df1cfe019c2eb802707b20b0427086410de633241ac850107b60f7c08084f903b6019ca7b87fb0b5a12b440583dd03d2120c16588030a9a04cc39189f51cfe13ac4ef8a7715de339c54981ff03060aa417b88b9116a39744578a471d320dec33444eb86b214041ed83df020213e40ed806729ee1fec2d684ad10160f740f484830596164c401854d02661c8c73f8509104a27044e989bd138a0eec3c682a91eae22d445b88af126a3a64347837b09cf19a44dd43598a020f6c1ef810109f2076c03394f70ff616b409984ad13ea39fc2eb80270b8a174c1ec85cd002e275c57c8a730652138437991fb06b22bec38e813114b2190454582a91eae22d44578e99070628b21acc06707be0f642808101095a0f6c27c81db29ee1fec2d689d713ea2be42708e7f23f61bcc1ee88030a9a07842eb85c50f46206c4cd8a9f0e42281417581f306e62a82080c0670a020f641ef84e709d604041ac96a1140a1384094864b0de6296457d839f0a5e2a7c575854510f225ec51c89c88a8b335c4e4452f8202140403384e706b25a843258afb09d628140948a59073e0f7c1ec84e10de6175c01383dd26ea2a2c16192db14e60aa490f88c111620c6474c44e9906e16b21acc4e70252040427383590a5e29621acc54506b21ca408084e700ce14041ec83df09c214bc37983331dbe2bd4a01857d0c524dc43a843598202139c2978af88203151427584e700ce14042eb85c50ba60f642e683df0a06040450584e10252339c3908aad15de0d641cd8a3286b30604529410189d6139c033850107b20f7c1ac84e10252192c37989e9141e04044e483dd07be0814a73832b119e52944588a0105ae4dd415389f125b60aa44f6435986b213a44e483910c96) (ReplayFast.packedGroup 6 0x439a2bec689040a4d322bdc0992abd056e032815a8ae3126451d4545a3520b3c88c4531903a59da297d0b1047e40020e3c195038d148e36a92250e0113fe00685290e22200caf48e6c89df0dcc1b7865f1b8913ae10284e78d120092252c28b05390fde3ac8765102d0f7ea3180ef247e013402591f487bb361c618855d1af50f6e40587fd0eed0be63998620859700ec03942b19042528c1e342a38abe261a125c00d0f321e74b01422383f207dc0fa8b2a838f086410b879f06ed04d625c965480cf2c141e240259056328a006c9c9054600340128529038e003600686a5026a0a9200fc0f90549005e8b7826d21ad0036158849905620b2c111801f001a009403380171392092c03984ef054613aa125c4950532129c12582a314e5092e17c822904950be61518a4284970a8c521824b004a019c1ed83df159a0a24450886b116e50cc56e96550e6a13fc4eb813303fa0572158cac1059626b40068a750446092c03383f70562129457089db15ea1cbc09e942110ce21ac45988cf07ba0be2165c0d7059612de24c82a487bb08a4522892f0cd10b2e11189c900ce005c00f80d700e613bc01284b70595088e012806700be13bc29682228547092c03395f88447019c02f84ef004a14a411184a11581088e29789ca80eb20d4151400d804a00341a08075143d071e165802480eb0094273852900ce088a006c025001a01d42948ac080eb272400684e700ea009429881c7260659d41ed83df1cfe0f744e58ab90272148a298c13303d259cc1ee89cb0a4707f4291852f80ca267a291c24b00ce0574436885f156a49344cf4075801a009429480250e6e20d4273800d0a46005c00f8075004a1da414c93031f7913ae29289a8804f559c7f6400d9392139c27589db07b60f7c73f8ae10272019c277805f049600943a1800d221a176c39b85d7004e07f40ae886b0a5e233c54782c306fa54344b58b008a5f139c27589db07b60f7c73f8ae10272019c277805f049600943a1800d221a176c39b82b314ba510c1c7937d160113ae03384ef004a1cdc00f80172bda01d2273c0250e6e019c00f80170686521427384eb09de57b43e0807289cf139ca118ac08a471b243bc451d8e6e3b72275c52d0049084641782112979139e012806709cd12de4cf820100ce20b42d583cf12562ad442f967511fe28f2256c829079d092e25684b70496125c0128067003e005c4e580730a6213ba125c4b7095a0094033801f002e092c4e5807309cf14b4277424b8932019c012824b0a66508c277424b895a019c4eb898b13b637b41018829125649744a889bb2cea27341e78689049512de25684b709d60ac427389c089d712dc53484e7863e272225bc4ad062a00942e285cd0e6e12dc41b84a51396129c298863b0efd12de4e480250e6e12b418a80670b8a173425b89cb157e4b6ca42832b040a4c0c52882b315020a6431d83d918ea0e0456244b7804a12b418a8491056212dc19586351cc226f225bc0250e6e12b418a80670bae17142e985cd13ae27344ed832b105a081434489bd298231d449589510d66188c1ec89e3072e53ca256c33713910fde28e802487bb14a401243d9905e555a1e7c0bb0c090f263648fbc86b355ac7c54329900a1f7a17bc83505410b2e2928abe839f1e541d18583109d071e39b8310826b019cb49410190061f7a060c1c70dc500964e480250bae17142e985cd020203045194101804a04d408081cf15f10406165802505ee15c408042f7804a0b2c4d780bb05ee040457c42f7804a19220e7c1cf0a462b0a080c3b7004a04044ef81352cfa2bbc03383db07be20b49d18a67149e39fc0968ae5258e282a165c025093e2be401285d70b8a174c2e68a33004a04044ef81ff00ce272441692550182348a080c9c9004a175c2e285d30b9a28cc0338025026a5a0457c882d24aa24c446a820507960306012838f072a14bc673402580ce009408080c1059612b417b852b056213bc4d1805f04065344495893110be23540708f9301720fda17bc025059612b455c42cb87b60f7c1658e7f0202030441280671392299c9d042cb82020304012813500ce175c2e285d30b9a273c16582f709de14d457081ff104a50ec495885f12a20f641ee8583093612144d18ac70176037c37a942e85ef174c2e680250b8a175c4e78101018204d403383d907be017ca1d892910d62d2c2c184e10e3a056c19a8a5485970b2c00f801709321eaa165c10100ce13bc24c85348203009409a88330af604040e785231571073e2bd9681004e0f6400b83df0b02231a080c3db07be144cb0885ac8183009409a806707b60f7c2758add1cfe12b453989d706520404060940315ea15f40e78a05059621bc4b686290ea90b2e25689d703e60f6c1ef8e7f14e604dc0338158839f29ccb3e8aeb0b1e12dc27585d7004e04b452c82c10c822a2c3c682a9127222eca6240c1818207f44e440c1892a2b3419481372cfa2bac2c784b7039e0a6452180c1109a06040c18a05113a2a2a0e7c8cb05962a2c17b8a05025a29644e4837b039d0bde4e4837f2a790b2e2eb85c50ba617341658a0507922722165c587074a0b2a080c4ad13ae0f6c1ef8e7f14e60ca409b967d15d6019c4d481fb0202219c0ae8abf00be14542774101935215142c784b7116621341e78f5703060a9c3208a8a804b)) (q (ReplayFast.packedGroup 6 0x1564501472f8aba2ba2320c2170c92299432582b1042a16042328641045202da2c0c64b0562175410b906f2a961602325c4a70562086410b83970742192c5e989f2894f0ac410c8217155e129c1be8395152a2f4c50644a7894e26c415880b70baa085c397822914f2192454a824f0ae209047e690e701da552c837472f894e26c415885d5042a085c845826b04da409c85780ed2a9655d2253c0b704fe2e2a1e5c55d27f10ee6a2c8aa303fe271a1c0c0b704fe0a6a158c4a7056202dc13f8a1b146a286451588210702081444d88cf119621ac94287bf05360ee414483ca87734a1405b83b90e4733c41e5c49514410ee60068219042a02dc1148a15278628ac2c685d90b8e17542e7828307721c8c189830d0266050c18a89b72b6208fc0ae43c7843208541e583c7113607f418a872f13a9129e05b827f0f7e129c14d4281816e0ef410c821504520a0450a93c3290a288c4db859127dd1efe05b87ab84fe0a72158ca350432085c1b7818913ca0ac41cc8a1a856302dc3d5822905611eae3248a148563085410c9093042e422c1b7818906e21e0c0e383531436289c4f2831f0aba07dc8f682b1271a00c416785f125263a923c6c26d21151b6e10a821720de42bc076823f1ffd192610c8215042e0dc41b78803298d1906845826d215d17161278a308ae3085410b823f2115048605b82170716093c7e640b7abaa02dc55181212baa15c42e280b71596007410a80150c920a6436489a701760804320809901be126442f807311a23ef418a83c48c831b6c10a85710c920a64320801d042e00543c695608db708542b8864905321b24361801d002a1e34a6646498c820484aea85710b8a02dc5658219042a2bcc34482a501f203cc32481fd13aa1b6c9b583150e5f0c7c9778a708db7085410b95608c9357542b885c5016e2b2c34486410242085410b956126991906aea80b71455048605b95d50ae20de43248a8915460df451540b78ae202dc0638ebf02420de43248641143629f432583831a3e2932320c64106fa0e5c1c78a951a3e292a320ca1907020dec51a8d1f1421048605b85d90b8e17542e78121079f126ca8b4121816e048424d8a98824315c405b80c71d7e1a1c10b80f301f20a642e385d5040a048436d956b0d0a4d3468f821b14b5048610a82170ae202dc07980f90532171c2e7849b0c761904135908e816f02dc09083cf0c461b2492980b70ae217144cc8a9d19022a9a1e7c0b7024208541e78fbd062a4e8c4cc82030ae2171454e87ab0e5d0f3e05b81210ae2171400e8215002a017c039842d19424e8c4cc8a9d04060f3c3d58829154d1bd66508ee2824315c409080b70432085437a882d24aa24c446a9307062a0cac3f6912b0f811bd62b88121016e17144cc8a9d04061bd4397caa7105237b4495885f12a24d4a37ac57106f2192453e83c30432008c10a82170d2e1b0c14b86c91436192c0f181dd03de0e0c526871305da1f8c9e396210de9048605b85710b8a085410b87bf0e5e1fc44cc8a9d1556080c41294d11256217c50d83cf02424ed23f8c72f016e15c4102882d0b5624c446a930706720cac3f68ce68e5f1cbc3dfc5c70b9e1b2431c472f816e15c42e282150e5e3ef418a93a313322a74555882529a224ac4a88a9926621264553472f816e57542b885c5003a085400a805f00e610b465093a313322a7455582030f5654ec1e746f5842a085c37a44ad83f6019425646f58c82560c090c26f211d02de05b85710432007410a8217002a4bec3df882d02421bd403787f50d2e0a5c36481e90e5e3ef237ac57102461bd2090c0b702421efc41692fb003a085400a806f0fe23ef436487f58ae217144d58acf103a2762090c1210ae11fc6aea87f10f7e15c405b83790c9217642e385d50b9e0d3c3fa89c306fa53ca3fac5710f7e20b497d85010b8a14143fa881913562b3c40ec0bb0ba5206636487172c551fd655b849915bd1fc62ec82190b8e175410a85cf27861fc419f834115b51fc610c8215278617642e385d50b9e4bbc8958ada8fdb086410a8315066e0ce418f87ed25de44ac4ee47ed937e048609086f48f830c7c52447bf8ae202dc1bc864914fa286c37a8383025a29323dec1452c1102de15280b709322a623d5c215042e286c36186c9004600543d594cd2aea5a8cab047ab803a00543c647a990521a2443193b4816f02dc15247658c461aca3aac3eb08d502de44d88d310c208142b88215042e1a5c36186c9052e02dc3b287a90eaa03823d4c01d002a26443aa86db0f1b12640394765842a085c2b88697052e02dc416809926de12644ce475580be17642e385d5042a173c10b94cd2ac21264a8b47538e3a5812397c3472cba0d42395d5fd07511c9e05d934a8e4b1a24ac5457b954e20b457f8a8d145e171c2ea8685042e0ebc503906f0abe15ea390d0a3048245da37cc1fd066e009237ac3790c921b8c50d89f3071229f2371c6e313ca0dfc50c46e386fa0e544f746db842e0d62334c49d0549199e10c8215042e07840f1939a8c97286c557838b14f9192610c821706de0dc40f188051d7d190610a8605ab0e3ed22edc6892b45175e812823f1f55174e19b95ea8b8b034c3508ebe8ae315c42e28a3a8b9b1a24aaa45c589360a822dec2792719160610a8581204e09048364581842a085c135908b0482) (q (ReplayFast.packedGroup 6 0x15fe00692448af7003495d4575801a4c3a2b8c00d279115ae00692f08a6300344b844bd801a4a42253c00d24e9051e0068146892b003490543cf801a4832014c00d00510f1e00685dc877b2da410d8b8119cd0e063d98670853709fc70341c7816e09fc0e3829a86df423c7dd4335a04a090482f42f58f26522a178c5f7291d0ac628b84bc853b20b492a42898f26538a0a0c0311e7901a60a08068850f0814484427d8e62578a127c82d2ae506a61d19596830702249fd417b8216307a09bc00d04fe02dc98241218776510206dc20301b50306190940680470cd4a234015842e02dc0d48015049e05ec3df86c320de0264079849d093212244ce8abd24622aca00ac7bf035205ec00a80c1016e0ef410c82150b121a0409b81212752163c0c181c7132202e41018023013209f4510868f276a21f442c8133250a22f4189897724860bd450a427d89121efa011c0c1002a1efc418868124ce008c2ea827d05071224225427d8f7e0304340827c838f12843df41a9850606a40e3428381821b0c0d4821704324bdc50c817b20de12745448099132e02dc53e882d256106a610c821701824bdc50c8219042e030497b849f151206a45468829016e1a2c00a80b102f640d4358895711aa226c53e41a9802a02c40bd8219042e030497b81a882f705ec1c085d90b8e17542e783ce84fb0054060858927561f8a0bdc381002a085410b80b1204609d407c823f1c4904de0608831002a1a049338a268243127451540158242127c0bd80b704fe0a7c09b8023002a279405a82b082f7086410b80c125ee04dc37189f2826f048424f81370432085c06092f7004600544c88997016a05ea09bc28301ae086410b80c125ee008c00a829d016a04dc0d4c1a9143104de1b782890506048413e81810b1e02dc0fa80b90432085c06092f7077a04dc42681d7050e232c45288c5142a57441e292430fd20bc44bb41378432085409b8a152786288c09c83c6826f04dc1e3d681136d09f606b8023002a02d413e436f853a0a2406b81210046005405a80c1078e09f41b78a2684fb07d405b80b9042e026c81a827c878f030410c821725ee2a1c1b7c6c306dd0a1e05b80b9077a086410a884d03ae232c45295d1078a1fa44138315050e44ac2e28a9086df20cc2b5429d8f0202da144c0d70432085c06092f714fa008c00a80b502f6286a141c28306fe0e2450d42838432085c06092f70dc629f2140c7372b7d069e38883508243069c0908219042e030497b86e3143504860d38a2b13ca07e410c821701824bdc50c817f02420e041408a1b016e226c46592850512122c5104281816e0a0c10c82152786288c50d889b047a090446982811462140c63b4283845228520e3d61f016d069e0908219042e030497b80b70046085400a824f13de2a240d3826b04da071c05a899720de409c05c82830d862a34414928a838f03040e386810db5071e10c821701824bdc4f78219042e030497b8a7d016e086410b80c125ee4db454641a78432085c06092f7016e093c4f7839514f904860908219042e030497b80b704fe286c515829b053a1b8c41683c711964a1439141218432085c06092f7016e069c5448a7d0dc6048444d88cb250a33c42458a82834f071c1c481a7016e09fc14e8217042a422c2b882411f9a439c07686c120dd071e0d38a03016e1eac10c821701824bdc05b89f30dc6226c465928519e2071a0d3c217018202dc0118015016a40d40bd8a03131a069c50382b10d02085cac942b18182085c0d4c68120dd069e3458829113e4a820bdc0c1016e09fc10b838920de1a0414f4121802a008c05a8219042e030497b80b704fe1b8c6e3906e818302dc13f829b093e0484060817b094e0ac405b836f092a093c0d381a8892b27bc2af8a8886df27cc2af8aa2834f129c090817b0c96069c15841a9824205ec32584a70562171c2ea82170d0a43a4335857b15e5069e05b8821078e232c94288bd19e21224541939513f104862e385d516d6085c32580b70562048412780c1094e09fc83790e9013202c43d782a109322a64958899c8243171c2ea8b6b056202dc0bd8a7d094e2084325821720de026405892b1132d03060bd864b094e0ac40908a7d018219ac546849d25c22a22060c17b024229f4060864b094e171c2ea81a716d6469a0d3c57f0aea2a24543820527190486060864b056202dc10b824f21ca048423090e8824302dc13f829b042e0ac40589034818305ec32584a7056202dc0118217002a069c4f989ef049e030481a80b501da15c409040c18f0e2084b3580c1271d069e0bd864b094e0ac405b81a914fa093c0bf81a683530ac405b84a71f42232c94288bd272a0dbc46988790c960ac413581a886df05ec32580b70b8e175410b8cf115060dbc87484890d090dbe0bd84a70562008c10b80150cd640d454684950169071e24a89f8834f4e5446288c3117a21e44518975034e14c44cc8aa7092a33c454e417b8c96129c1588219042e071c1b78649031219040bd8a6d13d607dc2ae85bd23d905ee3f68219042e0dbc0c481c7094e05ec24f87c10abe1cba0bdc219042e0dbc0c482b10b0202643f680b70c82129c410817b06e21e0c32582151c1e1fc4114878c8fe34e3c102849f14051fb61588219042e0dbc0c4864b0b8e008c2ea8015016a2dac83747c193fe) (ReplayFast.packedGroup 6 0x2fc61e87da929b02f404583730a7e155c40387ff129a38ec61e81bd0fb602fa4b6c557100e1ffc2ca85990b2e339ca9a8cdf19c633843ef85030ab638ec0de8bfe8e53022c1b986150a7e4844378c5570b8617e45ee4373844e56e42fb876b25e501d61b980750de21e8c09680be8de30fac29f855705d20b945ee87290b9618f461e407586e61e8c29f85570ffe203438b87770de20fac03a863317ba0b942e886850e511bc6045853f0ffe1c5c40687770c2a0dcc2ab86f117ba0b942e187290d7e18ea378c08b0a7e1ffc38b880d0eee18541b98215100e0fbc31d82e505b6133c39486f10cf1259e70c87b31c250dce17283729167185431d47479b0e25bc5db43739166155c3a3853f100e16540f3859705d204a409682db16aa0dcc699896712da3e2478c8ebb2afe1c0a4b6c5950b3234d42828c4706fe354a4b3c12d0aae1d1c1f580be9167155c3a3853f1df20ba416d8f071d5e17c4381896111c24a044598eee8e53155c3948b4092bb0f9c77048819706112a29fc53f102b126c25b463d8d824a7229fc08b189e135c045863d102a011c29f88811c32179494088df127a16542cc80bd02e6131c6e885351bfe1d0c36996390df637ac3d18db091032054420453f902a14fa420c249008d205636481c88c7b089c40a88070ffe210431e95b881b316642cd96428117022c023888101b224d63b5887e921701ec014408b81b2090404540ff81fe35fa440c9710856220241ec4e51079220606c84d10ed617dc1f5841b085e12644408e67047e37d2440c88112161394738823f1bfd242e73a823f1c0522064408e65047e37c2440d47b11b2239431c883d0c0651f46ea45df8b2a16641de40bf8b2a165c1ee80bf0ab6156461b40d981b225c444085df0aae07b42cc880d0b2e242c189947105b6259c270490b8aae242c270877502e60d3a485c6c10bea59645f848bf859e0b54757488191020a92456c297053d220606c86c112e1210e0b780768bbf117406cc9710b32166c2ef80d912f63d2206cc5df0ffe201c2ab87db12e217c4421888107d603647a284cf09ae1ecc7998f370da6261437d895912ba48744809261117e3cbc29c960b001622b245fcb7f08aa3a4c1338e2e910316642cd897b1e15210e2ef89710b32166c42187b312f63d12421c5f12502237c49e83e10bbe25c42ab8703108624d427048438b32166c45f897b1d691c0e2f882cf1fa1177e4b888431102177c49a83d30aae13845ee84ab117e1b34381860d1d06399472b8035059e211a381c5f112164a047938eb3059e1c0c4ac88850c8a191c7878b7f1d21242e2f888d911be221449e8703059e25d4322864712ee2dfc74545df92e2210c1e985571d123e94795860d0bbe4a0446c893517ba1b3448549358b2a166449a488192e216542cc8881126b1dd40b9896c9103210c1e9855717ba1b3444085df0f663a24795860d25022364485c8850c8a191c6bb48818aae210c5ee86cd09c212ac2ca85991d063e947938f8512ea1edc01a82cf1e0a495c172823f170205bc709484387d6210c26784d71ee63e14272890b089a2202421c5ed09ae0fac3ff88070aae1f6c4218f89099e3ddc272890b0a7211347b1490b8b32165c6b8484387d60f4c2cb87b3116639d430684cf1eca1b4c6c0893516fe115474d890b0c8e210a459c3eb0b2a16642cb88b31b4e36b42ad896f188e048c5e548b387d616542cb88b31b0214142ad8bb7024630da4c2c599130a26262818d78930b16546c3497f8b32166c4bdc613083610224bbc5990b2e3adca388f4c92eb16642cb8ec728e23dca4b8c047048239f233fc67f186d25be2828d7892db10ac29a496b8d82410a276c92d03ae13b42d549698bde52624b3c1730eea0d42394c7b30f6e3c1209dc729104604ea3a3c8070ffe1d1a485c96712d22dfc485496984f222024b3ce4b1c6e09b429c8bc0929b3be416a8f889273134426c89359ea214e47b24917803201ca484cf191d763d940758f5091ff04e4a2448c78b32165c29c8c4a918b1b4c36a8f15117e3aca461c5830e2231e233fcda9183519e633c867f078d23062cb8d1f0e2620bc3c987db102e22ee33d86830c8122e601b93c4916f08ac5df8503177108ae282822a916b359c2828baa91670fac6c348b18216597a457c5f31b91211e2f787b3108e0fa239cc739029213e2455cc050aba33e2452c09b2731228eadd83129143418c1679044913f1cd43bd489d8402060470f43cb83020f2a44dd5ef0ff23d0243dc8290d6521be25c84f890db17d4342486780b23b12431c6330c5e0f1a427c09b26dd213649888d52bc9210611392d10c2a56e240ec0d1005120661ca92e08feb160c3f147f18b2e15cc91a8c79102d15be25c93fd0ade541a3f4c7e928851fb60c0931f122e52a23f4d5bf0e224a342e28e6e8f83014416547bf84064baa39cc4f71ede1ce4160405d8b9e1854309805d00511ebe1b383ac8f575204b0094ae8f2f202c3fe87788f1b15a428985ad03b64ff23c3c6172bb9003600696608f030034b06472f801a591a391c00d0f2d1b8e00696328db70034b1f468f801a4a1a0c2c00d0309192e00695e88c930034ade4641801a57ca2eec00d26f117660069602880700342014119801a04622eac00d1d2d17160068ef48b7b0034a2842b5801a0ad22c0c00d2801)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c0bc8ed508424c443068ed0838309541eb861507ce3a3403a804302623bac0458ead021617c410c82c703de07b43ff81df03ce20340e0835308221dec76c863d0bbe3b9c26d81790c8e3b340278257006a51d20e0c075008607041d443e784aa022c75682c703da20341ae93eb16a20c442e8897887af09540988eeb008e178c1f385970b32022c75694711dae1b4c1eb8075008602f42d08e271d9a11a422b8ee72502150476a45a180ea136c0214575804209922a0cba111b111565878b0d0a062c42045c2a708aa022a29dc00f10d1115603a804309ba095422a82cf1dd511a603a84690085115603a80430382160c3c5408b8262022a12ac1310a820de412a845500720b1c18a833106560ccc40687ff00ea010c26a877b0a76178402f85950b2e166c6138d491aae35740fc955b10ee350442f8ad7249a2cb22a0c2d305a23c1a29dc123174d115616982451c31104603a84d50085095616482d31d9104c603a84dd0085028e8ff8ed880eb028c6e580a3008e091c12a80a3008e179c09880751d9a3794775928111be24f42088e2708aa3ab416786d50e0209042d088db02e22f4222ac0a3008e179c03a8ecd2502237c49e8eeb0aae16642cb947109c23b5c0b896391d96112616f88b08823028c05e425587d609545ad80a3101a01d43ff8779008e135c26780bd0b42091c03a81ef03da077c0f38ed11c4e3b5c76c8455118e3b5212ac0a3101a01d43ff87790262011c6f28e1905a61d2c67381290b2a166429a80a300ea1ffc2ca8599101a1dfc8ff8e0282632104051c13109ae09540518df100ea091476640bf9156157c2ac8c02814717cc94088df127a028c09884d9047a091405f82d31ca21044224817101da48ca224c13109b202fc2f9928111be24f42638dff1baa1b4cabb861512d2259c3a1863c882304c426c80bf05a6131c12a8dff1baa55dc4b38dd104d637647ad828b00324d2212ac131027705c407c9232817f386412a8e88814704c426c80751dd617bc20882c7017e37940b88039059e4a0416a8ead11c63b2c2f0885711620664713821b2466035c05140bf8262136403a8eeb0bde257c46e926111be24f44718857082201d409884c71dae136477596391d960b3c75682c70da604ec3d686fb1dce1e8c21885290a5a25bc05f88b10332389c10d8065014504ee03a813109b23bac2638ed71b86155c40387ff0b32162c2cb859b0e861bdc10d84310fb63b9c64f8cad194e0e04344853b027510c62fa823f0d824ba472d44118262136403a8eeb0bde131c76b86d308223794017895f108e495c46f8ee70e8624f4abb87a312d5104609884d900ea3bac2638ed70da616542cc843102e214d43a1896886e710ac31f425d84da19ca12ac431009e4b2a098c97f026216dc37883eb00ea155c0f68599101a165c12a825d28e213848fd8311009e0dca12ec1310b6e01d40f6880d04b90dce1228df484af185401c926d005209fc03d825684ab04c437883eb1e1609542db837300ea155c0f68599101a165c2088eb5043251c427091fb13c21b94188835328f6185446c8245078e486c9368df51eb6190c13f80391d26242c12b4411826216dc03a81ed101a0a9c12e4255826216dc03a81ed101a006c085825504bb0c3c11e82451cce4c9c6fa42558b32166c208413192ee16dc37883eb06e601d42ab81ed101a165c2cd84e1047a04c473a8f19042a1854a3d88d911c64874447825504ba0f1c22586e50032150212ecb7f1d36085432a84491f0a09b472882c9048a3aec701810b009e00e401442559e32155c27089091ea224e44f086e5114e0f1c74d865706ba3e1477c8277145104c61b986f10aae0fac27085b7047a01d44a682150c2a07b44068971061e1b941e389e106a60b8c0ef842f02f2126424d813116fe114c22882451be2384c6ec91fd1ba104c61a985570b2a165c098812b007a11ac32b867b16aa05546f88dfb1bb209546e8413183da01d4406830f021604c412e8575053d09760f781e704ba02b404b49718de2155c1f584e10b6e08f44a691fb264e25c41228dfe92e325c41228df092e351ec46c89011c8a09146ef494d87d601d40f6880d062239c473291fb28f6359472b45b780ea07bc0f681df03ce3b644b885b71d5a25d472d8977129a3b5a4bbc6f100ea13445f885cb101a1ffc3bd8373093218e24bac0750b6e3ab40f6880d061e25c437883eb1d9a079c0f781df1db20dcc3ff93271bca126401783e511b224047228ed709a21dec97445b792e201d437883eb1d9a079c0f781ed03be3b642ab85990b2e51c42708ed713c213941a9947b11b22394480842f1bca01141ff85b7096214e476a8b7f08a611447468e2723fa3b9a4b8c0750de2106c76844118c26104245fc0f927051bc603a80d9117e3b440f381ef03da077c76c86f11cb6203418887ff10fe1dec26891fb1dae3ab44a6c4e5107a39a4a3b48bf8de222fc4a68075101a25bca21887e92df16542cb80bf024625b65d78bb10ab22eda4a6c075101a07b418887ff0b2a16640a991ff0ef6510c38b85950b32165ca9a831b1a1a141468548bf8de208f473a47298636340a378c61506e6484229fc33106562e721b9c5f70de1022e45f8f07059a3b2203ac81500ea14fc0458557100e1ffc2ca8599101a0dcc3948777017a25b44a691ff0246) (ReplayFast.packedGroup 6 0x1d42cc880d03da04a466f806d16460ef467a82572bd907b628080a301161ffc2cc880d03da1dec3bf842f0e2e337a153c04f26bd07b60458599054e334c18a81ec854f14041f341ed80ea261a090c501011601d43ff85950b3220342cd8ceb1b22359c09087170ef60c544c38d44824316642cd85951b22028c03a8d93060a20940368b39040616a44988d4511aa3e4a06dc075008616642c5859708e211bc21880db086e160c2c28121096a207c283845727ee249449888bd0a222f245e1878508d207b42cc880d061e0a9c159921f173114460fc81ed0b32162c40685970a1236940c088651a320c3c15382b3243e34c2283cc450a122d4a25acdb30a122f2a22bc3150b324fdc49888d52952115c5cf44698f4e2e4222bc5990a123542090c07503da16542cc858b101a165c6d58bc51b4236b46208785103606040f981211a2e115c18783151a9a0edc2d383992712232c3a2893288af07cc2cc859500ea0a9c15993d51a5d10de09480db8146017c0458075008616542cc8ce719be33cc4128b8100da2c8c2c280db1802026c62e44318146022c2ca8599086204a466f8cf300da2c8c1de849919e910c628080a3011601d402187ff0b2a166440683e719be33cc2c28583180233dc9fb893111aa10c4217877e8863022c2cc83152952334a1f3c0a30ffe203438b88bf0eed08ae2d0822a860b16542cc859b08623642115c22b1e32095471680a3085a04c4795808b00ea010c2ca859b0be20f9c254844f08c21a947878f2724f209e4182927687cf03e40514299a9222112142d2790062524212bc315130e334a115c50102621ffc2ca8599101a08ac12b91ff0ef607bc1f385010ffe04c440685990b2a08ac12b91ff0eee028c3bd81ef06824c9c732828500ee166ca308f0b0b2e35cc68684e504523c5465e84c305320fd62e585c30c750f9e18a80750b32261c1f341ef811607ba12bc1311e560fd43a682571d990fd6280813101161ffc40682570ef653ea115c3f502a608ac0988f2b118a022c22b8511121e256c21b445782623cac0518749085e011a1fac22b0262140479588c50146022c3ff85950b3220342cd83f519da36445de85071b3a1dec3bb834108424c9c7858e650a7a23ac49e84378be21c021fac22b0262140479588c50146022c03a80430ffe16544068597085e107402387771e16178c3a483f51b6e10dc2278f0e87eb0f4c380895912c2221448983f50a1508ae098850101461ffc406822b085e1dda115c0a3085e08aa218c5990b3622da115c1311e56231404585990b36011c2f187490e02256c41f895d0862115c1158bbe88af04c479580470e92028c2ca8599077a03e459f43bd8146017c03a83bc886304c4795874907cb022ca7d43bd81761efa12bc16f0145036621780a3814603642d08df081b30364051c2450145070636988ae8147104405140d984aa374404580750086038c471888f24f22244709826b04ea37646f586570fb2552c0238e090d861292051c0a31c0600b40458075008603642f9846308c249c471d93851f09036603a804308b63c62051c0a301b2022c03a804304ae1bcc2f885a11be200d41f28e5111b2237c454893d099637fc369957703820ef417282db1bd6377c1c5859e877b1d0c3d1808b0b2a16641de81230862140c60283a10f1637aa218c7a30116166460083a1076637aa12bc0750086137470c40d981b25a4442041e780ea010c26582db1d71036603a80430ffe203406c81e709ba1dda0f7c1ef16f9036605180d90c46022c03a80430b32079c12b86c90b0a160c218898707ce33945ff8689175910c603a85950b32165c6b98d7b1862361c27287ed1a790f9e1a283d79a7214145ce4257811616542cc859b19ba35ac1a288b483df022c2ca859919be141467141e7811616542cc91ff0252077e66f819b99c6140c67340d981b21684785819b1c5e1b24719419b811601d40218e51033609ac13c8ef31d263d1432b84b4814701d402181ef03da077c0f380a309aa3b62051c1ed03be14040bc80750086132c76b8de501161ffc2ca8599101a137426d80a31dd61dec76686d31ca222bc124804708623b9c24c866b178d028e03a804309aa07bc0f687ff0b2a16640ef81e7101a1dec051425580ea118c02141c1811637c492b8e188117022c16380750086160c2c283b2811704c41eb83e708223e240458ec904aa070403a80430b36136c795803504ae38642108f4907ca2364472883d08ae3a2212bc3d707ce022c76481c1058e201c0f3823f04ae3a221f3c08b1d92070416380750086011c05e8e4f007a06fc2f0816f19dd0f5e03a804305aa1a3416a83d701163abc12a81c1058e01d4021859b07ce00e4210816f0bc23bcc0df84db1c523bbc01883e511b2239441e8e5f08af013c7ce43e785aa0f5c6f5808b1d5e0704163880703ce08fc12b8e5e87af022c757810b03820b1c03a8043008e02f471481bf2a0a05bc1248dea84af0bec9648bcd27d5095612a8f7705aa3bda12ac0750996010a0e0c25502623bac0e082d51d95070612a808b1d5a042c1eb82c700ea010c0f6880d03820c4416085d104ae12d4773425784aa04c4775807500860b1c406808b1d5a07b40e0831127d60d4c20881df09b63b342cb859928e23b5c72d83e71d1a17c41eb86d30b3609b48fe8e271162)) (q (ReplayFast.packedGroup 6 0x334225ec8350eee203c41a87772c5612f24adc35112b512f640184bc93f34f0cb008f6e93ef47fc4cf960127850c9e6738339064d27d6ac6827904da40ca4f9d57504ee53324f8c9eb263127be116802893db0df41cb8c1893d70e541d083891a49278e4f18bb5171e0c8c5ce49e9871e0e6c1ce8c2893c7524c190833b1a1d277e5d195591ab927765db8b9d169e08845d741dd8a22182a0bccb27166a030459240cf83ba07a40678179007201ca4edc09127d12766172887493af0d7415f85d11ce5274e33183c6937f0ecc4df83ae93a302441324125824a410a455c5f513750496455929c8233049408c49cf8cae23e462186410fa21dea4e6c5f52bee55343e887c90a79272e12d83ae9393202c3fe877a938f1e4c1d749c58c2657fa4e1c3bf02621e660f687989373047c014496b900626e22bfc96b0afd27063208776937f0b641bb49bd8abe30824ddc5990d091a3e054868e9373198c39d479f8f3e521a4dbc6830cf61cea4dac6910e5e54520a8c01902a126ce1bb83ae9363596c91c49af90060d8418949ad8e7604c24d5c80306c20c3a4d4c3af1a3e0ea24d3c73706820f624d2c82f08e1268e34b827f016e0f0c41a86410261268619f9372933f1404a99499d84ae08e239cc84b0e711ca666a87291745194e32987998f320f1a260c4c10e7a0f1a4cdc48f2601266600687968f3b1e741e34997a856479a4cac58308d5264682d874920bd263e1d483b30fa22114afe473b8e7e1cec1e3498d84fe02dc1e1825906c612540904455968a11524c5c7230db6154a4c2c27f016e1a7c34d872f07b525fe41188251b0525ee3ad876702610546010815092ef09fc05b83c304ca0f3c4b54975886e480a4b8c363075125be1b18091083d25ae1b1812087af0f5c69e49678f921f4409847738ec21dcc098495f9a3e540a4aec5990d0a347c4a0495ba95e14d23a5cc2507123482310c6210e9646b43a6919e8e971d2c3a791a292b3026c60d416d82ca05b40904621a29a45243a4914489df1884253425f811213bc12f494d810e02d246dc8db20d925060f88684856b1d040a78511056924e641787dc921f200c3fc877891d7243c4758c1a921f0e5c1ca8c36921756ac60d490998660e5469f41f18c8207c2475c3a11a85236e3a59070918f042c01448c581e2039409048b9905e129c3ed466d8e2e19b245bd3cd18a6315c1918ce6916359c467348af8db61542455c7c908d1229e9f387e890f7190468f81f090ef1c8c2a6486980623b02433d6170a152196488850a9003203c400877a850b09e4142484d8e6a53e2422c4370581210e1d5812d075d00760f2801b003a00640e788c1032d210635d95128cbb197422547b98f7219c2367c36d04c910a6214845b117e03e436484a9093a1b3c31f424b877e092c098483f80fe0a1241ed2290d6a51c240dc277102f09d483f40e781ce0482406c21b0fd1201e1d4845707651ffe07c82ca8fdb111c2a747e9992a32342818c908f8f157c2ac8c2e81a317e4214963d00761134245848301a201ca3dfc37d24a51eb61e0814302411e9e426943a8a3b0d0c28e4787841210c23c2c20d018e0482371c6e323dd1d1625c95188e0312e42b694448de30d7491446e98a324f42373c137052d1b8602b80530241045e08b86ef1d0901ae026806b00960ef200fc6c9003d1a360d681208c9f04ac1e7460d81220482304c1f7065a055a0c2c121030a166a2efc5f50a62570a2ddc0bb0406217c4a893d710f5010e02188668b6f010c45c45a780861e1a2d0c0430fd10f7e02183de87ef010c1fb459f808651722cdc0432765032e02180ca8b33010cb32459780861f1a2cac0431ea9162e021922e8aff010c7ca42c580860b122b8c0432c8915060218ea28a7b010caed451180865492283c0430dc112f602195de896b010cadb44718086581a237c043247911a60218f5e88af010c2dd443780861ba2218c04328191046021857e87cf010c2b843e580864a7a1dec04323e90c16021894084af010c968425580862e5a115c043251907c602184bc83df010c91a41ed808645720f3c043247d066e021922c820f010c083410980860422098c043102d048602181f081b707dc1bf963b25f9029e02186e7014d02f63ea91328147010c0d693b280eb010c433840c80db002c00280a0808f010c10a87c30f9619ec96883c68087011c051806d082210bc03a8043017a118c71d406d808e01b406d80a30b2a16640b8853481b7095471d80bd03da028a045c0f9108501b6051806d02de01b43ff880d0262519a036d32b0145011e06d804700da139403a804309960484051842f045638dc01985010456028c045807500861ffc40684dd1eee066c3a1877b24ae05bc36a81e703dd066e04585950b3247fc094819a83db1b24a0a41218c9e028a06dc255008e01b42728075008602f42658e36808f036c02382410c11036e11580a300ea010c2cd842104aa38bc2308f451f36022c9c240d9911e49e2036c0a30b2a166409080db00da35cc21780750086113c03a804309ba011c28087ff0b2a166440687771ec61d246d5406d814607b40368047048251b446d406d8b32165403681ed01b247fa0f6c12101b601b40f6808b0b3203640948cde83db028c02380bd02de07b43a783e483db3b542298e2680db048428080a30116) (q (ReplayFast.packedGroup 6 0x18444b3459f818e5372158c59f05622a5c580862111622ce45944621952e167c10d8b008b3f0ac42cf8a572b3e2c922cfc21b19ce167c364862104ee1b0c4cb459f99ce22c431f8ae5233e09dc13a899708ca41f2158ca970a7e2c042cf82a507da20d4316877b0e621cd41588aeb1625268e7ef82771fd9167e1f696971002272488f82a51c0e20d431889a308e210dc2cf82c104b6044c1ba4a9789422a5c31f8a2516522cac5508a56952f03cc54b4b3fa28e09dc8ba4a978a7e2cfc62c84a107da0fd488f8b2b14c605241608a87950e122c54b4b3f8a7e12841f68ad32d2e1f7c43695c916212ce68a282770d8645ba595d14505aa45c2594c63f11622b948b64b258ea22d7a573c10f05852b865708ae696471b241524b13a28a09dc8b74b11a0a209e48a54aa194ca0e3c4efcaa113bd2c3e12491da961b3f7c13a8faa96071b241f64b01abae3f7c7f782d518b12bfe25294c887270e4c6a1839f18352bf607c84b700ed2bee13a908495f351bc8d54ac78ba22b1a57acd410c5234fa1c9c393072230da40dcd431a7a156469d4817902e09e440d4af38d020a92277ce6f09dd283e81a8a0e95e30d941d549ad8bea18bc4a041bb8f961f0c4d641259dfa17d409287d10d0906ce0dd81b3024125ae405896a956f16fc989410f821e2ada3a5cc150e96562241bc351068e20dc39b87768b3317ec2cc87c30d092bbe11782f895db338cafc8cd095d7338c5be850519bd2ba6417846895cf315c19b8b5e95cb339c3148ce495c30cc41958b628e530cc41958319171914fe29f872919a10cee19d950e95bf11c44ce4add87d6298a56dc3a1072a336a56cc471068d257e3b3895e95af1fbc9c74ad58c825432537ca6f18f91f7e41787de935b0f044d645979a3e165a569c5c90b8218ea542ca8518ca0c945b14a7794ee2d8a568c8030ff21dda566cacd1ced2b3e95f8acdac822dca25fc4bf10ed2b261cc8d1a958f170c3424ac58daa25a2561c4c309c129b612b83c6862f1cec18b4a3b936e347c4b349e990421c9a4afc75b0b321cba125c835049501ae00c806a808f1a0c02348ff8a0a23fa427c395109d0f7e21683de8f831f045f347ed93d229b23e0c38f14751e16250895e84bb17b412e45678066159a3a2c79b0e89034606884288327064c3f6467d87861e1233cc4170f810ac60e386788293052415846778cfa19dc0e383c684af089c12b47bb8c3a04c2239c02f08e519461cb87ba855f0e5415743d587aa4b5225ac65109692b06928822f29e92afe008926493a7071c4e94abd811a024423749178022245a55dcabb17460cc466a4abb86560cdc5c24729866e2df22eecb89066e0cf46ae4317aa0217720f8c72903e22e1418b8b9283e30c841968cc4801b07c40068800957300343bd4ab78226048255ac8350ef12ac67289156953f2a7c61a4aaf90424e2a556d19f04923fe2555c3cf09f52a9e8ef824920252a8e1bf8d2a93a715ac4e94aa1a96e2e7254fcc0f186e0c746054a9d97fe33441cc8ce88647325463e832318cd2a6ea6b8b712a1e321a54bd6010c2652bc20440f78ad604c2073c0f701cd2a0e63e8a83149913062608130952b19241154a938a0221ba53ecc6314fa315a548cc7b18a929b653694ff19112a3e32095be951b57c410686e10f0a49b2539ca7319052a2e64895f918f92a26a9c8580815f0ccc19c8c86815302a4057802886c314d42638e7e85b30d8416c85408f0f0ecc3c383aa950f14047b78a628d1f05343474a85866e0c7c5b04a8397d60e4462c433986560ce46734a8186fe378253ec39917c529ee71f81ee94f30cdcafc4a77abf22db253ac8050fc129cea6a8cb294e35644ab64a6f992e0e645f54a6d87260e445fc4a6b9ca23fc2534c245047a3efa532ca6514cf091c1228ffc94cb45241248fde9497292c123823d2159298e5b28c910a0a3232530c50124fe1fa2453c501114d1cae39583b294bb5604643831f18d9296e920916c853300c414c4a5994b2321c19b8b7094b30ce419e8b6294af554464a4a55848a08f47e04a5398fa494c6484a4faa4e293a528c227046a095e0e18256949f4d8c2b54a4d98fa4e8c6484221992e31f45f58221191d26d634989b4941328245ce83391769154e2a983dd87ba1f1c61b855b1b01292e84b82412291292636d854e948f3fec12491a4948b09ac7e64a4384ea09a481f4a4183c2025c0a34a3f93d22ff41cb8c06947b0e245fe426fab06423c137958694770df41ca8bfa9473414413590cc946f4394135906a946b438c13a8269207928ce05384e094633fa4315c24922e50ed62f283b50c5528be1608f8e93430ecc1d782b3134128b6822826b218d28ae86d826b20bd28963a88a2506560ccc5d34a25944a339a514d0990482455a513c23d2189289619e833916f5288e867826b20a5288634b957c864f48041934a1f802a00343ee4a1b8e22579a4d9c1bd13660eca505ca0b1fa52866866826d2295285e1b88196942b09b413c9040942709b413b8fcc9423051c24a834e93670b7c4d94a0fa0de09d479d481b903641a2506d56f06a1282e1348ffe94130cf419b8d4093db4374134914a93d727ac4f68c0d071630a2503c9f5048a0d62502c65f0261205e40b91a094073eac13c8fec940309d483049ff84ee09e482849fd84f245624fdcce325be) (ReplayFast.packedGroup 6 0x39647de80c10bf61c743ec40c188ca03c47de808f01820bb408f86571dfe0a2c4bc8019056608ca060c08f018203c472c8fbd0a120b1c16f84a5056327542ee411f9456092458640f181e2036c047811f0bee0bac268863925d2268c30886132b1e019427b89ff01e6115208fc08f01b6030428480f10e3626e461c8a2c81e3023c38b8bcf132e262c06d80c10a0a1424047812f025a26e4431873528a60f740788b3f054a00544ff84cb01562aaa078c0c10a0a262c5e7808f01b6265c28489b910c604b408f812f15a628b41588dc5011201e409b80f112ed218e6bc866b1ae90ac606d808f018214244cb8bcf1372262c16f8a2d023e04b409789c92d2e188c28288631c0e26cc09b81e1052e39e402e88b11af20ac41eb4a2d93ea12944ef4a1d86d2065a4efc2790bad265e4c580c1084a17e431185050c76184c267964b1a7235e4158c2b11ae9262e06d8957811e5434389858318f1036e06d852290cb0a944328e0681b7036c456c86d179e2b4a382c4650bbb1f4c50e8a230bde237c49e94691459036e04785f52a1a1ccc4cb863a8183036c2ee80c0856f091480e40639f96436c86790df218e018c9a04149835647fa060c7051f7a030425281490549030606d85dd018106a6122901e81831c140608bd501b62f5c3148fbd056e299404782eb03510ade134827521b636ec82f41a98e0a3ef406080db011e27545d8812f025a047c0d482b690cb03a414b40c1818217ec3828fbd01b6255c3ecd54d2a0613440d588ad23fd0306060845d0e0a3ef406d808f025a0adc8ff8d8528ae06ac25c862909960f748b942b7aa9a10cc984962f08ca32ac50e8a2b0fa6138c11bc8df0e922192060c08f01b61c147de89d5044e04bc096811f035247fc6c28c31035619ec34189df1c0e2b041ca80c11a1906a60e38fbd1c7e10cc984861f240e58bc11b81a90fb2262c15b8683078d262e11b920712ce1d04152849126011f660e387d9182629923ecc6550ba217043ec896709c2262c3a084c293ab133c0d583eb23fd255e38e808e90c70ebc1528e0704b202ac4fa482ba92a13f238dc4250c7d1c1606d8523979e18fa06dc08f01b6396210fd177043b09247f640db81b6087410f8bd8864b17e4459958e843f023c5ea866b0c4604b45ab83a10d5e255c46a934f1745036e047950d0e26200c3998737043a2f545c9821f0c7617d438d95e7074e0e8c2ab8b5717362e8c18f882b01b5087e047950d10061c4c557821d13aa023ca8687310cf6218a10ec08f179e1c1459283371ab61c5c5928337064a357c0aa874315a621b43358b212042401410e821f0a452c966c187430e2e2b4c4368b2115d626e67f68063043e26e2590c5f90c761854ac78aeb8cd6361a382c7172d2e54344178733248e18ea37fc7050b661bfa4cbd50d0e62265c0e388628a470b1c92b92710a461b4c46f8fdb202224f416f84cb0e0a4c8c7ff49b9a2f60b1c8ac89b924ae237c36a86d3127a44448b4870505be132c8a587b7167d287651192730fa526e67f6917b2ac645624c8c12f137104264c8906281cb0394084408f943a126404748ad91f2126c1f5843319561214980805511592abe2c195e695370a3ca9047298e522a6c5bd831f16ed2a6e19b8325198528765e7808e932f19ec46148b1a40e5254af042b1a60e23444a882b0829303cc4fa408f811e052462c48498d923eba0a4c08f02922d9419887099922155c4c38c7c811f023c10d88b10e12265a3a8c24520291ab697180650a122cca0c1cfaf0549023e29f8183011e3f9c84e8a5b043618545be863b00ca128459041838292155c0c183ed0c46086c5be8aeb19c61cd40ff877b106a20bc66895c919ca33a433586ad0fde2aba330c505165d13262c183b2830705240c18fbd04362bac26481aa829305243308a571536265a330c1490cc21c263a88bb506662df2330c1490cc2265a0d5d239240e13dc27c861d292905260d586f30a7e05246488c590e124adc52d8a630e22325c63e95cb294a29945948c8e8e1306ac0a488491922287429f85f7164a128431695d71fd21c24388856b192e07bc2ac8723191d2c960d587570bee0524648853f0c761854309909d14c650643888c8f192e15647f4823f213d052629f8b250292296c7d7873504362baa0a4cb250a7e296c59292b703563ef410d8aeb0e6a331c3848149054a381c25295c9052229943c3814f145d2c9629f81ab03071b243b185f70c761854424880108d22c9413c826d04ee08fc2eb90890306425a592c6651346009c13c81831f552c0622e8fec93af1cdc7d74801909217dc3b187572a2618ec09886150b32563a158c66b0d5d06ae0d582b11002265e0478a5b25e64272400c1ab14ae198610d88b0856328940d5c2b113920fb440089970a7e2c047f3916b07da023c4e496970562579c8b78b25094220d40e395d70ef611c413682790c82435c82d866113ae06acb549534964b023c31d861521392c061f6880113920ac44cb853f2d2e579c5928b2b04362c845be8ce900ca2c02595d5d71fde3fa47f687b3192d2c96b4b95e70a7e0ac42508b2518b22bac6748ce50cd645d4a9a8b299e820eca592d6972bce14fc158821b14c60ecc7a08b139922323c64b85592b292c067f78aa19fd21ecc7f64a978c2618ea4cbc6c10c432b4c2fa86850c76)))) (q (q (ReplayFast.packedGroup 6 0x1a48fd8adf06ee20bc1d7952f14c9033e703800d008e3ef41458227256e598c40a8e3f094220d47d7847115be1cd42a48a07019d003602388151c7e003433285f50d822004569863b2d2e2ba4aa5400d80c638fc95682b10019033e63e8c9118ce323418f941d125d00360318047102a033c09180f1001a018a078c1a9008e018ca428815019e2c8c07884a1259a0fd409f812909be0b0488f8c58819f033c250814910c9033e70382a5019e081a078c1a900c638fc40a804701e2381c0e38b2300d2046462c8c7d17d60cac1c895988233046412c809508d6155ca978a692b2906a60318e3f102a011c07881a9140e0036006820d1c0e0a3409483a9024e2632006ce07051e018c02381c7054a18c43168129001903c6703803d056a1284034820d018e052407842b59c0e0a940678079040f1aec14b41a98c4217720a4c9c90bee544a08fcd291a821efc6c24047840e018c0238143259a4762023c20702920ad4703833d05260a2c40a8e3f00c64ab409180470fd206ac094811b18b21344425898f223d011e03192ad1c7e0524703833d056a048c103829305160b8c19c84a1151a172c30e954d12ce011c9618a65023e06a460b4339a3b2081a171c465040f052415a8e07067a0a4c40a806308aa050c10392cd054a0b8c3f492510e8253ac0948b5108ae31641d987ed14c90b8e031845502864b341528e07067a08bc0a4828b102a081c50382b502520b8c7b7841086670ce46a0833319a111560a482b5067a205403192070246115453087e9114e076c10681ab152604a440182a5192a2fac6488c7d163a13442658c8f18b20f8ca59855b0722227222ac0631c0e0cf4091828b08aa03cc50344559c0e0cf41458149140e481c40a80630a9208e430e93e702520ad4208c21b03bd0cf60a48fbc811f023c7d542b18c2a2a3459140af867202bc62b400d87520ecc12d800c81e31044432408f8492417a031c33d01e2023c72c82b100c62f3c52b42b185620cf607882b4856303c40478e5900c6126452b4125893618fa078c0f1011e1b0409240f185620cf436484550bf218ec30a80f088ab0cf415885a309160ac419e85a301e61b240318623011e1154256452385660c3222ac2c70a4611522d1c063011e0b1caeb8e512005148e19b8c7c895b2db45b78b6710521a2435985a312a90cf624d833d0c6a0a9222ace5122a50cf615884550d921d4431186152c9a106c24d8063090a148c19e8cb1196a2c7c2568c9c8a472db45b78b0716ce080ca6086890b7624aa22ac0f10563018c04782b10bf211545318a570e6a1c5c3bd88350c76184c267964a88ab1094158c6c900c6023c0a4969114c60a941588615150e22c2158c7170e6a0a940798e07018e27240e382970562592c09784cb23de025423542b18e2e381c15280c713920a5c30980f30e2e122ca29884d16e6132c235421f8ba2113c2228ac282931b2429140f194aa4272031c62b011e3964031808f029203c42fa821508a903c604781490c56018c71f82b1139217d410f80f110c9087e15889c90bea0054432821f0cae26b2031c71b0c22018c31c90fe8e37018c31c871a8ea317e4974473b8e760c423a7c48b2c0118ae031874f0c56126c5048a5a8c3752bc2048f010c360c423a7c1490a451c6e38d9017047e42ea38dc2790d5b3ec411f90288c7303cc315c1490549034e35080d28293023c0a486c91cb10b8e25085490912103215aca5b048e1d420a4c1490c22126436180631412005a069c0d3052d052603186c914e1036e599809b1861018e03180db056a47fc0a48fbd07d6266c21942b580c61b0c0a482b51f7a0b8c753828b140d0b8e15a806302923ef41c386c3140d0ad622f80630d8618e471f80630942071c047803d05c63a9c11682b5036a084a171c6390356132c0a480db00c612840479207086612e4096897305c618ac3568baf169e156c5d8463982923ef2308c28b1c0d0b8e0138e1d13450526364806281b7023c38b8b0300c7018c04782e30292494406d8fbd0e2e137c30891fe8293036c0318fbd011e481c38b84df09a210cc0a4406381b60fb431c8a650e36023c17682b300c606a40968c1683531d343a781a88e37018c06d83ed12e50e1e14583868e0b00640cb86e08c73018c06d83ed054a023c4b982df24a2126c8ff40db9872018c31c84a501b61886310958e8c73036c5034621847a091413c8fa6824b17d4092801508ab2f3c10f4125811e38fc09282b113922f3c31042b18bee1d5c3b187131375087e31f8ad315aa21b2078c217139d018e078806314ca0ac413b821e8563018c0788fbd094a119408f406381e23ef422a8063011e0b7c25282b1043e27543088bb5176618a4ab44611a61210cc8e3861f24a232aa158c465011e03c47de84a505be0bac22a82c714561f4c3a482b088ab03c472c808e81e3148c0788455187217764ff8a011621115622a80f112ae023c17582df0e86018c1638bcf046645ec8888ac522b1115622f80f113ea12944ef958e84672ecc3358bb681e303c404788ad002a17d433d8ad481e317d43a18e3f011e0b1c17582df1392188407888f907d61c12078ce3f05d6272431081c70cf626b2060d2bf1329018e07880c1043e018c13b8a6480c703c4060821f011e39647de82c705d60b7c25289d504da018a060c08f01e2) (ReplayFast.packedGroup 6 0xc541e087e915050f0651a81df901a077a13ec3b307520634a9189710f3e0d24336827d0b0604321b1c163094203a47038e3f0cfa034c147809106c62b4c367875686c704a40b18e070cfa03a4069897104fe02dc94c817306c60f042458408878316fc2e48a8f2aea1fb43d7854486c704a40b18e070cfa03a4069827f016e02442c08349091610241e085cb06d22d42069d299052e034ca94418d87520d8c0c6819106be27bc9cd454b90061fe42cc43838706268a1e0c22d287221da049c0930a962202087c3c10f5a043c407495994562b8a02ec0f900ba135c00649479c7e048202ec12300b921de20495388bc7178c51f436d9fb60b3c810405d87d6127c26f84db024e117452187e301e603a409484cf02de046c10684a11c7e066c1b6805d1432203c50783dd062a565240bc1ab1f85203e0488a1c86db1514507836d01221e6a2a2c315128e317c4c38c5686db38fc50780911536065c1b6875707ba15148d2827723d11d5e115863e8a8b188c572834313e5017626f812902e6049c08d84db099e03cc521875701d2083471f845d0fc600540b781630a8a0f744c1879b141e0fbc226880f00ba21da407c3ef089a21dc2a685c915a2203c3f4479ba88a4afc132879b0a991d5e22e87e3102e29543ab89590aba286691d8a1894ab1f8c631894723c2478c3da919c948703a4093845d0252136c26f820d0ccf38fc703878b0752066c3ca81910cce579c1a44a41928e3f0a333c66707660ea4737898d031a27bc14b4a1f943e57e457a49bdabf226f24f9ca0f070e27ca50aca1526c928fe3a486fa947b20243ee4a37842a2192516c67d1c0d28ae11e90be8abb50a42ae4a1f9b0618a46c24a19889a153207fc0ff0a0630b42ad8d708f4b1a9c3d24a1791260bfcb204a0b8dce381a4dec9bd1ab11ce67b78738908b179494047af95b628fa39fc7af108915c684182491f650b3639f8570817f3f0c3029575059a02fc0cf8c06940b2c145a647bb8b1a16442c98d90812f47c404b4619846a186495487ba93ff2af42c049f18c822ad24bbcdaf2b390efe122824720310b2688c82c9228d0796a0289f1223e0efc21b40a383ca028a4aec69f15dd0b663fc82d8907f09e441f438f871e31ea39ec73d12ed2136364884c91b72084afd42958cb60a52463c219118d2306250895c89db163427647f194c2295a00ec5830039076641787f08147076405145738ae6230216cc80505b10b4e4178a1e85a30b4416989ff11b515766598ca90aba2fca500c6b50f264f6c20f49ff84d643aa4f8d3cb223d27b6194950293bf01f4a448cd904a50e0e1cd87c1070630324a3cc6317c6157c62f40118022251a4eac1872a850e7654d8130871f0e3c1c1839d1a49025e04b89cf8256047401449c99c2a5412376d4bb19090af608593cb0dda0af24dcc275147126ce32b92cf272126b63f2829e858b0b1409842bf98ae31845f185db18b5033e32b939129ba033c967411385820afc08992c293471f046658a3d18ad0a5614a94dc9337290c51b45758ff615d24ccc20329c9265e3fd9546931f202c373498ba96a13da4bbc40509ed025e0c3809692b3467416a91e292af30c46168505169d1ebe1df82bc8aab1b6c2aa44c3875a0efc09087af02610436270810d09850ef60da83bc925f33a46718bff15523332485c1f90b5505e60bc8b0a837706ec1a7423b85f608ea475cccd19a20dfc5ff482b83c20d7c189481d903a23aa33fc67f10562b241a9838d0cfd23ae16a88a5a03e08fc862481d85aa1e8612482411f91028682388a50066411c45280e311c6215c05093470f410336066881c86f70dec60743298ffa0ca2456ce410be20894660870282031fec08048a391460d22166c2cd2ae9229e0b18120837317d454b41b1837206c409048a5a22a0b3c8c346ed8dda502a44ec1470625218e2f985f10bce4712166c2cd05aa3f74124913a909b10ac0e4482b9546350a298c7df0a6239b23ecc7d92a812056b2a92390691203e0a284fb0ec71fec3b148018316153a3b1c803101613022a2c7630a89045608a95a48fb34cec35744fd89fa21bc4018a168f7f0d1457e47a180fe43823b1c2d5059a44da3abc75705aa0b3489a4757a3460b3c88b45759006202c40784c0858b197c1b58575058915563918554826f04dc70344d389a6003238dd25312151c2e539870b1abe0e84611470b872e0e54628461d8406229206dc61d25c2036a382ce070d7a0a5a306d42d0ce10236046860c8d7714449e946918216150231cc8eb14dd18d628b840a8c5727c4548462188ae071c3488693133118764ac8b2682330dac08c40638e66018a30dca1314150e4e1c98a9c8b7751fc5028e728b4700cc6eb44ad8066191c6eb445583d22902208c79507510ef608e81ad008600a21d7d56522b10dd64f6827714310cf6280800c8673455c1248fe085c71c2c38c83c6856b51ac17642b19ede20aa103d089047e3f2a0d4c01b0e0905263618c388233197c3d0400d801a0464ae9413faa6e417a08cc49d001903c6b00861a819f043c16040bd852e381a034c4df2d39018e401873113a5011e10b803d011251fc24a83bc801b011c40a8063255a381c00683ed256e3ef4145812300d202f453283752a5d01a6703800d00c6011c1f68fbd05164adcb3188151c7e4ab406782a529e2)) (q (ReplayFast.packedGroup 6 0x2fbc40988051016279495e8695263a155c2d094290e8a12e44c54695905207fc3864681891a2fdc4f289b517d512365f98509091a2fd434a86db17d912362848beb09362c546f6892b091a217c23d93b48cb31a54350877d09362c5228fc5050e35123624681fb17da1a845f0869517ea208c92e943a891b2fb4246851f17e514ae28194d0891b12345f5451f968e2fb43508be10d2a2fd4411880b04062fac28f8bef0a064974a68447b8406026405d847b0a1219645a3447b84061ac492680bb0d0e534449288fb08f60fcc2958065168d14ae02f94d112562544412852b0d0e0fac24c84330eca2fd232cc825100a1ff4343880b13ca140c5f796692a3a53ac25c83f308f623f447d942912960fac92386810cb256d2358c0bb0d0e202c42c885f11f624ac23d94d128760fcc2818b472a3a2fba340c687132a199434086b117e91c6e0ff88291bda1c36495885f00ca49749268be10d422fb236dc4a1162a209403286068d9f20143fe8557274e50a2131c263026112d625a89408d8b0d841a6467d88363df2336c9fd20a50e769fd839c8ccf20bc45d867b1571197e642805d0942376c635461f8426165230bc7fd14e90a2614486b50761176e03b800c8b9f184c20d94b88b5b1dc4362863e8b3315a425c878d0b5a200ca674581966a026c61a41778d920dca039c17715f9004e009801b00e5035602580d487770eec1db8cfe8a8b0c0c11a45319c4a09d452244bb897632ba293c61114e11466aa98c3489fb4afc23544f380ba0d3a277c4f30a690afe50f82be81cb017407244bba7463212240c8cf1ae6502468644459ede04321cac395170a07f466a443789aa135c235440f802a273a131c65f04c506363a5818d154a304a206c0151cda2b4445d89388783185c240439583fe08145bd42bfa3ca0afc83e411b85fa046c0904389996e32120c6c18d071230441be8c1c87130e241ca8d1c870b0e141c88c6e870701742508ba486c71f041c1836313450efe5738312823310dc08c813086ff1ec4644437b8fb631e42774369932a0bd432e87da867306bc45343298ffa20143ee43238c02270218ccbeb192631f42ed8c8a85a3169c20742bf907e474a05fc8eb017e0e441bd427d8b9e171c31d420da83e544a0d2cd3f24a6360a0c8c3bf1461063663f8bed06fe31ca0a1c32b0632319208fc11f1861049e1918a8a823f494c60d411b81220da47b58ae680bb048c02e40bf8e1a306a047c7ed011d028638887f480bb03cc05f801500ba030c062858080bb03e402e4093936623e202ec05d01260032047c7af14f9017607c8129041a14ac049805d0f5a047c250852d0a5618fc04984d909aa046c09381430a4e140405f80151c0e02840c6822d0b021b6c0c8808e831b263c9b0411f891603c2047d52f04fa266c51c811f0e360b44671405d8a5a149c2958501017e024c02e84a109b218fc193818d0672287c04781a522f10636193863f143e45220b2c56d088e11aa05fc0f9017e024c0068165145902fe04980bf0a4e264a0b9c23d216902fe07c80be821f230ca2140bf81264ab4296852b094218fc04992ad0a5a136429585190a02049c09481e303c201740a98863017e071c0c68e06817f128406b832706723ef450f92991fd655e48af409381f2127c049816302e6128415f80bf138a17d431e863b08361ef205fc2bf02c605cc0948127012612ec2508e07102a031c33e84d1099612e41e083292a9a043c1a49203116202fa087c48b041a126c7b789f9081a043caba87ed04de2902194c12902c6049c04982bf1c0e031c33e8173102a13441e084b9099608342508329020256fc1a4844512fa043c432444582e604a40938093102a132c2688163057e381c063867d07820404adf93e71146103602d861f0936122c20643c184fe02dc1d9818d0fa257bc1a4436398de0e145f442bf80ba04a4049816302e60afc70388150cfa132c25c84a10936122c2358ad32ccd0afe09481270236024c0b18173041a12847038815018e19f426884cb0972199c3f182bf094a203c05f42bf82c605cc02e8129024e046c04984bb1c0e09fc05b881509a218042bd820d018e132c33384a110ca3a1433e805d041a126c245846b2c02032c27e427d97d632546488c8f12fe5a1a0cac2cf11590286703827f016e19f425080a08127126c0494115918656fa049c4a106c6058c0e38e070cfa02841b18093094218fc0b981c71c0e38fc13e876b0ebe2b4c08d8127022a1adc230886d0a621b9a08ac093094218fc02e81731c0e058c33e876b057e15b40ca846b022a138215fc3630126128431f805d02e6071c7038e3f04fa283c1fa876b062a1c24086427d82c619f409483b307521e540c8822b0b020a4ca9c409386c6058c25081c71c0e19f404980a1894a0244544409389420174094817302c6049c10681c701d2381c33e827d1c7e0c5406b848b07820d0c049866508c211442a28ad10fbe1384222884b032a166431580a1057d16661c1821b125d15162fd87110ece1d6c4dd444595a204343ef8ac68127046c0938173130a1b9c50785990a8a15b436d846b0462024c22285cb8e5e13822ccc34302e604a418a91fb10961c242704545941e046c0b18173025216640cb80cb132a01a431580a10a8916664c0819106e2112c0348ad08783071c0748e0704fa) (q (ReplayFast.packedGroup 6 0x2f406682130a22053c1a740cd9c7e06d40968511029e0d2a05ec66909aa136405e81bd08ca03347378079010e38fc042816d089221d45ae8379007a114c0e384c70032292402183df0a02026429a9393042649440ee813309de120c25496310792089c1dd811f02f2278c693887d034202ec5d540cd817a38fc03c8087010a05b4224803d08a613540e384c7003229240218501054a127429a9251037a12741bc8e3f0132084c0ee813313ba0f7408f89e3022102f671f8079010e02140b6803d08a61354263804309b202f423287f508a6071c00c8a4901120264152849d091214d428f897306ea088205ec0ad00f319a471f81c727a6273c0d681b50dc2048c096803d077a114c02183df054a126436283c88087145c2948e3f038e00f402186c90d5601e400c8549077a26b203cd4791359010e232852d00f227240da811d035a38fc1ef84d909ae071c01e8601008602f43cb890f01a61a8433180cd091d034e0e3808900521b842a940bd80f214b44e4811d007a04dc03c852d139206d40d68e3f038e00f409080ad028e517a021c52d139206d40d685170a5238fc0e3803d077a010c94c847f0112021405e40798a2e1494294852d1c7e136426b803d025a253403c93d30a92119404286010c3e243c35080d305ee0b4230fc3410c3d1a860e38797121e120c331848f93e21aaa1b5c8350ef50c5e41c820a80df00e407c807700de38fc035803901f22afc973807709ba47c426f869d1c0e0c5c32b825b09f90c5e8f8869d054a123c13283172c822dcc361846a862f099400a91fb06d6134418b8f230bf62dcc3aa469d8e0a0a921c5c5f52a9a1a7431b423380ba12841198b6486fb0e3c1c58cdb18c60df4667438b8f462a441c5839719950b2e21382ca8d3f0a34703469d8ede1d74455469b848e28a234cc28f0d451a56282800c8d1f01741a846818942219407d8657011a099233cc6d5059e1d244b445458482422225ac05d11de20e4152415182a202321c6c8030ff6095c2a242ef8ff60bfc39f42ada56e598c56f41c18ec613da036cb35165e140c599402d80da070484682450492434c01690f6838303e411f8fce80db03e47e7402d9d2a085430a8e07052612d487c802d04f203cc81c402d9d2a185425080f91f9e49ac87d805d1c1a432401690e105ca0e341a3903905de01b2016c4a10c2a49ac87d80f91f9e01743408e071c1a432436a868f111624f474a8215052612d487c85f1005a1ed437e87430ea243b40e088470cf243ca036c6d500ba035c340868f110e2234454885500da0ab2347c5f1005a0894340c2cf1c1a432233cc4cb21e919ce20c96008cbf2384071465980b6173a319c04f09e112d636085f5096a18f2072c0e513910e360de80e510e9034633c80d0801f14ec025800f014606d41f240a580fa225442992611d4a02941c686728c17128432f45fd806e50c4305808508de4d122e5c9d9037a05ac0b186ba83631f8c0d891f71479171e14383cc8b8b0d44a65834e8b871e5490745c18bf222ca2dfc66305c5103e2bd82a0838b569c9384187838a061c20745a1921e1f6a2a9c3c90549149e00a868f23f1147e0788e7e87b72b8c123895886331b0c04b82a4821b09ac86d409781f200342df85f50bfa1b0c04b851f01f21a0c24d849f0a4e381c06385fb0916114423284610b861704703834107b62b4418a8665063218e42a988b1021a1ad417289790889154e14b95751f8625bc2a94527893e126c245846501f2147c04b86c30bea199418a805d069e168417285268b430b6c4fb45278a4e28d418c45339f86067c11440cf819e046c4d9451f81f2003402e809701e617ec07c86c30bea199418a8351068e2b441ed89a50766023c245849b063255d42528445ab5e06261248530812f476425f812d012d052617281c4812f4764341849b091611440a484610bfa17ec2fa85c70b8617042df8e3f041201741a8834715a24d6404b80750889025e39b820903c2078c0c489d10f0e0efc703822d012d141602e8346897f03e400644a3909651149f9448d838e1d7c54a824b075510c63f193fb2bcd0efe21883be845308a45a3805d096e2faa23dc05f001908a65f5847b17e608a45fc881f03fe27945f4848d066e234c496943b2bf2261c5fb85010a0a155ca148bef09721d141f5873d0b95100e49581d3267d08a623d8bf3045229e45f4422988f62fcc20189e50a1214145fb8bef17d620bc27f873508e204c45f283c3038608a45f0448d866e0f3223dc49717d5100e5f589e5091a2fd420189b517ed100e201865900ba12345fa84a317e611ec5f6448d891a125c5f9448d8d4a1234201865917da017423dcb150176080c358847b01bd12365fb865917da125c2464403968e125c201448d88062d1c02e8b1501762fcc5fa88290d0e279428f8557091a14cc311860f0c661acc3d489550132232423c8435097e17143aa45338a6601744c2829e8a3f100c5a3853317e620a402e8b1504061a1c94d8c9924ba188c4c28be0891b100c5a3805d0d2a2fca201cbf3091a1a045fa851f162a100c2d0451f89362faa201c6990d3a2fdc3fe89e50a3e2fbc3c08beb0c66100a2d0cbf517ee1a1c4f28beb093614a458a851f17de0fac2d0869f0d362614397862328a6326434ad1d90d9d16865fa8bf717d614a424d8b150a3e) (ReplayFast.packedGroup 6 0x38fc4ce43bd9c7e25ea1ddce3f0ee50e7671f86e0871b38fc460437f9c7e23120c2ce3f0309029e71f80a680eb38fc03a415b9c7e056a1b2ce3f0b6d0d6e71f85a6867338fc1fb43319c7e166a189ce3f0b150c1671f851085df38fc28342d99c7e11ba162ce3f08d10a9e71f83e684c738fc1f242599c7e0c12115ce3f0455066e71f819a820f38fc08341319c7e04c2126d3fd097256a2125ce3f038e0f8c18282e283df014427841d998e2026c60741839ce613f2089c11325ed05ee96d818313c205ea0c1c18306861cdc02e81d9156a0a920ecd4850e6e01740e38d070495060e96d82bb03b252141a181c70e2a14b40c1861503de0f1c2bd865b273e0a9c95641838a5a0d0c39b805d030507be71f86150f3a07ba125c24b054907661a1873702463b744d0411993d604620bdc73706860174152852d06d504661148a8106fd034e4018798812b38fc172869f012a0b641a48351067225c43d640959c7e0b9430883790232093410b83150ebe1dc4115848d073a0d94152809507520eac02e85052baa15dc32593c302f205ec1eb955d01a6232c45e821b19c24d9c666417b84362bb20bcca631499046671f810b05b6076412c877102f2098c162822b0d22046417e89ae823338fc3b882db04561a443ca8e3f05b6042c0ec817b0d22285c08c425985b6042c0ec82d904b20bba17bcfb9047e40c2177c2db0691096671f82fd02360234985828d04b21b1c77e42d982d60d42168ce3f0bf9083e01d820e84f709ec94b42cb8bd651d44a942639c7e3d6c1458019071a098a155c5f90c26105431d4295865a31f2147c03f0bc1098628b964a84b338fc14a82628127024c58b8a04844305bc57e4205840a223210fc4690efd08463758b18840b00cc102420f80a2105c927420591c20fa20fec2ab0cdd07de63c8e6c82f705ec4ba41f38cb61a62007ce3f001d078e71f85ca808f0174023406b9c7e01aa051c1e30145079e71f83de83bb38fc0f341d990160bba0e1c0f9059506ee28985988373202416c40218942008207bc1c7044e070c41880f6816b00f405a81a1836a38fc34640e59c7e03920c9c2050b3a4e4c02e8998831b113410f416d807a0ef20adc79303b1055e198815a824b38fc35d40f18a4a13a2067c0f11edd032610785692651025e2019412812707cc0fa81f716110246341853d08d2199a010c49f01f2032404b846111f2033c049810100420244a27849b0cae017447c80c90126033c092840d0326040401080910b8a09841a7848b02ae47fc0b69575045e580415840218192024c47c80cf024a10340c9802100ba06320abc8f90126033c080819301920494206802100ba055c0b6818d883e2bfc1a7416d8192024c47c80cf024a10340c9805d01221714a9741578192033c7fc8611047e42a2092cd090126064c18a88f90f4600843c280cf058e195c2cf80c900ba085c3328623024a1d0c2b9834102da2504320822b037222cc2cb87950916274420f944f00324e4c0d084e32bfe592c09984cf02ae0634acd4157a72654bc29790ab0dfe25844708913194a143c357894f10d6055cab1823f214d068602e80fb0b29064e064800c819f032432b89db0042064c9c894d316ba033a0c9c0c90cae0084684805d042e0a3c006819311f2259c51d8641069d064e064809680433424064805d0042381c147800d068e0d4439b8967019d008601080c90d29008610b809303261a0c4db802108a2195c98581db08c228044f6845d029e3424064805d001a0d444178a328043381c684805d0cae085c147828b0e760c4c1a8882f134a1e5420f80210a81064e06480cf812e23e2064c1931c0e0a2c14783c3019e140402e866501f2077406481a10f9206ec3ba957504224e4c245818c8377064c70383c3051e0a2c07c80c903421f240ee80cf0a020174332849f2726122c0c68a692b31032670380f9051606ec24f8e070a02033c0ee866500ba4e4c1e1828f05164afc064818d01f2064c10b834f06a20dcc51d957481930174064849109de1a020eec0931c0e0f0c147828b032603e43ca81a100ba07741a783510746532426a810083bb381c1e1828f0516064c07c8795034206ee1b98fbc8343162c3b98fbc832703e4230849f0cae552c703828b019e14040d081bb098e064c3cd41bb9f7a0c543c59575137a1c2a0d0c6572a961184703828b1f8504862ba86410a69033e10480cf02424ebc9c883a509aa4b02090c0cf0b0e0684063805d019e3424aea82090cae06ec3e489db0242053c24d8535051e26920d0c0cf018e017468482090cae06840dd89db074a048420f815109ea0a3c4b341bb8412195c07994168343161c067c6571c0e033c4ed886d2a9a16141e18209018e0484058821701f2126c252945b034253b44e7825910850686104805d1f7a05241a340cf8412195c0588585282d024e07c85fb00ba195c10b88f90e220684049828f0375024e32b930b034233ec2fd88f91a12024c37282dd01f6033a0d0c1790bf623e438887cb0f86342402e8657042e1304006849b06b505e61478e0682db18bc43d41378a024dea088c8030ff619eca8440d3aa7e235c6c140d183fa0e4499b8608819b033441288271a7903366c2882d1a8102f62968076810f00dcae3407981f20342021c4b708a6010c71f8079010e02140b686690a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x99e6768d9d063a367a11bc02f0b26163c2c8858d09ba08da126c02f13c247ec2c9858f0b22163411bc4d109b2511491c8da1090e363a0f1c7f9049907562438d66838b164c2c8850707f637bc020803909e9050626f802e827716442c6850d12223f12081c4dd005d022e36f81031971011626c802f808a07540a08e49005e04ec0458e3509b62bdc71e414188be00ba045c4cf005f022c2048141083200bc13381e3048a07120f1c1410832022c017826703aa08dc7c841c5827617bc93888df123a07542c7858d038a158477287b703c63c0a20cc13b008a38ac0ea8f2502821062045c141008a075409d808b1c563c9420ccf1b1232114c78641a1809a012c0d0408b883205040ea808b1f2200d411bc1b903cf114c7a9408b8832022c0ea813b006a071470881e71f05022e0ea813b0846384401a82371f3210bc319808b1d0208f47724423827600d40e24419828200d41334409881203cc022853c881305040228409083107162f781c4881300bc204441981e638aa204c0f304cf04ec2f7804503aa392471e81c5838a586a0dccc3f2c29050602281d50276118c2278e491c62585447a89072c3a588a022c13b008a17a40dc80332c3249c49d688df123a586c0a08f4b089e3d9a0a0c1b90276011426580330bd249c446f891d2c36238c44788d9243649e40a082c7059e3bec75e92290de20d4c7528e9c8373099c26782670372011409d84091e965874482891b2c36116c7a94409889a099e0dc8f0d008a04ec1338f1315ee113c78d4267889e3c6c3d9961b1242247448f888f1286258493c814104ce1c0c1638eed1d1e1bc475841b9827601142c98eab11ea2474b0d84091e3610d404c81d50b1e16344ca85850ada15e46dc8c491b2a122424581b91951102622d85931d5623d448e961b120e58742678f668803164c2c88400837319ac04d8b42808b07540228f25089a3d7403f81d5008a3c9409d85930b1e10ec47a89072c3a133c7b84045808a075409d85ef006606e47c18237275a3e647ae84191e861024b1a8f708833075409d85910b1a3dec46c88df11ca2444283850d1c22054c99544098b26163c309847d081212e46b441b9806604ec2f781d5098e4c847b8404588320114211842b085a3c841248dee808b10640ea80451e4a10942138f9904923842022c4190276164c2c884fd0a1e06e421284271e7e382c02283fb11d223cc755844d1eb106e628785930b223c24790842f1bde01141fd88ed111e0034015922724f23bb411f82c7059e381c7318eb1021606e4274450f8826106c79044fd8a1e104c27e450f8276106428787490b2616442c685111e12142c486921d1d56113479645118a1e1d242c8858d0a25143e78b84270492380220cc50f083204ec01981d50a2248247a145118bde4eb401983e911b2237c472891d19763cb4227961b1e71143e20c803303aa143c215842d1e7e3e6470583e924fa141a287c3e109fb164c2c7858d092e121427e8d94883304ec2f793ad0066075420d84191ef6143c46f8f991eb22474b0d844f1f19143e09d85ef275a00cc0ea8f7b046e237c7c18f4f123a586c2278f7883ab144433287f30b26163c0ea87eb0b1a114424c84610936125c2428d951b361eec59d8c9b2516143c61d45278f46178a289c8671975144622e85270a2204ec28984651c56584c47a8907098e589a293c513027617bc9d6851108ca149c09d453d81f2373a293d47b11b22404b0e84c71c691446289845d08ca04ec18c84610a4e17bc9d68e391c7a14f472186bf0a2251ea29ec5910b1a1d24285932d1089149e2c785910b1a38ac78b8f1b2c2623d4488891d0ac6067c776850b0e861d2479086bf078d144e22e845108ca04ec7188f0d2c6e236447289012c3a3d2c2938f2d0a0e37e404584c70a25149eb1b88d9120258747a58033098e0c647a782371eb21afc54b42378b22163411b451191b2237c90e891d2c5a144471087a311f1144e2c8858d0bde00cc93888d911be487448896131da63d3c3a6850a846f08dc7bd45118b1e16342b0450f8972200209dc13b1f461174794850f1ec211947269613243a37a2287c13b08a23e8a27ed4530f7513d6217924e827704ec27e8f2909ea3d1cb27850689eb13d472684fd1e5204ec2f693ad047e09247b08e870cb23e7a283c5930b22583a27ec4fd1f3e10942fc813b0d9222cc11f8e8689fb092409dce1709fa3e7c03c8f2909ea39342c8858d117e054c09d8f87294e3e6a27ec241048e3a1ca4f8ee889eb13d422f8f2889eb13d42298f6089eb164c2c786450872487446c947a805b01f403f802c89df017424d812d0a7d13a64be8293045507c602e84a1172a42e40f844c18402573a25bc5891cdd0dfe17e837e89230e741e1448f894218fa246c66b265d102e205840900362d64a1c425784ae16fa208c7e308221f6a19ac46f066905ce514869b02e511fe11e8247218511be11e82472059087e71f821e812338fc04841519c7e05421c5ce3f0715023671f808c877f38fc1df41c19c7e0702156ce3f055911a671f8526823738fc08d44499c7e1d5a20fce3f13fd105e71f861882db38fc0b644159c7e1a420d4ce3f0351103671f854a836738fc0d944039c7e2b7a1fbce3f15290f9e71f896687cb38fc4af40e79c7e039a1efce3f0afd0f1e71f89cc8787) (ReplayFast.packedGroup 6 0x1b9417080db06120bfc26c94ab00ea039c00640758faa050417084d913c20d740a980db05fe01d437985db2d020ccc4fa8b1d191a31f464a87e92835054e70382190b7901d617084d90dca1f343e28f6f06b61d0406d82190faa52ac3eb87190b7a092c2ea807501f60a8209dc9f51515042e170810b02760ea2085c10b0bfe1b9410c8155081e1b9417082c106ba17fc10c815282ab1b9417082c106ba17fc10c856b02a7036c226896a8283054c37282e102763854160814106ba0a843e687c5059a086417185bd08a6198a0a0c1530f9a08640a080db03da1a4c17141418276054c70a82190dca0b84160835d08a605020a9c6e505c204ec70a82c2828717dc162863a82831c644b5413b8b0e0a9441885c313c1040e13f80b70af503f61a3822f10c9000600087a481df00040eb40e1800224da06fc0011265036e3e687c5026103263ca94de815f01349f840a395c202bc051817b0285028e62b8ae1015e0c7c0bd8c528117243c20140878a6a176a042c22301b620646a18b2727ee187449381d1277901a631c84a100d2361c5998c311a7a324404d882126de02ec037c4891ad501a631c84a100d2157c64b8b371a86026c416936f017612246b740698326128461b82291632306c46d88d310c201bc070806902520842034c63907ba08a460d8c370326236c469886100d2232c45e92530aae12841d98bff010a021c0bd943d12ad021e5ff822909422c642518c0b2c82076415483570d8609cc88e4085986e0f742c085190dee0b5c61686e90e022a7a037c4a1163202ec02c406989422c649da8059891230aa02ad5cd008a064c02a92e118350156ae68055192e20646a14055a7ee249c495887310be4ae40e8805501be2c7202ac8190c3a2c9a022cd87166630c469e8c911042213c0e882ae807b1c443b6803d09a2039405181b5008a251c24c86c301ca04740da876d106a082c2688261007a028c38881c7015a273c1538057005d011636180e5023a06d441a820b04c200f405181c7010a273c153849900a600be53892d90e8d002e056816c8007381c4ae834680030004005841b0c2600bc2fb84090c7500060008003008a3cd2005c00b000601141248f7e801f241c7e2400b800600bc007800b09b23802005c00b00d2000c0008f3501de10b49ae400f8006000403480551db6378c0078ece80ab091c02a400b801601a202ac003000201a47bf8f3f1c16003e0289462801703bc0434003800600bc0a084d102063c4c0e688f5120e022c0e04005837a00540b64003805e134403480f3038e00bc00185f7027600140aa815300d200f4000858f0b221634a3d88d911be48744808911123a142c3a1800b1e62184c20d80590c6e173c33e8555092635ea005c00100d2164c2c78591096612c400580fd0b721b34220800f1d9e3b4c02c85ce801f01a4017858f0b1a0ba426e9505263606643d1856503cd000e001802f1eda1374a3d88d91202022c1268ec2800b000c0008055001e3cfc7b6841d0009003e02a800303aa04ec0a9842f001d015600181d50276054c0008e0b1be6106c007c035000201a402a8e0b1be601642e7800e80b30064004405580024fc402880051e61003e2328df903723842004c05900aa02d2002c1c700d200f40ee800100d2164c2c7859108a651ec46c921d120212cc00580fd087600a40288f2c8007000c034802f006a002400282eb05d203b40379268801317942c8858d02a6529c9384005800601a401e800f0fee01a2001c02f049237f4a3d88d91202022c0048ddc80030004002802f000613447b640038006593c65d40038282000a000c1410002000e0e688f111ce0712000c06908a606ec00088e511b2032447488f30b26163c00185b1087103265ef8f5c800301a422985930b1e1644283840107f60fe400380010b5e49c446c921d087637e40648e6a83ab03cc03441778ed205da0e6c06908ca114c79296151e1900160e6890311ce001401784df038b32ec0e28f20839b0014045802f09be13740e0c24d1d6100268fd823713c100162c9858f0b22070425984b1000a00220e0c5930b22240c48388e711be0fe41fd85af1b3106ee2328068819310bc3194009801216cca4683fa80d306ec06481c1005e137426884d90a9a153c40181e127fa1eec244840d00d106ee06481bb0b1e16346bd41bb8b1e16340648593090a3652064c02f0b26163c2c881bb090e03242688d8f0a364acc3fd9334819306ec0e0802f09ba13447d480c88377121c01784dd09b207340dd81d4839b00bc26c84d10b26163c2c88bbb1b1e351c91c81cd0642344a0e6c5930b1e00bc6a381c10fe60734034849d0cca562c6cb41e39cfe19cc91c41c1820600bc2c7858d09a2136420c81e3038211f427b84f9100607842a884851af507060818451005e134426c841903c648e42c9858f0b1a34546ca8acb288a1d14696831d04ce070218ec02f0bee0c72133c58d0b26040c01784d109b210640f1858f1b2a511469684470e8a2b2c91c8d150846101c20289910e5e0b8c1334423820600bc26884d90832078c2c9858d1ad5078e2c9858f084611f40dd84971ad106ee0dd87fb03c5108e27b899709f1106620c81d58b26164424b81d48833163c2c8858d0f76110c6d04409893a16342c98489093235aa18ec02f0b26163438f87150e32)) (q (ReplayFast.packedGroup 6 0x11740ea905d03ae114482b80830c9a076446c88df127a487421f843d02125a3c29b846d20b21bbca38826920a20b7c0a58739295e051cb004109a0a6418c2f783d1208a1b5444286031142414c83185ef28d21d0c31e810883b351ec82941d793ea1174228905d20a640cc82b947b11b24874b4784c720b10756228905708c2117482e90530be600d493888d9243a5a3c268905883a3325c64882a318f90736ad7826904ea410208cc06512d900ee01d816f0231022626f83ec8077109c01d84290ffe01460278a4a8077109c01d925b089a0142014c01525ba02240d681b5118e00a412f828d020d06e657c827715f5014692780510371063e0c796aa81c32324070400f801e39120c9c1930446308a0dbc04f0385005e23d8fe7036e013c0e181d122de07348a9847b1fce06dc01a80f9053e09fc14590d7002e075422982cb22c507560e8847b1fce06dc07c81cd053e0a2c86b827f22de454c2f9803520b651d47c041d1836e11ec7f381cd22a603e4228861108ca0a7c8b190d720b609fc67e865f112d073623d8fe7007206dc23d8fe7009e126492741b788f63f9c00f8ee2835f03cc02141a9835e06dc4a34197905e0bd20c8c4a10555061e0768364829b3ee4124908682970b7c9e54147883a00320a1c6e323de1d7c77e413b835208e208ec4fb09ee053433e4119884e4caa085c123076502de05b84ef15e502de2c4810b0e2220bc18a95d52c0a168463c86230ef6140408c84a1023a02dc1dc9501172a1a2c0f8411d821616243888315105e16843ed96050c9614fa08cc82f0fb616840e386490549042e0968a248153082408e80150152061a06dc6490625015e852917880ab4244120910e80a700848ec403d90664dfa012c05d06a20d1c39b830107ce1e1a00cc49f0942006401e80f324b607cc0128a3501f2003418a8a8a804b496c25081f31a0e00f400c80f301d203ec30788050ffa202c07c805d2ae221fc1fa8ad32b66050c0068a0f05a60154531850529f212e40a783bf004900f6029925b05ca00f202acd1f003201745319453025a00962ae802480a7006425f403d894207cc683805301d203ec402805d01b614141fa881105fa07847c784b70e550066250925b01e6213424f803d041a341c25081f305e21404307868701f209fcab883f500ae00641bc8055140e202c02e958f02162a14277830d056626a2085c20712ca175a00cc4a107ea183cab882f101f2188c1948a0f18b2006453493bf219a2594828401985da2014343805d0942042c15a940b2772157400c838882170acc096811880af201434382c700aa0de48f9832916a2502c047405581f2188c25080552172494c5038c8480ab01742508abb13ea29dc25d86f9190500f6683805d007a014c9c9884d09420bc428080f301d203ec402880b091607cc25b805500ae0c3416f853f0275015e083812d145d015625083f480a7183c2509570807b01749c9884d09420bc407980fb1a0e04b49c983b910160e5488f89d515360af4188814b139d0096343880b0c460174250849f1a0e00646428b6f195e261c970832d062a182c60a852318c100661149393128a320c5b6933d18260094190832d0e160c54634830b18bd002662c8ce90cd63392001c05700321c5c06980090d92015c3888499093a118c25080990d7a0ef40858003024601a402a40039c0e0a442508003284e014c01e410b877a1d6c38881d52b9a02cc0568123038e0d1c44e8147021655d200cc01901a71264023c6330d7a00dc24c84a1008e004c5054047894201dc34f804680af126425081c700ae00dc03b891709e212540aa405780ae006600c83c880af1b24004845f08c6114c24e84990d7a064417c86c3106a071c02b83450c020dec0cb80d3077658ac538874705ca4b620cbc6c3106a180418a80630eee140454594cd04da0dba02bc00908be114c36486bd03221b0c41a84a10c02381c0cb828d00ad065e36188350942180417c869d01a611c4023834681a7071c40180d30b75064641a86c90d86117c30084530942381c145805780c6010c3bb4053836638541098947060a0d9c4e3819680331b2435e86cb0012118c229849d0932006200dcc59052a2d9200cc4a10032010c1f64019839a006426c82ac8033013c006871700361cfc029804f00ae1c5438887590672131400c85c90462248c0eb86b5032206cc0e8419197a606420ebc4a1082e20042a44019838e270c1d58018839b1c5438b87110e6e3ebc2968bd103990746b37828903230f740c841cd8e6e071c00c83ab1c0e25744e14019ab9a2992005c779121e1cdc52840098912126400581cd0032128400441cd83de58047be863514e1042e4d783ab02160ea2005c49903de1404005849909120732005c499091258040e381d10e221c5cb00800b03ab0e4c1d9957483a31dac21083c8839b1b2425e41c593ee0d2a0e0cfb704ee3eb20ddc6770fb506e6025848282ab012c05a415381124ffa0a0c70f0e0e15ec4d2410b8f1e0e941d38b508207498c12e40e780ba0b740d340db8ed60d4203ac0db00ea47ea06dc0e709b2003203ac0e70e221c6403a84d905c21f5c3ea86e504320bfc1a880db00ba16f42b594e90282042c21983c10ea9039e8fd89e105720d7438c86e51c0e040c06d830700721b9a03ac7d70faa1f1450d91fb02a6) (q (ReplayFast.packedGroup 6 0x30c1df8504812b08240f091f9029200fc04a84550a09031624d801903e2123c115878309420aac3af81c90c46122c24f805d272600940ad81f91836031469b8aa50ab60f5ca0c8d3a83f3128469f415b80ba127c9c9849b0032188c22e84a10fb224246c18ca518664bd40ad8d8a804b128401281ba83e3117424d80f9094207c4192917683e303e422e821c827f07c428080f3094207e41b9849b093e287c09f41f98a02126c24f8a8a83e714041b98a1f156107c6172868e805303b401440f7842a31e4af395bf0c9617e407b41ef88da2b320e7c5ed0449061e172802c828f01742508d891a7e1e9c5d940a9875a02a2078c2df051d014602e91d902461c4404784dd02d203c426884df02f647ec0b7817103524adc0c38051028d061e02e812302d20584092803902de071c50781cf0aba061c45741cfa34a460c1648dd283970cb418d8c08836303cc50741a9803e05de0bb800d1646126c49a41898d1206220d3c689034e072c85c41a78d1249ec9ab418990461aca0b1c5671f9503de10a8615094e119c45983f72a1603da072c1a9036102ae21a83f308ed02a6315803a805b00140b180e4804b322c3928c7c802b476423084a10042126c01688650e9e1284010849b005a219402e80ab069e381c57e8025015218fc1178015093e267ca9783611559005617d80150936008402e83710ca6127c1b083188157069c05484a10042126c0168865044e009402e8afd062a0d040f780ab08921f7c1dd954d1162127c31c9393155a0f5c4ab8747148e0f142af84808157126c01280a9034e200c00a87f901560e3434186390942008424d802d10ca009402e8afd03de177c56885170a4a0c540bc80f3088902ae2508021093600b443285df03de2b4402e8afd004a02a40d385170a4a381c00a83152a9a4a8c0e78991015654bc0c441ef881a0ef20d3c4a1004200b47038025002a01741a880fd07ca128424d80211c0e00b402e80fd2ae20d44054802515fa0c5407281a70776145c292818903bb0d8c3ca808e834f017405480e50942126c0108e07005a03f4ab88865068e0c0c1a8802515fa0c54736883708ba017404780210936291c1ee9453031305e40c481cc81531284010802d10ca381c012805d08c204b41a3822d015100b60f78021004a20140cc849b1c0e0a4c35b827f00ba2bf4aba836f0162114422e826f0c0a390401689df10aa16c44468225058e20740d381dc83df009424d86b71c0e0a4c02e8afd2aea0084079846104de14cc3024025894207bc010886501d20b9401241ef893612843438379062a19940f781bb26d631f20f7c1ef1c0e0a4c24d86b700ba2bf4010836f04d618120f7c0b1101626a40f78e07052620ac172850483df26a4402802100ba26fc1bb8d1f06fe0d1a0f6c06103f907a615280c98e22071c36486c30b0e0f8c56881a12c0a20bc06480030d7a381c0918415068e07a495292bf086d07a638888b909ae18020f3c63900d20114aca8085130e306a062c315091634f42738d6a8187030c06289ce837b35041cc8c3482ab361c3d38d4280e301c40b8853a809b13c448b804d02a904860de802100ba128440588030ff6127c923867b146e04820dec4d918f104062c1810083772f3c64940758d262014418861700ea06ea0dad22913f106b6995800c8087010c006416b84b21e5422b869305a5058e02e816b02c604920c3c04b009e1a720b6c3a903ce0eca002c0f3015a06f400a816d054a02b424c81e9037e0c5c0028b23036a06b40918187037a0054091812d139e0d341ce899f14e100160f481b5035a048c0c38b23037e50fc001800503da12a422f8432800b02b400241ed88a61f9470341e9808606f40df81ad289d018e361806283cf31e422b41dd86f2502c1c741db84ee51ba0ecc39b0709075e1cf83ca83ab1ccc10f415383b6054a0cbc711032d029613880a481ff167407f40018d5200020e0c47f0e41034619680d0834320bc2d0415383d211a20a5c0ed05a1051e10b841e80af015c1238a26821b2b5c9a64109874207e42af866b091a1fbc97a4037838209e413a8ffe805300dc0a98e1d034200a2075d49d06762e1c1978bda81c7145c44f40bd900626ac18782df082902be07c80bc812305840574083811e0ecc01d405b810626e44fa86c30212020c22e8a2304d6436402d87d316921344228864321aa434c071924b03d5016e4fa845d1446020c084826b21b217cc019963711b2237c90e893d00b6043404886430ba21954869807f03d610fc86a8537098e525c00b84e30e9258942ac821b0dfd0246b1b88df127a09ac3618091002e0c6433c81d50d0a431c12087c90fa208645369088812309ac04882491f9502460b8946d028d016e36185f500b610ac1c583c70f922104189405b88a2434c03f963711be24f446c8901243a1b0c00b805b21aa07ac29c80eb0da6190c25890c72a96139410c87c90fa2024420d90d080b71144869921d03ae190c2e8843f087a052c29b846d0daa525c02d90c683af17d4aa587a30f921f4438182c529ea431a0a5c45121a648742f983d10d8610fc21e88850a6e11b4301814b0e864a720a5c5f312d21bec16787a3218e2b1ca38805b85be052c39c94af00b619f20eac6cd0a4e2b1a0a3c26b0a8900b606b802d013d042623089f4810727d423089f52066) (ReplayFast.packedGroup 6 0x36454c8b9d103623fc0b2818b1a72193c4a340d9818a03642ac84a1049e1614245849b0012530c28080f111fe1e9c07b81471afa00946ba40f7a60e23444a888cd129219ac32885cd0d5e1bcc6b68d691ace188c44d40f18916126c060805d094208cc5d9857d175503662c2849b0012017407894c3176e004400e80f308d610d400c80f1260e234c464849f00ba126c09587470a0203a407d8107091603e425087a71ade36346c5868909d64e9423a8735004a188c65f83f316e62614373800d01fa0ac2062c49b01824b946a180c125ca1284245849b018a07fc69f968d1a6d031624d805d1739030607d80f300320de41be8585258102760e882288013126c00c84a10012027400c849f0942126c24595c919c63344672857d19b9027600c849b18b1025607d80e9003a006402e834705fa046c3c381b080f7053c1a3402580321cd49fe84b902a651141d5402180321a3a00ec0210936005400c849f01f20174079800d0a0214fc00e401980f61c74012801900f6347c07c80150936160c1f381210019006624d807b004a127c07c805d012a003400c853505be49444b9813e812b0b94012c025002a1fd403d4025893601ec07c800d004a131c010807b0032127c02e8535058e0044250848b08ca147c4b9805b03e501ee24d84a1012a01ec24f8d82812b01ec096849b0063127c04a848b093e1c2c02e9393013a00c49a6409d893e34f203dc49b013a04b4062807b0212157c40c81f880f7128403d80bd817a309203dc05d093e4e4c250849b091601ec33580c0813b04b404e80d9093630da04ec4a1013a358a06cc12d00ba127c9c980c501ee036424d8bb681ef128412785ab1262235491b80f18936350a06cc0c5025a004424f805d0a12126c2808d431b1a1d1c40c871728a60f72062d35b025a08a49fb893111aa3e84061c49b18f9030606180c104520e5c2be8c2a818718e42be8d6e8183157c1cc810c817b126c60d8c7d013f04246a1409d894206ec24d807b1b1502565758c9080f70e5c970855f1865012619e9252807f14042158a8a80573fb47f081631f55007602d8a8a8033007400a8018803b20bc38980fb0056269c1ec890f02020e9c1d1803f07860074248403f81e6347c00884a1007d00ae68f83130f2a03cc00884a1005600fe4328021018100ae07d8d1f105e0c4c3c987950c46071c07985290a02127c25085df094a18540128379074e04ec05e812f08aa10d4245811f034a00ac99e925300631a246b5402b9a7a34dc41481a6804b1354ae040198e260b9426a87e28023135c0e3849b08b6117c07c84a1005600447d980190b8208fc81540198022006404a4011803200ac018803f07e2126c25f802508b6117c226845d0916127c07c805d0942137c26780490b821d7c08e82f70f661d1c05080f105ca004444e850480930454568854d07b900660158031007e126c25f802508be117424f80f900ba012426f84cf025a141400c9239022a1d1c3d9814c809312fc07c802b08b6117c00c8570805700c4012849f00ba00ac13c8adc805700ac25f84cf025a48e4282402b89be00c401f83f1097e117424d849f00ba012404e809f00f61d1c01580a080f712fc250819107de01ea04fc4bf007e1d7c018848b013e133c08e409f897e03e424d84a10b82017424f83f108b60f5c4ab8399215600ae07480fb005502760248095899e00fc22e811501f200c41f8845b0936127c02e8095102e1d1a04ac4bf0936116c24f80f900ba03a407d833105ca205c1eb89570732291a024c4bf01f200c401f83ef07e2009422d844d08ba126c24f805d01d203ec04a804912ae067c19882e5014214bc3d9874680930fbc25f84a10092064403dc02507e2035c0a18f6f00f5012624f849b08ba113422d803f022a012203dc50500f60b1c1424095894222cc07b804995a20f74267854c8063126c22d80f9094200c42e08049202608fc85b404981f603a407c844d08be009425f849b007e00c449a84a10b820fc400c86ad0e86017406b8331058e02540244031813a009422d844d01f2035c267803104f22a9c061809f161e403a061d1d30492402a04fc64513ce3b0204ec45f01f23ec4124907c812b0b1c3d986ff01b2258a024d1d5107e420201fc49b097e0c5422f844d08ba127c02e84a101ae00fc31f8351058e0afa01fc4bf099e126c24f805d23fe48e42794025804a0c5422e849b01f21284192802508ba03e415b8247004b07c426f845f089a117407c84a101ae00fca668025203a3edc806807f00920a64163836d05f61412024c4a506b100ae1728330804b117422f81f1007e012401580f9299a137c22680d7049247ac8eb85f100fe00940cc809f10a2486c3088a152206027467e92af058e0b3c13f8353047644e2012c45d007e092422f80f9299a126c245849f00ba4e4c703828b142a0092024c249210900fe22f845d093603e425085c1007e3edc11f902e807f07c400c849b094209f415585c1091e072422d845f089a117407c8095203640348048fc7295a01fc02480e901f6030c0f0803f099e066c80882db04863f6a061c45d01f2116c80d90170936127c02e95e12a72255c0cf803f030a0b947ff409583e20064250849b0b82116c22e80c5047e430200cc4a1093609f41fa848f0ebe170400c845b08be113404a8209025a)))) (q (q (ReplayFast.packedGroup 6 0x4b6c41e818e812b080400e8d8d079a234c49688c90186122424e8d6f1b0e0254a1a89870a0226242ab814529c212e4437880301561532061c01d093a361c4c3849d012a026609183dc812b36340aa8bb68033080c0fd80191a7a12d45ce408d8aae057c40d406ba60e57e4469850100f623249d2843526b211ac40084cd15a1017628080610942071c02e80491661018600482a4801f00141248099006e00cc22793551fe900160469185000a030c8a4801523563e6c46e926111c6215c46c921d0132076c0358ffd001e00cc1e88095232601fc9aa8eab05e63b0492c868903ea0184909883b12aa21e40be4095801e113c8d2400f80d655d404a90e72c5e031400791ac818b02348c280050186452400a91ab00d602640ed9575012a439c7cd88dd24c20a2c004925f0701003e8c5808d230a030c8a484d908b2467c88d800f09a2465a04ac06b000a02640619149002a46ac0ed808d230a55d47fe80330bd60f4403e84af040a46b493c845922363e6c23991fd03da2362046c03b01190016836800508be4612002c4630186452400a80950009030e533806b80764614035822104360b1c051914880d7394402681cd03720054061404d807203b4026806b2936048c0b081690249030e3088a4a800b46ac8d28009235a1ecc01a80c121ce4b7401480051ffa09148a440c182060fa2046ca65002a46acaba84d709be133c26d919f235a465c0d58a470fc61ecc0468413253102368c584e507d635e203bc123093201da00dcd4100363612028c6c9018a030c3618a150182122402880770942048c0b88039012205a41f682eb011a031c12d83a8811b0234063930b131a0992063c08d01aa0f7a062c247013d014604f80c5003a01dc0948050818b1b2404f807702e20fb400e40c3813e000c00e40c1803a027e023805b0d861774250891727f62a6c3658131013e381c14680c10186276c088897081870b6403b40c1813e02f624e80b18942079a053c077175212247d7852128c1027e0918077894201da04ec1c714220f3c24a8086812b0ba4016407b8a022acc6b58049116901763308b0a8093062c09593dc807f00245934025986a30b461885030539008e2448d36804318e4529401d941204a4199401b837a4ddc61a401983ea080460d4011847a3f22004c01b0012006424f805d0936122c0108025062a57e401f800900924b14008801d0042006c0128315130e155c058846b257e57e4280849b003212843478e6f18f239b42d688650cea008a024c0210036009418a89870aae57e4280849b0012007400c80490d1e31e473685ad0821012600d8021004a0c54afc848b0936002400c849f00ba00fe07381c50e220022012c0210036002400e801901f2017401280b7144a1ca40068e070e6e1404a80925306f207740a08938804b03e400d8021067a57e2011c01d0012006420880e901c900862458009003a00640088583004600844178711143639bc28284110f221e5470382090162060c063846b06d20a5c18080ca804700242c1848b0936007400c8011093e017455d8023004a00c4079846b00b600fc38092be807f11ac5b9805a806347fc29a8016804b295c545402380ba127c00c801d00122aec2c18011105e1c4450d81a1021e10443c887950162060c02d803e8037127c00d849b1a79006e02e801b09362e7200dc0190036126c668401b801200c42c3801d00620024011871101d2017405b8209004a006c0ff80112bce1e4c024807b298224a443580e50266056203dc50109c100c601180090b060024417801d00321c442084025803607fc24f84a10062355403d86ed184a0094aad855b03021f9c4388873122a249c2a385a50956140491c838280f700242c380090046007438895e7038e128427f8d3e80931c44737882f014e053c0724031803a008c0cb80088047006c00c849f00ba128401180eb1ac254ec0188d5511fe353c9e884b90a2a122c0f1895a806312840118d61093e54ec02e801901d6006c01888ff1a9d00c6004849f09423584a9d80250916006402e849b258a0d443d5402589421bb4b438c24804700940ff94c112562544250849b0916350469b8af50311006e0ff84a100360094011849b091634dc3448af52171008e6b080231a09009624d94b68037006428280c3001200740cb801b0032017425080b70636072c5ca8d0107365a2200dc0090e2220bc071801d00ba03cc07d805b02a2160c2184009801213bc004801900ba009424d801a804b006402e849f00122aec01280190012023c07c83150091009624d849f1a7a128404a40098942009424d807b001200c404ac0bd0942027c69f4031893e12840188d5a801302542ab849b00320094047849f09424b9400480311899002602e849f004a4e4c00c808f078a234c43c80950aae4b9424d80090062127c02e84a117aa36fc0eb856d1b690256008801d01e611ac2458019004a0ecc03d85dd00320ecc00e81b1012a2b3a03dc49f004a126c04e402581e6007400894a1018a126c06080fb093e03e402e844f00f6294c0bc8b130a0200943f8407b889e031424d849f00f6513c0c58b1280f7017424d849f018a03a400c8787151601ec53140c58916126c24f805d094203146c18d6b0d1234f46c3866b2b4103160798011003a126c07d80e9093e0174250824f018a) (q (ReplayFast.packedGroup 6 0x55d40008015058e3ffc0078ffb0086001c7e6846b2c5e0a2c7f9804707c200b47d680151ffe001c7e68033000a179493888d911ba239493083811bae19c480085b50f460ed43a18ab724da08d402082fb03de24ea007c02d1f5a011c53280151ffe010c00a800e805b012416381af005a0032024c001008f1b24030404380124bea003c6470b463fc2000ca652aea000400a8fff000e00142f380431f5a49e4444926124ee3fd42268a6a808700547ff800708be29aa003c6111425000653280151ffe00142f3957500121a9431286292446186c7e680471c0e09fc149800719ce0164000804307aa01247fa83d1089a3fc2000c0151ffe1aa435385e71bce037c3c183bd200224e4368800114be012202cc00910b2037458d40438db21b5c7eb81171fed001e5328005048e55d42f386a5002a3ffc35386a90c4a18a4703827f0012488c7e6861b000e0d049038ff307a6010c024c647110a220c44388992432073a021c2db1fae1b5438b9000800f09fc00480151ffe1a9491180471f5a3f346f3800705f63f5c02180490dba1b6406f404987aa114c7fa40438012216446580dd1a962cb2003c0151ffe191c6f392071fe60f4c021888724362394442825304a2254c00380810f120ffc1fe872d01c211e2021c8910085011eb148fcc8087117c7f8402580a614c200dc5830d86128424c801b0fc6052c0128042806314041bc8a52804b1b0c00d81870fc5006e703801b0006126438e802380320d2200dc1a90d2e114c24e80030932128402383c905220a2c00d80ad0166027405a401b808e0f2400d87c50f2a1c741b18a64803720c40e386c304ad006624e8019003605ec00e401b80320c5400d80090bb614045938d3d004a2e7405b80651a86207c3038022803300c400d8009164e34f400c8059173a01940248d410192350c40f93171a72122469b8607249a140442f85db247227e44958341245202342d44059824600c2024c097287500c600d8d3d18360094024885f12560164066803080b3006c9fb851d1a85012600d8c1b00122c9c69e84891a6e4ed404d8c7c8063350448596530a0254ac9e88d3a804b002400d8193164e2e740328025249a008a012c01b173a306c69e8009164e217442d885f10d621cc49593f72876350c6a087370d92269c668805d02ae556c28083d70ade34ea00dc0090036009418a803100b2024c24e8b33176230c4032804910be23441e283cd072203341a08ce280bb1b0c1bc816b017d016624e801b006230c40048b33004a0d0c06680588063048c01283150036002424e8b33176201942448d6b01761c9c08280cd0192361a012c01b004a1d0c413801d0062048c24e800916660a1c5d885c700ca174c46781d310d6057428085da80630094413801b001200c424e8c3100b312246b580bb01550126926806e804b009400d800900922cd4599852510910126012801b0402012409195d51b0a2ec4064833700ca1b246c381051f5e20840e981368093009400d80590092009400d883500ba212436487790a4a2cf202ec8352c9214945d88c310a2e019406881391ae50166024852d1091009600d80090e6e00c40128049893a3612018c49d16650096012812309121cdc00e88270e82006c24e8d6b013230c2012c737003a1d0424e80308037009400d812300b1009602495f90a0206b400dc0492bf2140400d80250d920a02012c0492bf2261c2ab801b0d86071c012805d00d60cfc52785011062115c098879301fe48e424481b480d70124afc89870aae006c2ce86c323fe1224061405d8d86048c3a98350804b20b402495f900361e8c2ce80090e8200948ff4059905a0124afc8501130e006c3d1859d0012016402e8741004b01b4244802480bb140402c855710621b0c9b9806b00ba53bc03a81310f2603fc24480ce80d71b0c15d807508ad01762808557136203fc3e782f480b31b244eb404980360c5400e80c90d921cdc7d783d90c42140405f92528037006c0918009105a02542ce8049003a261cafc85590a0247fc24493d11ad22cc408c8726809320d439b8049062a14fc3649410809300244168095130e15640248baf1662019424487271ad1012600481c72bf2140439b80c7068220b404a89870ab2155c001883500361674361848900ba485c03d80bb0092174ca7e85d90eee01ac3978b750d2608bc4ae88931e02102a00dc009105a02549cb8b190036032c1088b4f066e1c9c02c401b801220b404a93970b3a007400d89872bf2140c3e3850127a230b2065c009105a02549cb80c501960cac3e38bff25c2520c33f40cb818a0c54004882d012a4e5c0e3812301960cac39b92db17fe031c15985010cfe494a065c31f1815031e41a877f06d618c431686b90e4629ea062c0090b3a048c0f34095812a2cda061c5010e8227dc7b780cf25120d4450695c08093035c0e38727130e0a8c08c8049042102ae4278c90804b080400e83cd11a624b404a9681018602ac0918024818735b46b5852b1acd02ae00e80998176213c3f48a8a812b0254244849d1ade361c05d85d3176e02ac0618099130d02ae2448d6f0176174c5db849d1b0e025409a80ab01870c54195831f19d2344439b852d0e2e0daa055cd790176174c5db8201076e0f344c384c111a6155c4648123025230dc0ce80ef09da04f423b8d11086a) (ReplayFast.packedGroup 6 0x26000800502460c9c05e400580020d249958cc9005a0e1c7de40018012001403b806f00061b0c0058a0f02460104000801b2b99002e00280770d9220d400a828b0026003426c800a8027004c002401b825a001200ac6c9000a01dc7de80138246006409683468013002400280770026007400a4009802a1274002806f00121b2403b8013003618447de82e700721ecc2c28fc2803b000c36182e5140d006e36194cd0c22006a00ac49d000a01bc0048019091231f46338c91063e031400a401b80061b0c1ac8249142900560128c7d191601044f44013800a01dc03786c9006620d400186c30216006c00a8013140d006e3088af100363ef200ac00500ee0074009c019068d001600980050a02127400186c3002a381c145802f0e220ecc5078020805f00bc00a86c91c0e00c4009803305160014280849d00061b0c038804f140e294a017c015000a00cc3b08807000a01cc00a86c9007d00560178379000a127416380150a02047c5298069008900be002849d058e005400985010042000c3618611141d004e00286c9093a00640098fbd062a00bc1638015017900bea2f8fbc802702bc002c013000a00bc00640138d920fb418a86c3022a02f2002c6c9265600140b783ec800b1b240198013089e017c002883500061b0c352802f256e014400f847103aa095423f803708dd00be3888042802700bc3648033106a1b0c01d8013007a010c95b403d88e20ef412a83da80274cac00280030d8611ac364803d0f7a004c41a818d00d500de0b985a30c8600da021c49d062a02c201ed51f265600cc3648489014e2ea4a3084bd077a538432e402f8d861b242ab802f00771c440fb402f893a01a2002c6c9106a1b0c226845b000a00bc56887770fb61cc439983ef009201d44e58e06805f0014313803c800b00ec364800500621c5c03d803b007a1b2422d849d089a20d43618ad10eee58ac398873300860d141f78075005e0a2c75440438d9200ec01fc031000900ee01e87bf007601ec041403b8d9200cc0e1803d265605d4131804b106a1efc0b3844d12e200fc01d8776807f1c443ad84c2807b1b24044403b87de018a01cc7a1114900ce34b8e0680630de4018400f94b2003a00ec0a3001f0104007401b95b20d42001c0d3000500266a18d87105a0022001c4990006006c00e8019069d006e24c801d02460c5400d80bc803b000c00e402d8d86003c1ba8040803b126424e801d001a0f247038291051600cc28086c3015a02cc0918a8b00b20dd401681b28067006c019849d093202c2019c499003900c603d808e8057003c015809f00c100ae030800f265600e40b4844f000e122401483db001e00d422684512386493c13186a5009e547c93888dd24c200ac3dc81c0805749c446e92610d4a39440e08a4b058e375c33886430f4651942254029801e013c01c924e803f1274361801f000e0f84384846a804f1b0c35281c126aa00aa00fc04d001d001e003801f001d001e013800f0062009c007800722b200a478e803b0c22433c0198e068077009c0b940338c8e01f413f8253243624fc021926e8063013482940298052119402940298cda00a41d7402789ae009c0078079036e109c22f84db09be083c995844d0056191402b83db0f660cd40b4805d0386012c4a38123099e04a453f935100620b54167803d007601541af80a88063109c00b807909be0fb40ef402ba13609048b24027801e117403c81b70381003e0078fe11602009c7f7802b1f56199401885ed001e3f8426d84cf1fd22a847f2844d1fc619140f59215245500c60078fe108be280a015c00f08be3f82013c00f09be3f82007c00f000e3fb2007c3e1006600ac7d580270bd619945018031001e2a84b1b81951ca223747ea82d524c20004915835d257e3f8a019c1af0019009e332844f1fc600cc0df84d3006a3fbca3d88d911c6486c4479227000259447e5802701824abc72887a306a60b1c1d84033889e3f8c32284cb09ba3fbc7d58f9b11ba498413d8fe500fe236490e843f0a863aac47188570066155c3328a0310d20bcc05d8354805700ac7f7817700623ef2015cfcb1fc23eac257807d04e600cc2f586651f3647f401593cf11b223740bf921b014a3e0405c835480633f847d580310d4a12947e5829b11ee3e02018c6651f56280c7f084ad0c223f2a00ac5010a520054037800700f60de4388882f13f62ffc67185570ab61f6c3c98ce0802b14a40188e070a5a018434b8067134e01ec0378501000e0de40cb803f1a7a25dc02388d310c2047c5d892a7002900fe929811f1a7600fc04d805a806314a4018807b800e028203ac6c313a501c641a808a80cb0b1c0f2404580ca011202dc1810ab6388a029c05300b50026004809480df00240f4406d801201c2035c1c70645019e0e380da80cb0024042405d80120242022c009008901660048086802700240094049838e2702023c00900cd010600495d6806f071c397402d838e0f3a012c009163900560048b328023023c0ee87e0800b00041248004801f3ef40d4958500223fba003c6c300c100060008ff1000e11747ff400780023fc42268ff5000e3fec0168fad008e2994aba8665006e19142678ff703d623d490e8907127e068c07a8fd708b24002003c00108b63fc2000c02d0002009401b400187c200b47d6804714ca))) (q (ReplayFast.packedGroup 3 0x4cac00186c3144a27d400740058016048c000834900120c0c0028e070d2e201a005ce07000a048c00586c30d2e13640b684c90009002e0048005000212740068077144201441d983a9014620c43ca8457002e09543a087e8800f017c00383e100061b0c015846a801300240028001093a1b0c35286c90016017ca8f807700a200440e086f50fd252bc45b8007006a009c6eb860d0c861e8c1d8870105050046005807700d9002e1e480098002008a002c0190d920024000832710620d2400186c30bba381c34b8c59000a019409182ef0452002c014828b00be044c0ec8a648017000c36185dd2142292c00f844f0021) (q (ReplayFast.packedGroup 1 0xc3618fbd070e281c093400780a20064002800100122974003400980be00640008a5d000a113c00f4005800200641a7812900121844000800506a2) (ReplayFast.packedGroup 0 0x3084990d9200140038005001a140400c8001093a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35618 : (runProg 6 (evenMask 217) (s35618,get4 s35618 0) p35618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h74 h82 h84 h86 h88 h96 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3252 127),Z6838,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z4172,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1791,Z5109,Z1791,Z1791⟩,⟨(R Z2593 u82 82),Z6011,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z206 1),Z3464,Z7030,(R u1 Z206 1)⟩,⟨Z1141,(R Z4476 u36 36),Z1141,Z1141⟩,⟨Z2015,(R (R Z5367 u86 86) u96 96),Z2015,Z2015⟩,⟨(R u102 Z2793 102),Z6287,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3697,Z7482,(R u1 Z424 1)⟩,⟨Z1375,Z4728,Z1375,Z1375⟩,⟨Z2242,(R Z5603 u96 96),Z2242,Z2242⟩,⟨(R Z2989 u42 42),Z6524,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z622 15),Z3881,Z7692,(R u15 Z622 15)⟩,⟨Z1504,Z4973,Z1504,Z1504⟩,⟨Z2390,(R Z5782 u36 36),Z2390,Z2390⟩,⟨Z3123,Z6680,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3268 63),Z6883,(R u65 Z28 65)⟩,⟨(R u18 Z881 18),(R Z4282 u86 86),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z1854,(R Z5143 u96 96),Z1854,Z1854⟩,⟨Z2645,Z6043,Z2645,Z2645⟩⟩,⟨⟨(R Z270 u38 38),Z3539,Z7340,(R Z270 u38 38)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4536 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5404 u86 86),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2852 127),Z6338,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u74 Z497 74),Z3749,Z7588,(R u74 Z497 74)⟩,⟨Z1400,(R Z4816 u36 36),Z1400,Z1400⟩,⟨Z2278,(R Z5660 u96 96),Z2278,Z2278⟩,⟨Z3013,Z6559,Z3013,Z3013⟩⟩,⟨⟨(R Z692 u10 10),Z4020,Z7725,(R Z692 u10 10)⟩,⟨Z1520,(R Z5007 u96 96),Z1520,Z1520⟩,⟨Z2467,Z5853,Z2467,Z2467⟩,⟨Z3175,Z6708,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z88,Z3321,Z6943,Z88⟩,⟨(R u20 (R u18 Z974 18) 20),Z4348,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1897,Z5179,Z1897,Z1897⟩,⟨(R Z2699 u84 84),Z6090,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u15 Z320 15),Z3593,Z7393,(R u15 Z320 15)⟩,⟨Z1285,(R Z4580 u36 36),Z1285,Z1285⟩,⟨(R u106 Z2116 106),Z5509,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u88 Z2898 88),Z6438,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z543 79),Z3813,Z7635,(R u79 Z543 79)⟩,⟨Z1424,Z4896,Z1424,Z1424⟩,⟨Z2304,(R (R Z5715 u36 36) u96 96),Z2304,Z2304⟩,⟨(R u127 Z3063 127),Z6592,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u74 Z716 74),Z4072,Z7762,(R u74 Z716 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5035,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z5891,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3203,Z6774,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3397,Z6980,(R u20 Z147 20)⟩,⟨(R Z1071 u86 86),Z4420,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5337 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2745 113),Z6254,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3639,Z7436,(R (R Z378 u24 24) u40 40)⟩,⟨Z1321,Z4684,Z1321,Z1321⟩,⟨(R u106 Z2183 106),(R Z5546 u36 36),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2940 113),Z6482,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u74 Z593 74),Z3848,Z7661,(R u74 Z593 74)⟩,⟨Z1480,(R Z4939 u86 86),Z1480,Z1480⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5750 u96 96),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3107,Z6627,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z747 79),Z4119,Z7844,(R u79 Z747 79)⟩,⟨Z1712,(R Z5073 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z5982,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3227,Z6819,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3256 127),Z6854,(R u1 Z9 1)⟩,⟨(R u79 Z786 79),Z4180,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1812,(R Z5116 u96 96),Z1812,Z1812⟩,⟨(R u49 Z2597 49),Z6018,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3491,Z7295,(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),Z4498,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5372 u86 86) u96 96),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2814 63),Z6292,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3716,Z7569,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1383,(R Z4740 u96 96),Z1383,Z1383⟩,⟨Z2261,(R Z5607 u96 96),Z2261,Z2261⟩,⟨(R u106 Z2994 106),Z6535,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z647 79),Z3886,Z7697,(R u79 Z647 79)⟩,⟨Z1508,Z4977,Z1508,Z1508⟩,⟨(R u102 Z2394 102),(R Z5786 u36 36),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3137 63),Z6688,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3272 63),Z6927,(R u65 Z34 65)⟩,⟨(R u20 Z922 20),(R Z4296 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1860,(R Z5147 u96 96),Z1860,Z1860⟩,⟨(R u20 Z2665 20),Z6060,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z275,Z3553,Z7348,Z275⟩,⟨Z1236,(R Z4544 u96 96),Z1236,Z1236⟩,⟨(R u104 Z2081 104),(R Z5408 u86 86),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2870,Z6348,Z2870,Z2870⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z3760,Z7604,(R u106 (R u74 Z501 74) 106)⟩,⟨Z1404,(R Z4853 u96 96),Z1404,Z1404⟩,⟨(R u106 Z2282 106),(R Z5670 u36 36),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u63 Z3024 63),Z6567,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z696 u10 10),Z4036,Z7729,(R Z696 u10 10)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5011 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2478 u40 40),Z5857,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3184,Z6716,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3325,Z6961,(R u1 Z104 1)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4370,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u102 Z1907 102),Z5183,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2712 49),Z6095,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3613,Z7415,(R u79 Z335 79)⟩,⟨(R u18 Z1290 18),Z4632,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2168 106),Z5519,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6448,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3823,Z7640,(R u79 Z551 79)⟩,⟨(R (R Z1442 u84 84) u96 96),Z4907,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2319,(R Z5730 u96 96),Z2319,Z2319⟩,⟨Z3085,Z6600,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z727 15),(R Z4080 u96 96),Z7775,(R u15 Z727 15)⟩,⟨Z1629,Z5045,Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z5934,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3212,Z6778,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z172,Z3433,Z6987,Z172⟩,⟨(R u18 Z1081 18),(R Z4432 u36 36),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u102 Z1970 102),(R Z5348 u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2764,Z6262,Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3645,Z7442,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u74 Z1330 74),Z4694,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2193,(R Z5550 u36 36),Z2193,Z2193⟩,⟨(R u113 Z2953 113),Z6491,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u74 Z602 74),Z3860,Z7676,(R u74 Z602 74)⟩,⟨Z1490,(R Z4946 u86 86),Z1490,Z1490⟩,⟨(R u106 Z2375 106),(R Z5763 u36 36),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3111,Z6660,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z751 79),Z4136,Z7849,(R u79 Z751 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5077 u86 86) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2546 49),Z5986,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3234 63),Z6825,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3260 127),Z6872,(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R Z4258 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,Z5130,Z1817,Z1817⟩,⟨(R u113 Z2622 113),Z6023,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3498,Z7320,(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),Z4506,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2063 104),(R (R Z5378 u36 36) u86 86),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2834 127),Z6312,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3729,Z7576,(R u65 Z447 65)⟩,⟨Z1392,Z4749,Z1392,Z1392⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5616 u36 36),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u106 Z3003 106),Z6545,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z658 79),(R Z3986 u86 86),Z7707,(R u79 Z658 79)⟩,⟨Z1512,Z4985,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5824,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3152 127),Z6695,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R u127 Z3292 127),Z6931,(R u18 (R u1 Z41 1) 18)⟩,⟨Z962,(R Z4306 u86 86),Z962,Z962⟩,⟨Z1864,(R Z5153 u36 36),Z1864,Z1864⟩,⟨Z2684,Z6071,Z2684,Z2684⟩⟩,⟨⟨(R u102 Z288 102),Z3566,Z7352,(R u102 Z288 102)⟩,⟨(R Z1261 u17 17),(R Z4552 u96 96),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2104 u42 42),(R Z5413 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6411,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u74 Z506 74),Z3764,Z7622,(R u74 Z506 74)⟩,⟨(R u20 Z1408 20),(R Z4863 u36 36),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2287,Z5696,Z2287,Z2287⟩,⟨(R u127 Z3045 127),Z6579,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u74 Z704 74),Z4046,Z7735,(R u74 Z704 74)⟩,⟨(R Z1551 u86 86),(R Z5017 u36 36),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2510 49),Z5861,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3192,Z6726,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,Z6971,(R u65 Z118 65)⟩,⟨(R Z1045 u17 17),(R Z4384 u36 36),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5189,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2727 113),Z6234,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3617,Z7425,(R u79 Z344 79)⟩,⟨(R u18 Z1299 18),Z4640,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R (R Z5532 u36 36) u96 96),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u49 Z2917 49),Z6460,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z562,Z3829,Z7646,Z562⟩,⟨(R (R Z1446 u84 84) u96 96),Z4913,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2344,(R Z5741 u96 96),Z2344,Z2344⟩,⟨Z3093,Z6612,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z732 15),Z4100,Z7808,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5049,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z5956,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3218,Z6790,Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z189,Z3451,Z6991,Z189⟩,⟨Z1085,Z4454,Z1085,Z1085⟩,⟨Z1990,(R (R Z5353 u36 36) u86 86),Z1990,Z1990⟩,⟨(R Z2777 u38 38),Z6272,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u88 Z393 88),Z3663,Z7460,(R u88 Z393 88)⟩,⟨Z1343,Z4708,Z1343,Z1343⟩,⟨Z2214,Z5572,Z2214,Z2214⟩,⟨Z2961,Z6497,Z2961,Z2961⟩⟩,⟨⟨(R u74 Z606 74),Z3866,Z7681,(R u74 Z606 74)⟩,⟨Z1495,(R Z4950 u86 86),Z1495,Z1495⟩,⟨(R u106 Z2381 106),(R Z5774 u36 36),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3115,Z6667,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z757 79),Z4144,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5083 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5992,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3240 63),Z6829,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3264,Z6878,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4266 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1849 104),Z5137,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2633 113),Z6028,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3525,Z7333,Z247⟩,⟨(R u88 Z1218 88),(R (R Z4514 u36 36) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5391 u86 86),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z2846 127),Z6328,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u74 Z488 74),Z3742,Z7584,(R u74 Z488 74)⟩,⟨(R u20 Z1396 20),(R Z4758 u36 36),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u106 Z2272 106),Z5641,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u106 Z3008 106),Z6552,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z671,(R Z4006 u96 96),Z7721,Z671⟩,⟨Z1516,Z4996,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5830,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),Z6703,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u127 Z3298 127),Z6938,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z967 u84 84),Z4316,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1892 u38 38),Z5166,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2695 u84 84),Z6083,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3578,Z7389,(R u15 Z308 15)⟩,⟨Z1273,(R Z4568 u36 36),Z1273,Z1273⟩,⟨(R u106 Z2110 106),Z5418,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u104 Z2891 104),Z6428,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3774,Z7630,(R u15 Z519 15)⟩,⟨(R u20 Z1412 20),Z4877,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2300,(R (R Z5711 u36 36) u96 96),Z2300,Z2300⟩,⟨(R u127 Z3056 127),Z6587,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4060 u86 86),Z7743,(R u74 Z710 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5030,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z5865,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3197,Z6730,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3392,Z6976,(R u65 Z129 65)⟩,⟨Z1063,Z4408,Z1063,Z1063⟩,⟨(R u102 Z1960 102),(R (R Z5330 u36 36) u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2738 113),Z6246,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z364,Z3632,Z7430,Z364⟩,⟨Z1315,Z4676,Z1315,Z1315⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z5540 u96 96),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u49 Z2927 49),Z6474,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z588 u10 10),Z3842,Z7650,(R Z588 u10 10)⟩,⟨Z1470,Z4918,Z1470,Z1470⟩,⟨Z2351,(R Z5746 u96 96),Z2351,Z2351⟩,⟨Z3100,Z6619,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z742 79),Z4110,Z7833,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5053,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z5972,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3223,Z6812,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z193 u84 84),Z3456,Z7008,(R Z193 u84 84)⟩,⟨(R u18 Z1095 18),Z4466,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2001 u40 40),(R Z5361 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2782 102),Z6280,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3670,Z7466,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1366,Z4716,Z1366,Z1366⟩,⟨Z2237,Z5577,Z2237,Z2237⟩,⟨Z2983,Z6516,Z2983,Z2983⟩⟩,⟨⟨Z616,Z3875,Z7686,Z616⟩,⟨Z1500,Z4967,Z1500,Z1500⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z5778 u36 36),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3119,Z6675,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z762 15),Z4158,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),(R Z5087 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2570 113),Z5999,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3248 127),Z6834,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3253 127),Z6843,(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z4174,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1796,Z5110,Z1796,Z1796⟩,⟨Z2594,Z6012,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z3465,Z7031,(R u1 Z213 1)⟩,⟨Z1142,Z4482,Z1142,Z1142⟩,⟨Z2029,(R (R Z5369 u86 86) u96 96),Z2029,Z2029⟩,⟨(R u102 Z2796 102),Z6288,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3699,Z7486,(R u1 Z426 1)⟩,⟨Z1376,Z4732,Z1376,Z1376⟩,⟨Z2248,(R Z5604 u96 96),Z2248,Z2248⟩,⟨(R Z2990 u42 42),Z6527,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z634 15),Z3883,Z7693,(R u15 Z634 15)⟩,⟨Z1505,Z4974,Z1505,Z1505⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z5783 u36 36),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3124,Z6683,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3269 63),Z6917,(R u65 Z29 65)⟩,⟨(R u18 Z882 18),(R Z4290 u86 86),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u104 Z1855 104),(R Z5144 u96 96),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2647,Z6044,Z2647,Z2647⟩⟩,⟨⟨(R Z271 u38 38),Z3540,Z7341,(R Z271 u38 38)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4538 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u104 Z2073 104),(R Z5405 u86 86),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2855,Z6340,Z2855,Z2855⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z3756,Z7591,(R u106 (R u74 Z498 74) 106)⟩,⟨Z1401,Z4820,Z1401,Z1401⟩,⟨(R u106 Z2279 106),(R Z5661 u96 96),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3018,Z6560,Z3018,Z3018⟩⟩,⟨⟨(R Z693 u10 10),Z4028,Z7726,(R Z693 u10 10)⟩,⟨Z1533,(R Z5008 u96 96),Z1533,Z1533⟩,⟨(R Z2475 u40 40),Z5854,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3177,Z6711,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3322,Z6944,(R u1 Z91 1)⟩,⟨(R u20 Z980 20),Z4356,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1899 102),Z5180,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,Z6091,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),Z3594,Z7395,(R u79 Z328 79)⟩,⟨Z1286,(R Z4584 u36 36),Z1286,Z1286⟩,⟨Z2135,(R Z5510 u96 96),Z2135,Z2135⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6439,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z544 79),Z3814,Z7637,(R u79 Z544 79)⟩,⟨Z1430,Z4898,Z1430,Z1430⟩,⟨Z2313,(R (R Z5716 u36 36) u96 96),Z2313,Z2313⟩,⟨Z3071,Z6595,Z3071,Z3071⟩⟩,⟨⟨Z717,Z4074,Z7766,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5042,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z5906,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3208,Z6775,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3399,Z6981,(R u20 Z155 20)⟩,⟨(R Z1072 u86 86),Z4424,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5339 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2750,Z6255,Z2750,Z2750⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3641,Z7439,(R (R Z379 u24 24) u40 40)⟩,⟨(R u74 Z1324 74),Z4686,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2189,(R Z5547 u36 36),Z2189,Z2189⟩,⟨(R u113 Z2943 113),Z6484,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u74 Z594 74),Z3849,Z7662,(R u74 Z594 74)⟩,⟨Z1481,(R (R Z4941 u86 86) u96 96),Z1481,Z1481⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5751 u96 96),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3108,Z6628,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z748 79),Z4120,Z7845,(R u79 Z748 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5074 u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2543 49),Z5983,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3228,Z6821,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3257 127),Z6858,(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z4184,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1813,(R Z5117 u36 36),Z1813,Z1813⟩,⟨(R u49 Z2598 49),Z6019,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,Z7296,(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),Z4500,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5374 u36 36) u86 86),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2815 63),Z6300,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3719,Z7572,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1388,(R Z4741 u36 36),Z1388,Z1388⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5611 u36 36),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u106 Z2997 106),Z6536,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z648 79),Z3976,Z7702,(R u79 Z648 79)⟩,⟨Z1509,Z4978,Z1509,Z1509⟩,⟨Z2401,(R Z5787 u36 36),Z2401,Z2401⟩,⟨(R u63 Z3138 63),Z6690,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3273 63),Z6928,(R u1 Z36 1)⟩,⟨(R Z943 u17 17),(R Z4298 u86 86),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u104 Z1861 104),(R Z5149 u36 36),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2668 u36 36),Z6063,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u102 Z277 102),Z3559,Z7349,(R u102 Z277 102)⟩,⟨Z1241,(R Z4546 u96 96),Z1241,Z1241⟩,⟨Z2083,(R Z5410 u86 86),Z2083,Z2083⟩,⟨(R Z2880 u40 40),Z6402,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z3761,Z7607,(R u106 (R u74 Z503 74) 106)⟩,⟨(R u20 Z1405 20),(R Z4855 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u106 Z2283 106),(R Z5671 u36 36),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u63 Z3025 63),Z6568,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z697 u10 10),Z4038,Z7730,(R Z697 u10 10)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5013 u36 36),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2479 u40 40),Z5858,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3186,Z6719,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3326,Z6962,(R u65 Z115 65)⟩,⟨(R u20 Z990 20),Z4374,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1923,Z5185,Z1923,Z1923⟩,⟨(R u49 Z2717 49),Z6096,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3614,Z7417,(R u79 Z340 79)⟩,⟨Z1292,Z4634,Z1292,Z1292⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5521 u96 96),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6452,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z555 79),Z3826,Z7641,(R u79 Z555 79)⟩,⟨(R Z1443 u96 96),Z4909,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2339,(R Z5738 u96 96),Z2339,Z2339⟩,⟨Z3086,Z6607,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z728 15),(R Z4084 u36 36),Z7786,(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),Z5046,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),Z5942,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3214,Z6781,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z174,Z3434,Z6988,Z174⟩,⟨(R u18 Z1082 18),Z4448,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u102 Z1975 102),(R Z5349 u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2768,Z6263,Z2768,Z2768⟩⟩,⟨⟨Z390,Z3647,Z7443,Z390⟩,⟨(R u74 Z1333 74),Z4696,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2197,Z5560,Z2197,Z2197⟩,⟨(R u113 Z2955 113),Z6492,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u74 Z603 74),Z3861,Z7678,(R u74 Z603 74)⟩,⟨Z1491,(R Z4947 u86 86),Z1491,Z1491⟩,⟨Z2377,(R Z5764 u36 36),Z2377,Z2377⟩,⟨Z3112,Z6662,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z752 79),Z4138,Z7852,(R u79 Z752 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5078 u36 36) u86 86),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2547 49),Z5988,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3235 63),Z6826,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3261 127),Z6874,(R u65 Z21 65)⟩,⟨(R Z810 u96 96),(R Z4260 u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 Z1845 104),Z5134,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2623 113),Z6024,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3517,Z7321,(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),Z4508,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2064 104),(R (R Z5379 u36 36) u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2837 127),Z6316,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3730,Z7577,(R u65 Z449 65)⟩,⟨Z1393,Z4750,Z1393,Z1393⟩,⟨(R u106 Z2269 106),Z5627,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3004,Z6547,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z659 79),Z3996,Z7709,(R u79 Z659 79)⟩,⟨Z1513,Z4987,Z1513,Z1513⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5826,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3153 127),Z6696,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3293 127),Z6934,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z4308 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1868,(R Z5154 u36 36),Z1868,Z1868⟩,⟨Z2687,Z6072,Z2687,Z2687⟩⟩,⟨⟨(R u102 Z291 102),Z3572,Z7357,(R u102 Z291 102)⟩,⟨Z1262,(R Z4558 u36 36),Z1262,Z1262⟩,⟨(R Z2105 u42 42),(R Z5414 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6412,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z512,Z3765,Z7623,Z512⟩,⟨(R u20 Z1409 20),(R Z4864 u36 36),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2288,Z5701,Z2288,Z2288⟩,⟨(R u127 Z3049 127),Z6580,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z705,Z4048,Z7736,Z705⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5018 u36 36),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2511 49),Z5862,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3194,Z6727,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,Z6972,(R u65 Z126 65)⟩,⟨(R Z1046 u17 17),Z4392,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5327 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2731 113),Z6236,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3618,Z7426,(R u79 Z346 79)⟩,⟨(R u18 Z1303 18),Z4644,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u106 Z2174 106),(R Z5536 u96 96),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u49 Z2920 49),Z6463,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z565,Z3830,Z7647,Z565⟩,⟨Z1447,Z4915,Z1447,Z1447⟩,⟨Z2345,(R Z5742 u96 96),Z2345,Z2345⟩,⟨Z3094,Z6615,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z735 15),Z4104,Z7809,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5050,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z5966,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3219,Z6791,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3452,Z6992,(R Z190 u84 84)⟩,⟨Z1086,Z4456,Z1086,Z1086⟩,⟨Z1993,(R Z5355 u86 86),Z1993,Z1993⟩,⟨(R Z2778 u38 38),Z6274,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3665,Z7462,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1345,Z4710,Z1345,Z1345⟩,⟨Z2224,Z5573,Z2224,Z2224⟩,⟨Z2965,Z6500,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z607 74),Z3868,Z7682,(R u74 Z607 74)⟩,⟨Z1496,(R Z4951 u86 86),Z1496,Z1496⟩,⟨(R u102 Z2382 102),(R Z5775 u36 36),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3116,Z6668,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z759 15),(R Z4146 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R Z5084 u86 86),Z1765,Z1765⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5995,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3244 63),Z6830,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3265 63),Z6879,(R u65 Z25 65)⟩,⟨(R u20 (R u18 Z875 18) 20),(R (R Z4270 u86 86) u96 96),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u104 Z1850 104),(R (R Z5138 u36 36) u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2634 113),Z6038,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3527,Z7335,Z261⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4516 u36 36) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5393 u86 86),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z2847 127),Z6332,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z3745,Z7585,(R u106 (R u74 Z489 74) 106)⟩,⟨Z1397,(R Z4785 u86 86),Z1397,Z1397⟩,⟨Z2275,(R (R Z5653 u36 36) u96 96),Z2275,Z2275⟩,⟨Z3009,Z6555,Z3009,Z3009⟩⟩,⟨⟨Z679,(R Z4008 u96 96),Z7722,Z679⟩,⟨Z1517,Z4998,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5832,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),Z6704,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,Z6940,(R u65 Z65 65)⟩,⟨Z969,(R Z4330 u36 36),Z969,Z969⟩,⟨(R Z1893 u38 38),Z5168,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2696 u84 84),Z6084,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3579,Z7390,(R u15 Z309 15)⟩,⟨Z1274,(R Z4572 u36 36),Z1274,Z1274⟩,⟨(R u106 Z2112 106),(R Z5443 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u88 Z2892 88),Z6432,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z525 15),Z3794,Z7631,(R u15 Z525 15)⟩,⟨Z1413,Z4879,Z1413,Z1413⟩,⟨Z2301,(R (R Z5712 u36 36) u96 96),Z2301,Z2301⟩,⟨(R u127 Z3057 127),Z6588,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z711,Z4064,Z7754,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5031,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2521 49),Z5868,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3199,Z6764,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3393,Z6977,(R u65 Z130 65)⟩,⟨Z1064,Z4410,Z1064,Z1064⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5332 u86 86),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2739 113),Z6248,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3633,Z7431,(R Z375 u40 40)⟩,⟨(R u74 Z1317 74),Z4678,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5541 u96 96),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u49 Z2929 49),Z6475,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z589 u10 10),Z3843,Z7652,(R Z589 u10 10)⟩,⟨Z1471,Z4919,Z1471,Z1471⟩,⟨Z2352,(R Z5747 u96 96),Z2352,Z2352⟩,⟨Z3101,Z6620,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z743 79),Z4112,Z7834,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5054,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),Z5978,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3224,Z6816,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z194,Z3458,Z7026,Z194⟩,⟨Z1096,Z4468,Z1096,Z1096⟩,⟨(R Z2002 u40 40),(R Z5362 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2787 102),Z6282,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3680,Z7467,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1369,Z4720,Z1369,Z1369⟩,⟨Z2238,Z5581,Z2238,Z2238⟩,⟨(R Z2986 u42 42),Z6519,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z618,Z3878,Z7687,Z618⟩,⟨Z1501,(R Z4968 u96 96),Z1501,Z1501⟩,⟨(R u106 Z2386 106),(R Z5779 u36 36),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3120,Z6676,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z763 15),Z4160,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1787 u36 36),Z5103,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2572 113),Z6000,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3249 127),Z6835,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3254 127),Z6846,(R u1 Z5 1)⟩,⟨(R u15 Z768 15),Z4176,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1799,Z5111,Z1799,Z1799⟩,⟨(R u49 Z2595 49),Z6014,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3467,Z7034,(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),Z4492,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5370 u86 86) u96 96),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z2801 u86 86),Z6290,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z429 u10 10),Z3701,Z7567,(R Z429 u10 10)⟩,⟨Z1381,Z4733,Z1381,Z1381⟩,⟨Z2249,(R Z5605 u96 96),Z2249,Z2249⟩,⟨(R Z2991 u42 42),Z6528,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z645 79),Z3884,Z7694,(R u79 Z645 79)⟩,⟨Z1506,Z4975,Z1506,Z1506⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z5784 u36 36),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3127 63),Z6684,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3270 63),Z6920,(R u65 Z30 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z4292 u86 86),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 Z1856 104),(R Z5145 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u20 Z2654 20),Z6052,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R Z272 u38 38),Z3542,Z7342,(R Z272 u38 38)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4540 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 Z2074 104),(R Z5406 u86 86),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2859,Z6342,Z2859,Z2859⟩⟩,⟨⟨(R u74 Z499 74),Z3758,Z7595,(R u74 Z499 74)⟩,⟨(R u20 Z1402 20),(R Z4828 u36 36),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u106 Z2280 106),(R Z5662 u96 96),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3019 63),Z6563,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z694 u10 10),Z4032,Z7727,(R Z694 u10 10)⟩,⟨Z1536,(R Z5009 u96 96),Z1536,Z1536⟩,⟨(R Z2476 u40 40),Z5855,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3182,Z6712,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3323,Z6959,(R u1 Z92 1)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4360,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u102 Z1905 102),Z5181,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2706 49),Z6092,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3595,Z7396,(R u79 Z331 79)⟩,⟨Z1287,(R Z4588 u36 36),Z1287,Z1287⟩,⟨(R u106 Z2165 106),Z5517,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u104 Z2902 104),Z6440,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z545 79),Z3816,Z7638,(R u79 Z545 79)⟩,⟨Z1436,Z4899,Z1436,Z1436⟩,⟨Z2315,(R Z5726 u96 96),Z2315,Z2315⟩,⟨Z3074,Z6596,Z3074,Z3074⟩⟩,⟨⟨Z721,Z4076,Z7767,Z721⟩,⟨(R Z1627 u24 24),Z5043,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),Z5910,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3210,Z6776,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3403,Z6983,(R u20 Z158 20)⟩,⟨(R Z1074 u86 86),(R Z4426 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5341 u86 86) u96 96),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2753,Z6256,Z2753,Z2753⟩⟩,⟨⟨(R u88 Z382 88),Z3642,Z7440,(R u88 Z382 88)⟩,⟨(R u74 Z1326 74),Z4688,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2191,(R Z5548 u36 36),Z2191,Z2191⟩,⟨(R u113 Z2947 113),Z6487,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u74 Z595 74),Z3854,Z7664,(R u74 Z595 74)⟩,⟨Z1482,(R (R Z4942 u36 36) u86 86),Z1482,Z1482⟩,⟨(R Z2371 u42 42),(R Z5752 u96 96),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3109,Z6656,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z749 79),(R Z4126 u86 86),Z7846,(R u79 Z749 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5075 u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2544 49),Z5984,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3229,Z6823,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u127 Z3258 127),Z6861,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z789 79),Z4186,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1814,(R Z5127 u96 96),Z1814,Z1814⟩,⟨(R u49 Z2610 49),Z6020,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,Z7299,(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),Z4502,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2061 104),(R (R Z5376 u36 36) u86 86),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z2820 63),Z6304,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3725,Z7573,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1389,Z4745,Z1389,Z1389⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5613 u36 36),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z2998,Z6539,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z656 79),Z3978,Z7704,(R u79 Z656 79)⟩,⟨Z1510,(R Z4980 u96 96),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5788 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),Z6691,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u63 Z3274 63),Z6929,(R u18 (R u1 Z38 1) 18)⟩,⟨Z960,(R Z4300 u86 86),Z960,Z960⟩,⟨(R u104 Z1862 104),(R Z5151 u36 36),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2678,Z6064,Z2678,Z2678⟩⟩,⟨⟨(R u102 Z282 102),Z3563,Z7350,(R u102 Z282 102)⟩,⟨(R Z1259 u17 17),(R Z4548 u96 96),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2095,(R Z5411 u86 86),Z2095,Z2095⟩,⟨(R Z2881 u24 24),Z6404,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z3762,Z7618,(R u106 (R u74 Z504 74) 106)⟩,⟨Z1406,(R Z4857 u96 96),Z1406,Z1406⟩,⟨(R u106 Z2284 106),Z5683,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u63 Z3030 63),Z6571,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u74 Z702 74),Z4040,Z7731,(R u74 Z702 74)⟩,⟨(R Z1549 u96 96),(R Z5015 u36 36),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2503,Z5859,Z2503,Z2503⟩,⟨Z3189,Z6720,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,Z6965,(R u65 Z116 65)⟩,⟨Z1023,(R Z4378 u96 96),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5187,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2719 49),Z6099,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3615,Z7423,(R u79 Z341 79)⟩,⟨(R u18 Z1293 18),Z4636,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u106 Z2170 106),(R Z5522 u36 36),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2912,Z6456,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z3827,Z7642,(R u79 Z556 79)⟩,⟨(R Z1444 u84 84),(R Z4910 u96 96),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2342,(R Z5739 u96 96),Z2342,Z2342⟩,⟨Z3087,Z6608,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z730 15),Z4092,Z7790,(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),Z5047,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),Z5954,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3216,Z6782,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z185,Z3436,Z6989,Z185⟩,⟨(R u18 Z1083 18),Z4450,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1977,(R Z5350 u86 86),Z1977,Z1977⟩,⟨(R Z2774 u38 38),Z6264,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u88 Z391 88),Z3651,Z7445,(R u88 Z391 88)⟩,⟨(R Z1336 u82 82),Z4700,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2198,Z5562,Z2198,Z2198⟩,⟨(R u113 Z2956 113),Z6495,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u74 Z604 74),Z3863,Z7679,(R u74 Z604 74)⟩,⟨Z1493,(R Z4948 u86 86),Z1493,Z1493⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z5766 u36 36),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3113,Z6663,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z753 79),Z4140,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1752 106),(R Z5080 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5990,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3237 63),Z6827,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3262 127),Z6875,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4262 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1847,Z5135,Z1847,Z1847⟩,⟨(R u113 Z2624 113),Z6026,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3521,Z7326,(R u65 Z239 65)⟩,⟨Z1171,Z4510,Z1171,Z1171⟩,⟨(R u104 Z2066 104),(R (R Z5380 u36 36) u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2840 127),Z6318,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3733,Z7578,(R u65 Z450 65)⟩,⟨Z1394,(R Z4752 u86 86),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z5628,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z3005 106),Z6548,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z660 79),Z4000,Z7718,(R u79 Z660 79)⟩,⟨Z1514,Z4988,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5828,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3154 127),Z6700,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R u127 Z3295 127),Z6935,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z965 u84 84),(R Z4310 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,(R Z5155 u36 36),Z1871,Z1871⟩,⟨Z2690,Z6079,Z2690,Z2690⟩⟩,⟨⟨(R Z294 u86 86),Z3574,Z7359,(R Z294 u86 86)⟩,⟨Z1264,(R Z4560 u36 36),Z1264,Z1264⟩,⟨(R Z2107 u42 42),(R Z5415 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6416,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z513 15),Z3771,Z7626,(R u15 Z513 15)⟩,⟨Z1410,(R Z4866 u36 36),Z1410,Z1410⟩,⟨Z2293,Z5704,Z2293,Z2293⟩,⟨(R u127 Z3050 127),Z6583,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u74 Z708 74),Z4052,Z7740,(R u74 Z708 74)⟩,⟨Z1553,(R Z5019 u36 36),Z1553,Z1553⟩,⟨(R u49 Z2514 49),Z5863,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3195,Z6728,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3378,Z6973,(R u65 Z127 65)⟩,⟨(R Z1048 u17 17),Z4400,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u102 Z1957 102),(R Z5328 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2732 113),Z6242,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z349,Z3619,Z7428,Z349⟩,⟨(R u18 Z1306 18),Z4648,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z5538 u96 96),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u49 Z2921 49),Z6464,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z585,Z3831,Z7648,Z585⟩,⟨Z1452,Z4916,Z1452,Z1452⟩,⟨Z2347,(R Z5744 u96 96),Z2347,Z2347⟩,⟨Z3096,Z6616,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z739 15),Z4106,Z7811,(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5051,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z5968,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3221,Z6806,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3454,Z6995,(R Z191 u84 84)⟩,⟨(R u18 Z1093 18),Z4460,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z1998 u40 40),(R Z5359 u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2779 u38 38),Z6276,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u88 Z396 88),Z3666,Z7464,(R u88 Z396 88)⟩,⟨Z1355,Z4712,Z1355,Z1355⟩,⟨Z2225,Z5574,Z2225,Z2225⟩,⟨Z2972,Z6504,Z2972,Z2972⟩⟩,⟨⟨Z608,Z3873,Z7683,Z608⟩,⟨Z1497,(R Z4956 u36 36),Z1497,Z1497⟩,⟨(R u102 Z2383 102),(R Z5776 u36 36),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3117,Z6669,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z760 15),(R Z4148 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1782,(R Z5085 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2568 113),Z5996,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3245 63),Z6831,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3266 63),Z6881,(R u65 Z26 65)⟩,⟨(R u20 (R u18 Z876 18) 20),(R (R Z4274 u36 36) u86 86),(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨(R u104 Z1851 104),(R Z5140 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2635 113),Z6040,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z268,Z3531,Z7338,Z268⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4522 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5395 u86 86),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2849 127),Z6335,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z3746,Z7586,(R u106 (R u74 Z492 74) 106)⟩,⟨Z1398,(R (R Z4789 u36 36) u86 86),Z1398,Z1398⟩,⟨Z2276,(R Z5655 u96 96),Z2276,Z2276⟩,⟨(R u106 Z3010 106),Z6556,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z680,(R Z4010 u36 36),Z7723,Z680⟩,⟨Z1518,(R (R Z5002 u36 36) u96 96),Z1518,Z1518⟩,⟨Z2454,Z5833,Z2454,Z2454⟩,⟨(R u127 Z3165 127),Z6706,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3318,Z6941,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4332 u36 36),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R Z1894 u38 38),Z5170,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2697 u84 84),Z6087,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3589,Z7391,(R u15 Z315 15)⟩,⟨Z1282,(R Z4574 u36 36),Z1282,Z1282⟩,⟨(R u106 Z2113 106),(R Z5469 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6435,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3808,Z7632,(R u15 Z531 15)⟩,⟨(R u20 Z1414 20),Z4890,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2302,(R (R Z5713 u36 36) u96 96),Z2302,Z2302⟩,⟨(R u127 Z3061 127),Z6590,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u74 Z714 74),Z4068,Z7758,(R u74 Z714 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5032,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5869,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3200,Z6767,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z139,Z3394,Z6978,Z139⟩,⟨Z1069,Z4412,Z1069,Z1069⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5334 u86 86),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2743 113),Z6250,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3635,Z7432,(R (R Z376 u24 24) u40 40)⟩,⟨Z1318,Z4680,Z1318,Z1318⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5543 u36 36),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u49 Z2930 49),Z6476,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z590,Z3845,Z7655,Z590⟩,⟨Z1478,Z4920,Z1478,Z1478⟩,⟨Z2358,(R Z5748 u96 96),Z2358,Z2358⟩,⟨Z3105,Z6623,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z744 79),Z4114,Z7836,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5055,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z5979,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3225,Z6817,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3460,Z7028,(R u1 Z200 1)⟩,⟨(R Z1100 u24 24),(R Z4470 u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 Z2004 104),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2790,Z6284,Z2790,Z2790⟩⟩,⟨⟨Z406,Z3684,Z7478,Z406⟩,⟨Z1370,Z4724,Z1370,Z1370⟩,⟨Z2240,(R Z5587 u96 96),Z2240,Z2240⟩,⟨Z2987,Z6520,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z619 15),Z3879,Z7688,(R u15 Z619 15)⟩,⟨Z1502,(R Z4969 u36 36),Z1502,Z1502⟩,⟨(R u106 Z2387 106),(R Z5780 u36 36),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3121,Z6678,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z764 15),Z4168,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1788 u36 36),(R Z5104 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),Z6007,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3250 127),Z6836,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3255 127),Z6851,(R u1 Z8 1)⟩,⟨(R u79 Z785 79),Z4178,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1800,Z5114,Z1800,Z1800⟩,⟨(R u49 Z2596 49),Z6016,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3488,Z7035,(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),Z4494,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5371 u86 86) u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2806,Z6291,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3703,Z7568,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1382,(R Z4735 u86 86),Z1382,Z1382⟩,⟨Z2252,(R Z5606 u96 96),Z2252,Z2252⟩,⟨Z2992,Z6532,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),Z3885,Z7696,(R u79 Z646 79)⟩,⟨Z1507,Z4976,Z1507,Z1507⟩,⟨(R u106 Z2393 106),(R Z5785 u36 36),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3128 63),Z6687,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3271 63),Z6921,(R u65 Z32 65)⟩,⟨Z917,(R Z4294 u86 86),Z917,Z917⟩,⟨(R u104 Z1857 104),(R Z5146 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u20 Z2656 20),Z6056,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R Z273 u38 38),Z3543,Z7343,(R Z273 u38 38)⟩,⟨Z1235,(R Z4542 u96 96),Z1235,Z1235⟩,⟨(R u104 Z2076 104),(R Z5407 u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2860,Z6344,Z2860,Z2860⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z3759,Z7596,(R u106 (R u74 Z500 74) 106)⟩,⟨(R u20 Z1403 20),(R (R Z4849 u36 36) u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u106 Z2281 106),(R Z5667 u36 36),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u63 Z3023 63),Z6564,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z695,Z4034,Z7728,Z695⟩,⟨Z1545,(R Z5010 u96 96),Z1545,Z1545⟩,⟨Z2477,Z5856,Z2477,Z2477⟩,⟨Z3183,Z6715,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3324,Z6960,(R u1 Z101 1)⟩,⟨(R u20 (R u18 Z985 18) 20),Z4364,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u102 Z1906 102),Z5182,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2707 49),Z6094,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3596,Z7411,(R u79 Z334 79)⟩,⟨Z1288,Z4628,Z1288,Z1288⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5518,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u88 Z2903 88),Z6444,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z550 79),Z3817,Z7639,(R u79 Z550 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z4905 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2318,(R Z5727 u96 96),Z2318,Z2318⟩,⟨Z3075,Z6599,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z726 15),(R Z4078 u96 96),Z7768,(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),Z5044,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),Z5914,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3211,Z6777,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3432,Z6986,(R Z163 u36 36)⟩,⟨Z1075,(R Z4428 u96 96),Z1075,Z1075⟩,⟨(R u102 Z1969 102),(R (R Z5342 u36 36) u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2762,Z6260,Z2762,Z2762⟩⟩,⟨⟨(R u88 Z385 88),Z3644,Z7441,(R u88 Z385 88)⟩,⟨Z1327,Z4692,Z1327,Z1327⟩,⟨Z2192,(R Z5549 u36 36),Z2192,Z2192⟩,⟨(R u113 Z2952 113),Z6488,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z599,Z3859,Z7673,Z599⟩,⟨Z1483,(R Z4944 u86 86),Z1483,Z1483⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5762 u36 36),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3110,Z6659,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z750 79),(R Z4128 u86 86),Z7848,(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5076 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5985,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3232 63),Z6824,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3259 127),Z6869,(R u65 Z19 65)⟩,⟨(R u79 Z791 79),Z4188,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1815,(R Z5128 u36 36),Z1815,Z1815⟩,⟨(R u113 Z2621 113),Z6022,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3496,Z7304,(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),Z4504,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2062 104),(R (R Z5377 u36 36) u86 86),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z2826 63),Z6311,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3726,Z7575,(R u65 Z446 65)⟩,⟨Z1390,Z4747,Z1390,Z1390⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5615 u36 36),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3002,Z6540,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z657 79),Z3980,Z7706,(R u79 Z657 79)⟩,⟨Z1511,(R Z4981 u36 36),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5823,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3151 127),Z6692,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3291 127),Z6930,(R u1 Z39 1)⟩,⟨Z961,(R Z4302 u86 86),Z961,Z961⟩,⟨(R u104 Z1863 104),(R Z5152 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2681,Z6068,Z2681,Z2681⟩⟩,⟨⟨Z284,Z3564,Z7351,Z284⟩,⟨(R Z1260 u17 17),(R Z4550 u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2096,(R Z5412 u86 86),Z2096,Z2096⟩,⟨(R (R Z2882 u24 24) u40 40),Z6408,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z3763,Z7621,(R u106 (R u74 Z505 74) 106)⟩,⟨Z1407,(R Z4862 u36 36),Z1407,Z1407⟩,⟨Z2286,Z5694,Z2286,Z2286⟩,⟨(R u63 Z3037 63),Z6572,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u74 Z703 74),Z4044,Z7733,(R u74 Z703 74)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5016 u36 36),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2509 49),Z5860,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3191,Z6721,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,Z6970,(R u65 Z117 65)⟩,⟨Z1025,(R Z4380 u96 96),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5188,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2724,Z6100,Z2724,Z2724⟩⟩,⟨⟨(R u79 Z343 79),Z3616,Z7424,(R u79 Z343 79)⟩,⟨(R u18 Z1297 18),Z4638,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5531,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u49 Z2914 49),Z6459,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3828,Z7643,(R u79 Z557 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z4911 u36 36),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2343,(R Z5740 u96 96),Z2343,Z2343⟩,⟨Z3091,Z6611,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z731 15),Z4098,Z7807,(R u15 Z731 15)⟩,⟨Z1659,Z5048,Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z5955,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3217,Z6785,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3437,Z6990,(R Z188 u84 84)⟩,⟨Z1084,Z4452,Z1084,Z1084⟩,⟨Z1989,(R (R Z5352 u86 86) u96 96),Z1989,Z1989⟩,⟨(R Z2776 u38 38),Z6270,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z3661,Z7448,(R u104 Z392 104)⟩,⟨Z1341,Z4704,Z1341,Z1341⟩,⟨Z2204,Z5564,Z2204,Z2204⟩,⟨(R u113 Z2958 113),Z6496,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u74 Z605 74),Z3864,Z7680,(R u74 Z605 74)⟩,⟨Z1494,(R Z4949 u86 86),Z1494,Z1494⟩,⟨(R u106 Z2380 106),(R Z5767 u36 36),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3114,Z6664,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z755 79),Z4142,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5082 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2549 49),Z5991,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3238 63),Z6828,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3263 127),Z6876,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4264 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,Z5136,Z1848,Z1848⟩,⟨(R u113 Z2632 113),Z6027,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3524,Z7332,Z244⟩,⟨Z1181,Z4512,Z1181,Z1181⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5381 u36 36) u86 86),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z2841 127),Z6320,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3735,Z7583,(R u65 Z452 65)⟩,⟨Z1395,(R Z4757 u96 96),Z1395,Z1395⟩,⟨(R u106 Z2271 106),Z5639,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u106 Z3007 106),Z6551,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z669,Z4002,Z7720,Z669⟩,⟨Z1515,Z4989,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5829,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),Z6702,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3296 127),Z6937,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z4312 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R Z5156 u36 36),Z1885,Z1885⟩,⟨Z2694,Z6080,Z2694,Z2694⟩⟩,⟨⟨Z300,Z3575,Z7388,Z300⟩,⟨Z1265,(R Z4566 u36 36),Z1265,Z1265⟩,⟨(R Z2108 u42 42),(R Z5416 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2886,Z6420,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z518 15),Z3773,Z7629,(R u15 Z518 15)⟩,⟨(R u20 Z1411 20),(R Z4867 u36 36),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2295,(R (R Z5709 u36 36) u96 96),Z2295,Z2295⟩,⟨(R u127 Z3051 127),Z6584,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4058 u86 86),Z7742,(R u74 Z709 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5020 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z5864,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3196,Z6729,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3380,Z6974,(R u65 Z128 65)⟩,⟨(R Z1049 u17 17),Z4404,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u102 Z1959 102),(R (R Z5329 u86 86) u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2733 113),Z6244,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z353,Z3620,Z7429,Z353⟩,⟨(R Z1311 u10 10),Z4675,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z5539 u96 96),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u49 Z2926 49),Z6472,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z586 u10 10),Z3832,Z7649,(R Z586 u10 10)⟩,⟨Z1469,Z4917,Z1469,Z1469⟩,⟨Z2348,(R Z5745 u96 96),Z2348,Z2348⟩,⟨Z3099,Z6618,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z741 15),Z4108,Z7815,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5052,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z5970,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3222,Z6807,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3455,Z7003,(R Z192 u84 84)⟩,⟨(R u18 Z1094 18),Z4464,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z1999 u40 40),(R Z5360 u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2781,Z6278,Z2781,Z2781⟩⟩,⟨⟨(R u104 Z397 104),Z3668,Z7465,(R u104 Z397 104)⟩,⟨Z1364,Z4714,Z1364,Z1364⟩,⟨Z2236,Z5576,Z2236,Z2236⟩,⟨Z2978,Z6512,Z2978,Z2978⟩⟩,⟨⟨Z611,Z3874,Z7685,Z611⟩,⟨Z1499,Z4966,Z1499,Z1499⟩,⟨Z2384,(R Z5777 u36 36),Z2384,Z2384⟩,⟨Z3118,Z6672,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z761 15),(R Z4152 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1783,(R Z5086 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2569 113),Z5998,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3247 63),Z6833,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3267 63),Z6882,(R u65 Z27 65)⟩,⟨(R u20 (R u18 Z877 18) 20),(R (R Z4276 u36 36) u86 86),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨Z1853,(R Z5142 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2636 113),Z6042,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3536,Z7339,(R Z269 u38 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4524 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5396 u86 86),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2850 127),Z6336,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z3747,Z7587,(R u106 (R u74 Z495 74) 106)⟩,⟨(R u20 Z1399 20),(R Z4797 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2277,(R Z5659 u96 96),Z2277,Z2277⟩,⟨(R u106 Z3011 106),Z6558,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z691,(R Z4012 u36 36),Z7724,Z691⟩,⟨Z1519,(R Z5006 u96 96),Z1519,Z1519⟩,⟨Z2466,Z5834,Z2466,Z2466⟩,⟨(R u127 Z3166 127),Z6707,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3320,Z6942,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4340,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z1896 u38 38),Z5178,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2698 u84 84),Z6088,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u15 Z318 15),Z3591,Z7392,(R u15 Z318 15)⟩,⟨Z1283,(R Z4576 u36 36),Z1283,Z1283⟩,⟨(R u106 Z2115 106),(R Z5472 u36 36),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u104 Z2897 104),Z6436,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z539 79),Z3810,Z7633,(R u79 Z539 79)⟩,⟨Z1423,Z4892,Z1423,Z1423⟩,⟨Z2303,(R (R Z5714 u36 36) u96 96),Z2303,Z2303⟩,⟨(R u127 Z3062 127),Z6591,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u74 Z715 74),Z4070,Z7759,(R u74 Z715 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5034,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z5870,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3201,Z6768,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3395,Z6979,Z141⟩,⟨(R Z1070 u86 86),Z4419,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5336 u86 86),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2744 113),Z6252,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3637,Z7433,(R (R Z377 u24 24) u40 40)⟩,⟨(R u74 Z1320 74),Z4682,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5545 u36 36),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u49 Z2932 49),Z6480,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z591 u10 10),Z3847,Z7657,(R Z591 u10 10)⟩,⟨Z1479,(R Z4938 u86 86),Z1479,Z1479⟩,⟨Z2364,(R Z5749 u96 96),Z2364,Z2364⟩,⟨Z3106,Z6624,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z746 79),Z4116,Z7843,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5056,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z5980,Z2541,Z2541⟩,⟨Z3226,Z6818,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3462,Z7029,(R u1 Z201 1)⟩,⟨Z1129,(R Z4472 u96 96),Z1129,Z1129⟩,⟨(R u104 Z2009 104),(R (R Z5365 u86 86) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u102 Z2791 102),Z6286,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z421 1),Z3686,Z7481,(R u1 Z421 1)⟩,⟨Z1371,Z4726,Z1371,Z1371⟩,⟨Z2241,(R (R Z5598 u36 36) u96 96),Z2241,Z2241⟩,⟨(R Z2988 u42 42),Z6522,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),Z3880,Z7691,(R u15 Z621 15)⟩,⟨Z1503,Z4971,Z1503,Z1503⟩,⟨(R u102 Z2389 102),(R Z5781 u36 36),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3122,Z6679,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z765 15),Z4170,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1789 u36 36),(R Z5105 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2575 113),Z6008,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3251 127),Z6837,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35618 ok35618)
