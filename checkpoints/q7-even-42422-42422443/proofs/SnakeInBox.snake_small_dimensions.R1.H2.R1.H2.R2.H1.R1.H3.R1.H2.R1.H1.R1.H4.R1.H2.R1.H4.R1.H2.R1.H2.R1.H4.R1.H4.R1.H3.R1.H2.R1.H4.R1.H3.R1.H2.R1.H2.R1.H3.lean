import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s35871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244349) (lf 828743701202665492) (lf 57349)) (node (lf 1333122668064743462) (lf 117659824472116) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8781650092016033906830) (lf 8043744299713359953998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 1004418178778546244) (lf 7986896979) (lf 7986896979))) (node (node (lf 900799099506311300) (lf 3514795) (lf 9003056034351061729318) (lf 900799099506311300)) (node (lf 11363716799950966136852) (lf 963856087935942684) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 66526426882121) (lf 1099000913752653832) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 1044956066809110620) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161240211) (lf 13087653934) (lf 97863783350322) (lf 14161240211)) (node (lf 68723839311931) (lf 963869282075574312) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600517664) (lf 990873288258060308) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1056891) (lf 909801896486076424) (lf 1056891) (lf 1056891))) (node (node (lf 120956816408724) (lf 7084387473004291375120) (lf 1044956066809086012) (lf 120956816408724)) (node (lf 118211393151111) (lf 8855364995867386429492) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500509225) (lf 105015306321970) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260685) (lf 101162317971468) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3293509) (lf 882786896731209748) (lf 1597575)) (node (lf 1071961176664227982) (lf 109963645616186) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 9298240000213807661152) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 1004413780866187334) (lf 2007157) (lf 2007157))) (node (node (lf 1206973497100812292) (lf 3309933) (lf 107756703416362) (lf 1206973497100812292)) (node (lf 93696104730989123407757334) (lf 7600869292068403839004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 14965768204) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 828737101985054728) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12147990677) (lf 16644595832) (lf 1098979471933276216) (lf 12147990677)) (node (lf 1581247) (lf 1135017065582231592) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 860288695038050342) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 891787500258377736) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 9150593946049359642640) (lf 1044942872669519940) (lf 1269911)) (node (lf 57730333745161) (lf 7600923351756606799930) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742795) (lf 1099000916571226162) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 1044943972181000204) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3359055) (lf 1044916484659019796) (lf 1613957)) (node (lf 63225878437907) (lf 117661166649416) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443400389) (lf 1004384089891045384) (lf 16443400389) (lf 16443400389)) (node (lf 16980582645) (lf 1004418179181199434) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222791) (lf 3277173) (lf 1098989367538040874) (lf 11745222791)) (node (lf 66524279136309) (lf 8265006121918684200988) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567305453124927516) (lf 127556167467020) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980598971) (lf 666607518889443336) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127827) (lf 100065222246416) (lf 1044936275599753272) (lf 6107127827)) (node (lf 565315) (lf 6863008546213539004462) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 122606687453222) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 81369766199308) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 136349911810076) (lf 990907373990936658) (lf 6510092321)) (node (lf 1663051) (lf 8043681241621995257920) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 105015709368376) (lf 7584211047) (lf 7584211047)) (node (lf 3424553) (lf 127550597431308) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 9002839861568947552294) (lf 13355901063)) (node (lf 1482805) (lf 123159932829786) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 909801897895477256) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 1044957723190165586) (lf 16712130803) (lf 16712130803))) (node (node (lf 1543675923) (lf 3408255) (lf 891810587452342322) (lf 1543675923)) (node (lf 136352328261812) (lf 9298122869240100470812) (lf 136352328261812) (lf 136352328261812)) (node (lf 2072797) (lf 1004403881905946644) (lf 2072797) (lf 2072797)) (node (lf 70926889492541) (lf 801715504489578504) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537319477269) (lf 8264843985735028801552) (lf 909835981346619452) (lf 33537319477269)) (node (lf 1876165) (lf 6863008549512073887796) (lf 1876165) (lf 1876165)) (node (lf 15638257863) (lf 122609103093802) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 828760191729549324) (lf 3227907) (lf 3227907))) (node (node (lf 56628540137479) (lf 100067235512366) (lf 56628540137479) (lf 56628540137479)) (node (lf 1663173) (lf 9150666030031676768320) (lf 1663173) (lf 1663173)) (node (lf 70926084186217) (lf 122610311200828) (lf 70926084186217) (lf 70926084186217)) (node (lf 3309875) (lf 1098959680723828756) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 9002839851673342902292) (lf 548869)) (node (lf 58827831894059) (lf 136351522422836) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695889) (lf 8855419053356566134862) (lf 1695889) (lf 1695889)) (node (lf 7718199347) (lf 990899676537126980) (lf 7718199347) (lf 7718199347))) (node (node (lf 109960827576452) (lf 3228003) (lf 882803388063301674) (lf 109960827576452)) (node (lf 12148170901) (lf 1116978477548240924) (lf 12148170901) (lf 12148170901)) (node (lf 1549304248956297302) (lf 105014500835340) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445950812216) (lf 1098999263142862940) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004465171) (lf 12885426211) (lf 9003001997752602951730) (lf 29139004465171)) (node (lf 35738221977629) (lf 1135007169977434152) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101304993) (lf 1044957719029415956) (lf 15101304993) (lf 15101304993)) (node (lf 1007735) (lf 1044909887320457224) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 7379562399781945344016) (lf 1099005860212703292) (lf 270351)) (node (lf 8486466154191170060422) (lf 9298239976024551850036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 1004410480989077554) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408145) (lf 120952453562380) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3227975) (lf 891794095985967124) (lf 1089541)) (node (lf 12953444497) (lf 131953878499386) (lf 12953444497) (lf 12953444497)) (node (lf 12470404365078690807826) (lf 122605479125012) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681444) (lf 108858027212870) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1171471) (lf 3408241) (lf 134148203708458) (lf 1171471)) (node (lf 101717107859607) (lf 9297969746852769595420) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 108858027065356) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180968632) (lf 74772696367112) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3691175955) (lf 810733699330375708) (lf 8117450199120411656248) (lf 3691175955)) (node (lf 1581121) (lf 1135024762163740712) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 882810541465698342) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 74774039166984) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 10469310492) (lf 1044942872938086468) (lf 1237135)) (node (lf 12101532535098123517960) (lf 9298023806540972556346) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16846250187) (lf 882810542673657912) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 1044946171204288524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 91263491981350) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 136352864600136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832672917) (lf 1004400582565707784) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 1004423676739420234) (lf 16980549861) (lf 16980549861))) (node (node (lf 9346855575561) (lf 3424633) (lf 134148203937834) (lf 9346855575561)) (node (lf 35737953542185) (lf 7600959364060951412764) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218715) (lf 7248535564) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 747672310840082440) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 113259361976336) (lf 990893080339775544) (lf 12550643867)) (node (lf 1614019) (lf 7379562416274619760686) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 105015306240042) (lf 2007269) (lf 2007269)) (node (lf 17249050873) (lf 91263491948556) (lf 17249050873) (lf 17249050873))) (node (node (lf 15101075617) (lf 12214255656) (lf 127550597431384) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 9298059838636526469184) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 1099000916973879352) (lf 7449927727) (lf 7449927727)) (node (lf 3260715) (lf 747678906030800916) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541129293831) (lf 3391835) (lf 990883183661121574) (lf 22541129293831)) (node (lf 33538661834773) (lf 131956428636256) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 74773166751752) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 120959097602136) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422740499) (lf 3539327) (lf 1044932977064640562) (lf 3422740499)) (node (lf 33539064422427) (lf 9150593952646429409308) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 122605479100436) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 828737102253850632) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 837748699420753936) (lf 108858899480636) (lf 51129237020685)) (node (lf 56630687948871) (lf 7379535397975390371892) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 120959097602090) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 990889780730806284) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 113261375242286) (lf 127005875364007) (lf 127005875364007)) (node (lf 14765605060) (lf 8043708267617806041160) (lf 14765605060) (lf 14765605060)) (node (lf 1657395039200706664) (lf 12818677820) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3424565) (lf 7305712375291212873748) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 945837291111677972) (lf 286739)) (node (lf 25841409253391) (lf 109963377180726) (lf 25841409253391) (lf 25841409253391)) (node (lf 1646737) (lf 9150566962934502342742) (lf 1646737) (lf 1646737)) (node (lf 16443662547) (lf 1044957722250641476) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885902347) (lf 3178857) (lf 101159096746026) (lf 2885902347)) (node (lf 16443187381) (lf 7600842270470639566876) (lf 16443187381) (lf 16443187381)) (node (lf 51133398278219) (lf 6375686156) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 127558314983528) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1243022085866012676) (lf 13423370312) (lf 882806686598266936) (lf 1243022085866012676)) (node (lf 11658630518499585720348) (lf 1135009369000722472) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 942181) (lf 122605479493652) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 882780299661443080) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 8265006115321614434320) (lf 8560181070686570725444) (lf 188431)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 105015306551346) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522833) (lf 891820483057057804) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 909808495837659156) (lf 1409392645)) (node (lf 1974465) (lf 113262583201856) (lf 1974465) (lf 1974465)) (node (lf 16309215443) (lf 14965997631) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798452) (lf 1044943978019749958) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301739535) (lf 3506545) (lf 107759387836458) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 7379535384781250838556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 115461539381260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 1098953083653816328) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 1117010363385823267) (lf 891813887195267128) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 1117015860944044072) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1089999768121016514) (lf 1004413778718703654) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 9445859000902036996286) (lf 9003056017858387312648) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826959) (lf 102265050841116) (lf 990900775847395398) (lf 1826959)) (node (lf 15638012103) (lf 9298059835337991585850) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314408036) (lf 1004418177973239864) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490079) (lf 1098993765584617484) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 801731997163995174) (lf 4765048839)) (node (lf 102816485367955) (lf 131955220676686) (lf 102816485367955) (lf 102816485367955)) (node (lf 120960373522580) (lf 74771019038728) (lf 120960373522580) (lf 120960373522580)) (node (lf 2023543) (lf 122609103372362) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784712) (lf 3219847) (lf 134148204101674) (lf 1224996691971784712)) (node (lf 106115288719541) (lf 8855337961075482624028) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853149) (lf 134155384815628) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 9002758780282980319240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 131951059927056) (lf 1098979471933669432) (lf 12550627467)) (node (lf 1613893) (lf 8265042160611307880494) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 12818284586) (lf 7986815079) (lf 7986815079)) (node (lf 17249018097) (lf 1044926379994693644) (lf 17249018097) (lf 17249018097))) (node (node (lf 417827) (lf 13825065000) (lf 9003056064037875679324) (lf 417827)) (node (lf 99740291233317385788735498) (lf 9298086860234290741312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 108864469516348) (lf 16040943823) (lf 16040943823)) (node (lf 3408175) (lf 9002758786880050085908) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40134926016521) (lf 3244381) (lf 7305793449980110340134) (lf 40134926016521)) (node (lf 64325524332597) (lf 138554572243056) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 1004423672310235144) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 127558314950744) (lf 16577650871) (lf 16577650871))) (node (node (lf 82814444134824463330082835) (lf 864770297587589136) (lf 882803389405626418) (lf 82814444134824463330082835)) (node (lf 94905178124558541550600218) (lf 9298275991627431346204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 891794096455729172) (lf 778319) (lf 778319)) (node (lf 139105067245789) (lf 7748461248061741924360) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 7084333429808762830864) (lf 1044946171204288572) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 7379562419573154644020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 12818677802) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 101159096745996) (lf 3211529) (lf 3211529))) (node (node (lf 126455515504774) (lf 131953073193006) (lf 126455515504774) (lf 126455515504774)) (node (lf 61028197556239) (lf 8265105225299742343240) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248952553) (lf 134148203995196) (lf 17248952553) (lf 17248952553)) (node (lf 3473719) (lf 8117369114535909539860) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 81371108704276) (lf 1204357)) (node (lf 11142328850567594819598) (lf 131953610063926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101141137) (lf 9150666044325327929434) (lf 15101141137) (lf 15101141137)) (node (lf 16846315731) (lf 1098986074036666436) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944059559947) (lf 3342697) (lf 101160975794218) (lf 15944059559947)) (node (lf 1499191) (lf 6715425576528734748700) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 105015708942348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283577) (lf 134148204101727) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537312403) (lf 15033983072) (lf 101160975827000) (lf 10537312403)) (node (lf 532543) (lf 1116998268757737512) (lf 532543) (lf 532543)) (node (lf 942115) (lf 105014500868134) (lf 942115) (lf 942115)) (node (lf 2105567) (lf 9002893888271801679880) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 8043681215233716191248) (lf 909834884116725828) (lf 1319063)) (node (lf 57729259986953) (lf 8265105215404137693238) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1044940128856637490) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195157) (lf 1044942872669356044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122437) (lf 3244363) (lf 81371108933652) (lf 1122437)) (node (lf 32439284441139) (lf 131954281152576) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 74773166129160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320629) (lf 122608834936902) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956875) (lf 3539315) (lf 111056580591658) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 9297996768450533867548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 6376062988) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 7231790284410349322248) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 85771570872336) (lf 909828285704781880) (lf 1269787)) (node (lf 11806492703664705568800) (lf 6862999539014284247086) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 1004423674323501094) (lf 7047258181) (lf 7047258181)) (node (lf 8658067553) (lf 828743699054886924) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 117658213859356) (lf 990900776921169990) (lf 4362346525)) (node (lf 13490495625) (lf 9298239979323086733370) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399517284) (lf 990893079467360312) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227943) (lf 134148203937804) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 828753594928267302) (lf 13355786375)) (node (lf 1089973376620331187) (lf 123159664394326) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134155184144532) (lf 882780300131205128) (lf 134155184144532) (lf 134155184144532)) (node (lf 7986896983) (lf 122609640079442) (lf 7986896983) (lf 7986896983))) (node (node (lf 10805715081) (lf 3506557) (lf 8560118010396182773810) (lf 10805715081)) (node (lf 105565532897460) (lf 8043708243428550230044) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980386013) (lf 122605478952980) (lf 16980386013) (lf 16980386013)) (node (lf 68727732019261) (lf 909801896485928968) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 990899676335603772) (lf 1286173)) (node (lf 11953940559313576148996) (lf 9150593962542034059310) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 122608700391466) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 111055640805388) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 16107044904) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 8855419045659984740416) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 122609640030268) (lf 16040714415) (lf 16040714415)) (node (lf 3522863) (lf 882786895388819476) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205152082650513412) (lf 3408225) (lf 9002902911963730853926) (lf 9740205152082650513412)) (node (lf 11363716799950966136882) (lf 837755296490520604) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553853078) (lf 105012488142856) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621122665) (lf 134153237332056) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161191059) (lf 13087506460) (lf 9002902918560800620594) (lf 14161191059)) (node (lf 1126004372998078618) (lf 819754091852234792) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827023) (lf 1004418175557320724) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975708) (lf 828737105475076104) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 87971467575444) (lf 7600869285471334072336) (lf 120952453791804) (lf 87971467575444)) (node (lf 113812943986823) (lf 9298023803242437673012) (lf 113812943986823) (lf 113812943986823)) (node (lf 57731139051561) (lf 134155384815658) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326217) (lf 945857082320945164) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999399) (lf 102266661453876) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893198023) (lf 8855446071655795523656) (lf 13893198023) (lf 13893198023)) (node (lf 7986913395) (lf 909834883244310596) (lf 7986913395) (lf 7986913395)) (node (lf 3391803) (lf 828743699323617300) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3277117) (lf 8117396136133673811988) (lf 90117)) (node (lf 1333122667058085896) (lf 119858847760436) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1695945) (lf 8265105228598277226574) (lf 1695945) (lf 1695945)) (node (lf 7986896947) (lf 107758045659199) (lf 7986896947) (lf 7986896947))) (node (node (lf 900799099506311300) (lf 3539297) (lf 1098969576329019430) (lf 900799099506311300)) (node (lf 12416622771) (lf 981870486713860124) (lf 12416622771) (lf 12416622771)) (node (lf 66526963769417) (lf 105013292728332) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926621024345) (lf 1044957723861254236) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14161436819) (lf 13087703092) (lf 1098976173398622258) (lf 14161436819)) (node (lf 33539064504349) (lf 1008905279020367912) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 1004423673115541524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056887) (lf 945830694041911304) (lf 1056887) (lf 1056887))) (node (node (lf 120957017759892) (lf 7379535378184181071888) (lf 120953527566396) (lf 120957017759892)) (node (lf 8486466157489772093634) (lf 8855401024664405458996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205487820872) (lf 97862910705714) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293453) (lf 1098979471933243404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3342661) (lf 8117450179329202356244) (lf 1204363)) (node (lf 1581231) (lf 117660227125306) (lf 1581231) (lf 1581231)) (node (lf 63227757748243) (lf 9298276029010826690656) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528306159669) (lf 945864779774967878) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1206980094371930122) (lf 3342701) (lf 111055640952874) (lf 1206980094371930122)) (node (lf 101717107957927) (lf 8043591149838238384156) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 107764957872140) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 74770817318920) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147925125) (lf 16912449571) (lf 7305793459875714990136) (lf 12147925125)) (node (lf 1564859) (lf 1008919572671741992) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 1004403883113906214) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 8560199052099731406856) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 9298167898639304491024) (lf 107759388000324) (lf 1269903)) (node (lf 12101532535098123534404) (lf 8265006138411358617658) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315742763) (lf 101159298105400) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 108858899480588) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3408207) (lf 9003056024455457079316) (lf 1105927)) (node (lf 92484965266054652776169490) (lf 119860189937736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14161584277) (lf 1004393985495842824) (lf 14161584277) (lf 14161584277)) (node (lf 139104933028021) (lf 111057050468426) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 3309941) (lf 1098993765584617514) (lf 13892968591)) (node (lf 35737953558569) (lf 8855301932278463594524) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492374438441861148) (lf 127550328922124) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846315739) (lf 9002677715489687502856) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 102264245534736) (lf 101162318233656) (lf 6107389979)) (node (lf 581699) (lf 7084387489496965791790) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1098983323579875366) (lf 15638241477) (lf 15638241477)) (node (lf 8657969249) (lf 81371108376588) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805813393) (lf 138548935098396) (lf 1044956066809086040) (lf 10805813393)) (node (lf 58829979639883) (lf 8265042170506912530496) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 101162318291000) (lf 7584211023) (lf 7584211023)) (node (lf 3457321) (lf 1099005860212703244) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3293529) (lf 882796790993616934) (lf 13356032135)) (node (lf 33538930286643) (lf 131956025983066) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426915254343) (lf 1004413776705437704) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130791) (lf 115455969452114) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 3441023) (lf 909824986230259762) (lf 1812111379)) (node (lf 1531963) (lf 8855419025868775440412) (lf 1531963) (lf 1531963)) (node (lf 1810589) (lf 81368088805396) (lf 1810589) (lf 1810589)) (node (lf 68727329366109) (lf 7231925392399170682888) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537319477261) (lf 9150287701274697891856) (lf 108857557303356) (lf 33537319477261)) (node (lf 1613957) (lf 7896026217641687826484) (lf 1613957) (lf 1613957)) (node (lf 15638257831) (lf 122609640030250) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 97860561813516) (lf 3252619) (lf 3252619))) (node (node (lf 88859811084653856798556166) (lf 102266258800686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810635) (lf 9298239982621621616704) (lf 1810635) (lf 1810635)) (node (lf 1657386792662171752) (lf 127550328660028) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3326259) (lf 6789203541226405904404) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 90119) (lf 3375425) (lf 882786895388966932) (lf 90119)) (node (lf 10994736874783047434250) (lf 138550545711156) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101190345) (lf 9150593980134220103758) (lf 15101190345) (lf 15101190345)) (node (lf 111830139851395719213236274) (lf 1004423676336767044) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1138699) (lf 3260771) (lf 909824986230177834) (lf 1138699)) (node (lf 16443154611) (lf 1134992876326158364) (lf 16443154611) (lf 16443154611)) (node (lf 1549304248486510664) (lf 91265840758796) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 113643491687329514818043960) (lf 1099000919389798492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182836931262867980292) (lf 12885450816) (lf 1044932977333436466) (lf 10182836931262867980292)) (node (lf 68723839311925) (lf 864793387331960872) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564941984) (lf 81371108728852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007727) (lf 74774038937608) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 7600923328666862616592) (lf 134148204101692) (lf 778273)) (node (lf 8486466157489704943750) (lf 7084387493895012302902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 891817741525762098) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440913) (lf 127550328635404) (lf 3440913) (lf 3440913)))) (node (node (node (lf 872488965) (lf 3260743) (lf 891794097328144404) (lf 872488965)) (node (lf 16174817455) (lf 136351925076026) (lf 16174817455) (lf 16174817455)) (node (lf 12470512451469747699730) (lf 122606687084582) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 112434676557187077582389300) (lf 122608834773062) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140973579) (lf 3441009) (lf 909834881834975274) (lf 1140973579)) (node (lf 135802102669479) (lf 6863008536317934354460) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 122608834625548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 990866690986311688) (lf 2056315) (lf 2056315))) (node (node (lf 5838659603) (lf 900825483422728227) (lf 8560172056890246201400) (lf 5838659603)) (node (lf 35738222010401) (lf 1008926169741606952) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990891) (lf 882796792805621798) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 8560280116893024223240) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 95667980976156) (lf 9003056050843736145988) (lf 1564823)) (node (lf 13490512069) (lf 7600959380553625829434) (lf 13490512069) (lf 13490512069)) (node (lf 137454927306954) (lf 1004410481391730744) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359007) (lf 111057922768908) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 909818389160345638) (lf 4764852231)) (node (lf 102816619602099) (lf 138551887888456) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482261) (lf 828737102455177224) (lf 16443482261) (lf 16443482261)) (node (lf 16980549813) (lf 1044946171204460618) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143082815497) (lf 3449251) (lf 1098999263142838314) (lf 18143082815497)) (node (lf 66524816023605) (lf 7896107269240841109532) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977949) (lf 14966161420) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 8117315064743311228936) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 117657408552976) (lf 9003002001051137835064) (lf 14698127515)) (node (lf 1630403) (lf 8855301942174068244526) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 122607492284458) (lf 1876165) (lf 1876165)) (node (lf 17249050865) (lf 882796790993436684) (lf 17249050865) (lf 17249050865))) (node (node (lf 1008911880453062800) (lf 12482723880) (lf 1099005860212703320) (lf 1008911880453062800)) (node (lf 12175256455500754599946) (lf 7896134310629814681664) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 107764957872188) (lf 7449731119) (lf 7449731119)) (node (lf 3309867) (lf 747678907909849108) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133315338247) (lf 3473755) (lf 1044926379994873894) (lf 40133315338247)) (node (lf 64325524299827) (lf 136354475212896) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003799) (lf 122604674023432) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880247) (lf 120952655151192) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570224147) (lf 9663963152) (lf 97863783120946) (lf 5570224147)) (node (lf 32439015923739) (lf 9298167905236374257692) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 882810540257738772) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 7231952413996934955016) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 1008885487810969616) (lf 1098987168514752572) (lf 51131384569877)) (node (lf 47834057990151) (lf 8264979113515059462196) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 120952655151146) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 1044932977064558604) (lf 3326211) (lf 3326211))) (node (node (lf 127005875298439) (lf 117659421818926) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 8265069196502723313736) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 7248535612) (lf 16175194345) (lf 16175194345)) (node (lf 3359031) (lf 7453286327881157722132) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 81369766526996) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 113261912113206) (lf 61026049810471) (lf 61026049810471)) (node (lf 1974497) (lf 9150593984532266614870) (lf 1974497) (lf 1974497)) (node (lf 16443662515) (lf 107764958199876) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 3211625) (lf 882806686598234154) (lf 5033517067)) (node (lf 134702591025301) (lf 8264925057125391384604) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626206978123) (lf 14965620748) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554745) (lf 1099005865245966440) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182836931262867980292) (lf 13826023502) (lf 891813885987225656) (lf 10182836931262867980292)) (node (lf 11658900734477227950108) (lf 900825483422728232) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 876647) (lf 1098959680724000788) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 8117450172732132589576) (lf 2105595) (lf 2105595))) (node (node (lf 778255) (lf 8855301925681393827856) (lf 891820485607211076) (lf 778255)) (node (lf 40136939708425) (lf 9298023804341949300790) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 122607492595762) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391763) (lf 909834881834975244) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 9002920916466635718676) (lf 4630618117)) (node (lf 1974417) (lf 117660629778496) (lf 1974417) (lf 1974417)) (node (lf 14430134419) (lf 127558314950719) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250566708) (lf 1044943972181205062) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301723147) (lf 3539313) (lf 1098986069003108394) (lf 5301723147)) (node (lf 9076653869361651925158) (lf 8264979100320919928860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 115455096930316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 6567707497755597504520) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 1117012562409111587) (lf 8117459206319666413624) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 1135030259721961512) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 1004418176765280294) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 1098953083654602760) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627507527822) (lf 105563585773596) (lf 1044943972181147718) (lf 8191210140627507527822)) (node (lf 13490512009) (lf 9298140900131284402234) (lf 13490512009) (lf 13490512009)) (node (lf 13429788193594314408036) (lf 105015709204536) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522847) (lf 120952453791756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3277139) (lf 7748434242956652068902) (lf 9597689991)) (node (lf 133603213615283) (lf 136353267253326) (lf 133603213615283) (lf 133603213615283)) (node (lf 134155184259220) (lf 105012487749640) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147507) (lf 1098989367538212938) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971768328) (lf 3375485) (lf 828760191998033970) (lf 1224996691971768328)) (node (lf 136901614297269) (lf 9150485866255372320796) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353243) (lf 860278798225293332) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084829) (lf 828737101985300488) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111115) (lf 136349106503696) (lf 891820483057057852) (lf 14698111115)) (node (lf 1459221259681833026) (lf 9150512897748741242926) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7047274567) (lf 14965768234) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 1098969576328445964) (lf 17249018081) (lf 17249018081))) (node (node (lf 1482885) (lf 14362001448) (lf 1098999263142969436) (lf 1482885)) (node (lf 14698537163) (lf 9150548936441364922432) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 122608834625596) (lf 16040943791) (lf 16040943791)) (node (lf 3440943) (lf 801722100888190996) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740061023700435124228) (lf 3277149) (lf 882796792335859750) (lf 9740061023700435124228)) (node (lf 64325255864341) (lf 138555109113976) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 1044940126038065160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 12818677848) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 864770297789153296) (lf 8117450195821876772914) (lf 10134659219)) (node (lf 138001260109979) (lf 837765192095219752) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 1004411578487455764) (lf 1843423) (lf 1843423)) (node (lf 141304224719069) (lf 828737104132898824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 6715425569931664982032) (lf 1098989367538040892) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 7896071253637961613364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 14966161450) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 882806686598234124) (lf 3227913) (lf 3227913))) (node (node (lf 126456052375686) (lf 136351119769646) (lf 126456052375686) (lf 126456052375686)) (node (lf 12322920488879339946054) (lf 9150548940839411433544) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1974505) (lf 134155384815676) (lf 1974505) (lf 1974505)) (node (lf 3506487) (lf 8560090972305744085012) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1098959680723976212) (lf 1597573)) (node (lf 11745419407) (lf 136351656640566) (lf 11745419407) (lf 11745419407)) (node (lf 1080987069697294480) (lf 9298239996915272777818) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16846315699) (lf 1098986069003329604) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559941) (lf 3178861) (lf 990893079265738794) (lf 15944059559941)) (node (lf 31339772796967) (lf 6862999529118679597084) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 122607894986764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905641238713) (lf 134155384815724) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147925139) (lf 16107044899) (lf 990893079265771576) (lf 12147925139)) (node (lf 516155) (lf 1135012667535654952) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 122606686912550) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 891787498916200456) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 9150548910053085855760) (lf 945863681135755332) (lf 1319055)) (node (lf 57730333745221) (lf 9150593966940080570422) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621465800) (lf 1044957721042681906) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3227925) (lf 107759387836428) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 1098959680724205588) (lf 13221568645)) (node (lf 63225878454323) (lf 136352327729216) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832787653) (lf 122604673400840) (lf 14832787653) (lf 14832787653)) (node (lf 16980549875) (lf 1098987168514957382) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 3178869) (lf 990902974870536234) (lf 9731956871)) (node (lf 1515577) (lf 7379562406379015110684) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 14965997580) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 7305577260705321746440) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 9664004112) (lf 909828287046959160) (lf 3959660571)) (node (lf 12953526433) (lf 7600869301964008489006) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 1044940128051331110) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 81367887151116) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 119857237147676) (lf 1098987168515063878) (lf 6509830173)) (node (lf 128106595131529) (lf 9298276008120105762874) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639378441600868452) (lf 1004423675531460664) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309863) (lf 1044956066809085964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 7231952430489609371686) (lf 11208351879)) (node (lf 1089971177462849682) (lf 131955757547606) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761367) (lf 1004410478170505224) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 990907373118521426) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187977) (lf 3539325) (lf 828760195219259442) (lf 1187977)) (node (lf 1116998273120780468) (lf 8265069172313467502620) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304989) (lf 860285395295158292) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558125) (lf 1044909887320309768) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944730714125) (lf 6862891436130552741904) (lf 1044942872669356092) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 9298167915131978907694) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 108864469516330) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 127550328487948) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 16643981352) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246155) (lf 9298140903429819285568) (lf 15772246155) (lf 15772246155)) (node (lf 8855513644349823500462) (lf 12818513980) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162419) (lf 909808493555695636) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205152083120300038) (lf 3440993) (lf 1044926379995103270) (lf 9740205152083120300038)) (node (lf 93091568025198314593337364) (lf 864776894657396764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 74774039224328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122649) (lf 134148203995224) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12013723795) (lf 327715) (lf 909824988512075826) (lf 12013723795)) (node (lf 137451705688218) (lf 864790088797028392) (lf 137451705688218) (lf 137451705688218)) (node (lf 1843297) (lf 105013293285396) (lf 1843297) (lf 1843297)) (node (lf 140754468946140) (lf 9002839845076273135624) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489084564) (lf 7896017190651223769104) (lf 127550328864828) (lf 990879889489084564)) (node (lf 127008023060679) (lf 7896107282434980642868) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 860288695843356722) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 101160975794188) (lf 3178765) (lf 3178765))) (node (node (lf 57727112241161) (lf 105565196386356) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 9150593976835685220424) (lf 16040714439) (lf 16040714439)) (node (lf 8255348851) (lf 1004413780731969604) (lf 8255348851) (lf 8255348851)) (node (lf 3506491) (lf 7231952420594004721684) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 8560117993903508357140) (lf 155653)) (node (lf 10920940896786378440712) (lf 123157382692916) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1843407) (lf 8855401038958056620110) (lf 1843407) (lf 1843407)) (node (lf 8255332435) (lf 107758515585092) (lf 8255332435) (lf 8255332435))) (node (node (lf 109960357789828) (lf 3162467) (lf 828760191729549354) (lf 109960357789828)) (node (lf 101716973740181) (lf 1008892084880736284) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449987498056) (lf 81370235961356) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66527500640313) (lf 120953527591004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 8560280139982768406578) (lf 7748434236364146507923)) (node (lf 68723570860085) (lf 1135006070465789992) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695200) (lf 1044940126843371540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 74772696760328) (lf 1056879) (lf 1056879))) (node (node (lf 270363) (lf 9150422809263519252496) (lf 1098999263142838332) (lf 270363)) (node (lf 7896134315035445444742) (lf 8265123228703135580212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807456308923179341512744) (lf 122607492366386) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326221) (lf 107756703416332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3162439) (lf 882786898073387028) (lf 1597587)) (node (lf 1433745) (lf 119859250413626) (lf 1433745) (lf 1433745)) (node (lf 63228026183699) (lf 9298276037806919712880) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329415221) (lf 1004418178912763974) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1206980094170578948) (lf 3285391) (lf 120952453562410) (lf 1206980094170578948)) (node (lf 101717107957911) (lf 8264952078723155656732) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 107758515421196) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 882780298318807048) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 810733704834072708) (lf 16912449603) (lf 7748515317645549535288) (lf 810733704834072708)) (node (lf 1564855) (lf 1008923970718318632) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 105014501015590) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 990866690986934280) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 9150666003643397701648) (lf 1098986069003272260) (lf 1564827)) (node (lf 12101460469257547055112) (lf 8855301948771138011194) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7181262891) (lf 105015708975160) (lf 7181262891) (lf 7181262891)) (node (lf 3391773) (lf 1098987168514752524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3440975) (lf 1098959680724369428) (lf 1543577607)) (node (lf 92487031319406406334308386) (lf 123158724870216) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443400341) (lf 105012487602184) (lf 16443400341) (lf 16443400341)) (node (lf 16712114405) (lf 122609103208522) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 127550328864810) (lf 7600842263877932630150)) (node (lf 66524816023607) (lf 9150449837458353291292) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305051) (lf 127558314950668) (lf 15101305051) (lf 15101305051)) (node (lf 16846315707) (lf 6789149491433807593480) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 105562780467216) (lf 1098979471933505592) (lf 10537361555)) (node (lf 614467) (lf 7379535394676855488558) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 1098969576328912934) (lf 1908965) (lf 1908965)) (node (lf 8657969217) (lf 1098959680723648524) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329821) (lf 11677319208) (lf 120953527566424) (lf 12953329821)) (node (lf 50033081278475) (lf 8855337980866691924032) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 122607895412792) (lf 7584210991) (lf 7584210991)) (node (lf 3162411) (lf 134148204101644) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3342681) (lf 891803990382575654) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 136354072559706) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 1004418174752014344) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 122609640243282) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 3473791) (lf 97862440943666) (lf 3422724115)) (node (lf 33539064487979) (lf 9150566931048665137180) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 105013293056020) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 801715507710803976) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129505521677) (lf 9297861653864642740240) (lf 990900775847247932) (lf 51129505521677)) (node (lf 1630279) (lf 8855256909476329340980) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 12818513962) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 882803388063301644) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120682653817520134) (lf 105564793733166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722117) (lf 9298276011418640646208) (lf 14832722117) (lf 14832722117)) (node (lf 1657395039200723052) (lf 127556167467068) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3375413) (lf 801722101559345172) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155655) (lf 3408193) (lf 891794094777925652) (lf 155655)) (node (lf 10994736881380117200906) (lf 102266795671606) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843401) (lf 9298167932724164952142) (lf 1843401) (lf 1843401)) (node (lf 16577896691) (lf 1044942878508122180) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 3309923) (lf 97862440861738) (lf 2885787659)) (node (lf 134702322573461) (lf 6641611578635998052380) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549304248956297288) (lf 122606686879756) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 113643749955258445145505848) (lf 127556167499880) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243008891726479364) (lf 13087801408) (lf 9003056040948131495986) (lf 1243008891726479364)) (node (lf 68723839311901) (lf 900822184887795752) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 105013293449236) (lf 843877) (lf 843877)) (node (lf 974959) (lf 1098953083654209544) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 7896071233846752313360) (lf 7453376426261984362564) (lf 221207)) (node (lf 1646665) (lf 7379535399074901999670) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 1004411580500721714) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457297) (lf 7248248844) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 9002902902068126203924) (lf 1409359877)) (node (lf 16174669969) (lf 138550948364346) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 107764958093380) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681396) (lf 990900776048754758) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1140973575) (lf 3457393) (lf 107758045659178) (lf 1140973575)) (node (lf 100617327796375) (lf 9297978754052024352796) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 111057050353676) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615731) (lf 1044909887320064008) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 963880277192015907) (lf 882806689282687032) (lf 5838921751)) (node (lf 70922862567481) (lf 1135026961187029032) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925315) (lf 1004410480183771174) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 990866692060708872) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 98966515908636) (lf 1098986069003436100) (lf 1826967)) (node (lf 128106595147973) (lf 8265042167208377647162) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 1004411580903374904) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408159) (lf 1098989367538040844) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3162451) (lf 1098969576328478758) (lf 2617434119)) (node (lf 100617462112403) (lf 117661569302606) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443285653) (lf 860288693024784392) (lf 16443285653) (lf 16443285653)) (node (lf 16443547829) (lf 1044957722653294666) (lf 16443547829) (lf 16443547829))) (node (node (lf 1224988445433233416) (lf 3539321) (lf 127550597431338) (lf 1224988445433233416)) (node (lf 66524279119913) (lf 8043681221830785957916) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810651) (lf 134153237331980) (lf 1810651) (lf 1810651)) (node (lf 9298289549712696230074) (lf 8560036922513145774088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 119856431841296) (lf 1044936275868319800) (lf 12550627475)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 105015708942378) (lf 1892455) (lf 1892455)) (node (lf 17249050849) (lf 91265370996748) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 12885426216) (lf 134148204101720) (lf 319523)) (node (lf 12175328513094792527882) (lf 8043708263219759530048) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 107758515421244) (lf 16175194347) (lf 16175194347)) (node (lf 3326251) (lf 8117315071340380995604) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541129293829) (lf 3490139) (lf 91266713354278) (lf 22541129293829)) (node (lf 64324987412501) (lf 138553498501216) (lf 64324987412501) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 990866690986729480) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 122610311200856) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 9664225296) (lf 1098976173398392882) (lf 3422773267)) (node (lf 67623924949035) (lf 9150666010240467468316) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 7305739390291907379208) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 1134986279256391696) (lf 111056580591676) (lf 51131384569869)) (node (lf 98531217821735768226848834) (lf 8855274923874838855732) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 122610311200810) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 97863783038988) (lf 3350935) (lf 3350935))) (node (node (lf 100067236438150) (lf 119858445107246) (lf 100067236438150) (lf 100067236438150)) (node (lf 61028197556295) (lf 9298086864632337252424) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 14966161468) (lf 16175194345) (lf 16175194345)) (node (lf 3408183) (lf 7748434233061047418900) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 990873288056471572) (lf 1106053)) (node (lf 11142112669538808283150) (lf 117659958689846) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1843345) (lf 8855446081551400173658) (lf 1843345) (lf 1843345)) (node (lf 16577880275) (lf 107759388057668) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 3228009) (lf 891813885987192874) (lf 13624369291)) (node (lf 16443154581) (lf 9150368772665060474908) (lf 16443154581) (lf 16443154581)) (node (lf 51133398212635) (lf 105015306240012) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 1099005860212703327) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243022086335799300) (lf 14362894422) (lf 909828284765143096) (lf 1243022086335799300)) (node (lf 11658900736126696718364) (lf 1008911876090232872) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 942183) (lf 1098959680724262932) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 8560172030501967134728) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 9150449830861283524624) (lf 9002902928456405270596) (lf 86441664369572614215221262)) (node (lf 57730333745223) (lf 8265042165009354391606) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621465828) (lf 990896933328093234) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490067) (lf 107758045659148) (lf 3490067) (lf 3490067)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 945837292856688660) (lf 4630683653)) (node (lf 131954281660560) (lf 119859653066816) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309248211) (lf 134155384815679) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028083) (lf 1044957722384859206) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301723143) (lf 3424627) (lf 909835981346619434) (lf 5301723143)) (node (lf 9076653869361651925142) (lf 8855274910680699322396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 122609640030220) (lf 1810525) (lf 1810525)) (node (lf 8255332443) (lf 6789068426640514777096) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642887) (lf 1117015860944044067) (lf 8560181064089500958776) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 1135039055815114792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 122606687289382) (lf 7315726437) (lf 7315726437)) (node (lf 8658067577) (lf 81366679191564) (lf 8658067577) (lf 8658067577))) (node (node (lf 1318945) (lf 109961632350236) (lf 108858899628102) (lf 1318945)) (node (lf 128106595147913) (lf 9150593969139103825978) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639371844329750628) (lf 101161445818424) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162407) (lf 127550328864780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3342675) (lf 801731999043043366) (lf 10134560903)) (node (lf 133603213631667) (lf 138552290541646) (lf 133603213631667) (lf 133603213631667)) (node (lf 134154513055892) (lf 122604673794056) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147479) (lf 1099000918181838922) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 3391869) (lf 7231952437086679138354) (lf 9731956873)) (node (lf 136902151184567) (lf 9298059818845317169180) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 1004393986301149204) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084797) (lf 74770817564680) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698373275) (lf 138548129792016) (lf 909834881834975292) (lf 14698373275)) (node (lf 1459205866317692932) (lf 9298086850338686091310) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7047274535) (lf 107764957872170) (lf 7047274535) (lf 7047274535)) (node (lf 17249018049) (lf 101158828195852) (lf 17249018049) (lf 17249018049))) (node (node (lf 1876149) (lf 14630469672) (lf 1099005860212736104) (lf 1876149)) (node (lf 13893197963) (lf 9298122889031309770816) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 111057050353724) (lf 16040911055) (lf 16040911055)) (node (lf 3457327) (lf 828743699055067156) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 882796793678037030) (lf 9740205138888510980100)) (node (lf 64325524299797) (lf 810733698323644444) (lf 64325524299797) (lf 64325524299797)) (node (lf 999917328870719638) (lf 1044909887320743944) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440393817) (lf 7248535640) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10403094675) (lf 10469269532) (lf 882803390747803698) (lf 10403094675)) (node (lf 104466155454618) (lf 927837185984806952) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975708) (lf 8117396129536604045320) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230805) (lf 6862999522521609830416) (lf 1044950569250865212) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 8043645206227906461748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243881) (lf 134153237332010) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260681) (lf 891813885987192844) (lf 3260681) (lf 3260681))) (node (node (lf 1035927981531652230) (lf 138550143057966) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12322920488879339945998) (lf 8265123239698251857992) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2105585) (lf 891820484734795844) (lf 2105585) (lf 2105585)) (node (lf 3522871) (lf 801722104780570644) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 7305793440084505690132) (lf 1138823)) (node (lf 16040452263) (lf 138550679928886) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 9298276025712291807322) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1099000917779185732) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887580933094851559428) (lf 3244397) (lf 1044936275599491114) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 7084360458003596869660) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 12818284556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 666607512983797768) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99516339626117) (lf 16107044931) (lf 1044936275599523896) (lf 99516339626117)) (node (lf 516151) (lf 1008916274136809512) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 860285396503117862) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 8117459179931387346952) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 8265123208911926280208) (lf 9002956971651933814852) (lf 1564833)) (node (lf 48933166948361) (lf 9298276005921082507318) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664621449416) (lf 105015306715186) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277077) (lf 1098986069003108364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3293515) (lf 990873289130475540) (lf 1220741)) (node (lf 63225878470707) (lf 138551351017536) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443482323) (lf 860268901815189512) (lf 16443482323) (lf 16443482323)) (node (lf 139104664576181) (lf 1099000917913403462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222795) (lf 3195253) (lf 1044946171204288554) (lf 11745222795)) (node (lf 35737953558581) (lf 7600923335263932383260) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 120952655151116) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 666607517547266056) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 95667175669776) (lf 945857082723811384) (lf 6107144219)) (node (lf 17248559289) (lf 7896017207143898185774) (lf 17248559289) (lf 17248559289)) (node (lf 7315693637) (lf 1044957720237375526) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 882786895388639244) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 123155772080156) (lf 1044946171204403274) (lf 4362346513)) (node (lf 15638012041) (lf 7600959383852160712768) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 1044940129259290680) (lf 1957999) (lf 1957999)) (node (lf 3326247) (lf 120953527566348) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 828753596807315494) (lf 13355835527)) (node (lf 1089973376486105234) (lf 136353804124246) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 48934106587207) (lf 891817738707189768) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 1004423677276291154) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319057) (lf 3359103) (lf 9002839868166017318962) (lf 1319057)) (node (lf 136351858475188) (lf 9298086840443081441308) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980386013) (lf 1004400583371014164) (lf 16980386013) (lf 16980386013)) (node (lf 70926889558109) (lf 74774038790152) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 33537051025421) (lf 7084252365015470014480) (lf 107759387836476) (lf 33537051025421)) (node (lf 1646789) (lf 9150666020136072118318) (lf 1646789) (lf 1646789)) (node (lf 16040927463) (lf 111063492804650) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 7248101388) (lf 3195139) (lf 3195139))) (node (node (lf 56628003282983) (lf 16912449576) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314800843) (lf 8855446067257749012544) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 14965997628) (lf 1974385) (lf 1974385)) (node (lf 3227955) (lf 1044916484390076436) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205152083120300036) (lf 3473761) (lf 8560280133385698639910) (lf 9740205152083120300036)) (node (lf 11363716797751741530132) (lf 900805692213231644) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287348809) (lf 1098983321566609416) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 134155384815704) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161207443) (lf 548904) (lf 9002920932959310135346) (lf 14161207443)) (node (lf 35738222026805) (lf 900818886352863272) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555800609) (lf 81370236518420) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105000128732) (lf 882780298319200264) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 990879889489084564) (lf 8855247882485865283600) (lf 7248478268) (lf 990879889489084564)) (node (lf 118210990497927) (lf 9298059832039456702516) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 1004403883919212594) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195149) (lf 990893079265738764) (lf 3195149) (lf 3195149))) (node (node (lf 57728185999369) (lf 109963242962996) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165199) (lf 9298167929425630068808) (lf 13893165199) (lf 13893165199)) (node (lf 7852679251) (lf 945863686705791044) (lf 7852679251) (lf 7852679251)) (node (lf 3522875) (lf 7305739396888977145876) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3326269) (lf 828743702544842772) (lf 286725)) (node (lf 1333122668064743432) (lf 131953475846196) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1974479) (lf 8265123242996786741326) (lf 1974479) (lf 1974479)) (node (lf 8255332403) (lf 122608700555332) (lf 8255332403) (lf 8255332403))) (node (node (lf 109960827576454) (lf 3195235) (lf 97860561813546) (lf 109960827576454)) (node (lf 134702591025331) (lf 1080949679992406044) (lf 134702591025331) (lf 134702591025331)) (node (lf 1549291054346977352) (lf 122605478772748) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 113643749955258445950943288) (lf 122610311331932) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220629) (lf 13087752250) (lf 990889781804892210) (lf 1220629)) (node (lf 68723570860061) (lf 837769590141796392) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450662432) (lf 1044916484390510612) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056863) (lf 990866690986704904) (lf 1056863) (lf 1056863))) (node (node (lf 270359) (lf 9297996761853464100880) (lf 127550597431356) (lf 270359)) (node (lf 8486430125394151096454) (lf 9298167918430513791028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 882810542271004722) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375377) (lf 5906071564) (lf 3375377) (lf 3375377)))) (node (node (node (lf 873778601320824964) (lf 3211591) (lf 9002893894868871446548) (lf 873778601320824964)) (node (lf 1974447) (lf 123157785346106) (lf 1974447) (lf 1974447)) (node (lf 12470512453668972421186) (lf 12818571276) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867061) (lf 108864469663814) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1206980094371930116) (lf 3375473) (lf 127550328635434) (lf 1206980094371930116)) (node (lf 135802102669491) (lf 8855247889082935050268) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 122608700391436) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315186360) (lf 891787497707765768) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 16913031292) (lf 882806687940509752) (lf 1237015)) (node (lf 1564847) (lf 1117010363385823272) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 122606687060006) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 1044909887320686600) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 9298275985030361579536) (lf 990899677409542212) (lf 1826971)) (node (lf 12101532535098123534344) (lf 9150449853951027707962) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040943819) (lf 122607895019576) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 990902974870536204) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 828753594659717158) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 131954818023496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 860285394489851912) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 990902975072010314) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187857) (lf 3252619) (lf 7248478250) (lf 1187857)) (node (lf 66524279136297) (lf 9298023790048298139676) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101305051) (lf 12818677772) (lf 15101305051) (lf 15101305051)) (node (lf 16846250203) (lf 747672308961034248) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 109960827043856) (lf 8560280143281303289912) (lf 10537361547)) (node (lf 680003) (lf 9297996778346138517550) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1099000915765919782) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 828753594659684364) (lf 8657838145) (lf 8657838145))) (node (node (lf 15100813469) (lf 12080021544) (lf 1098999263142838360) (lf 15100813469)) (node (lf 58829174300683) (lf 9150485886046581620800) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960527) (lf 1098979471933562936) (lf 7449960527) (lf 7449960527)) (node (lf 3244331) (lf 6567788569145960087572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3359067) (lf 91265371176998) (lf 1122313)) (node (lf 64325255864371) (lf 138553095848026) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 105012487979016) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 1099000918718709842) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 3506559) (lf 990889780730888242) (lf 5570207763)) (node (lf 67624059232307) (lf 8855446047466539712540) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980353181) (lf 81370236289044) (lf 16980353181) (lf 16980353181)) (node (lf 68727329235005) (lf 9002812823478508863496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 810727101253877776) (lf 1044943972181000252) (lf 33537050976269)) (node (lf 47834058006599) (lf 7084387492795500675124) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 14965997610) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 97862440861708) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 109962840309806) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810629) (lf 7896134315027861192776) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723048) (lf 7248273468) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391797) (lf 7231925398996240449556) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 909808493555843092) (lf 155659)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 1974473) (lf 8265123247394833252438) (lf 1974473) (lf 1974473)) (node (lf 16846332147) (lf 1044942872669577284) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 3342691) (lf 1098976173398310954) (lf 5033271307)) (node (lf 12416622741) (lf 6862972507520915324956) (lf 12416622741) (lf 12416622741)) (node (lf 1794139) (lf 12818137100) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 127550597431391) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1243022086335799314) (lf 13422362659) (lf 1098976173398786098) (lf 1243022086335799314)) (node (lf 68723570810909) (lf 1080966172666970152) (lf 68723570810909) (lf 68723570810909)) (node (lf 876645) (lf 81371108990996) (lf 876645) (lf 876645)) (node (lf 909407) (lf 7305793433487435923464) (lf 909407) (lf 909407))) (node (node (lf 221199) (lf 8043645186436697161744) (lf 891820484265033796) (lf 221199)) (node (lf 48933166964805) (lf 9297996782744185028662) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835899593) (lf 1004418177570586674) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490065) (lf 134148203708428) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 8560199058696801173524) (lf 4630585349)) (node (lf 1581201) (lf 109964048269376) (lf 1581201) (lf 1581201)) (node (lf 14698602707) (lf 122609640030271) (lf 14698602707) (lf 14698602707)) (node (lf 13724918087124272316468) (lf 1004423676470984774) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154255887) (lf 3482023) (lf 990899676335603754) (lf 3154255887)) (node (lf 135801968320663) (lf 7084387479601361141788) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 122609103093772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 74774038544392) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 1008923977362178134) (lf 9002893914660080746552) (lf 12282159251)) (node (lf 70922862567457) (lf 1080987063388209192) (lf 70922862567457) (lf 70922862567457)) (node (lf 1990851) (lf 1004411579695415334) (lf 1990851) (lf 1990851)) (node (lf 1827007) (lf 1044909887589253128) (lf 1827007) (lf 1827007))) (node (node (lf 1564815) (lf 100066027552796) (lf 909835982286176326) (lf 1564815)) (node (lf 110514274869385) (lf 8855337977568157040698) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930661) (lf 1004413779926663224) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473695) (lf 115455969345548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3195219) (lf 6789203551122010554406) (lf 4764917767)) (node (lf 133602945179827) (lf 123159127523406) (lf 133602945179827) (lf 133602945179827)) (node (lf 134155184259268) (lf 1004403881100640264) (lf 134155184259268) (lf 134155184259268)) (node (lf 9298276040563618513076) (lf 111057922941002) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784716) (lf 3187075) (lf 1099005860212703274) (lf 1224996691971784716)) (node (lf 66524816023593) (lf 8265042150715703230492) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353243) (lf 134148203995148) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 747672312182259720) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 123154966773776) (lf 9003056044246666379320) (lf 14698111123)) (node (lf 1728707) (lf 7600959373956556062766) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 122607894986794) (lf 7449944167) (lf 7449944167)) (node (lf 17249050817) (lf 990883183660941324) (lf 17249050817) (lf 17249050817))) (node (node (lf 352291) (lf 13422362664) (lf 1044956067077619804) (lf 352291)) (node (lf 12175328519691862294538) (lf 8855365002464456196160) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 122608700391484) (lf 16175194343) (lf 16175194343)) (node (lf 3359023) (lf 747678909252026388) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134925950981) (lf 3178845) (lf 1098969576328626214) (lf 40134925950981)) (node (lf 33538930286613) (lf 136355548954736) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 990866691188293640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 127550328922200) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 13087408144) (lf 7453367409167124955186) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1004410478975811604) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 7453313342881852227592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127537679366701088780) (lf 6641611572038928285712) (lf 990902974870536252) (lf 85837127537679366701088780)) (node (lf 98530627489893313900199942) (lf 9297996781644673400884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266164902) (lf 127556167467050) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 1098976173398310924) (lf 3178761) (lf 3178761))) (node (node (lf 126456052433063) (lf 123156980039726) (lf 126456052433063) (lf 126456052433063)) (node (lf 43435743043599) (lf 8043744296414825070664) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974511) (lf 134148203733052) (lf 1974511) (lf 1974511)) (node (lf 3424567) (lf 801722103438393364) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1044916484390223892) (lf 1138821)) (node (lf 11142328850567594852366) (lf 123157516910646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16175079625) (lf 9150593986731289870426) (lf 16175079625) (lf 16175079625)) (node (lf 16577880243) (lf 122608700719172) (lf 16577880243) (lf 16577880243))) (node (node (lf 111061010333835) (lf 3309929) (lf 909828284765110314) (lf 111061010333835)) (node (lf 1098979476296319124) (lf 9297942725255005323292) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033349713947) (lf 122607492284428) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283625) (lf 1099005867393450088) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99516339626131) (lf 14631329882) (lf 945857082320977976) (lf 99516339626131)) (node (lf 1564735) (lf 1080969471201902632) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1099000914557960212) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 882780301003620360) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 9298023783451228373008) (lf 909834882774548548) (lf 1319067)) (node (lf 48933166964745) (lf 9150512902146787754038) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461640) (lf 1004423675128807474) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178773) (lf 990899676335603724) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 990873288056700948) (lf 10000343173)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 105012487356424) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114419) (lf 108858899685446) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301985295) (lf 3506547) (lf 945866977925742634) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 9150422815860589019164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 12818513932) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332411) (lf 666607515668217864) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429905047) (lf 1135043453861691459) (lf 9002902921859335503928) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 1135043453861691432) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 990883183862710310) (lf 7852597349) (lf 7852597349)) (node (lf 8658067569) (lf 801722100888010764) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 113260167282716) (lf 8560280150977884684358) (lf 2214830097)) (node (lf 15638012101) (lf 9298167921729048674362) (lf 15638012101) (lf 15638012101)) (node (lf 1639378441600868458) (lf 122607895248952) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211559) (lf 7248478220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 9002812839971183280166) (lf 11208302727)) (node (lf 837769598330101906) (lf 119861129461846) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1098999269451923604) (lf 882810539452432392) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147447) (lf 115461539430482) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 3416479) (lf 8117396152626348228658) (lf 1187983)) (node (lf 136902151184565) (lf 7896134290838605381660) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843421) (lf 105013292908564) (lf 1843421) (lf 1843421)) (node (lf 68727732019293) (lf 882780298319052808) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618171440365453450) (lf 702640709391581200) (lf 107758045659196) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 9150566940944269787182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 107758515421226) (lf 7449927751) (lf 7449927751)) (node (lf 17248821441) (lf 107756703268876) (lf 17248821441) (lf 17248821441))) (node (node (lf 15302295684) (lf 15033172008) (lf 15302295684) (lf 15302295684)) (node (lf 15772377291) (lf 8265123235300205346880) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 122609103093820) (lf 16040911023) (lf 16040911023)) (node (lf 3506479) (lf 81367887331348) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 9002893904764476096550) (lf 79791760605864921497911300)) (node (lf 11363464596172608782356) (lf 819740897712603164) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1108007568553951382) (lf 1044957718224109576) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295513) (lf 14966161496) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013707411) (lf 10469531676) (lf 9002893911361545863218) (lf 12013707411)) (node (lf 137451705688242) (lf 1008901980485435432) (lf 137451705688242) (lf 137451705688242)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 140754468946164) (lf 8560117987306438590472) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 121506840682645) (lf 7084360451406527102992) (lf 115455969345596) (lf 121506840682645)) (node (lf 118211393167559) (lf 8265006135112823734324) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227497) (lf 134148203995178) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293449) (lf 909828284765110284) (lf 3293449) (lf 3293449))) (node (node (lf 31338833174537) (lf 100067638165556) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339913230) (lf 9298140907827865796680) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 1004411581708681284) (lf 1990771) (lf 1990771)) (node (lf 3359035) (lf 9002812830075578630164) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 7453367392674450538516) (lf 1204359)) (node (lf 16040452239) (lf 105565599039546) (lf 16040452239) (lf 16040452239)) (node (lf 63228026216531) (lf 9150666047623862812768) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 909835982755938374) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 3260781) (lf 1098979471933243434) (lf 9887580933094851559428)) (node (lf 93696104730989123407855638) (lf 7379508363183486566428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 6375833612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 747672307484426248) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312389) (lf 16107724912) (lf 101162318004280) (lf 10537312389)) (node (lf 516143) (lf 1117002666804314152) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1004400584578973734) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 8560181037701221892104) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 9298140877041540218896) (lf 990899676335767620) (lf 1826977)) (node (lf 57729259970569) (lf 7379562422871689527354) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 122607492759602) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 108857557303308) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 9003001981259928535060) (lf 13221666949)) (node (lf 63225610002451) (lf 113263120072776) (lf 63225610002451) (lf 63225610002451)) (node (lf 14832787605) (lf 666607518017028104) (lf 14832787605) (lf 14832787605)) (node (lf 16443662517) (lf 945866978798223434) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706443) (lf 3228021) (lf 111057922768938) (lf 13892706443)) (node (lf 31339772813353) (lf 8043645193033766928412) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567320846489067610) (lf 122610311200780) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980599003) (lf 8117233999950018412552) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644179) (lf 98965710602256) (lf 990893079266000952) (lf 3959644179)) (node (lf 1153027620231119008) (lf 8855247898978539700270) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 105014501408806) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 909808493555515404) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 131951865233436) (lf 1098989367538319434) (lf 6509830161)) (node (lf 1044945627757707400) (lf 7896107289032050409536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211051) (lf 1044957721445335096) (lf 7584211051) (lf 7584211051)) (node (lf 3375401) (lf 1098999263142838284) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208417415) (lf 3227993) (lf 828753598149492774) (lf 11208417415)) (node (lf 1089973376620322962) (lf 138552827412566) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 65426915254355) (lf 1004411577682149384) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986667575) (lf 1044950569250971730) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 3383707) (lf 882803388063383602) (lf 1204243)) (node (lf 136352328261814) (lf 8043744272225569259548) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103322218653) (lf 860288693830090772) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558077) (lf 1098953083654062088) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 18143888187405) (lf 8043483056850111528976) (lf 1098986069003108412) (lf 18143888187405)) (node (lf 13490495621) (lf 9298276001523035996206) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 111057050353706) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 134148203560972) (lf 3219847) (lf 3219847))) (node (node (lf 56628003266567) (lf 98967723868206) (lf 56628003266567) (lf 56628003266567)) (node (lf 8634058124478159274122) (lf 9298167925027583557696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 120952655151164) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277107) (lf 81371108556820) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79174032212100) (lf 3490145) (lf 1044926380263669798) (lf 79174032212100)) (node (lf 11363716799950764785684) (lf 927827290380107804) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526963769431) (lf 1098953083654496264) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 1044956072647655516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013756563) (lf 1597480) (lf 1044932977064869938) (lf 12013756563)) (node (lf 35738222026781) (lf 927840484519739432) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695256) (lf 122605479329812) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 140754468896988) (lf 891787497708158984) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 120957017759898) (lf 9297969740255699828752) (lf 134148203937852) (lf 120957017759898)) (node (lf 127008023109831) (lf 7896134304032744914996) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129453998121) (lf 97860763222066) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244301) (lf 1044936275599491084) (lf 3244301) (lf 3244301))) (node (node (lf 1333096278779019272) (lf 113261777895476) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 131405532717255) (lf 9298276015816687157320) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 945863680263340100) (lf 7852679219) (lf 7852679219)) (node (lf 3178813) (lf 7453313349478921994260) (lf 3178813) (lf 3178813)))))))
set_option maxRecDepth 524288 in
private def p35871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd64984c82111854c1e07292eca60b1e7c461530380ae018c1df530180c615b41c552ff818202f4013435986820d6297ec4d90a154b4e96989cea5f70b0c4d752f9827605c297bc6c105ed141e2758506a5eb158c2cc4fcb9f96419c0b38f4ca5e33c1475481671d7917362e785cd0a613afe43d88c991962322755ceab139a0b144e44eab858e0b3c5074e9da5e23aac0b5816d1d393aae75f81671d554bce2b18594a5e33adc75181691e0d4bbe38a871d0de94bb61a0803502224a7c1ac52eb869e0d2422a52e989ee19b41bd84789f9b0efc1fc838a9e9f3f347a7816720d10be619182f8a5cf00e402b807e8f9b20243e652e59436276c1618a3aa5c7006c010807ea5c3007c03f52df84be009c0a882faa5bb015c0f952db8ad6159c398424783a2091a96cc6c105f14b5e2d181cf2471495e3a59256a5ab1d3c19f52d394220b0c51752d18aa601243bbc58700f2225c43a8776a59f41dc0198f52a59b158c0f7520f815e0c742e2874324ca179c3e7d20f0f9d15660578218853b1564301829d0a3607943b6888e85f70c8c17d52cb86461b0417d52c9829205fa963c7350c4e1bb2962d2b725794b0e29c85868f1b1e344eb52c18bae174c29852bf88ba122a95ec1cf011a083295dd2bb23420e648c751e1a3c20efa95dc39f072646ca95cc39f0a720d6295bd2090ef54ad68f18a0913ee0b144fd52b3807a0492958c71d0e261a9a957c7370dd94ab6019835aa5570c8c307861305ed4aa60e7809304190d6e29e835a8eb714f42d18341039e0234019875a904321d441052a78a964a9602081d6a5471524327479f90ea1e7a950c5f10bda1cc294fc8230f4320243d0529d8a4a149c36651e78ada479a444c3210eae072419f478d84462714117893b0462276419088fd11f613ac3a181bf0cb614143c6814902aa26a425c89d48f1b13ac117893b037e08c44ec874311f623f41908223138a196c282878d05f51f1e3a786fa8f1b1b0436589dd096e275232dc1bf0e8613ac2e2831f015e0b8c43b887d11be22bc3d587cf11ba1e34456929b0432033c06885e50bce1554023808d0056168c29a820d0f961f1c43a88c70ece22243dc80130a360794094865b032a1c4409c86ab05f54a6e2e2831f015e085a94cc73b06694a5e27587430a094a5614a9286a49b14ec92652938fb61e5a948c6bb0e921cc2947c34b09f213dc1c5528d8d2a1a74398528b8126082a3edc8cf0fb54a261479287807a075a942c10308710a7e18e829e86af00bc1ab807525071dc440d525d86324972940c02f06ad49fe1a5805d01860e2a93ec063043a07c293dc2a323cd49e618c874324be499493bc80b24eb237c3e7527390f249c646b87a4a4b7195c92d526f8e8613ac2e183f724db179c90788408d771af435d8530a4d7169c2ed52698a821a6c2ca52678b8a179a932c5c503b60862931c4eb038249742829261902621fe440887ea4bf0c74161925d83820ce292dc31d03b6171410c81910541496635c814305dd495e2e68730a4ab13cc26d850aa4a713d419186cb0e6149260eb8041007a11620c1c61d0206096a0c0c181032e060a91cc51b249216e2918c26d01ca044a917c55b00a20dca3b8c8d10ee11d8e3b19238913b20641ac46a98d821cc2352c6a90e2a1a923b1d2311de614cc7bd802b0a96449c1a0839f06b2450c40e8763113a42642a491450b4648ba928c6e30b71493e4128818a45f14cc917435386820d4a926c6e50b71492e28d92499136233c44252478b4216d2918d2310a924514299854b0072449c8a1834101b63dec84c9119010600cc2d186e5071a490a922c34106b548d62d185b4a46348c42a59235224d48c684c854b224e450c02c913107220d0c2a491450a66168c918524386ae49062dc923f903a48f6463889ca4671b9431847c5a4661f123b2c765118218c23adc20d0f8a1d6c40c835aa47719c409b82b4a47315148a0523781b6020a91ac0331ef520d641a9233919e2062918c357103a1d8c44e922f8b721b9488c522d8a7e00d41ad522b8c361b2c12e522981ce044a913c671026e11da912c3470bfa039c216479d914a1e72911c19510d2235c3d65221906a233c3bd521f8d221a5c398521d82d2029a044c6bf095d021e0448015010d486e2b182a90b77017c0f945b78b76143c2db521981ea049290bc5a10b71485680d82911ff1484e36482f68f7b001c00287bc81eb03d407981b28dff13e42ec84008dfb1bf438986fea3bf0a348ef47bd8bfe091a3b6c76d0f7920b643a882ca3fb47f43e252118e22179c46e920f91be229a906c8cf106920963ad8824a41720944678890a413233c3e252038b46480a429c76510a5224e2a983708ebf1d7c44947df8eca1f7a413c75f104d481e41c88c710a148161d88596a407226c2dc52018ed21f2a8ffc5b9106a47f6467889aa3f71cdc2f347b791a21eda41ec5f30b2d1da63b4883c8f6b233c3da51f9913a1d8c45f8630a3ef1f748fac8c70f8d47ce06991f190fa47be457878ca3db04c409a8026a3d704cc0978026a3d302bc06851e780c607ca19bc319066d0a1614291e581ee096a8f1d1e323ca0b0450751e59476478e16582bd143547861c484030715477e07b91dd8c26096a8edc199034205fa8ecc19b034605fa78dc391073e0e6c78d435586820d528ebc1c10669) (ReplayFast.packedGroup 6 0x4ede3928220a76b12f439c8504a76721f445691ef10ee49d405785c52763499c2ac81fb01a11376360874d09ba1bea9d7c30d271d0bc635982f0a75b0cdc37793ab91822032419c83310f94ea644793a790ae11c29bac14b26e94e960e092fca6b74d6c2f253a3823e05ea9d0c3c107e94e7e8f88506a73b49d43c3539ba3d60ada9ccc0b707ed4e3e0dc938e8cbb1acc09d831b097a1ce40dd84eb10ee21e43fb927111820bc4177817102e61bbc37691d7011a168c2ff80e50b6a226c90487db0f66082c123865d0b9222329b3c5c326cd4e5e05883f70732179a9cac0af066e4db406753938b8a4dc49b085e4a72349c43d6538f897a4bf29c6c35d089d4e2e0a1849ea713015c0f8538787a612b299bd3370a094e162b181f0a7071cec19b5381829612c29bfc42f09554df62e183f4a6f715b41c45379827a12ec9bbc6b1093d4dd61e984b0a6e7055436584b08bd31c9423c45e38bd21c142f1537183724dbe3a28336a6db1e3c409536b8e8e0cda9b4c03903ad49ce9398172a5fb1d1c97e536781620fd29b2c8ad0bcd4d8e2e1836707ed4d8640a88b2a6bf1d6440c535d80724a2a9add3510a0d4d660e3850aa6af15fc9aac5c30bcd4d4e282935190fe22c29a7d25b01a14d364208786a69708bc043534989ae142a9a3c0db010d4d162bf9266a687172c10c52dd8ac64b729a0c0d124b6179a99fc853103d4cf6358849ca677044c99cc00f01494cde3779335918221e2999d32f266347c406852e5a5ca0cd297ec33725cb204c43f8504a5a320843d752b98f9a1ec294cc03d251715140eb528180a601540d952638ece1eba8f9d1f3265d497e0ca88b4a4b71e444595257803a01fa928c53f2619490e25a8458a4630ddc23c521d816203423fec7fd110547a6081861d04b9475e376853b0ddd196e191865a913b14fc44e4fcd869a3f32474c34124850a760e6829c91cf0e64968435786820d5a472c2c724b5238e016811091c300c490e48df8a76494246ec31924c5235e27992fc91ab00bc95c46bd8d7a495a2acc31f0ab10bde19382f691a33aac97248cf86324a621adc34106b5232e1a09280918f169494548938686224a457c74724bd220601a923084870744121433986320ce210bc31f042d08360e7820c8417073c10543d1868a0f4243ac1bd23d11416275850486db0d0c1b6437386860dca150c31d054107960e681e483c707340f14219863e086210ac31f04290f361a283cc84930744124424583a20912436c31923ad0cd618c833486670c64199433186320cc240bc03506a910ae1a3842a86df0d0c1b7437186860dc21bac34306e9109e1a3842688530d1c214449b89da126a24fc4ed093d0fd627883f4893313b424c4795902e1e5240ac81710291ff640b87fc8feb205c3fa47d9902e1f623c8c8170f210656440819481e3220407847a991021ea2424c88110912026440886c8f1f22043c740139012004a403c809100d1e1640487848ef320243bc47e390121f8a3b3c8750ecd218e43a88628f0721d43c148ad915e22b2423c8af108d20ce45788328fab22bc3ea47c3915e1f0a445c8cb11151fa646587e890af232c42b4831919620c23b5c8d70ed5230646b88d490d3235c43447f991ae1fe23f3c8d70fcd223646f888c8f27237c3c9486791be219a420c8df10811fde46f87f68fd7237c3f548a5914a2302439c8a510e521864528860900722944014871918e21c241cc8c71071200646388008eff231c3bf485d91a221723d9c8cf0f651d664678758909b233c426471191ca1c4245cc8e90e2122de4708710916b239c388488f91c61c42446c8dd0e21182e45c860a911722d43054887916e182a28dc88b0a352216443851a8f67221428d47b1911e146a3d7c88d0a3506563d881948f571ebc0ca47958f6606523c9c7ab032903c63ca80f08ed71e4c07840138ed6004a3b3c76700251d863b080128ebb1d7400947598eb2004a3d2c1bb09d6141443c88d70f4a04ec0b888d50d661bb443b88df0fee09b4177c31b05dd0bc618d82f0893b13b424e446f89de11ba236c4ef08d911c6277847087e713c41f943f789e20fda1e5c34507950f3e1a283ce87930d141e4442d868e10b2281c4eb0a0513fe27584fe8a0313ac28052f786464bda044c4f501114b5619092d4a5b30c8c96c527b8ada49ea997c1bf252d49763a3925ca553169495452858c3a4a12916c341245949560e39254a4b30c6c92c522f868648ba909c323242508861938220880313e420044ab89ea12aa1efc34d07bd0ace19282b2856f0c9415b42b9864a0ae2996c32305ed0bd619182f488730d3c21c438986960e2223dc4f708f511e627b847888ef13dc23b42b1864a0ac215ac32505690e2e1a5838a870f0d2c1c3438386960e0a1c2c34b070911ce27b847288eb13dc23a433f86420cfa285c4f30a1512ce27a84b2895f13d425744ad89ea12b2258c4f509614c061a59300a52b152494a522789ee489a91dc32524754cae2a0864ea6530394123929302254c9e8f381f30ac60efa93ec56d24f91eb63d68194a64b14742a2930303e14c8e01a8358a643044c98fd29f06b14c7607392eca63715042ca93198a4e193a3e0c8cb0f81216644088588fdf232c3f75317829205e298ac1671d5d4c4e0f681ef2623005428e81d6a61f00d4986c62f2617)) (q (ReplayFast.packedGroup 6 0x59ca5554f990461de40fe8078a9ef0b946aa54f5805e0d649418076a9e720641ac54f18b4a4ae495454ef83fa00bc41194ed8ef201e2a75c7c506b153a619283211d55539e1c8839f18b9538ea718e0d0a7a3a32a72c325064e0a4498954e38a6a14e470954e181de1d62a6fd47f0f9e1562a49c6470d412be6a498af8a9bb14ac32742db864a0c8416d54db86460c9419381ed003e097c29381eea9b3012403c54d7811a0282a6ac5a30f6552fea5f8b60a9a7098416c54d1a9824c1447154cf81ce17f421554c18a6e09b4a6054cd86e610aca65c8531055530e38d83250e520c84a6154c98a6e19f447354c789e202dc0ca54c5904e1d72a61c2df05b2191c34f54c18bfe52520fac325064e15b403181f4a97f0c9419392cca97b164434f54bb871e0d62a5cc783014952de2a9836ca96b024c2d283cea967023c05254b190424912a4ac67d0c5d350e19183251a7f040c30e825e9a4b000c002820d23ee0922690c3270642525268ec8a70bcd34663ec88b899a74c140884c8982224c143174b61a962334c6448b610e460c8c38d819d034a34fc69281791a32059ca5a94b31a420a441418d430dee347437282e5157152d66928d3f16c21c8c191871b06422abc1728d1d0516350c37b86e5158d52ce6928b610e460c8c38d94b5058629e417283011a3a52cc54554b59a4a2d8439183230e360c9455582e50602347455694b385161bdaa58cb610e460c8c38d832506420a5414782891a86348468e8d251a7e1bdc68c86e505ca2e3c58882c3175152be3098258a95b0bfc5b754ab811a0292a54c2e5294f168c95e54a5873a0d62a51c17902ce528654e8a9b06022aa2a4fc67d141152661cc8553291f01241b9548d8e361ca435354878722154c9614d3b8c1203bc2154d29940a280e50184b714152d86a438323064a521468e8d29291a2d8469282e51a3134a6a428d1d254e34a4a438d431a76334ca4c8035291e17fc12387e1293b1e7c088548fa90a09b468e4d3b9a860c8c1928321283a00f469d8d1d03ae099c2a28d2105b7523c16d5487864a0c8416c9486a93717fc317549986460c9406f80e504ae3472a4bc3270642036ca4ac5f30469521ea4383211a42524e4e382c313f55246192832105b134ee6a18325064200f40eb85451a76523c50482db0cfe3482a47c71b0e521a7aa43c71b064a1ca419094851a3a52346a1826d04ce334c6909289290e0b6aa46d4851a3a0c94190929519a6099416c8d20a91700e4a44c54903ad521619183252909521e2a2869ea90b096412b8521290700640eb5481864a0c9c02b81eca8ff17142f2547d8616233aa3dc31b0d662232a3cc19b034605e230bc61b0c2d51de38a8478a817502c1df53cb816e4f2a9dac87f101214140c2849ea66b12dc358873903764ed41879334a84706fc05894230a0d51d60e1817ea8e70e6c9615471808e00bc03c928306a951be0aa86cb095d51b63a486410d45506639c9418a8d71d4c35140bb817202ec013546989b6519e3a99358a6db4db419c546582761acc17754638cde0ae2a30c739096e14129a4c75326914fa60df93e8a8bf06fc283545d8cbe04b4150545b8d5a1ecaa2cd1eb004e093415a54578b861792a2ac8ad0f4d49ce9398502a8a7514c8a6868123a9514e33e868522a12cbe2bd8b2ea8a329aca27ca4509022962a21d43f2885513624189c09e8305ac0b68f40a89715ec59b53558afa4d52a24c5c31119511e09b847aa88b12dc4e153378d624cdaa21ca41288311fc524543f890611f452e40fd820203f40d9543d88fe26e2a1dca7308fe297aa1cc57f074d50de1dc803b010950d62178472a86704840bc5431864605240d9542f82920beaa0ac14b07ae12c29fac12d28294f869fa8358a6d707049b5538b8d724e2a96cc14925b1167629f8353103e2074452923d0c52145c2fc85fb0b7222349f0459b8b3614742ce53b18b8a02bc3d187a724ea47bc45693b0a85b02c40db93b523e347c4067542ba7c6033aa14c42f08ed509e02381e4a84b06ec9da5407a80e05c2a11c3f52843211c43e541f831e0bba3fac12d0fe9507607b8256a83704dc23c54198a064cd699a86ec8feb13bc18d865f04720a7c3fa88b896a702c40578b52a66f1ce499b5413a82610bc38e84aea82f0d3c1a684aca82b197c14f5413885e12b423b83d923d9504643b8504a81f0f640a984b0a81b007c09253a7a74e2112a05c06701a150269a680d0a80f1ea43fd5391a72205c2a02c0470aaa498a3d2c4bd0f494f0e1fb83f50aa64f0c1e754038f3e1f2aa00c42f244d4ffe09f82ee840b076410253fd81424fee3c28822a7f31d9c3e553f790721d829fac58727e71d7c40d53c986464f229f8d28100fd4fbe0838621083a11529f6c4db25914fae4348878a7d302c406742f182760bc29f3c145028e009a178c30705e14f960a5817ea7c747bc3d553e1914e17929efc7570a154f762bf807126814f6e0a2811902f94f6622683e889cf139c9e853d78e2a1c7437d53d58b724f4e3c288a2a7a3060494a86fca79f4ecc99753cd8cd21cc29e5c5cb07e94f2636282f90c2f185c39842178b96085a9e3c1c525914f16409887f0a0d4f0e3b487aea78300cc05253bf80b202029dec6c905f54eee21784af0e3a11da9dcc1c911af1d3446b5383861a4e0a32ec3070cb9) (q (ReplayFast.packedGroup 6 0x4c1431855698e421c6437d5563833e069c27a8a650972558c4e0556794da28143138a6a937726ecab38a61097a299aab3c4b9097629b2ab1c12102f950fe0cf81a702fd22ce38c84f309ee067c27a88b31b7e295c52c943f1d0612dc52f95630c82192c52e8a010596559619f8a32aac71c8438c86f8a87f558c70884e109ee13cc52c88b31b7e1c643938e710d4e50fc52e86811d2e112c21e8d091cc200d407388171032208c42687a1085604442fb82612545558e4598dbf0e3213dc39384471d2e1a84738868114b9558605b8216aabf03946cd555d856e0962aadc1bb2ab3552c2825557a53e0432aaac85d1035554e3bf8772aaa31d142e181bd2a9f4d9419c554d8e864cbcaa5d3510bcd4f463a28332916713dc2798a5909ea295c15d88b314b608c4519874711ba12d425c84b713724f4452f48b389ee13cc52c874309f229342e184f514ae0aec0cf81a70bce22c4459887f102a4974519822f12964cbc25a84b902fe26e29b2d365102155260e087470d6212dc185947d27574eac376554780ae00dcaa2c0db00fd550e27b84f50bee17f465a954181f210e2a9fc0f7256554f615a88d0a9cb17fc07283591032208c40f87db0f425392a9dc34f250954e611782e0aa6f32ac9808c8caa6b13dc27c838d073e0e4461d8cab2a6701641c255318a7213dc27c948719564c0464685550b0e0e341cf838500b230ea26fc74d09be4d62a97c6cb02aa0beaa96c30d060e287a3dec53f1176230c3ed88210f7a0d629d6c73b0d624eb2a22c5a11ad314f46b4537b80c64dea4ddc9bb288a26f23a5c7510d4d1aa63a586a8aa5703942ff826d02224a4e9498248aa534fcc2c25527873614e434281f90b0d549629b9494aa47230c31855218ac6540a613c08f184d547e12491f7294d547628b842caa37181430482eeaa3315841c35517822654563ce8780aa2710aca88c00d06e5543e33e8582aa1b0fac914550b811e0282a84c2610c5d48a60479228aa0f154c1cc804906e148a62d083cc99cb09d4672816711861e7c9145505873246d2a81c2a303e5540636086f6a9ff1554a1354fd8aa60e642c354f98546096aa74c7a10221511e3389446a3ff023c2d091ff0799539e0a882f4a9cb2294a71c24911020c1c31854db801e0922466c81511992ece5d98bb709722ae2a5fc8a5113d52c6a5888c2a9031d0419c52798f3a207c9224e0d8eb21e5a6cac631117e48f49264cb18762164a641d4851b2a331c73f8e0d1a86328c64182611962039c01a8c9d19a633926c0c323064a3602919c283290939fe191832505125072713c39f25d938366ca853f194536561918325199a3606309828b04b135a6922923f0b69357602380729a4b168c2dc8307255133962fe923298cf19fc3174c578032007c91b4b8da47a2e3261ec5a311bd309e24883ce975f05a4a554bad87220d625d5c39929b12e361e780a50976485a5b0c327064208d24c1c08f079908f62d18d6e83eb52fc5b0823d03ea3304a40802b18e507d65b09481047a2e342a581f5005a00ac6419289193207f464c8983297e1c8c38d8729252a1bdc66686a1193a1b9433f8b3683eb08f45c6854b06a2260c0148b61186e00c461e94db03ae07d494a8c4704c2168c63e85ff18a60b946924983847a2d84a408982971b2e34017802b19452e3662b8033186d260e663802b18f122be2a985848b3b4f4c90b423d8b3a22bc0facd5506460c9c5b0832503de354464794db1a9207440fa8d5b068652fc6b7854d0e461c6c0ce81a51ae214d41f383e11ad21bec0bf8d5d02da1ba42d08ab9155a08f491c48af915e309c5b0948103ea260c62e83a11c4d2d16a5487cb161b1e0ca55498387320e5463348af839e2d84193832503de15340f6804329b607d46138baf0bba08cc209840f080e360445782e51bd2374464e85350b460d0c04685b519ca226a457c323064a0c9c1908983161a2e7c5c68b45175a2eac2e5855924ee22ba6c0c7230e3606740d28d80975f2d84a6d87230e3606740d28327064208d40638411081210545d78e0d1b03361c64a8d811b3a0f9c37d817f1b2a38c60b686e915a938360e7832716c20c940f7854d03da010c0fa82e51bd2374464e85350b460d0c04694d70ef633963ac82410f652ebe1918325064e0c845868b9f171a2d145d68baf175602dc93c4c27a97e38346608b6129b652fc6cc8e8d1bca52a43e5878307ce52ac0b68e7e8b3b52fc5b081f506a252042ce8e3118e60e4ca7188cb29b620646b78d991d1a37946609209295116765b0948103ea0c9419383210a72539c1ac88230f0a07b40f780430a3a53a42ee8235018e53f4a6b8cc70bbe178461b94f9064e0d6441187850642177411a80c729ae32746638ce50ce632646138b61062e539466686e50b3953f629c835910461e146478c451aa2029ca7c81671a9a4a2466b54e996c20c9c19281ed008614e40fa948129ce0d6440e923d29d231146b88d5129f216dc6a686e529ca35d2a74c32716c20c940f7854d03ea5204a73853906b2206c3af85830ce653a4672cb61064e0c940f7851d29b60d6440c920929fa53fc67292891af63694a548dc099cb343467294a919b553fe6419289193153f60e78b61064e0c940f6804329b60d644118785068253f40728013011a3264192832105bd53f664a8d8129f7) (ReplayFast.packedGroup 6 0x39dc411881f0a7217f433e8785114a02943178629061e37b267bc3f10892385c29c924498530a3c6144c639c724c046a04c29852a1c6439386a11b8a06b438c819f0e4e0a246844c11873e53ba5c6c31d0cae2232329c39b06b110869fd8358816b004467b80b50ca633bc01983f10a720e441ac8819068a24cc68885a10dc23374abd8cf900660fc429c839106b22064906808f1a2216841e784971266208c3c29229068a30a405089230842073c66c492380660fc429c839106b22064906922907de208c3c28825011e13a41b98049009e02940db93e301a11b860e887b30c1217fc67c843d1a2d194e1f887190e4e194c2238d1719fe1a7c33e843b1cc2117467c4653872a33fa05ac011016a0f9c67740b599ee00cc1f88539248a208c3c28819241a208467986530022248c27c84f7260233540e6808f068a24cc61484f309d233a468885a124521ebc05088e9288a1ad406386e10bba177c20d80b5076607ec620465389ee13e41c6839f070a016462040b590361d7c40c87b50b0e194c45a884907ee02d405b81e292470fc438c872709ea33fc4918cef088e345c34f867d14c9248e1f88cff011e14e4019839b06b2206490683cf0b423442008c19f034e2e340088d0302f6248c22c493389ee13e42aa855319aa4c0467949239a2e0fc438c84f30e4e33fc34f867d0eef248c3bb835d0a9d1dde1d0839518822494679454f95a612e45fd4011971a1ddc1f48c630022110c1f887190e4e1a7c2a7844312461244499835d27b124ce1d0839518ca2494712492389e613dc27a8c1718220d7423e93d88a9f13a427a8c311cfa39642488933299a153a008c777171a0fa4631844307e2248c29b867d1cb217f41f894e92492155400854e98aa6004600894cd8b4239da491c4f309ee13d473e8e67092253344918c0ea99b13dc27a847f09060d745f7543ba87619fc33e8db6a87739f43428dc898c70fc472a943b18c619f4722543b8e321c9c34f4c6387e239141ae93d907420e5463189251c414f6627984f717f651045f953a989ee13e42aa85531a624c0471045138a2e144ca89442188420dac3ac4cc5816206fc216d39f01a100462488345184e20ec3b488530f5e004421646dd89ee13e42aa85530da734b49808df682cb05940658cc5013d153e24885fd0a6e0d14613883b0ed2229442987af0c52109c216854f0aa2154c36986dd02564ea2924c4f709f234d49808e2a9d7f113c738852125113a5e02b80849d2314e428a85550aa63a0c01984f709f2491440f88a50c521b8c3738d412602374a741c4f709f2351c9808e3c9ce313dc27a95409c9b14e427b84f501f210e42fb85210c5e09849434777971a0fc427b84f51d1614dc72687771c1639c472e834f250a03e46cb8e6d087217fc1cd867d0a424c3413092489ce32e341f88e8b1c9a1ddc20e844e8eef0fc474585370e321c9c2218e5d0d3e39b433e877707420e5463889251c5d1dde71a84f709f2398422e8e2f2602249469c8c71008e07ec3bb4e6189ee0d745f94e4d9c6a000400280330056382c6388443124a39747368e2f0bfa11741ca94cc9c6b13dc27c85550aa6384669c93011c5d2e369ec8d0319ee344404783f10a6a16847088cf9088233bc01992451032208c40e920d0f0a2e32708c5a1184e483444d83f10a6a485c3748ce8851b184c07b828d04b936fe0b680a49b37208c3c280a49a7b52ac9fd835a9a130cfca9e4cc5aaa601da63bc0510ab60dc256fc09f018e01fa56cc49115b22b7c1b38acc8ec31d8441c922898673afc3464a67906a0d6a530c059251d249627b84f912491d963b2881e924b01641d7838492470d742408bf4916714ac21c47ab8f021e740864705a9d2208a233c61304b90fc61f88e7088bf11a423383ef07da497a1f8ce83116613dc27c83f106921124223843b07ca0d746848e9714c239846628e911c9a299c1a3842108ba00c404785a10a7638d49808383070a34f42a68043039a498a1f8ce8309c61c1425a88b318661c6427487271c22248c74b8a610d3e14fc35887ab124a1ce423f847d138224841a9813d0376207c4528a670c5e0c3c63b8e6108aa118422f810702e21e8c4338793111a0fc424f4c7789ee13d4942843f1b3609b46844a6789ee13d420f85ff1cc24a146cd49259c22248c74b853f0e4e1c6434f87050d9e22cc27984f709ea2464ab38a6b04c212043408dbf051e342422a92ed250a557a491ce111d0622cc225843d1a12398422e8e35124a205c4918818924b13dc27c838d073a0e1402c8c7692473a0c49183e31c99248e27c84f7260234f40e680e71c2200d41a08cc5011e1d640218047070a0ecc63b47ab89e613e4ab44705aae634247488e83096a22cc61984f309d213d427c84e109c6299c491892514aa29b44e1813d037650ec223843d1c223984738803506b6039c22e8461103202cc3c987ab10ee211c1fb87050a0902ce05980b50eb150ee74184e10e321c9c34f84f314da13dca1d8e70aae73a0c38c84f309ee1c9c270844b14da39c434f943aaad3293c23f8a5294c313cc27a8a6111661c643938e710d3e55caa1fc4b714693a0e741956909e613d4a1f89baaaf713dc27a953aaaf313dc27a84f907060e142929577803a0f7aabac549251155ce23f8a64aae30ae416e556f8c961be2ab6c1112ad7)))) (q (q (ReplayFast.packedGroup 6 0x145437084491c6914562a9855512663a0c33e8e910e4e15c438c869f0a2a10ec71ac4f314d6558c71a45158aa615544998e830cfa143428a862f11861e7c71280e7022200c4730530f8ae2144a952c67d0a1a14541cd930e9267154c2aa850d09ee13d49528e25088a110430889330dba10e41cd80df25d94a9699293e30a8e4a92a66c7710f314c961489324a7c7143436e839b27c6112c98e8932a92b374c9f9d3011a4d4f8e20e857108a24f660838512a64b15c428985550aa6399492486850e4e15c438c86a709ee13d427c8921264a039c0728e25250a4ea66c693011a3d4c962a985552492399439385710e321a9c34284f314d613dc52e847d14921434976835d0db9334e66994949c4b13dc27c8d3326023892986c54923e70a2c9b44c4389ee13e462f930118853a4631085530aaa1c6439385710d3e527c9244e6589ee13e46d693011a45398627b84f92a6d321e4129510986b13dc27c953297a71de44174b2789e613dc4cdca05126f11fc5004931872a0e447034513926e12d400383f10e3213cc27b8727190e10fc65a8ccb0a6a24c415d8b27195630d466895430892266c653869f19763234a9a867d08ba4a242898c1317e64c942f088dd04462f4a61ad57512612c9e66583f109f213dc9808c8d133714d421f8cb5068e11242258ca719a254d4aa1899b10320d4a4cdc555133524c61f88ccb087e32d41a38c9b126232342aa81f90896334433f95430892329ca9888911337306c6494931993610fc65a84b507e21c6427984f70e4e13e49808cab252a1a84668867f126211246538cbb2a6a11745f98c13164e0efc0fe80db133606fc8f94931a52a3344aa183f10cfe13e427b93011956332c29a85138aa610fc65a834709ee11246538cbb2a6a11742c189311122209442685130f65306e0e7853529a924de39087190df6001c49b8cbf19961ba46504bb39d3630d474549378dc2001c01e872109e6067c0d384f5197e0bec649817f19422ecc1728c97108703dc144825d0a42075a3bbc84315dd1b866438007926e33fc49b8c1b000e0fc438c84f3033e069c3938e611a2e1a7c33e86e11a0605ec3bb84588dc3345c33e8cd90b46073c4998535069a1b8421d8cf9068e17f43d988bb2a124a9a370c4f709ea33bc22a8341255a4a1440c86e119b9398600383e3126e306c0038cd9069a13dc27a8e6119f24a1466e844119de1d6c1728ce89cc324dc003841d1ca30f842284d9f8b5a160a49bcc1b000e0f8c49b4d738aaa154c9244d61a7e64b0a49bc3e107e235cc49b8d671ab200cc6b6853507360d6440f88a51ac2358c94a8d789ac71b8c3144d618bee39c46b192950bfa358249bc3e107e224dc2fb8e711b3e4a546b04e418736085ca394d619cfa358474549379ae60f841f885350e421c6439392950dea1a7c49b8e411d2238d249bc5a3039e14d436e8e0b1c3a1b8c49b92389c830d042d181cf1c81367e2d181cf0a6a367c1a08d9b1c6a39742fe8e41a5a24ab26cfc5a3039e14d470086dd1b3e382a6b9c3e11ae5367e1a386e30bfa48e26b9c3f11ae619f46b38e071cda366e1a08c3d247e4ab26b9c3f11b36359c7038e7d00660a546b9838d072255e47154d738b4619cc29a88e91ae61b3c2fb92a29b370fc43428d9b1d1655d46dd4d9b87e24a546b04d738b46073c29a834106b2206440e87b3247a15cc2da4d618a6a38746bc80330736168c4748c358dd237ca60dc3f11a22306c29c85371ac2385a60dc0071a22306c0198d7298370fc40038d11183630d41ac8d739c2e0f947438d730e421c64279819f034e13d494a92a71d361bd414482fb1bda05fc6cf82e50dce2eca6b0c44d1d3530d640f88a51a2235847328d9b186a4a5474d85fd0c5d30d67208e9b186a19fc1478dc49c83152473b8685251237126cdcd1104c230d494a8e9a986b20646b08e65068e35cc0e78c1b186a13d427c85fd0f66167c1ef801d10322134412803d03ae14749478e390a26117473b4d61807a306c2218e711c2e111473b85f70a4214e40198e9b0cfa4c3467bc26103ad30d627b84f90aaa154c6314c298046049260dc38d2af238e41ca8e769247208c3c294d69087306c25c8c208f13015caa2445f81ee049210bd3f306b102d66cd9244802348349144009873e232a003c011016a0fc46148535087e112c67b8011016a30a42d0808f087e112410b8009000e0fc429a84b509d2491440c8823103a48343c2923d24520f3ca8580a50b6a16e405881b7027a177c2f086b101a21e1c3c4884110ce49c41fb849d02e2154c3728c3508be248a004c3f10a6a37ec36e8e01068a4a540044217802202d42248c29087e0fc46b08345042e380422588429baf0b94a8f484387e21b7429a80099c3a17f46e780091ab1085e1f88011016a30a42d0808f00ce001c29a84b509e613e41cf88cb11d22064411881d24121ed49068785247a48a41e7950b014a16d409e80c7019603242ee85df0896106c1df836507ee210c42592710fb205c43728d251d06085c2aa804703f6078a6b0c535087e33de72093a9068e4a5472a8dd71ac217f4004c6e525ad001e0198007089237ea003c03318521684004800707e214d421f84490dba380494a8e1d0bfa48e43728dce985330a467b8033254e385a67bce51011e10fc73283f10892112c67b8e171d36) (ReplayFast.packedGroup 6 0x4dd626a9374a55b0d0495648c7839e231a436c74710d9002629c8008a54b02342d1820aa50b14fca5252778ce2506a924c55d0abe1cc2741c657053d3936282942107ed38d60a584ae80c301841c24dd7834206640bd4d738aca0e1a198c33124ee15626a3c2d303dd350694a92890a8a0b6a69ac61704b9245648a85309a6706e40de89389a6321c44284d2f96b202bc4d0427b847209ea68fc5c30162204c408878f109222b49cb80d09a3717442984cd3815e47c499748dd8e8e2372646c0b10b860fda0e4c1c927bd30c62ee841a985f1d2434f4c2b838a0cfa5f9c6470d492ebe2e1954c95bf04f40dd817295b317fc1234acb89e613d45fa8acd097a2fda496c3912645012e46a819f034e15c40258441125a32ec72c8007020e111c0bd8571000e39b40b484f709ea13e41ae83e115b23912496c04b088224b456584471cb92b2e46a845d11aa012c1ca84f706ba2902496c8d5072a012c496845d096a13dc0cf81a715be2b2c226817a95bf117427984f709ea0d745f784b917e12b2e1ae8aca925b12d446a8395009611040cf81a70ae232d40038169020e05ec1ae89b4809715c40258512921f117469d46b581ce03946c7465384c2522a24dc4f709ea0dae308843880970dac9d4804a86d723541b28571077e194c4988539006a0d6441187790f422064025871909e613dc39384f509f229045218a3f148a243c35a892d06d6037c07380e51cb2363ca2086130d4e191ca7c436b86d60d0c274810d01661d640dd813d078a126c6188c6b1cb201d423480992855126e274846508ba30bc911849a925b13cc52284f5148613dc520803506b2208c3d08621087a184421c8e6d01be5104976810d0c824cd452546b5820e13dc27a84b509721144086861101be10e2329c8d512620d9427984f709ea15c47038653077e29045218a4508ba51047008641087a292c25b8e0a8ca713dc27a86531c02184421c80190f12012a329c65301ce334a329c571000e329a2a7c6130c9d125e30982fb04b90db62a4829103ad012e0258d34809f1244a8e8c26809715c4025804f1a5a153c0038c8c809f15c4289857106da14e402588d5072a30ac1a1851509e613dc27484f906b22064411881f104a21343d088a510c2125c69c86530d6a34cc22e8429125a2f9c5f883730166013c1ca810d257e1a0c09e81bb0f26504235ac4f709ea0d3c942843d17e5194e27b84f501ce0394699953b1a3d125e46a8395020e012c27984f7033e069c27a84b5092e2fbc5f884b902f62b2a24bc57106da23541ca853906b2208c3d084f709ea1174699834f250a347c0728c8d02d20432025c8d5072a0d9427b84f50ae22ebc698835d1a5a0efc29c804b069e4a1468f836d06b2208c40f8785114a125c37094c11a8e10f43088d390872006400f8c8d011e05a456f4497888a351c6978e4c86db00d4289404b86ba34b429c88d5072a1454699845d0096213c4298827103e0dcc000835880972354699845d06ba34b429c8571175e34c41ca8c2b0a2a13a464680070062023c32980e71032208c40d842b085220943c2875f0c021ad424b837306da013c02583ed1a8202940af8195116a1a0c2f0858297e7347ca608d46975f0f8c2b88c8d000e34e468d88d5072a0f846968539006a0d644118c8d0f0a2eba2a7c8d5072a041c38c84f309ee067c0d3872709ea15c45f98d39191a05ec0b48acb159e2b3423f84b70a9e2b54320869e97e723541ca871909ee1c9c2b884470d3e34bc5f9843b08ba34ca697cd470cfa34d2669d30d2916373c6c482610c1235646538dd71c2d318e19f88d0988700b4a6c48d591aa14d463148d5a49223541a492a51d0635cc2b885131c6a34bc621802d254e098466952a591aa15c4289810709ee13e42239495260238bc95384f3033e069c27a92a4a92b15c428988d5020e067c22384f3034e13d469c92a7254b192c730c17d1375235636983411a5e310c46a88230f4215c42898e35005a04342b88513292a059c7304c6389ee13e463146d389ee13e43694e3581ce03949528e250c3a38d2a4ac4f709f252529f9c3ab083534be9478d2f2753036c973532589c605ea952c4f709ea037c07384391c494a3e1d98c349ae713dc27a85fd0bfe38949428e3494c3039c08849338522522a28ac5710a9a15542a989331886298428a80071cc114562aa85531266310c28a82610a9a4da4a4585211d0609cc1368e65254a38d2499c51504c2154c2aa854d0ae2019c6b983a1126615d49539325251e34bc1df81f1044e291a992c513020e4a9c27b84f5002a007c0eb85210a924c3e21c8454926714542a98555126638d4992930f04d2349a992cd7307421454130857109f213dc9808067254e0efc4e749339ae60e84033851504c2154c2aa854d0e3213dc39384f90ae24c9473286a712661a145248e830c264ea498093e386ba0efa9d4c1ad0e4e34bc15b928f003e096a992cd730aa6155438c87270ae24c94741869f0cfa276a992d30f0aaa154c3099325020e067c0d38e6102f2059c4d453258aaa154c28a82610a9a13dc27c93f3254b34bc748c2a304b6007ca814e3589ee13e49d449338a2a15c413985128a2b154c2aa851524911b7614892a68a2b154c2aa857112663a0c28a86dd254a144a28ac5530aaa24cc741867d1d221c9c2b887190d3e)) (q (ReplayFast.packedGroup 6 0xb46ae54a58a7a5292672c03119c957e639f95f8ab970a2cae54bdd8e7a2f72a9fc2892a7d4e662e59398a50b00bc94255ad8d8656b2ac1c6712b053c6e2b68f1aa72f1b1c9cb416580560592a09d41728254786b1291e0a6e34dc4ac74d7387f635ca491c92306b1597e23f8914acbb15742a18596ab87570c913552b85ca54aa2edc55d0bb5596e1bb9276acb306842575657a48a12fcb2ac8711039594e04a84a902ad027e007809ea61714fc01a930b0c655946b1c89ceac9f0b3c53545678ace07ba95cc5a52572231a9a9c74326a61792b26c1671689592e4ed847f13a54bde12592f6ac9300cc92856478aba41fe2a285969d3f3ab40fc8e9e9d9f41fc79781f91d9d41fe0fe81f720fd59162a29020ac873ba4af2d05903f64472af1d5e52bc559062c0857f14dd498e0289262ac7f00bca22563d805e4942aacc7432ab158ee82e914103f63bcab1cc9d70906276a1ffc3ff24d5588e01a9250a7ab168c04693d501415316a62922eab6b192cada55e7ac46579a9b8c7432a954d963a2936526e158dea1093caabcf579c51b5635ab1e15ecaa556338af6179a162c2c5124158c63a28338973319545cc562f88f2510a9a8d3510bc558b69e2925ca6b71d0c9ad562b83821d1c283926126d558a632186a2ac4f4d849b7562586960d241df5623abce06e44de4bb7976e0c041868ab2976f2edc17f8aeaac43040c22a47fd8d6204f425d849c85e350943fe82f0ac3f0bf45dd561dac3a0c041868ab6ac3b2bc417f8bbaa9e30beca78932cac37256c4cb561987263e520c6ce83031a0bba344c8cd0d1125de4cb830f12ed585e02881e4ac2b04840c056138242501a4adc95b12ba0c1c4c056118332142a563c303060a2b1ab07c30b060a2e9ab06c7a1113157e63a095f8ac170c3c5db495b86020c344ad4abf896e2afab04c1c10a0d581e9968b6c8dd7230437540a78e7e195423f80a68993132437a5605927e2514165895286eb01441ba4a258d621acc5125603ac060c2c1868958ac072594184897eac03133498755ff81f2113a146d1e9051a1142afecf9f07323ed2afdc199056d0b1648682c5120957e639a8bdeabef44c48a08391224d57d61818b9eabe7092ca7355f188ce57be8f48454906720cc1d34ba395822e8c1838bdeabdb0c0455855eb94de57ac53447a588fe24dc52f8a230f4a26e2af5c47f14b557a62b2838a97bb1cfc3a08bdcabcf07040dd89b2abcb57941cd83a11df957968ad839d1e11578e8bd9157073e3c12af0d2772885577e2b28382aba71474ae955dd84d243725d2cbe315860c1c5d255dba2423fe413690d2abb327ecaebc9b3061e28f2a28cac709722f6aa21d44328a157568d891c307323c92347d5a70d1d2ae617e830906162ae2ae2c6132b89574e28f85daaba34aac9514b998cae2e62ae7c53d29e95736184830b15dd572e30992a2ab93005400b80c4ab1b4d44ac655c786ce27aaae2d5a508a9570e09b95a50571471e33f91c6ab8313342555513aa261a2aadfc47f142956b626895aca8bb076ca2e55bd9092204aaddc55d0b2d0cd60dc8309066956e6293852b0bb556de15a82b3026607c2adac4e10de902260d08088ab670d7422c55b186ee11caad7c24b05f1501e2718180a05351ec359830711a61bb2810c55d0b29346e9ef83070276501a2eac5d51a353af6810902907263af2ad6c4351c6956ae3b88076ab5311dc2398135070d569e1a7834b08e556961a7861d0a61568e91382d882871ae40a1849c8e07187422a468fa3da11e2345c68f0e061a2aad0c431244d4e9e05b812d274d567e1e093caa74f0d9c32f93a6ab3b152c2a491ac8ff71e3c3fd559b8e7e141aaccc023003e0312acbc1370571565638b87250d3d2f4e5e98076ab27065c25753a7a74e0fdaac8c7710eb94b963a392e4ab1f1d0c283558d8e8613fa95dc7ef05413c4695d8f10ab1703fc0d955898dd21b948a555878da222321bac55b06e95616073842aab0704dc15b5581a4124a92040c01f01013e8e7e08eaf07323e8a467c1b9061a233aabfc869101955f6815839920813c86abe8f291e420e3c78b557daafa464c1cb91a2aafb0e4c1ce91b4aaf30e748ae5573887a489aab4c4d70391559e39c87a4aac7138c1f4555f94b60d9c5285553a3d20ae2619c73f1865550e26986f49e37018c0f84f119e4e3c6c788553d899a10bc22746898e6a189c344553780ae015415c55358f7620b4917486d838221b2419c8330a0d21b63a393c510d954c633f91ccaa5303f421c4c338906029e61985068147535c95b94a88007029c00180a2aa4f0ed402c9518aa3b0ef40435283a506232aa89c8c9115538367068112aa23070c0bc5509806a53fe2ff9250a9e303fc12d54efaa520d62a74c0e515b1537e00f825e913b0d0444e4e418a723902713c5391c4d53561a294f091d314f44744c678a6e319a198c1bd0661531e0468dbe9ac714ec6b154bb806a49126aec1f71ab9529601994ba99cb14ec6725337896e4cdaa4ac5c529bd4e4e3a29392a72b06f49ca47a5860a1e92a32c53d06a5334e0df8cd295bf12e456f492d8a7224b2354c3230d5151062aa9526a85700cc922541b8a7a485aa0ac31f298d4e8e27193a2a5fb06fc97e5265863e49926a0c28f1a8150460fd94fea7bf0c1ca32539789aa50529c1c1b92705) (q (ReplayFast.packedGroup 6 0x547c6514a9b9a8233ac5a18d87064606740d28de11b9605e4651826902ce2a6a5a0cb411b7648cc6c34dbb9682372c6a08ceb064606740d283271bc236ec6514b4196822d0c6c38de1a9ee372a5a1cc831c2637846e54b419b520c8c192832706422d045a182c315e538461fc95269c1700c40b380a49bfb1e14451924c9bc30c8c1928d3f1b0239fc6fe8e1919ca33aa6ddc17902ce2a3a6b6c1bd129d31c62e593a690ab168c2dc424786a64c2463341e58aaa0a6c0fc858711221ed43ed81e5001a091a215d3fb06a908262158e0b10aa0fc410496e52dda31c2104c42b1c1621541f885390a2600d41ac881910461e1440e923d041132fe08a8458841348242158e0b10aa144c01a83f10a7235b465f8e87294e4a9410494ab0b720c1c6f04d03839e02343ac48558856382c42a935d18e200bcb728e110a8a0d046b68cbf1d0e073c046853d119620643ac96df250e340a42ac42b1c1621546b68cbf011a3a1c29e92ad0b4636ec40e8d03247a0a542dc8e8b0dca37826ddd6df04c237840b381130f361dfc0524d97822234e6a66807890ab10ac7058033197d10ae38c84f309ee1c9c1f08cbf1c923a1c1a2808f0b4236ec1f883b7085600ac0188c711a064d74b71828f1cda1a8ca21442badde38bc2a58e971d1611042268e5d1cda340cb6f842b1a724bd43aec647254d10ae22e81cd00a21d74009882710aa48bc21583970c1231c46cb828b26b93a5eb778e2f0a765b8474b8d39039a156c93188852dbe209c68184431cda397422e80ef245e365c1cb828926ba31c274bc53b0a96158c97a92a70b2e19cc13085dd0c5e52fc2da4dbb9d0e0f8472485a1197e023c1a280410ae2145429a85132dbe00c46dd8c71124a0ee471794c51d165b849318e971a715bd6a8a8110a4c7073493154c5924a38bc2b885132dbe110408a8e5d1cda0734028839508ba53126ddccbf0ae2144c01896df1d0e14d428a83e11c921684047834509ee13d427c8e111b7638bc46a83ab039a0e0c1c2875d0026149c00f87b70f6210e4a0896e11cba0a6474586091b2e0a2c12d4dbb997e15c4289803107c239241a28e871cda36ec95356f386ba510a6ddc5710a265b7c29a851504c236ec0fd81151d1604446b696e118361e5a6ddd4c911ce3a2c34282911b755bc613092a6addf13dc27c83ad02a55bb61c68391186a38bab75ce71089d5ba69fe88ca9c2313dc27c804700923842b73c45d29315b961c684f709f20e7c1c983f102a638bab71c44d1a055b7e07380e52dbd5b862ff85fd2dbf365cabd8e5c831b0b0411c86b30c4e06343f28278831b1fac3fb818ca83312f40dd9418a4c3517c9309630adbb199423956db8c8a18dc2985273837649ca0a9c5610705053e0a9814eadb3595426056d785160be2b6ac2d518550f76361853107ba12c271ac2d11111184630786111c695b4e0aa86cb05f1236e46d8815066d48c63329230ada3233434356cf913648d2903d2072d71053e0a78026886f10dc33495a8ab830f5cae046c38d861b1c298533f8a7e4cfab66c55f0cd214c2b65c2251e355b26b5c8169107621cc26056bbad76109ab63c0332d7220d41ac56c590ba22f21e8c4f109da024c2d283d0981f13c427684ef09d6303c1bb8c06ad630f24b5884bead871d44b4e43af80b20ebc042403b80760ebc9df56c186b2555424256b989e213b4b5c56bf887e32ca99fc359267e109e2fe84ed09de109a698c4ed09de17f425f8d31084d12fe27684eb097d5af627684ef0bfa5af41ad44bf8dc612fab5ed33f084d5aee426885a879313c427685a1079152de27884ef296d5ae604783caad6f05a42148d3109815ad60b484c0885313b427780e708515ace1e596b1a41a21ba048d2090122083409f8758ad5f16841e74c11808e3042b36c0b72cd94e269b4851d27114ae60e792b8a5cb070497240838072015c04156ad864a199c39856a980c65aa2b55c58d0b1214c2b54c56d070d5a9e038893ead4b19b423c56a386ce2b7230ac6190c2a1cc223dc6690e62186423d53438ac607ca08ec60f0c1a1cc208bc117023a4bfa6dbc0b7268536ce6db8db3036558b63a381c12c595a8633186610a615a7e3aa82d718554db60de936cad3b199434f569baa164884914536da6da0342b4cc58b2d31517e3a1945ead33163c35d56978e921bd2b4ac57d0e7a02bc93387cf24c95a4e1d993bead231c342f3407d8cca11e203dc2bd0fe9000603e800100f55a3e29f88810bfe55aab46c5c5015e4f72b45c3832bbe15a43984b4f8b8617145a756898ea6142aa89c57b2a2658ca9dbd3b705710dae22c836b08a1017602e8384ad0f1714b195685837a1d1468f8336ad07171410c87cf2c671cf4b19566d8b964f2cb3682189a3313c418f85cb1a320862b40d36d019d59fe2be9550acfb1c4c38e86a2acf71904b3cc4e50df958d639e9634aaa704dc93b92271e36554ab3bc67305b959d635f894cace7192c37e56718c861bf2b37c641185d4f163a081c124ba120c9e2566d90921f5a08ac04b07e1043e08a8005021d556e3a1955aacd70c0453c56698586285a5d0cabd17420c1c5e84b0b94f62c6c1838b0a976f0c045774ba3976e2e8ab33c7430e722f8a5ebcac117be12ec5eb5665982a308425d8ae6acc72ccc25d8a84acc32ff45e1830d159d58962bf85e29abb) (ReplayFast.packedGroup 6 0xd3ca2395a70e2a11d40cc82c503421c74b8197070a5e009412d890305f2241c11c818d053e249c27288f8ae171234b84d55506a95c1e26b8918ac6b1cec9b654498e8a179a259c34b2b4e1c941a6834f08ea06a420081a10e3a12ccb81831d0ca2562c27084d72e0e24644908917122658d449389110e7e1ac42078e73123e512443b5707ab1624642418920ae0b0c2c9d24021867e1a6c01083bea5d7048432392eaa82b244c2018910853f0d2c1a7847503520d34ad387250802244c0d0871d0966245c32881272e060a7c3f5880b0fe606ec09e941512025204ae1570386960d3ca238904858b0aec16257018cce1a8ab7fc1b9027a05c2b7ec6b10e761bb2b7dd29f06a95be60d38730adef199c15951f785ca09248fb92a8a857483440c942aaddb20d491456cf82920bd2a56d2092d9d4b8e8b1839122f50b1619f82c4957348346134085a95a2ae2010c0210036021420892e2adcb4ecc32d48efadca036c47756e5a5c623be4778523069214a41a596e5107a3c42b72c8ef12215b8e291801b03ad5b8629e88caadbf14f42da923f11954a0e9418078ac531d24b1448ef881a23baafdd5fb067d23be1a58349077e17cc48f89190e865b7cb04945f121a08bc47756df8e860d2c1a483bf0ae221f445685e70b86100c48956178ab6585ab6ac71d0ded5a4605781bf019d47c60df91f10a09488e911849ca6831cf405885c30afa4d02b25c2ab03e558d62788912ab3714bc2918349069e1144acd844eab93071496a55c384462432ad0c0250692006c1a78451089e191c092535b8b864d6a32ed4252ace1972acdc1210c9d565e2419634ab171994ad354178296505a37fc0c30dfd552e1258316a95b0c3454b4ab9952e2ae4a565531859e28f2a8fc9fd09062812436c483059621b2a80c3fd2b9153de04a83de88af129c22b5413899a504a99bc37b177319c4ae14bb7860a4cda5d2c7490d4d2ad65d28bb7156a0c345dc4bb785fe2edaa6ec51f29b953be0988e78a9b71c9438b86a6a98b54c48e44ceb8eaa33aaa51c71508ed528651e8305143d2ea61878ba8a873592c4eb541d8e9e5402a04c5690cca0e2a720c0331c814ff6956803327f94fee1c5852507bd4fae28b8248a79b0d2c1bd95a10a614e9e01c807ea64317fc124531f80664a5e29c855529dd48ce1078f1aa3fb0b94a6d820c9d1700cc04680a10ef61e1490488230416143c1ac4e87806a4c8273cc66508ed077e09e81de9ce706ec25c85049cd3563c43d88312871395eb6d969c9bb706fcacd41e58bfe099c0f24d91a63e043a6b2c6712b2d35861cf8d61001132de0238cb69a8701241a388250eb2108ca4c45998b324c0267dc545251132de0fb807896df083c9524b0987f25aa2557c5f30b352a3e2b1883c94f30fe41c346f98b7247f495441df837612e494b93eb093905f66ed817d0e461c6c37d81df0426111c547417d951e077c10984470df233ec53c8323033a06941908e6902fa05ac54bd4a115722b1c5574a8f9cf21c8c38d86f70df233ec13a86f919f629e4191819d034a0c84a518cb68df3077c1098449064629e4192941d1b222a3c73c826b0e461c6c73486f90dce2dbc1728d64951f077c226821294f329e46c88a8f1cfe33ea547ca8f14f236446a181071b02114a547ce8714f236440d581af0e3606740d283250e520c841418e5694f3077c1098a79089207d40ce81a5035606bc53c828f1b660a6c394871b052a1a8c73c8ddb0e460c941908e690df21b9c5ce8b93059e2c2253ccddb033a069467d8a8f1cd205f40b58d6506460c9c1728a78951f33ec6ed819d034a32dc0bc81671d0e39e46ed81f50e461c6c19283271ce61bdc3728a8b155a076c54b4a7994f22a3a6dfc08f1b7d3a1e0ef84470425395e6d986a311a1077e73981df1cf2395c6c08d909caf32dc6b28ddb15b30b943ad41df83be35920f0c7db039a17fc07287b30eb2078456c4cf78a8a33da0efce871d16077c72b4e8799f64e9c95692331d0e36429d3ccfb06a2320c6c89351a45a48ce13680e51d2f00d43824e8b996e366c21f8e6883bf3a1c6c885ff01de077c9568cb683bf168c29e834103ea073440c92090f6632dc04692a503be00cc3ac4e878b4614f41a8834103ea073473f8d43190633ec72b8033011a4ab407385fd10321d6490487b303be4a92736c4f72799397623183f2991317f40738c8881a7086c0f840cd819a06240694e498e7a203c40888c9115a5a443464e2f816250246464e198cd60adc15c824f05c1127e28293eb093d384e36087c69bc314e41cf94f49b974d44997418d860a06326ddc7552da936a60ed80af0b8a15649ce80d09b0f0b44ac142458bfe0b941224d558e3e1cac38b924924d1350632186a499d70b5433386a6994717143a1954b28bd30b6292852b04ba56da5c5d3fb00052d0e29e85390a7e47525a0c67d24a12aae1678a389537149428f85948b33489c8f3432da4ee3c6cac1432b864a04bcac583178cce0ad2126c24d0561090e2a18561075a1662109cb431b0e2d0461681f506460c5c1928321153636a414d8ca31bc2372c7098d551716098ca54832b065a084c10887c90fbe090c12280ed01d2181c301925e95372d0c6c38d4119d6039454d8261052238642ff8dba94f307d4191832514f2076c5554dbb9686361c6f08e131aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc27c8d67260212d4b948ebf06ba0d8494492a7030255bc5658bb307c216745708c0d02d205ac6504c0d981a33fa570c4f709f25a8c570459d976638f46798e391ba632ac710853b006216746df4bb3896a5c6c5d94ebf896a3afaba2ccfb27b13afe75f8458aa1f1454a8757299ace076408a82912e515d0e0b48e86916722cc1ef57418d362abab9fc4f709f2054ab9ecc550726374ab9dc93109ee13e47038df7074254cc62d4a83896e2a0ab9cc5391b2300d46c856fb806a5bec089573788ba48ba565c4f309ea244456584b9096e2b52606c4f714be0d7452584f309f211f41b38c0cae6b13dc27c856107620e0ab99c5ff0cd15cc6318851724995cae25a8452ad1f09b4b47495f92ca257c25b8960ae4b54ec2284d67896a13dc27a972b27b2359c2a482910dba5c92544c57b0afe2a22a96d52d15a95cbe6f9949b1b0952ee29c94baae5b31240048d889acf1c6425a972b27b2359c0d6872708a61a7cabd82b905bd5cae25a84f3033e069c27a8cfb2e5255bc73057219b12385cb878d589d2f3a5c9164d67ae4233ec6b3972999f6151425a84f709ea5c9e953972583ae5c8e00c836aae434f64b908d6784c20b5c1488283096a13cc27b95b3288639f46ee8d931cee5c3c6b35721a7b212d427b84f5254e11641b58549290535860fd8d60ae3f0fc408a971d98220022344c1c108fe1954344571b8dc61b9c6f6556f8e421c64ab74e459c8a124472c5719808e2352b75d6eb08b15c5e023804911a95c562fe85ff1c0255ec6c455ed89c219049774457894a115aa96d5ed157526c6a9689b1060226ca998c75526620c5a92bc01724ad5c4e78d9276ae23294c23f8a4cae1f17fc29d86e50b4618c445d91fda4121f6c8fe434da93207f41a6570d84e63222334c53f0dc61d941ad41318cd204c423a57078a821a6c2a75703954a12ec5c256f98ef652aab71c6650d455b6e3a185e6ad9b02bc999557f897655fa901d4b5241a480ab55c5c510e956be2c7858b0a611b2e0aa86cb2b5d5a860ec92db0ac60452b4cc4e10df902262179429099e0222abfc13d267a55fc4675333837e4cca334c47324ee19a412d56678ac615840328026aa6b1314285819928514d3e9a79632a8fb54d4b0b4e57805a01e2344c2cb0d1251f200dc01b1cad597e00d96da87bb006c1ee46c380361b0ab04c01b2d99053e00d814ea7cf006c9f3560180365a62ae2c01b2d41045e00d8116a737006c9cd55c380365aaa2eac01b0ba902ee00d80baa8b3006ca2c52c180364b022e6c01b0b994b7e00d92dea523006c94846bb80361aea8f5c01b23d547b600d91ec804f006c0134531803614c2ad3c4e3259156864cd8a088c3318642508438ab371b8c2db48e191c21b8c3c08785114a228c318851711bd56462078234ab1714f41ab5557834a5be2a33c52128cd245e1678916a8931714a24408586520212122c26b048935563968d54886f149c21b526183824982638c47d18e1552e169954aaa9f1d1cb044d6d838235b2126c12f049953563a39666a5ff006c97f47a58e7e1e92a5ed60108b1519e29395c4a8bb073ca6a4ac785fa2b1aa23c53d0b6150ce333966ea82f052c26a94748df3169437c5415882a104c11a53e5806652aa9d5c2b305624e7638a933183320cfa97cc1c527c94bae2f98594a5b315f42f3528389c259ca931c6472d85482e1ae83e89d0702c49b64d9f837a58c2497c2cf0afa21d2493c1a904412486a3482e08eaf1d5c92a491f8462165248cc5d30441245e2be89148f7b17fc3de862e922b0704489c5c310e924465fe8acf09762fd2486c1cd0aaa367c3d94905806a2412483c6630add2416aab835892071cec9d58332920312f446e48ff8ab6498a47cc02f11d123be1838b78911f06ec0dc81b713211bbe25e86ee90eb1d14aa747e78fce3bf41cc915a8fcf0e4c1c88f088dd714fc1ac46b98ea252f2297c875273a1562296c755185514a633382b68a4700bc941434fab2201e21a6d20b29f90d2e32c9498869306fc99842c5860e4be20a0c141267909ee17a932d032e0636389833e804b04e424f40218dd621e200dc8ef004a0d2400d834f031a113c2288107058a0d3c0c6834900421144ac581212b360084ac5834b069e511c0c6852f004a0d2412d844f25b2188413d82bb2b924ad213dc0212b162484291834b069e008423a818d2b4e1c941a681a90802244c278871d0956049c32894470e7e241448b8903120e0c7435c82391d061fb43f787e7111e09ec2e582fd2b862402291c18d069e00841a584750332569c38a850b12310a7e15f945c80430634010829f125e148c26f94672b35148e0c680250692006c1a7844f08a20b1614a8124853f063414f95a112322484240840d12210a7e0c6829f1232137cacd429f831a519c48c4021831a0d241a7844f0c42148c488829f058a56843208647282e249c481891700422434aa482c911fd00860e2875506920d2c01045238a5e148c296852908fa2452162c47f1241063629785230a5a14a4b83818d2cbe2484b719707096a0d241a792eb0c8e115414786a50ae223e4162847d1222164448f9433124e505418693a4a82b570c48094150b96556aa19d67d09671d2437b42c5831a0a7e29785230a5a14a448a418d86960d3c23a819903420634a1984b311f10636ac589210696) (ReplayFast.packedGroup 6 0x33a46208cef19e614fc1c98359103a48f4688853f0dca215466c426384c609846938dc91b4e09d467092990a25349e131872f1afa184c1308727035a349c08a81d9056e36bc12c4d2784c61cbc6be82611a4e36be39081a705f5349e2a08925a906119a397c26304c21cbc13582691596249494a8ce09597345c56593d8924b24942a0869b046e06b439382dd05c20ae411892f2924b126c10486e188961b82397c26304c2126c104892504da369c6f9893318aa00b439783f1022a07ec0238ddd074201e43bc88230012111c6e7472f8a921a6c0eb80151766374c2a481d7002a24cc62a849b041210f46ec872f0e421c646ee8cbf05c2349c11196a103e132fe1cb94ca99370e54a654c67929e252c23f8952986b0054a064acb99f63722492c2631b4e33a467d851284c72b2c94a892504ca098c674492584c224942a281d700322b2c39081a705f6119c94a8d8504de3372565c261124a2b2c1398271253233a2565c92504c24a6468b826f1be52496289827304de249408a8df2924b0aec39381ad03b20adc38c819f0d4e0cfc8f146f58c8e075a2ced4431b65126e6338c9b0936316c1ae8acb0b3a1c6427984f70e4e1a9ca218c6a89372b2c28993d91936167425a81ad033e069c39386f5022a076415b8cbf02d200c40bd849b0f2e1ed44928c3507662b2c08a83f10b3a36ac0fc93d9096a13dc27a8df72c2e0a6cb928d88986b2b2c37a811507e2167464d93d90a2632fc0b484b5034e067c0bd89251b5607e439381ad03b20adc018849b0f2e1ed461a8e451bee36bc6c449259596167438c84f309ee1c9c27c835d124a1a9ca2189b5137226dc1b38e2a997f2b2c2ce871909e613dc3938cbf06ba1a9ca218cba997f326c65346f5896a069c56593d9033e05ec38c872109e613d437a89ba9937326c01a8acb0a25326e64d8acb06a212d49ec8cbf15964f641a884b503b211642ce8727035a0adc565851307e214e492288230f420d44633849b02d639146c280e51ca204441c88265189e30d46d64e4595964f6425a84f709ea5c9224dc10d021e037c07280e704c2126c8ee8d8e99372b2c1f88539248a206c3af8351071a4f6464d8e451ca247cca2084b508a255ec6c951f38a92319c2ce8c4f23e635f2728cacb0a260fc429c859d01ca4bb413282691b4d391625a95b29c4f09b49834daf8536585a64dcacb27b212d408a95b298cf2b2c2898acb0b3a1c643938c9b0d4e319a64dc1071b5e3914abd8acb07e216741c6835d1c4e36ac6be853901ca24140b48c9a9c4f0d741c681071b5e3914abd802d00ce2b2c1f88e270eea1de43ce88232e5a039413281109c4f07f4016807918865c62633c1071b5e3914abd819f035a16740168acb07e206c427984f7034e510c6c98db301ca09940888e270f3e381c46184411cfa17fc6334e458b3a2b2c38c84f309ee1c9cb958db12e3e38041ae86a7288639626d7c10715960fc420e972b022a07eca8e84911b5e12d47284daf9596167438c84f309ee1c9c6d7971f1bf60d7435394431c89547627a89d4809f4834426804e9ce35c0c25e84b7154539860728e969a47348c01a802f1881348e677802d18b52ece27b84f92a392b2e6918acb06ba167425a81ad09ee1c9c27a96a32af60ad4738836b003e5d1c5d98cef1b120994adf829b268634b25d9c4f715960d7425a84f51ce20dac06f96a32af6348c1c68bb319ba5d241378d8497672b2c25a8e712b662ecc730974709ee2b2c1ae84b509ea39c41b5801f01be16740d687272d4655ec15a8d23071a5d249a18cd5053656fe27984f713ee285cb7595bf14355d2601a87058e0a205aba3c4f715960d7425a84f51ce20dac06f96a32af6348c1c68e071b2633fc13296fb02d232ea738d6a3088a39c429387270b3a1c64351974715955a8eb518acaae53213448756a3896a0d74b5157278a7a39dab51c44f23bf4a542284d2395960e342ce81b1035a067c0d38db32d465c9c6be97291a46477ca658db0a3bf2b2c2ce91df088a39c429387270e321a8cba3cbb3081e1652b94c59d2e4e35f40d68727056a5a8c8ef8acb06ba36ac0d381b1033e36cc1c68bb30e324b74627840f005e0d5440c884d121e36c422286a325e55c9e8ef8acb06ba12d427b84f52a764a5422756a38b3a2b2c1d88dacaa3b15841c551df95960e342ce835d1b56338440b88230f4212d427b84f506d6037c01a95b317660444730c2612d452b2e2ce81b1035a067c0d3973f1cc236cc6d68acb072e313c75fc0db2a392b2e393859d09ee13cc0d381b1035a067c7308db31d7e510ca3684b515953afe2ce973f1cc236b40d381b1035a067c6d98ebf1a461c9c15b87192e4e5ca4351844523be36c46be94cb88ba5cdca658d3aae53167473081a7036206b40cf8db309e613dca2157278b3a5cfc7308dad034e06c40d6819f1b661c64393838f1b5611342f986a30b355c6e5218a45096e292a730d71b2e4e067c25a84f3034e13d473057278b3a06b43938ebf056e51b42cd823111a15c6e2ce8727035a3afc15b8719033e4a543518c62add7167438c87272add5a8e25a84f709ea4a54b93556f8c8e1a8a75fc563176620f26b3c9cf059228ba606cc0d18d60e4c7034bb38a822eca01bc037024930361cb838f18b52ece25a85210a865baa565c17b15952b862b185968b3b)) (q (ReplayFast.packedGroup 6 0x36b40fd86b907e11c1639384970e32012c35a8db10d46069c0d881ad033e36cc27b845d14b91b4e24b804b0d6a13dc27981a7036206b40cf8db3189e16741c682632876266c1f886b91b5a0edc0d381b1035a067c6d98db11b9236ac22a802f0dd60a2440c97291af91ae66e482632dde11541448dc51afa369cb878d4e8b3b06c40d6871909e613dc0cf81a70e4e1a8c2ce46b58e4e125c38c804b0d4606b40cf86b5056e318a35ac49700961ad435c85450e4e1c64351872a8d731c9c38c86a307e207f4a1d89da8d6b012c24b81ad0e32067c39386a318d6342461d8263009632043408a09033e069c1448c4102f231540b389c08097012c1f8849b041210f4225844718be1ad46208c5b0d72319235ac04b07e2126c104844718be112c691843d092e098c35a8db11b56338407387048d6b012c1f8849b0412111c62f844b1a46125c0cf843d04c61c8438c81a70d6a33e470086d3196e38946218cb5067e37640bc8167135a26cc323864b2dae0b3cb0e46d38ef2208c40b46b580960fc424d8209088e317c2258d2304c61ad402381f70da633fc0738d968da7098c65b876f0eea20943ce973714c25cd467946b5892e126c104844b088e348c02583f118be1ad427b84f90f321b4c35c876f0ef23354412882326020d64679850d08ba523a3ccc26319fe039cb9392ec8da7126c104844b0d6a098c27b84f90d7233549808cf329b211743698a010c8e2972369c71909ee067c16795648d73098c07397488d6b126c10484470896098c677872f14c21e5c3cc884d0ee2217465b86d3257e243c593828b1b11012e24d8209087a125c13185710096144c9ec86b5088e1cbc6d58d2318b638046508a6103f25c5c69c46b58096126c104843d0d6a5c5c1cf800903f6208c3bc8e568d6b00d41318c4f18ca31aca20960d14c1125eba28d271a461ae428983f10936082438c872711c619cc34f8291087a04541b68015002e006456584970d6a2454653826309ee13d427c83552df6247c40c816727f6209461d8cab19765b9c65a491f84c614e41aa96fb103220740b39209247a332c6498d25195d245628a8c551ac2373a24bc721034e125a471c1ad0d721c840d3872711c60a4408a836d05ba076400c84970571238eba28d271a461ae428984f711c652f4293891e91c70fc427984f701be007c56589152872510c1df836511aa07ec62a88e318b52b2e1f884f709f20e3465083851e21247e693974508aa55ec69186b90a260fc415d84f709f2247ca5e85f715962ecc1c68ca107063c425d9cd1701ca098c6c48d930cfa588a48fc4f309ee13e406f801f071647846069443122b37744718e068d732ecc14886b9122a5d1424d820909e613dc1ae843b288639f46ee8cbb1cee33fc6728e58922b1ae45d9828305221514ba284f7122a3364a5e8527123d33665d997450522317c69182830576098c06f8acb1a2e33a466e8d112e1e336268bcd1711c6329e6c48ca71c2e59346ac48e384c60d54b7d882302ce1e844718c3a9a2f098c74b8dce959737cc6bc8aca922b06b439382df05721cae979840f25e91ae65d9828305221514ba2849b04121cac39081b1035a069c39386b9008210ec1f2861f020a025c2d596670a611ae65d9819f2e8a069c0bc82d70ce61c8414182f9052215c415d8d2318be1ae46c28df30bfe354a35ccd230ce6098c35c8511122a0d6440f88a51a2e36849838aca9a2f144413189b10c65245670e85ff1b111ae6691867309e61c9c27c8d1719de329c0b389b5136626f44db86b9122a26fa68bc263093613cc9288acb19a2059c4d988dd1379317e1c6973f18192ece2a2974504c61c8427b81a7254e075c691801500322ecc17d8c5f0ce61a6c6068455297a55ec2fb8d531b1e345c9288cee9b1f098c6bc96232e4135e66d08e9b19a259346bc4d5384c6373c9288df298bf317c6a5d385044e4bca62fc1ad09ee1c9c27a8c5f05ba0ae4a9d845498bf06b439384672ae130366068e2b071a32841f8973f18be0e746fb4d2789360f9c1044ca1871a0e6cb9d4c498936111c104472f893608242238e0684c71cbc24d82091942098c21e957b1b41098e65082630e5e09846938da11b1e361449985491892352c1f881151aa64a9c6c44d538e4e06b40ec82b903f6145413182610a720e7c004881b0ebe59dc2c34d4b84c65d143978cdd005a039c1a38261254e075c6c480151766325c6c68167009236bc6a54d279942098cba282610e42069c69382fb1aa64d742a292a703ae348c00a80191766119c71e8d171cce33446bc8c811c3a0d0c02480e702ce36be681877b27c9354e39081a705f6349c65082611b5e4a9c289803102ce374c1f88d531cce35e46408e1d068e039c0e7808d2e2e4d7c0044dd384c6098449992a71af2387469e8e9a9b5f1c840d382fb194233446a9c2610a922492693cca11be615241308721034e0bec4924ca184c65d1427b84f51b5e54ec693851304ea328427a84f704c65d146d7953b1a4e144c13a8dd90bfa0d1c1f885370a2a09846a981cf1ba61ecc40c92a71b9e4ab46f64dd38b4637b26d7c72f1b0a09d466e4d2784c2151413181d7002a2ecc9ae9745254e348c69382751bb231546e78ca11ba65cf41a380e70a7e01241ac88191a06354a693c2610a8a098c0eb801517664d74ba292a71a46) (q (ReplayFast.packedGroup 6 0x43c48d081e520e533461bd856e999757f4754434d8cfe0d3265dc6c90a6132dea2994c4996b4104812839f1d8132be7bd867d1efd32ae337866b0a61285632b8a14994f175c2e9965f2b291a662d481b28d271a4c34c81b299430e841ca8ea69927324c65091890d0245ea650c67f0d0a45fa64bcc9722b60e548a94c97871e0e6c8b34c5baad6044a3f3c7e718b6454a649d121223a19f488c41e58cfe14dc0f24c878ad6592a640c71d0e4a16aa635c6430965319638e87130d41318e30e810325bd317e2aa906498b7459c1cf8efe98af00645934c55a58a535a627c1c3029205ea082c1a3035204125cac46704b204bc5ca4c498b864d92621c44108e93106a8f8a08987702540d64c31812e009a606c6c309552ece018879f0f064cea5cac529056e157c2c94b8d84c2096a5c1c8030f012dfe430848496f71994ad44b73acbe04525b1cb6308fa26f4536830d146d2d8e4dc8a33061a297a5a8c47d139d2cf60b380312a2e000a593c4f904b52c0638d87290d452b2e2f695ba94af16a41ef4a23811e05a401880a52a2a043a258c6c30961280629d86e32b3652fc319499b80625bd4a85497b829e0f6404b4935897a12dc566493182a224b60a68026895f12bc1ef491f9e0a0e4c8b140bfac6e509205cc0bf0172106a48ad6090d1d1c2621795c08dab1cd438486d50d0d238e96088d5a5fe088245ec3f92601218e02f805b0359217633e917c8f3301240fe83991cad036606c81ac8e6309b4a74472b91024a7c37547278d660c1ca0c47218162170c9ee4719838a4c5a382c1ad27ce0822370c6650d4d1af61d98478800f001c9f8432b800e0caa23dc00708f51ae60038d348c2b001c30a411d800e047235ac0072d151aa600396ac8c2f001c9244515800e4a82289c0070d5113e6003861689ef001ca1840fd800e03f227ac007279113ce00392808937001c35e43f1800e4b6a131c007251908ae00392908453001c90f4209800e486207ac00701e906ce0038730835b001c0d9419f800e1854a944115ab8a1a8a002c00f000a0282071c0e302b6044a025c53906b1001e0038115071a067c1a884f909ee012ca998e2b126208a208ac007033e012c1318115077a0fc429c81ad1cb24c7428941ad800e126c104843f035a33fa114cebf07e106b60cf849b041210f4abd8e7d034e364a08ad3470095001e0258ebf07e2001c0d6845d033e0e3c025849b0412144c4968823103e206c3d088a50ebe08a4115843d022a24cca208db08457067c289803527b20fc4131822b1cce55ec6d083c381ca0442115c19f06a214e4131867d2c4617dc22a819f006a098c27b84f52af610e406f811302ce5cba114c49b041232d421e957b19a2530464b4007800e32ac947804a800f08a4025928f07e223540cf839b0a7200cc1ac881b0ebe51046d6881f114a001c02582630e321c9c499869f1c7a19f4a608a0905063632114c19f0096126c10484f92a4e32ac1f18e211c72023c956819f0a7a00cc02583bd09f213cc411881d0f0a48f40509247018e30c20d6c19f009613cc27b838f078606b41148bf1077a08aa24bc20f254a1f14a52422b893608241f183f1033e0e3c24d8209045604549178825103224b4370422b87e21c6427984f70e4e1a7c72a867d182508a611483f10456144a114c4f709e608a435c94428457067c29c8515071e098c49692ed190e2062114c19f071e012c131871909ee1c9c11486a30d4e0ef43238b7a84530f0c0d6826309ee1ad424b8b7305aa2c045b184e9167a08ac1148b830e0a25ea274c1db2cd9125e15d849b11b90f0e131849b0e3213cc27b872709f22dfc60183c30c8e1a8c15d82d711ba2f2a0d6c49b041213dc27484f507da1c8424b84e109c61cac52f873913722174a1288770fee297452b86b10f3206b427b8727056a08dc12593df1445217615d84f709d213d439c942510ee220c40a88cf14ba295c51986b105a21e665c68a148e5713cc27b8a588e43098c27b8a010d6b012c38c87270c8e3afc34f419f9a4e067a1e1c4f309ee13e43958c02833f067c703422d88fa28020cfc19f00960e349a3419f8d6a1c6427984f70e4e0f0ca2186a30e42067c38c86b50e4e13dc27983c328861a7c02586a30e420b4c96e8d2d18ae021c27c95331bee13d45f88b95163a11740ed8e0116a210e4116872f8a4e14842cb419f8576126c46e819e8e43098c4fe43c38e4213cc27c8a4f0e421ad470e97150096098c24d82090e3213cc39384f5077a0ecc1f8869f1bee14dc33e89350e5e305c1e183e31bf51cbe1a1862f1176230c3d9886306d21212390c6b500961c643938721077a1a7a390c04b077a1c82395c4f709f25c42390c6b51c3a5c5413184f907e214dc33e862f117a1d7ca878a530d6a38741f8867d00961c1406d89528e0b012c033849b01624cca369c55b0f651ad602589330e5e31246d584f309ee1ad4a2186b907e204540fc94388d730ef402546b58c8e312424d8209087a380402582630e3213dc39384f9164e282435395271bee1174500459d8c12092224bc26309e613dcad041b18a4216520cfc2d7145d012e0cf849700961ad42ce838d1b92126c104843f2af610ec6708d7d1b56069e29f8e26833f125c35a8c4f0096098c0d881ad0e3213cc27b819f034e1c9c3518db328721b4c50487051cca) (ReplayFast.packedGroup 6 0xb044e445a98b5227ec16189f6ac974e1400f8c2cac6f111491345bba3ce16ec03e562f89762672b10d5fd26f558664fe89cf057e2842b06c9cf14920b344fe55fda44e479c23984750ad616eaafbc39d071e3bb23a5c6670e9557ce19681ed1e3607bc09a96a4ab8315842cb55bf81f60972a37d46f03065b4a6c6cd8d146d545e166951697770c0c1878bbaab534d7c40283109b67036c6d9559b82ce56a2ac8d63106722f7460f4ba79afa4cb2562cac5174e0c1c5f2492dabe624b417a4e19ab362f241878aba9b6724cc01c808725ce01fc02a959105be0b8470c8db3051e0ee497094bcab2300e403f805325ce24cc75f959504425642ad4c03116895646ac88086978b036c206808696632f1c2be8bc4965f2cbc598559b86160c2456a557f97c612dc5ec557b959e2fd4abf8bfca0474bfc48c4dd99bb252f25c2c69f0c2a56ba548c5c50b862a425bbcaa5170a2ddcabf8b869e7b408c7cb816b1e792b16b0e8ac4a04705b40b39022a5eb068497a551d88b2547422a55718c8e1162688c7251a214c6628e93188bd328242f489c6a0e70974adc86b881f703ec839556ba2ba457c3719158aacb334435d44af84be34fc29584aeaaa7173c2b7553385c20b643a995298cce1a7a58ccb1913ad549e4e482bd13991a86394871b0d412c66a9389a8962f2c6458b5135a26a57daa93c9c71396559c4ee490783d2241a6f6c6f10d7e295c1f44259a3ba184c07fc0ff01f637b412c551d894610e2a8bc2bf1435545690e925b28ad16a616482bf141d169e2d385a904c62a6aa87c03925164da42a486a49cb31d3c72c5509ab72047234cc5a70d3153ce2538450a62f070c98b54e99ace27f26d0cdf31b4133863548ce0a9b303dcb10548f8d520b622f4c2c713ed00de97084e3006d11ee2f4847aa26b523c895838f2269531626d9614a91f0e541cd91229633160458c8be0962f2c6458b54678ea61a7aa1dc19b080150c61618a1ca06f3ecc0b39036a833199ca2c4aab93b22aac537540d8a4a147c2cb47038e0652f29fdcbb327b14fc637293d4a7b3230ca4d53c98e3a1c4c34f535f82ce2eca0d8c52703614d5e4e5830113b94d566c98262a6775984b168abaa66f0c345cf4a8995122bb42c08a869c5738ac4e74b198afe15ec58c5331897a29c2983ccab27354b8600c92e0926f24dc5045201918e4804a5a52f5833205e23bbc4fb0eed4b7e135970e8e5700d439540e38062038a96ec74526ad34f60198d3ca09314aca334843807a210a6acc6c520911c2639e8d588d8f1b1c38452db85aa4cc2143c2872e0d0fc60ec83f0921b14d448642478a7e091a962c02f2dd1350e2d196de8a3314646a14091839e024295cc73d26a91bbe39c86eea5434cdc93b529f868a4ae2948c6712aa54a3e0a682faa1e3455c85691a523465c3c878528daa5e54ea8f9cd3f08a9478e8f191f306160c345525281946e281416489d6a49347ac15a4dc99b92275a90fc75929e548661678a52a3e72ddc1878ac0a3c72bac5ef8309170d46861cb9122a2cf185423b516393fa0af4508507381fe06b25b3c17d16ce084a736c9b11cd941967128b1d25ca2c4a824c25326593ed62ff88fe98af315c0eb4ea994fa2c841868b1296172c2c7544e6d9cda28b2585cb0b061a0bfc5884ea9951659ac53d4ea784a20bd212ac25526592ea6185830915d52d9e1ce8c5295272a4c05b8ada91df23bc5b34ac7958e2ea274dd1ed08ed39f6972952d061a2ec617f8bb09cef17346c24d8d9b1a28ba07ec45101fa0daa6c9cd9308b12df654f8b71061a2df2736c2ff1b1d008639c80210a092e963328ba499b333640d94e6786ca4e62732c2c9059e282272cc6bf0365395638f86fa9ca3394478481f720d539460fe81f91d8d34b638e8d2c9c8b07640f783f183ea0fc271ec0611e36518c1c14e39ae263592715ca2f059e2922713d15b17ef3bf40fd9062926b416c0fd8eea84ab094c12a82d89223244449a8ad509722fda712cb21163a12f453e4e218342025c8f54e1d85f60534593932c9a3302dc68c4e178a72085c2c14e0793ae38064f781db142d37ee0ed8db688f711ecb5285309be737cc16482cd147537ce6f98a089bef14c4668c66d19a137ce16789fa9bdb0c8c0d64ddd9e1a3bf475b95091dc1376607a80fd08a9374e0fd90489b9f00b4b86437d86fa009a47fc34311fd3726b278a369b8b2c4cb168b1c9b5b1d4434f87290ea21a7cb618dac9b6719c409b82b7050635926d8d18b22ba40640d390ea9b5f41b478581fb230d36b638e86b49b570cb4a214da79aca5aa493b4da1938e27346cbc2cb13b5364e30c84549b1f26c44e14d8d890628ea5a8c9d716a2274a6c4ccab057112c625889ba9b0b16ac2984d7d8d921b14ad74d7986ba11526b0c61724d11a3639e868c9ab31cfc39a8c2085f30be43628cba9aa7047430a845495c73aa4b0c8f9e8eef1ddc25e84b715c5353e39287170d4534e62b096a49a6b1ca40d584789a5b16acb044d278236009a688c71d1a21348eae2869e9a2f1ca40d5962f02f92afe25e8abe98e3283c51989e518e228c2688c5ab195534265378a47090629a267fc0bf14a133e67da867f1f7133ce08e92a299df218c0f64ce9838605ea672c7490d5133861f881f299bb0aac0d94131830604c266cce6d0cda14c266ad1a5224e)))) (q (q (ReplayFast.packedGroup 6 0x39f63a196e49a5b0ca473e4b958c262e520f0c26d03c1315e3928d2c8d8b521462b42558d8a09523dec53f0f7932de15d8cb69bef16fc2e087b2886310c46fb4af1914a18b230dc61b15d22bc425b8ae49957093c65582b72582249a8f6c1a1035247b2129c25702da05ac79c425184a6094295bc08d29564adc10551e5a7ce05fa614c0171851307608f8119004d186e9ab84bd0972307212bcff9223605a47b840f781ee479430d8256856b388415a4be1983e58b45f04cd98e2a3362aedc3b10801099613295daac231c54b08561ba29644fc33e9146930f4bfc11a496586f611ca4add61b12b6261c17f8964ae7729c44df830d147149fe93f930104415cd62e185c513d15c860a38096a5c75c844da4c0d9712307a2b3d1e70dfe159a0f5cc0d095a07ac0a74703a9b21c0a64bcc9725c6455ab97c0192a0753e42939502ae5b15ec55a408180320202b95c32304ad38f66b28e3cae53113caff8438ae4f1e84087552d93de54b44f947a5ab422eec3d28ab2ae4b138c8ed55ffabfe1162400c801117d045e08b9478ac175c948bf903b04d2440a5ddcbbb15e20c1455b4ab395660c0cb055357a6ae308ab92d72504ea09b487257259fde09ac80956fb89a24be2aabc01703ad54b623f89eaa943135c22c53ed838e4fb299bc4591727113c07c92b2971f059cb7d4b718ea6348a556cb8f17260bfc5564b6996d22dc417f8a9e976354fc95980f305712b1e1fe83be952f060c22a4a2da9b20ae2179c2a5054e0bccaab81ac91df54b45d8933705c60c1ca9642fda9420bf41858a2c810b23bc54b8085158d5c864de847d1371159e78d81ed0ace016c20048ef810a23bc54b571f83da4b349814f4785ea06847a3571994e612f44e0571793ba275425b89d6ae2b1c2439c8743184956a616b8234a51b4aa47af4ab185fa2ac2639d28d23d11c160c091db23b2047ca3181eb0e09255ead4895695eb17142e18af482ef084c0be839d073631ca0bac17702ea06b262ec39d071e31728f6c09723d95c4e1d88064ae1f02349624c31947629cc18689c086f30de41fe83f91861186e30d942e85e706b417995bea3d747ac15c4fbb82ce3eeaab2c71f2ac95c36206859aae13030c11a544b91aa08d259ad44b16692ec65d88bc8ae0f27e4505830113f55c0e2be85e2adeb15f493348e3829612b2128c25111c5594e0809652ab5325b41838968a6970e345c3d34b1b652d1e0b395a896232d1c58881db171d2ace575830515652dae187830314592a965c38aa5060e2daa66cc71d0e4a1ca466c40ff81fe096a168c2d11b652e265cd8b591a5e49925b6caa717120c1c5b656ef859e2702a93d5270b695bae180962a9d9707e40fe8ecaa0cb3aa483256e78d021a147e1564f932e12f44ae56298b46168485154e79e1a0e5c8b5426584ca09cc1338fe484cb406c13290ec9e8f539c17a81a32ccd13d627a8f46a88f184cb7b4e198dc6511a58fcb1f1de6386489340c5803e031407d43898cc60e228b1d163145d317e2a98c5eab1356248a886e72291587650f82c314193cc633196e69da33cc40fc8ed098fb314c63e86e518f1511ea23835a9c330e4c8984977ac0625dc4ae4b7d9c322df26b4c0331ad157de2d18d68aa4f48fc1ac4e21835238827f1c26b04ea3f8aa8bc1b7129d2bf60df81bb127117a657e95170bd1511e91f9446a6af12ec60b4a83897a2a0a90cca2f146e11f45194dab94be29b423f8a729b1f48646d585f3044e08c478d93571b1e549c7888e2a9b1f36ac1138f1b0be6177489a8d8f2a4f17cc6d5822726ae57cc90c841328854d5e3a894db25621aa472252199b5617cc1df905d844e3c6a764d21922823bcc1cf91268c7718ec32485309b573b246d587510be6536c95886a90d4a08c4a934ec99b5617cc2ee905d1d92104c3a885f30d4e19942078b509b57104c6d54ec99d9248649ab4dab8be6089c11895f7081e36ac4688e2b2ca23c44b04c40720f536ae7648dab11a157de2f985dd081e417490c965126af24d4b1496ad06a6207491e92351df2417c0fd914ca433486489583a11dd548661cd839d1ded46869ab89cca2cf34e4298960922cd399690c8a30963f57dc8d08eea923f247c8ab4afdac9e17a2165ce6516262bf41658b1eaa4f191c57cc5a92a4e2be26c7d1271de6450c6a19098936326c46c78a3d05fe28b2562d61d15895b5e00f96d6add30f9c0e45431947a50c44ee507bad5241ea26cc4d90df93c3e1d08f0eadcf1c743308e7685830b0457e4e659cca2f1c1668b70ac7707ec82f55058c2e14c298fccab056d41eeac1838300c215a415b4ec9ac764c7c83d8ec88187176406143898cca0e2298fc1f903ee3c9a83dc1fd03ee41ea82ecef32282449c1cf8ef320ba45047bd912703f64c7a7a8d1c92a0a3ca2061c0c304413d1e9de85309d3f3d1c74f81fd03ee3d42b6fc4e30242116249ac93522554e76239939d08e95b5e00e815710c55b4e65582b2ad875c24245507183ee0e5c1ce9070ad5b14e429e914cad4700bc01a8eb4ad430394ba4568b82ce043ab3bca470afa2922b35d2770b7558a684e8ed303f6411a7a3cf7f1d4207ec7a354cd98d61c74b144b7f903e19f45bf4633858e285a316c6330a2218b2693d4cd021d048e0918d26995f32bc7c15661896e51849998877031e219c99e564f93b6) (ReplayFast.packedGroup 6 0x1e6c86e910f1c823b9c03196ed21ee43b414b83b70892443488186a522121bf40fe86850dd22cda031c06321f25b847208ee7221e1e6c86e978b221a14d40fe83992f22148c87b57919c823b9c3cd90dd2f1644340fe806321f20e6488783e72506442487686e916415e2e7208ee70f3643742a296ed21ee4a0cbc581f720ae0a5cbbf8563024243b45fc978f846226c2bc5c06321f239047739103072e273ab76c06321f23dbc7208ee70056443c29e839311962074bc790eca1fb1514ae040639c823b9c3cd90dd00c6415c0fb90fd2dda443488183a1139d5bb60ea90fd107b158441e50fd9c823b9c3cd90dd00c6415c1d583b121ee5c7488640639c823b9c7b7910f0f36018c87e56e19c823b9c7b7910f0f36010c024804721f2415c87ed1e70ada48ec1c583eb26f60e3445e83ab21fa43dcb7696e0af0b0e341c985970ac243e2a7ad4f500164b12720c0db1d7e44347b7879b21ba4b9c04390570aaa07e41dc910321ee1a147204ff7af1e20723cdd7851dce1e6c7fb92a721ee0e748814ff78f365e2c8878ff719f6443429a97851dce00bc465881d21da5e3c7b74ff79fee43b2bc5d2a721ed3fde7fb910f1ede059cbc590f70a7a1084046908eaf174a9c3cdd7851dce0a3cbc5879b21ed5e3e8fa908e8f373fdc8768f6f02ce00b4130810f0f360f841f3877f21fa36fc884578d80e22a2abc5c28f1fee43b47b78167221e0984bc28ee70a7a440c6c8c39d1b215e168878ebf221a14d4876978521ee423c7b7803323ea20749565789871a0e449df90f8af0f1c646d957859d7e443429a90ed254e0a3c7fb8f6f211e00c40b3977d0dd20f9c88440d983da0b449c440d581aa03628fac08d23ea1dfcbc24895811a224444b889524121e0cbc2d23d294e0294183885495f7168c2d090c094f729ec187830d15f529ee53a830b14f5218e4319342900752a417287c910060c4abc1c03500663d12aeec2651fc73f8caee9008af030fe41df55c9af025724b3c86411b415e062729672adab5d5c067437d8d1e10cc1be4d6d9ada0ce2b00c7152da931aeb008c6aaa0b1bcc378811d2a091a1e3a08686accf068c0a29666aeff150c5705655acaa4912bbed4ab27a62152bbdd34908350bce061841a81ff0bcc07f4e918a421474748577981b600e49df55f589ee57d25fdcbfb1b3d316e2ff80e518b55dde16a832caeeb3e6c1ce8eaeaa330ec4a8c577385aa36cabafc2b30c2614c2b13c321064a2342259d6010965564e2d1820ca6c3353c8104b018c8e2c0272acf9d0dca3e12210c03308424f02594c22f1b651f7eb1394488fbb51249b0936a8b631c5c72a45738a761f743ef87db247a146c45d85b10ae618aa540ca81150a2ccc592842f2ebd2a0654084bd09722ca42178b2c95032a04545842f150529e62b083b114f154d6262842f2a6a142c38e9592a97f0dfc23c4f1f873a0e3c78f42ab855607ba454c6e30c5a52fc90b486990d222a2bb8cdd3214d43168bd90c523915dae710976aaedf15fc6124e3d9e3638f2bb6cf0d22be0e7c8c455138b8a544abb5cd11057155e64da830d145d40deabc8f0a9e835dac7a09036aed7404c7c3816922f130ce2d0923e8acb1c3461943ff8aca0ffabb4c04329e955eeabd891111b957d6adf82b89b8b059c7cd4be1811e023485f40bb817605d2544cbe1151237125b4c7170e3e1bda558cb692bea0c245585767808e0d5a988c0471dd13d3e14d8b06965f12f47a74ad3870a4c441c14ad1811e5aba544cb1717c22cba53eca8914fa2b4c2be8ad0aba7168c91f414f829e4a72345c57b0d15079688d90e720d246140f29180ab77018c013507daba656ea765cecb1e5607dc83e5765959e58ac55d4cdd843a3372bb1c26d23110e061c09276aec32d0cbb091ab0a7646a2bb0c5350a6e46b2b37d66f204957d6afa8aba97f3484c5fc566f84ea46b291fc53b0b7248fc91655ed8c825a621ecc4cd07b20fa2aefd5ed28d954ae6cd9188a6ab460478381fb20d1472eaf6966ea38f4dec11080c32bbd374e6e98ed48ecb14fc3b2510b9eb63f0c96f8f6aa19b43347e0904123aa442c018952a91671a6c9aa44a98202025425488b2a1ff1a148e348e78d0a239a314c5370c513926131859a97c32f84b168b3097f715ec7244bf99ab214c2598cb1716612f865fc8bfb17c12fe62c0857d17f1431686291cb25be43fa470c53b11c1419e8bd8f0503f6419a597d62d165d07860f088ba9f6b14ec2d080e51f6918a633e862897f715fc5fd55878bbe561ab95cd6d2e555d7e25d84bd16555d7657d93a516055d6e0cf959908715d668af90df04da402ababcd6d2e5628dabaac7390a0d51464c78991096e265a55fcabf28a1285632a8a14aea73d247c5575187ae14c2ba7d0b1011a3e6a74dc08d11fd10ce01184331d3504c693b8130945b0c940d98d93025e28b2ba6c53906a55cae0df8944964f5cac593574b9f9209b4828574784d609d47e3574589c211627a4cea303f63d228c6c34106864632699cd331365300e27584ef09e2300ab9fd1ed00f95cf633382b48c7318e4ad7543d937a50f44e057158602289ab34d669146d2dceae286a70b162dca082c221020a2352b72d1ed08e952167108528920f175c483541985a650629a2c743268925963368964a6af13ecb8a46e18ea61b8272cc3211cb1)) (q (ReplayFast.packedGroup 6 0x9dc2d2809309e20c6c35b824101d6033c078820b0f961f2441688a52932196444388b50dbe19e431640f181e22eac13f40f18fe61dbc41287b529324fd4a08827e819f09dc075813f04821adc18d8399009213c442c80cf2412209446394990256196423780f1032a058469381611cae01d40fd8db71a3206f43e9868311161b7c18a88010c59033e3bd876f10121e3c13b80eb0732012413e8187025601d4a4c80cf105236fc41c8143296909f63cb876f027e09041cc804901e209f408740eb827e1adc18d839900921444049855309e2146407584230c021dbc3ff8891293220bc3e688c7175609fc0ca827d1a320cbc18a87350e6e160a13fc7d71b6d09f618d84f10b6509de1cc80490a22024c2a981cf068613c43b380130eb21f2c4028897105e1dbc3cb92a9118e526418d86b70cb216143c387e5175634646db87d70fb209dc17482e504fe22bc2c181fd0cf21cd43a0860b08d2065413e82ab062909f6181827c84ff0d0c04981cf00921d9c3e592a905ca0ba446385111b6e1f5c3e98857002620bca4c86590d6e34643ac87970ef61dbc43288c3112e20141cc873d0e861cdc3a294fd03fa09fc181827d00ea123423781872956033a13ec5fd021a09f213fc6b706360124278831504fe11a42d9c195055706dc03a427f8cb218b444542778686024c0e780490ece1f2c46385111b6e1f443fc87d71012004c41794990cb24aa435b8d190e66083c3ac876f107e225c1cc85530ae209fc2c194fd0bc207f403a8277027606dca8d82ef019e08eca5a814314460aaa13bc3430126073c0248767112e1444a7e81fd0f964aa43ac879704ee0d0c0e7809300921d643b388970a2253f40fe87cb118e004c417820f0f2e20fc2d28571021616cc155d11f22ee41b480c82ab088a0a3c34f8a088b67526420f83ce84ff0d0c04981cf00921d9c3e588c71b6e1f443fc87d710121f4c009882f2932196495486b71a321d643b7839904fe1a0c03a83430126073c024876711421694288873d0e6a16cc42b865908b61f2c9548013107e17dc311860908de061c06794b5091e050c51191772a824062384d5f904621c22311d259079d09fe11d862304fe1e6413c42778476043413b4bab83f62eaa2c2c3990aa613c493a888d1b6e07ec2c3873d0b0934ee35b824127fd02d601980b498af00d493c81129877043c982949a81ef052407b82f497af4c4482c44f99b8a409207fc4f901fd2e2e2d1924b246903ee07d82ad1876009a593cabf17ad0fc60058043041607c610781f085571c7438a83f105550a9e38a82a7164d2cf60e288d7823e479244cc75505aa5c02366c64309663502216c73f090601c421644c78a4e149446b850b098e1b3203bce211a220ada000cd63018e00048258047167a315c95390ab005e2e2c85e855503f614e403b876f0ef21ed444c94110b0e0a6433982dd0bd2425a5c5cb3d254e42ac62b90a3018e4a647ac8fdb02ce42fc29e8b8b2645315e1c68b3d04664a9c855839f072642f487e90b4967b00048258b3d051e425c144908b053607dc14a90c121721a044e496f713b52cf613090a31fb6315c59e909698af3f6c000904b018e35743ba879d04c23d64b4590a28003428c00090ab005e3d6469d90971a8e098476c90bd073e3b9c7ed816718ad3b9e130929505124304845867f29fd3b661198d4703aa2b841c680012156031c1129385217e010cac54d479a8e42f494580151db1351e69d909703fa351c7ed826f138d351e69d909703fa0004855839f0a72031c943851d044a5da40f84d3b800242ac06390bf0a7a351c11290bd1e360e7c85a804906ad315eb9c8fda800300042a592891fb64a9c13090a3167b0a0c84580e5018e2cf47ac4001ad9642d41199097254e08bc85180012efe4a0cb0990bd073207f47544001a12e0edc00081fd217900061c680c72172315c0008fdb0eea3fdc7b78d3a9db308949c24d6381b63b626a3c233044a158c0f880150a8a4a2c6a392f298af315c226908f00563d6262bcee721821a0462b90b5072e0f9c85f90bb1a763f6c22190b70bfa4afcb628d629dcf11342238d3b1fb5315e2b083b70a860f9c69d8fdb1dce150c01f844323da315c23b508fa1821a0415d90bd0d4a07f41d094c9216a415e1d58a489edf111c8604d3b9eb242ec0b48f6f021e1e7c8518d3b1186430434086e70c593dbe13790a29a77111c08390a304de42ec0b590570f2e21340c089ad0882191c14590b71382422c3428d3b121e42f422d8f6f2169415e0b5810e9fef1e74016827314c2043c85b90a302d610ec85d4f6f875a15842a58ee78706101c2cb4e8b9b1e166a59bc2731d2d1f162b083ad0b2d1ede3e292a485830e6445740639ede43b459b8ee70582031c031935d221a00e49539369221e43dc29980332f121eda720c359175b47d440e42c180c62cdc773935d221a00e43cd90dd058207e4953905721ee4e2402b820f246e423c1c68e8a8583018c59b8ee726ba443401c92a726d243dc29980331c8248dc160805910362eb487c4e4180c64a9c87b8033166e3b9c88793690a6643b41c687b79fee0d62160c75f0f6e018c95390f726ba443401c879b21ba48dc02b805920ae43e41c896170582521a59bd08f005643b48878b3721ee14f48fa881d00120d6488685450be65e1259bd2a700c7) (q (ReplayFast.packedGroup 6 0x141418f3725be3cd2067c29d019e0014148828f01d64b7c7ec40cf87c2033a14ec0cf051e0a0c1f08fe681d30a4414780eb000a1b9429d828304c2145c2ff8f370b72228444f8821114a18b495686731fce3fbc33e8ff3076e2aba067c291051e03ac00286e50a760a0c06780e90a2e17fc2dc8f371fce2284019882106b503a614780cf052203ac00286e50a76098431888c3117e208491e85b90b423cfc956901e81b3151497540cf85220a3c07580050dca14ec13080cf0bfe03642d091f90b710366148828f01d6001406792df1fb5033e1478283000a3cdc7f5829101d614ec37285a10b7222843c182ed113648248ff834504c20aec7e986f9254a083c2e580b701d20a747e380d91e363acc7f4802b0aa6033c60d429d800a0b8c14782831e6e0a44075853b0dca16e444d9209254a227c45288a3100e22843c18261053a18ac0c086fd1fe205b4a638315151600ac19481db1d660b44556462b8bfa10ec7f642ed9d7e3acc0158dbf07ce3fc214ec1cf0dca14ec96b862b05d615543398fe904863fca074cff3205e3f74026c2e50df100160029347051e3cec026900b0066001414880eb05063f942ff8261071a0ef480b8b4120250136002828f1d7e405c14880eb04c214ec1f383e1202a403c809867d115100161478f3b052203ac1418fe50bfe074429d8fd7000a402c02680c701d2168c90492a5041e0bb480b829d1f9215543d9834507c2403a176c3b70be656a4557404d851e00148058f3b1fae3adc148804d01d50bae1a186d281d3168c44d88df01d10a7690492a5041e3c6c80683430aa6306a026c02b0a760f9c9ea86e3202900161478f3b1fae3adc015829101d60a0c7f285ff04c219a400282ed05d6023429d8ce319ce092496280cb0192023429d83410b4600ac2ff81d1119623a4210867910321b6c0b88df724121e8c95292750f2622349d88559009a0a72124c39d202503a61f39014800b0a3c79d8eb700560a4407582831fca17fc6718ce704c219a4956881910461f6c3c28249001e03a400280ed27820324065939092f70aa467748e589c2384a457c5c51675225e95d87d286f70dec1df47eba4ea1fac4724895a25e07e483b4457899a115c1f448918b8a0862445c73d25b1221e9778c2e8b0f154c1ca858690cb1aec37d4859811a14f41a085a302be056c01588e90cf2232c96287371032032490492a50b8a179c458819501c20114681482d803253e2402c3b9268d200607285ff2ad91ffe13a80e50bfe47da3f2d4ef244e096a13fc34704fd132629e9246854f1d3426440d38e4a0a9a02dc05b01a5036602b80d88f930aecae447b98cda52fa0a6c14d1d4d1e6627d972a837706eca8b43b5876a5de23bbc34523191c16b0a87048edb4cecbb24767837e39f239ad25d2b211b76b2592cc8d6f15045ca46798a7a549a322c3231c39188e00e897a8c170ca4736447b9a6a11ea24cc6b1096e1262264c6bf099116ceb2983e88b4b06dc0dc894484af29ec58d8b0506122a2a129c25304ae3df40b390028b0b53a48324583a0f649da237c0d124b65b6a234c6450b1e1a92219c1bf273e5b52211c03106b2208c3d08421001e0432075c0eb204e40ec2198ec3073a411429e8fe11e8a11bc80d42c18a8a2b82048cc1b01221ab492f4129873e14e4a7a40eb81d60edc0758ebf1d86150c09483e71e8a411481f804108460b042cb859b251615840c09671242a40b481d86e902da0e5c56a442388d2108c816446981d6150c09495c08847108c02080eb1d7e3b0c1f3903f0a8604a42cb859b2516157c0c09671207651ac1cb8e24884701041f380eb1d7e3b0c09482bb25161bf42cd8181242a0b5c81d83971d510b060758ebf1d86150c09481f715c23f42075c0eb08663b0a075d04520863d140759009058240b481d86a507421a1482b42c18a6a00ac81d81fd11cd03ae01582bb254e03ac90a8fe129521f2c3c183e120660f9c6df903e82533f8482284331d8604a481385dd1a860e7c2c141299fc23d1482285f3208614d421184331d861774015901b07c240cc094889520ba0b0481644238b0641142198ec30bba07f40fd853520123f4482e8f451fc240b41cc8423204e11a4a5694a68b0717cc8214495882208d2234c0eb05ca406a219cebf2086411429a901b1fc23d14234843308de409c1f39699280e38c481f446faf063902234cf451fc2406c75f9043208a14d41dc83b3204e40ec8169783175a5292219c039246e01648168ebf20860e5481d44239fc25e0c2d19526847f2ae444d41e387c61bfa0b2c3e308b104a67e881fb0aaa16840478129284e1eec3dc87830ed248f41f380a52d5e108c2dc412988663f44234812907ce40fa094c08f08663f440fd80470aaa345468981650252228c90b86e9203504a604796af092a16846139229068a07343b687850026078c0528129016e12ec3d69239047e1daa234c1fb008e53b441f4433874240ea211c4bb207d0cbe17e970685d312ec55e405da6f6030c02e91c685631ddcb3242ab897a58ba13fc1d129c109f698082b2826704cc158427788661c7439285ab19b109069798a9b2da5082e4ee8a73058e28720c3c7510d45058688c90d31dd2416488b8cbf2225050e23b96f2827f5624890911b0dc6447a078d125225210f489740eba54e1b741418062819f) (ReplayFast.packedGroup 6 0x68c0d080410a8a5dfc2cd85972c8e01941318931029d16eeb4484150336115a2aecfbd0dca3efa0b2c5f302ca02541c6961305225a6414e828304c2166c33982d707c2157417a89b08abb0bdc2ae85bb0c5e0bcca73462f9e160e5c8b445bb9e0e0e5c8b2455da2c20e5c78042f7a2f245f48bf916d05e714ec454416587ce0252080c02d006a3a9204ac5f305e602540e9828f2a220bdc16b8101053a0a4415d841101ba035c397855d02ca5cfa2aed5712d3211546ec84cd083a05f490c957b16c62d9a179c2f705a604041478b612b520bcc2c5855d268608742dd801f1165157617b95a902020b5c1798c6b071a025414182f50ce6151414e800505220a3c33d92c10bee098422c96df07c626c43178db12c4658a486f80e50ab919ee17b95a902020b5c1798c6b071a025414182f503a62d8434e86950ce60a740028291051e0984a258457020a037ca3c8b850b3e15764d897490c5e377485090df22a6418c7c281e10bfe00b474d42f385820bca22bc22104690bde2a285950b3659140d88291051e0bdc19084110806074c19d833d0446185c22b96a502ca47b222bc32108ae5d6c22a44c7994626aa17bc54525e62a6c14182df1b1204bc2cd854525e6591420881d32895078629d853f22b90406b8680950506103417a82c12c8e15142cb84150d3a2d84ad48e490442066c2634095834206940808017003a008c0a88095028e0fa42f982f705ae0b4c03e934303c2103420a96472895078600e82d326860b5c33985f3096a1ddc011808b0ae20a74002828305220a3c130855d0b7a2da4b23838d082252f42fb867b1bba00b46d8962903c218be03196a122bd078629d96230c5e437c0f090628cf7256c5d1954d15691576011828f116504062f981a5034606840cb8291051e0bdc34a810108f214ac6ec42f7834a068c0d081970a8a0a4414781b10b2a166c9748dd8820306842a2828305220a3cae2869d08f6040417b81a3034211ec0d281971bb10bde0d28d528203151438f855d2c8e14c4201861f2b7212a408083e909465b7c17b8156853b36cc117808706ba0a441478165053919d69ab85048cd300c40b4916f2306439c834808f1f6918c60b581671f7d18b6372853b2e6118ae681804301b64e9a168c2d10a2e48fa089c167006203942ff82e52526044a1e1c0e50062059ca54940302250a7600282830522098406d83c3053a018c0e880e50c563e3c8af918b215200c4956808d068220643ac8043274d18ae072850d0c5642ccacd8f9c8c572bec01a853d06b62064411881d24121e8491e81130b72059c183928d1f5914368688fc5237e0b949af87cb25510a76002828304c21434315853f0c5a039414e86e50c620b943ff93211f561f840b3879f110118c67ae816717c202d214ec5ff006a4d2c14e462d8a7e18c4372862d1866422a318d0fb1eda023c0b380b48c5b1b94ae9462b8c563d9487a90890062059c29d86e52ef918ae2ff862b21623d5c29d86e526be548a315d2df0ffe4662286c0db007214347c2915d21be4284018853b2c5203942ff808d075e4b9c8a988ff20c514360338341006a48b440c8823103e48343c288a50a1a43ac7b190e3210e58a491f94ab2452542c0af875b243a1fec9ef450d81b60394a608ebf00fe3e2c85380431a050f0e87880350a1a48b441187a10c560f0c872462ba45a207c45288230f0a1e8440c87db006a171c7b394fb2119171e29f80e50bfe538a286c06322fe43248e68ad91f71119633e8c3a87eb14f405a43c788b6547218ac0db06290ebe01c835780b2551218ac38d277e325a189c14d1e8d0c46585807112b50a763b286ea800b0c4416b8db305a603a40028291051e03ac14182611fea40648208ec10bfe14dc14e83151e863f7c01582e50626517481e83e520610c562a985552056479c7e741ef841e07ba188c28f062a00147608f43005640641418ff5052203ac13083111fbe0b9418983e720790c4e373816d298e2e0c1894311800a0a3c7a1828f062a03a40028cb5204a3b04015829101d60a0c7fa901904c20c4414c835711390c46075902500561bac16f90191fea3f7c172881924124aa48188823100e0ca4188816d07c640f21abc7db048a3f7a18ac29d051e001414880eb05063fd42ff80e9208214dc7ef8039075e40ac2a9901905ca51741f09030853b03a40028291051e03ac141826120723fd482090250bfe19f41cd925100663d0a076c38f2c9103a60028291051e03ac141826120723fd42ff80e9053a409418a867301da4d1c760431581d22aba14ec28f000a0c5481580e920320a0c7fa9039052203ac75f8ec12d3201241cb8aaf20720984339829d206a10ec81e81810dce2b540b68f42862b03a4176c545107903b61ce963c81d3103c1c68291051e03ac00282831fea17fc13080ed0ce60b5c6d98ec12c7a03a214ec90f08ba213c426882711760dcc286949a81db0a3c00280ed1d7e3b02076c005051e15149798fcf0b2a15848158051068615341c6829101d60a0c7fa85ff03a2343c685903904c20edc812853f250a00bcb1e8819103e19d433d88250f6622941b883730c62171c23286af06ae22d4058884907ea0f1c7a18759019603b492f40e9876e4092002c291051e03ac13080050dca03a4067829d05a314ec318930925590a76147829101d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7413080b30662315a059c0050f3600b4141829100c602cc7df91d30c5e18c48c240b384c20a4400280950506018c0e880e50f361f8cbb0810f071a4c8c4118819241a48241a0802d0ace37bc8c58df11f1e0f8c8b9808f24521d64b57876501660114024813d02be1e544259399254a42a22b3c2610522001404a828300c603943f19761021e0e34991881924120f8c3ff8fc51f5a159c7af47ff871a2e3a3f1c35d021d1e6e148829d1e663c341418063000a3ac40188167168a3b7a232c53708c91dde3728c5a8edb3644880456785ca024cac9450d873e07eca3842f7873e07ec94b416b85ee05ac0b38fbc85ef3e340b4918282cb074491c410f812a0a74002828305220bdcbb0850d021e04040b2876d0ace059c8ac90df22ba457c8ad83e303a203942ff9155068a023c2d0940520c6004c41f87b12452154c1f5879a802703940e887e300261cc4024829923ce454a2b3c2f70a1a043c7cb800505ee043c14880952ec20a0c13083e31f3a3e6c7cc8f651f2639540e885ff068a16842b98731053248e42aa85531e96159c7c8476d9dfa059c752416585220a0c002829d05ee1434087876d04c21ddc8d38f1721ea0f8c0e880e51f3646641a2808f1c1a05940238049053241d48c985678ace5aa23bbc28305ee143408787770fc343cc8ac8f97168a42ba3bbc2910506001414e809505ee043c3b6976104c20f8c3bb915521be456c7c283450b42074407285ff0eca20fc3d892290aaa154c1f590630f375aa48a9477787c60a441418005053a0bdc087876d0eee3d94877808f0b4237f4052477785220a0c002829d012a0bdc087876d04c25d84372855c8edb018c8af91ad1e3200b42fa8f9c8c632d14865410f84c20a44002829d012a1434087828300c6039417b86310eda0014141829100c6039401a82610eca208c1ad476d806a4754799800910461d963d0810a8c6318c437cd18b02ce3f12318c06301ca074401a83412ec218bc1f186312eda3e3c78691732646023c40c8823002648340238049245241bc8b583eb2d5118c60b38fad1f863ac40048819103a482491e8d251ebd18be3189184821f001491688230f4209840878005245a207c45288230f4220643ed8291012a0bdcbb0828304c218bc36985c7293621748c346d3a1d6059c7b6462f84c20a0c002850d0c5e0f8c916881d247a207c4528e610da618b47b146d3800a48b441187851032483401a850d0522025417b9761053a0a0c130815b02ce057c6c18ee11afe43a4871839f011e1684b5780a1019248fc3689749263a0384911462fa45a207491e881f114a3984883862d21cd1436148809505ee5d8414e800505060a3c13084b50a1a04040c0862f248a5c9c411462f820212d437e976104c218bc369915d21ea1b9c62d46d3820209843718c5b15aa3d94771978d11c118be031915f1f3a46b42facb4521651576b478c5b005a3c5c96f8ed68a1b0a4417b829d000a0a0c130833182d205ac0808f851f1e3e34b998f6285ef025414e800505060a44147826107c20f9c19885f505ee3a74334802d0a1a05ac0b48f8f1f1a3d8c29b86e31001143600282830522098428681670c6218bc7d38fbd1ed214dc2d085ff1b291436002829d051e3a74016828304c23e248b7918321ce0394852899b018e08d410792a5293a1f2a17bc33107ce0bdcb0982912d32025414e80050506098428686d314fa19cc2ae879b230a474c7df83c32195157629b86f90aba1b945d993d9220d1be67c493fb21cd1b4e8c091d10dca473a286c6d31e56474488291cf005a14ec62d42f78662584c148969907c2025414e800505060a3c13082f70a1a2b5454586d3219a442c37c879b1006433a37cd10b11c214ec01880712efa3b6a286c00505060a4413086e70dd214343cd46d395aa2bbc2bf8a8a85ef09841488283000a0a7404a86d30662584cb4c83e707c2152c1478a7d0ce6565422993c905ee1be42d58b708df34b8c22d842f15020ac42bf89108beb5ba42fa46d39e12461c8c490e9005a14ec3718c5a8d5f0b94867467b966a2c822fac0950662584c1f38291053a0a3c16b8005050617d474e86691e8259441d096768cd319a40b581691f1519a67dd91808beb29f486285bb936a51344de4331846217bc2dd8413080e08ccb0982912d320f9c1f0829d000a0a0c14782bb0bea089c33d86af066219a4560899100e23a72334c2bb0cd23a74038894e8cd325845758a9300e258d2198ca8516462bdc58a8b3312d60c342e5873b272a0cc40b481d9230a19a48b246af812a089cb0982912d32152c14782bb0d5e1b4c6c68f4113651b4e169969d18e11abe46e93c50da65c6233dc0952c260a442a58041051e5a6415d84532986185433d86af28861b4e798869e8d5f3d043b6467ba3da11e4b52871d1ced16ee141854b080e08c41f085bb2d520104bb582de8c5f059c2ae45bb8522152c04a87512d3a0e0c2928d22812b17cc04a41658bfe4ca2080c0310201025604a814f8a8a158490240958be602541ae80952efe166cb2382d7029e135c2dd414f8b360b5c33980952c260a44b4c814f02ca0104141826105760f841f382f52e7e23bc17b921925c6292c131c8cf102621fca128a44829f025414e82910be6098cb4c814e84c70d7404a4165812a0a44b4c8165053a0e342f9814f834a) (ReplayFast.packedGroup 6 0x542a2869b1a96038c83a90f5008e039413489291a061e5c085409d801a0014953821302ba003400292a719f64574b3791ad1f360384026928b0052006400a854526ba42c4ba7809d022643d204ed0b1039e4574b378f172a0641d4023809f23d20274364942f1359027e04a919a813b47a40c1861d2b4a54bc1528d39087102561a380e71c190036026800526ba00347578edd011a0254799853f01690256006800526ba4a2c00c8029009a3abc76e8f0b012a3cb463c815c812b0234a6380b50ef6143c29f9209041a3ccc17182e508ce3b92006c00519f652449458019254e003434d85f32c8a043c934931b27ae15841708e5906d649dc16e400d800a00349538cfb012a001400680e1009a4a2c014815b00c643448e6839d013d0036084809d000a33eca4880e1009a4a2c0148019254e056c071918b239a003406385f302be2da40b18457067a507435c416383464b2caf7415f8be600149458019002a4a9c67d815f046a030ca8c813102c60214a978455209210e20b1c00519f61514a3c822125820954197415f867a17cc2a280052516006406992a719f62a5c16a8aaf153659149508a2c82b7038429f8109009a056c863808d0169056e29f839d0845042604e800526ba5244070804d251600a49538fb72eea3e347ae809f1eda038c7e2853f04ea3642071c0052516006406985450d36042423382872a7216c470992cb0a26068c22b409f81ca09a408689050f2e143c28891fc813b0384026800525160054953854526ba548404e8fb72eea3db43958fc50d36352a04ec00525164d74070804d00524a9c2a280e2801b0e74005c09f00ea002c00687ab0139027e3ba87730f3a1dfc04f810c81c7038c40b88230f421e140a7d3390219038e790905d01c503860028cfb1e864a9c026928b005200642a2935d029e03ac7ef808d20320384287815b257a52e43e5415d8be6043a0adc2e305ca119c7fa414f800a4d7467d92a7204a01342a2853f1fbe03867a19025011a17cc0718420809b0014945802900324a9c67d854526ba15c40268d0d1d8240947a18341203205740b68163207a038406485f31fbe038c81c810f01d61bac40c882502be3f3c0238d0302b6053c815415f99f60014953804d204a4d742a28f430be6038c94580291a1a40640b6903d021e03ac37588190fb63f7c00a93432a420a641228ff482b73f7c80c8d0f1a1648bcb9b845b025640d430c81950f5a22c43b585e3046e0b941359606821f1514002869b02bd038667d804d1fbe33ec02680051e864a9c812935d1d824a2c0149039073a10aca6b404d800a4a2c01492a719f64d740b280e1046e0784310810f009a056a087c26d02ce13e4bba810e83c31be4002816b2922151434d85f302bf4c6c6aa8a9b2a09056e98a8f0a81c30384369800529224a2c00c854502d61be4084c0d30c260a1c37986f1036617346b040e182ca00149458019002a4a9c67d854526ba03840b384f904ea1b4c7579775250a14fca81881925da4c74904800f1f5e060c8f4861d054a0b8c7ae952f041a10e42cf8d39177103860b28005251600a400c8015254e4d742b886d31e1637ac6f3915d1f1a40dc0f0950306824a140af815b20da20640e680472ece026406487590be6038408481951162178c50341659f6e059c8be410f8a7e5392071c38d0b2e158479040b3868201241c9921e812b45f4026d15d073a36c2009c5f320fd00161308005012a043c1c680b300260a445a1804d01c64c8c40f88a5103a48f431640e384c2001414e8095021e0e34059801305222d0c02681a7006a0a0c6c190e91afe059428b85fb0bf217f407184b50dc6386437e930b0e7a177c2be867d111a1044206887712da517c59940e39dc243a41c6932310461e8440c920d2412439c1f18f6321c6038c04792292d5e1274286886b0faa36dc952908682cb0a0c1308005012a043c1c680b300260a445a181a721d24c8c40f88a52a4a4392080c3e31ba90136148828300260d44087838d009a0a3c6d8404d821e0e3404a829100262d0c0029323103e229441187a110321f6c059829d050609842e38ee50da60e34991881f114a208c3d088190fb6171c3b64013821e0d740098291051e490a009c095000a0f940098669009a0f9c8ad404d800a025433480b30506059c7cc8f6b009a3f02009c3e501660a740028283051e098429b84650026059c372810107ce3a747b4802d1001040605984650dca00140b3853705060a3c1308f3d1eca07442ff83e31f260d142d081650ae615542a987311e963e4414c91e680270f94232829d000a1f8c08091591f0a02cc14190df0bfe001407281d1053a3bf429b83e322aa0d142d0808f280a418c00988c52982455a232c00502d611941f3915c88cb02cc14180050da6039414e826102ce3abca688fb687cb043c1ae8464809b14ec37283e51f5201347ad446581660254002828304c2157486f915b08ca455a2aec005053a040414880952ec202cc14182610aba3d943bb8f9a8abb001414e81010166025414182610aba46a487a80e50eca2314a6091a28abb0014059833105220254bb0829d02021b9414182610fc20f8c2ae90ee86631684047924d27a6382a059c00505060a44031879b005a1f8c059915f235a3e740b385f481670a4404a87e32ec20014141806301ca)) (q (ReplayFast.packedGroup 6 0x12ec09e86b102e21e8c3d3884110ce1e4c44688ad191a4cf423594990bcd03a680c853d1e76232c40e923d10461e1440c8825241200bc1e080e91f923f5c952923529ae215410780af0b8a59b439b8f1b0432403493a95071a3903a680c853d1e76232c40e923d10322094904834119c6339c0e6817d202e06740fb8ff901d24a2c7eb80150b464a9491a94a710aa29e40ee85c50d661cdc80687b324221964917419d808e406429e852282fb406429e88cb10361d7c40c87b503f61554608941125863fe414c8673000a0b72039c073201608cc06d8eb702fa4064039900b0a7a031c79d970f1fad01ce0399017076e08cc039901700824a2c130859b0ce6191c07590190a760f9c80a83e11152403a0cac5430f8901ce79d8073201a036c75b83990092031c01592a71fae0014a6b8ff90efa07f4ad5407387c20eac80784091e765aa47e4807301b63ada039c0c70056011c0fd950b0efa1dc403940cf819e4a9a0bec38d073e0e4c80b90fd201905de10e938482e700fc22f416594160c344d6415f89761ac409e81b9102620343d4880911825bfc0b99377093a4b1c073899a82b70ef4b894143876e5972051c08502c1020604087230e364a9cb0995b502ee05940ad814302be021cb1382331b7a028c6d2416582b6050cb1381651b7905de0ad8b0082cb056c0fa8323064231346d281fb1615050e0ad8d210466057c040814300824a2c323859a828705940a1845302ca348411980810a86057c38d819d0e521104285815b0d46164c2b08d1682d70e5c22e8a4082cb0f9c0404143810206ac38d819d0e521134221817d0d46142c0a14163868a023c3b0415f8e5202041d581ab08f205f41db83b903ea0c9c1908163291a589c6de8c4d03f650e420c815e82c702041db94c282bf105c11a415d8b4a34ca09cc53927c104a6a20839b042d028e1918321158a5cb447740818146084c09c80811bca3a346c08cc11ade2b646cc4081810204e41098d8102b6057c0fa815d189a058c063812882bb07d4b8e8c4518a6057462340818272028c10992951b0224cc040415d85ca0592040c0811ade33046f28e8d1a0a3664019964c810306740d28179007214e40af803302ba05ac0408de882d707d4191832102d6336c6ce8d7b02ce07e4bbe86cf161505ae17281651b82593466f416583ea0c8c19281f91e9d057e0fa8323064a327464a8c8f19320a6c17281f9160d05760fa83251aa2352466b8d4d0536059c0fc8a76827304e4641871b0e461bdc0fa8323064a0c9c64e8c95198e333464786e505ca2c4209cc0a304262d0c38d87230dee04e40ae815f0d42589c6e0415f800a0b6a0aec03902ba35bc11e8e931bca4934372889b2ba6482468294a91cfe36620aec033064e0c840408d511aea1b940ae82350bba16dc450882106b20e341c893bf1ab505761928321165250c46a6408181b6168c0fa855500660d040e68323064a0c9c19082350bba16d45c58679113617dc1c68391241202049df815c8273084c01980a316861c6c39186f70272057c0b28c4518fa168c0bb88e882cb00cc191832102c635bc11e8e931bca1b94bbe88e902b20c420b1c03303ea076439681af06420bdc2ee845682bf2d0c38d87230dee07d419183211d1a31e46f48d71073e07ec0468b0b02b2108209ccb4303ea031c09c804702be3a340fd8de082bf00cc0fa81291ade3a4c9f88de4825307ec094415d84be3744a548d8a827300cc6228c7918fa14f49ea40a382b6084c09c817d006607d40ec872d035e1c6c1928729064217cca4b8457018e05743518d81082241fc2b08c5d25a636946e08d4d014635ea0aec72d035e07d40ec83210be6115c208859a82b70c94190815a82730c941908c9d1906325409c815b800a0b6209ccc8f05ca07d4191832519320a6c58381f7292e30da089d5e726e1043e0d1814b033d042e30b86a68213099ca4d40e3826231ca070c005254d035679691cf0742471204fc35d083502560b590191e8605b481e400b80560e84005407f82d23cb2026c00d000a46a404f807f012a5b3c8588f9b0e325e1c16c8f1705320a8c0269074812b001404f809521ea47a406a8454812b03848ae90b105ca01fc0ac809f204a03947cd808d0062042c3cb92090fb64fac106407f80fe038404a40d5800a0352070c09f204a457400282692cde43d406ac36d0032119a04ac00522ba027c27c89ac80ff00148ae90b1013e40940e782132a5e035449980391b6646b4b378223283a08bc118833b00fe001c7cd974f09f2010c09c803101c22a8c5468aa9154e025425a86df267a21a4a3f40d5813e40948ae800d2352001478b84f9135a26a4134966f03f643d41b692ab105a41d204fd0b122ba00348d48005250e4a54ace80d5013e54fc87a82e513f24cb438e87130d3e527c8d1409f81aa0014858915d013e43d4b6782e513f1027e00292870a4200f48588213001a46a44218e91050a052483a8299054a027c7cd40d5800a4a1cace8521007a42c48ae8213001a46a413590f510863a44142907505320a947cd953f0292027e0268f1701aa02766d9833b000d01360ac802b28222c343dd400d800a4a9c006804d19f602740c0809f01c3469c8ae91ad0dfa59bc3738aa8813f0014953800d216233ec04e818122ba3e6c109935d1e2e0384026928b0052) (q (ReplayFast.packedGroup 6 0xdd469b42d18a7616dc16882751ba90f2e1b7801f0796185c1f083e71c8e12fc439889f187a357a30bc36f003e185c70484bf10e6227c61e8d568c2f0f2c2d2c3e31bf10f2e00f836f09e248a441d8873097e0f2c7048853084e37fc21f8ced066237321e5c3e709e248a441d8873097e214c2138e5b088634041988dde86eb13c427783748707023c27884ed2d6617321b7c36f1c2a0f84727808f06de385400f84f109da0f2c41d885310e6109c73184431a1e173421d8e8486df0a9c00f853f006639d42d285b71d1e393c1b78e371c220d3463d8e63073a4cfa1b7c01f071e1bac40c88250ade4d1c63d434d89e213b4708856107f231ec1c1839d085e2fa2153c2a7069a3854019862d1c6e39d41c6801f0b4a1bac7478819077a2094317434d803e13bc1d583b7077238dc7478c7b0a6e0d340708dc2854f0e3400f84ef09d60a9c1d583b707721a6430b836f0cfa121442d885f104a21c4a5b84bf0d250dbe27884ef1c6631d4024836f10562184318461789e213bc350882b0d6a185c71946b589de13ac33e94b7090a5aec71146a189de13ac4298861084e121433e8e5e8d3314ec2778e291cde31a41a680e11b691a4e21d8e2c8c6339bc27784eb090d18be2b78c7a854f13c427684eb081a100c1538c068c5b0e3400f853f2d8e00cc1d886eb0c5a207c7478e4b10e612fc1f18e808c5b007c29f96c700661bac2d2881f1cea390c43984bf07c639aa30cc42f1805185e1b7804918e9185606d8c388beb13bc275867d07361214aaa974c8b4b13bc27585a48b9b13b427596b48b8f13b42758c612d9231ba2dbd42b2d7116a61cd8e6a8b4f493ca5b45a587362dfc3754593a0f614322b3c16d0169097e3a996e2803f3a6400f85671ca60f841fc825f081a303c153d53d1805097e00f85671ca60fe412f84f109da13ac5f48beb054e0f8c5f68e890dd237c22b3c25f0ace386c29e96c7199d159e27684eb07ce333c1e48e89107621cc260816d1be1097e00f838d05da3a5412f8c7f074239ea12fc38d2ef2007e71d801f04be3a541ca8e7a84bf38ec00f8ebf0ace31fa00fc59318fe3afc00f4057806615ca00fc59318fe169441280571a8a206474a801f03f2371c07085a6803f164c63f85a500ae35142ad8e950a6a16a400f81cd105e1f34413834309de51f414c8df1199e35dca5485a3294e018c44282e30bee097a2d4c59318fe169441288190b51015e2c98c7f0b4a209440c80570b5350dc2d3ce1b1cf6529466745a5807213c4277836f296e010c74a83bd246d164e27884ef00920dbc415886109d6121c73d45738a7a0d622b7c4f109de01241c9836e8acf0e5c73d45658be606522aec22326250fde420886707ee1c2c24e4523912e156228bcaf9062e3682195c32b045e584c2d4432b845e584c6f992a701ae199ca0b8409044a070c15d832b09c64b24a3a83e9185a53da000c08d011e000227bc4f7064914561198a3904660b0c50c45139b3e56f46464511837a5a02287c88904691436788850d07363c7a286c50d072e0e5478a450d9e1e464227cc8ad25b913cea83804917a5126e953864b09b111ae1c28383003e119ca31413ba7ae15bc432407f9d8201fc757410f82760bba040c081021d1196040897a82170204085409d8102027207dc08101f5117e0408dd888a70204a82442b810257d2211c08110c503fe04080fe8177020405d44198102337220bc08111650f96040870482eb02040ba43278102459a192c0812b7d0c8e04096d6864302042d3431181021a6217bc0812a110b6e0408ce0854702045c240fd810203f214ec0811aa50a6e0408cf28523020434940078102001a147c0810c290476040811c850f020435a42858102185a141c0810a29099e04084f284ab020424d422b810208aa114c08104510826040820881eb020407a41b3810206ca0d6c081035909261e986fe848b50a42179658847b08dc310810701d1031604090730046031210cc26904d603aa10bcb31162e2c4a109d5970af615920fac50908b10786332942883bb0c5c9a141b99a065be20d7c3d3080106ae1f38452834b14cc067419f82d2108a0cec0051d22075a074c005052d033e00293688123247c0488397071e3bf2048d153073a3bfa039c5f32efd00ee048900b007601cc1db901680e700ec80c80912016033c7fc853500e63adc0fe83ab1e76404c806802b11cd01ce01d80910772402a01dd0190122402c0678ff900e603a475b8ebf0106405c01d92a71f92403413083e107ce403c80a819d01d6110498690132022326c7f240e9a032024480580cf1ff203a480b81fd254e09841f083e7201e40540ce80eb0c8e404c34289da833b14d433f88a881d302448059019254e09841f083e7155e403c80a86730c8e03a20bec6730c8e0984074c2f301d502460748eb700e64b9c04841718a7a53ac463409181d23adc75f80e91d6e00e4039901701220e341c893bf2019024680b8f3b00e603a475b80392d26403480c853d00660d6440e923d10461e1440c88251f9215546718ce700a20dcc7eb92090066155429e83410b4648d495293e529ae306c68188550bbe178410881b70cb204ac04840e98492406429e8f3b1196207491e88230f0a20649068825005e338c67380e9201e168404792292a161324a0d83cf084202c42e180cb0e6e) (ReplayFast.packedGroup 6 0x62a0f1c1e30835132e38b87252add130e5ad87df17bd1306ac696da897f1024119822520f9121e0f39418886f32847d083971d5906ae0d58454873b3af421b839d072e4072027c04f0ef652ca155c95f0556267c25c89a288eb3c4c1c78f1c886f3ae41c78eba8507183c3068282885349d43fb941f1121102e34d82e087a315041428596803f007c42c43cb803e561a1e4c01f24bd0ed600f92108757007c8144391803e51ea1c1c01f0f250dfe00f879486ab007c388434d803e22e2153c01f116d064e00f88b48317007c44641538a82047429841018ac22dec0a940838a821584658401f83260f8c0c982a701060d3467e801f07360e3c1ce8d0719e2384461f401f803e0dfc0c584f109da0f2a00fc2a7069a020c08083551a0e343c9568819104a007c678856f1d7e30fa00fc01f054e0d341aa8d070a820dfc0c983f902a6158421b975086ab020c153834d19fa0dfc0c9818b09e213bc1cd835519e20dd41fc8be6869b062c1a68375054e062c1a683c9082610141bf81c90106040438784f109de2b5c5f38bcb072230121a6c18b082610141bf834d0392020c080870f09e213b45f48bcd18120e0c1c8c16702d216a49b2438381060404956881f10e613b427584c11a7a35aa1bfc40d03150d361a68101010600cc27684eb1d0a39d4747840b2db2012a1a6c193010613b42758e851cea102c260886f10e6213440f8429102e398c1c7834d1c6d0d560418539020200cc1c885a706b1064e080819307a25ae49068819106e209c41d887306fe0a9c041803307560d541c6838f073a0e0c67883b5187d0e0e1c186170b8d0f461bf8193054e020c08084ed09d6391c67a8169098221cc40f881729760e3c1ce8e4b1c3e0ed42e3437f9c86064c08096b9107621cc1bf43ab810604042db8539054e3a042e68d0686ff0a9c0808e6b0b9a33f20c9c4d7031713b427583d106fe2fd42788c070e1e062c0c987070812101c1d5437f89da13ac1bf83d1899a020c1a883d107d1102e153840b02010f461e983d08817343c0b48e8487a30a9c04183510c3211421d5cc15133a4f74595437f89e2100c6034375aa6a1c5420542d188e6584423a40838202020c00f844d088e0f84220837f06ea0b421bfc4ed09d6391c67a96b71c7d0dd6b5c883b10a621cc1ba83830852396a1bac3d11a010b466878e4f07063a12041c37f0202020c1d58e0f1c1217cc00f8541071a2b846958dcd1c2a0b44437882506e90eae1d58e1488171c4c12243ab8106382408083ab10e60b446e643ab913e14d40418e091b9a1ba442a8d5681073854080808307c617742788df924521684906889b0be6383c29a85b481070dfc1c6810109e20eac62c83e31bf248a441b882701b6020a1d5c40b0756383a205c38d0b4a0b0469584f1245220dc4138375a0fe0dd42b08df487570e847024083810634ac1ba83af1be90dfe1d58403090e0404153837f0756102c27884ed09d6301c26a8180890f10341d5440b99da103427884eb08062b6c0b484f109d6382427684cd180d0eae27884ef09d60eac5f8840517cd0f26265814b038e05ea1d5c2a706fe33b408083ab081638240b483c88817135c1d582a706fe33b408084eb159e059c6e643ab89da13ac1d584db09a22fd21eec3f907d10eae15384f109da0eac0e3817b02960f2e2028be887570a9c6eb801f09e213b42758bf517d618440a585490f720f721bfc2a7003e13c427684ef09d6151c1e58487096a0f8420583ab17ea2fac5f8861102960f742ea817b06fe50ea1d5c4b51bae007c1d58c430806300a205c3cb1bae13c427684ef038e05ec0a584bf0756102c9ac9477180112fe00f84ed09de2fbc22094a324a9121e153801f088e0f2c0ac81011a0200c41f08e472d72109e91094b2879704041f083e70796109a1e4c4f109d60f24206840315b5109e1f383e11a02343c67a96b9107621cc1e8c2d100750f2e00f844106ba0f240b48e5b1c8e481c21443c989e213ac5648405159d0dbe2a0883c85a313b4275816d0dd2130a080c101190a0a9e94a801e820333241688ca5006a040465e82a70dd2327a025c39b00950b4600f8441196610a4428883907c232b41e88c90854f13b427580350a7a595a080c3e319920b44656401f82023324153801f06de32cc21d8cbd2d620f84656436f803e13b4080836f190a489442888390202332415383e1079232b21b7c10119920a9c00f836f196611246988cbc86df110c153c36f0202329400f853f07960a9c0808cc9197a30e425f886f10e62094906881f07920d4c656838d0106322c1ba8cb9195217d47088cc287970dbc080861486df0a9c0808ca5005e007c29f8101199232f4b2a84be85a3299c1e442a78202007c1f18cc9194a32b41e4883b241a214c40c922d190a109cb5f4101803e0dbc29d83cb00665af492285b7103e21cc25f81011c7e0f8c72d41018796007c1b7853b0b6e0a9c08082d107c610fc67a42d1806614ec922881f10e612fc4308819104a340427784eb1cd617d47408cfb0c2e36e46378681073a1212080c01f06de0f2c019853b248a207c43984bf10c2206441282a7090e007c1b782a707960b44372853b0b6e0402168c0330a76491440f8873097e218440c882505a20f8c243c4ef09d639ac2fa8e810c2e31bc1ce84868c2f0ed406d80831c5a)))) (q (q (ReplayFast.packedGroup 6 0x4ea40758567077a5d843898fc3219e462405291aa8e2707e444a974d1ea64b3c8378bad2099159e117808700ce0ef44ed8c93045e088c28789d70bd25b7cb4c89a904160c1c25e8567051209ec4ab8b0f0e235b345794567852e06ac3c68d3e801f4c8c411878502ce382c0078e868a37146c304823b233a3ec43ad90c28a37074428d856710a63ee47d2890f1f61159e0e887b310320eec02b90b2878f15542a99078877707443d987b110321f3402b94a922bd03ae9a3803901d646b41dd80e123aa454438781f90f12420a075c0db01d63f141e390d1011a462c1de8b43006e159c8e943c7877a475400291512752420c0fc870e81d71c449d49083239a1c4c8d680eb006a0ebc8dd855b0072551402180db25c20e3402581291032454441280cf013a0dcc29083c68e274ea484183bb01c2475436486a522a207e44ed4711877a4752387c6c90e0f1a944ed4705846634220cec005033a0054b9746af8cca56c2132c6af04c91be6ae286a68def0b3c2be892f06721c34b6846f3867a36ca375d76f17fd0b7e46882df001107ce0f98da08dcf2824b078a092c3e2f9236fc0a904410a0e9958283263509b610c826d007509ae36980eb007609ac7f946d38da643a413a80628da709a4bb142a791820a9a366c1c1037e2652364d453196e0022216c1bf08591ae636485aa8103065c04046b58e7a5bd2232c1a108c9042e331810a85d7073417541478342051a357c0f31fc5188e00b86228c1b1d1430646a18a8a4bca0a1c5eb02851a66576896315d24cbc43b8867156e4e2c5724693839e2e2a13bc01904ed196e0168c888c630ca439a462f837e5982316c24b1259114e2a08452828f051cb334437886e332a234c46916e50c960cc81a9064917d6b098da08bdb27644ed857b139d16a6b2096768ae717d44fe426784ce55121e5c6210e6e15c41e586510d3d14de7099290825314e409445298cb64cba248d61d13950f565bb850511ba21dc5ba8b79153a219c3fe41538bda054a1d6c6630b12554a02cc6650d1e01640134101875a04021cfc5f328190be62a282850b290bbea218008855f1cec46d96fc84731acc11c830505dd0ab6b8b80712e350a6668882b484e3106c1ea8400849f093c07441f38a522be20bcc76728bd05de357918881e709c413780ea801300247798ebf2286002477983af1ef605dc893913501e505de00488051de503ce29e80330ae642640bc881c814b00cc720404f80662eb2004d1431ef600ac004914100ce02940799099223216a489340098012449c7bd83e707c205dc015913f22724514226844102fa013c89e4009a28614d40178009103a3dec84c8179a3ea44620bbc53700560f9c1f0913f2272450c371921711421e0c6df911881e7029477987630be60edc1f0859b0b2e3dec1f391390abe00ac89f91430b4207cc8a2967d0d4651ac37196970eaa2ff4b168bc8814b0a648a180a502ee17748a091450a6e03cc77983e122723dec015924711421e0ca59911907ce05b489f40a581e63dec77983e12272023c015844d088e05f489f8169014a1dec90691432d5e12440bc4177a28645048a285370d4a03cc0bb8f7b1de60f8489c808f00560e342d083e7227e237c37188a123fe1e0c1f580a1083601c424d8b3485333bcc07981771ef600ac1c6876307ce0f8489f9139228616842f9859b0b2e198c0f9914528d614ec371841b07d647fa0f9c08f089a05f40b480a50ef648346138179888244f2079c38d1de6449c6c780f282ef3dec0638ef300560f9c1f09143227e44e4a8585a10ef61e1490688a3184e237c89e8441228903ce3b18393073e44c4ae0914080bf486c0bb856300be07cc07982ad052e05e20bbc05f2686017c0bb854100be0a6434b8d4a85330abc2b18153062238840e9817881e7017c9c2822705820edc94a921b00be4e14113854525e659f42b181f3055e0b041c6946b0ce64a6436680f3007a009c71082ad05320be40cc83e311ae503c4dd914b22521ef486b42498492106a17cc26102f3017c9c2821d0ac607cc15682af243606640d085710a8a4d7494c92a705f205f411182271a960b041158179071a02148888ee91b463dc488f90910c33007c69e44c584c20b721bac4c506e9185e94e828481472be40514615a74a27bc3ef8a688c23297c23e8a6c8c1b1d0439d8c248beb5a9c4e34517a6ae141a12ec25d0a2d1756018802d1d45171e002928a829f1e0c3cf8169029d0c8e19181f288e711dc23981352a3116de50a8a1b0cbe2972237c1bf08dd16d605780d1269a4f2a027c0e7009d0e6e018804f82d2013a0bec17d07360f9c7fd439b9e7200cc1cd8eb51d7e171a1cdc03306a2019c2db839b200a15142f985970ac23ff41c985b4873700cc1cd45c7a00a0e6e1cd85b482fb05f47fd90070a7a3ce401985c68b9b17841a6c7d9069905f6803817d200a14d479c88051d6a00ac2e3cf3920063fe412986e92efa3f520bed003076e0f8455792a702fa3ffa1cdc39b200116de1c68ffb2d4616d68038ff91e723f542d4c53d1c810a860ed85590e1a0a822b4c6910622054a1c5c5ff04da588a13ed23b071615a413e45a7aa6227722d2d66913ad06ce37886f3036515be32b83b48a7f2fcc95344f19e4a0e6c79544ef950e2a149ad8a7e89db0ec42cd44eb837e06dc4de44db88c6) (ReplayFast.packedGroup 6 0x5c42b88447080609bc1348b6b21aa436c8428d3d1ec109be503893f2a9a2ebc4574171871a03f4004857120b24244869911f222a024c137911b088e10f48889117006a205c33c94cb02e22064108920d24de0f32137c541045712d4258421f81fa150410f822b0962446a115c0fd0012111c88880352e15087e5598aa483e72bf4097891b137e29c432e8a28825f5cd4aac40a395ea5562043c54100be024411a80870822165c2b0869701b64b3407e812f03e6185ca0b864708821adc05141f38d2203f4a36412f80be08d42a080870822165c34b83d1025e0fa437884cd0c2d04be34b808700be08d42a084110b2e0f4420483e3252a04bc32195571bd904be34b94f30c2d021e02f823501b60244348869701fa15040978acb0b2e0f4492985610d561b043238af9010e4a9c58f4087882a00240f9807d2dba06840cc8445087a4c945be8441010d07ce31083bb24324a5498b891116fa240a097c0911afa4a3c996864723b9024607e869100be02442c595b70c2656bc32384950d2203f434b95fb0d221a5c07e86dd067e065c9de40918c8e1d7434880fd0a822b8415b812f0332165c2b096f7268e1a5c1e8805f065a15c435b922b05c61b0419f8235252a0dac98b84b5282a579c0f980910c2a28ba0f9cb7d16c60e7458f8ae304de05945a3408781222444a74911a80bf1a4407e8541010e07cc02f8ae1124e0ada0f9d2c1043a511a02fc0870b1607cc07e821f062e017c71081d3254d087e2a086132b5e4b0435c828b1249017e07e82230b1607cc2a086910456020434b862105660c5c91d821d00be0b6c0978e21174e1b0c0e9803d25ea0dac04284b5081a4a049d28a3d136628d499a89fa83e71a4434b80fd0a8215a4188821d2ebd034e0cd977a810f083c34b80fd0a824a541128223010e591c570859707a2503422b85610346066c0d4947908f60a4c17a81f30d2e03f410f845301a6129430b429385161b1210fc0092d12094c97140d38c2e26c4247911524024242043c225010e088c94a820f0d221a5c07e8541071a162c115829301a6068c0d49479043e13d42b482b902fa04ac01689b1222a447c8488171076e444215cc0fd03e7191c0f942938a824d0c00a86f481a703f40694087810e4ea4a45803925c2408c31c422b8c6a4b04115428d8f0e1e3c93a88b111165b6c5c442558d0e2334a404153800a0b8207ec00508161a6c07e931b0d36537498c815281fb5d041ae82550d361504270874f0b624f5c3e38e1310ca396414685610ac60b7415c9277033206a407e8c290507100c6f6425584aa0a4c34d84e505050956149840b05261a6c2a083e50b2a1a6c0a9825529b90f960e282930d360b749e393db08ce0f92149c293280d0a9e2e182a6889702c4219c5c324da4df21f7c0b108650f2620483de84ab4f5c12a436f8b8a0a9e39e85e68257312c31083ef1dd63a840198009079212d41f18ef91dde023c2d0812b071a0ec402b88e90cf23bb440c88230e6e4834426878524525abc1f686b1089610f40be8ef11c161174ac292af0c020a9a095c3c91df20fbc750836f02550f2677c800907de3bac77a8ea10066150429e835b07d220642f983c9241220941c683b108063bb426492f31d8a5cdc7788445033e05f2264c58b0d2e15a49358b6f1da50fbe1f383e11dea3bbc226817d1d420e6c2208ef086df0dbc58f43c98a820f841f183c9163e15846c78596879317cc77c8eeb00ae2064412854115c23b147458acb281a165c114856100123bb4b9b922f18ee3bc422d83eb088a129c1ef802306d504ae1f18eef0be615045708ec5039a3bac02b8819241a023cb5792290b42207491e88230f0a209429e80330682312c7458acb0b2e08a42a685610d561ecc77684212a161324a0d83ef07da0144917813d036e1cdc3ac812b0cb20f221cdc0e70735146e97786a289ef12f437786ed23ae189434943c78e021c2c2f343bb8c22292a09cc55502710b9e19d81ca82a717c40a941dd8afe5aaa0d2c7550df105de4d996ef1351034e0698220800f068c0cd800681d702c42e1846e81a7174c6a785d72cbd0296184886c80bf017c0ee4081802a00740f3939a80b31fec06840538b861d0ca11404f807208bc9d483af25c2551402a8053009e033c0708005013a0cec290805900c6034c09884f704b62ec4a8e4059875e08bc043804f01c200e42e380cf0a420cec379809d034a0014aa2805325c2495c9d48223014a020416e8059080603ac01b845e81d70fa4254844e810308dc1c692e101d633ac93b95370ca21c743929601265a02040bb83c70ace0b9c2d182e522fe457cad0834104760eea173c31b21524324173952d2bd6319c2e285cd253502061c680eb0cd6020486490cf287257ac2be8a2a8103168c95e87cb1042015c8d2915f232a41dcad087a50686156c04040a5846e0cec379822f013a06941c69545044603ac7dc8f531f3a3e3c7af8fc30682168c1e380a505ba49dca9b871d0e4a5804996866b2b421e94040c0810a3519ae97085678a1600dca8e40a59ebe3e3c17286f32b2a4f24bb98645141a272c0ed89e2809f08bc043804f077a1a92027c22f010e0ee401c822f25c2495c1d793a901d6013c052927727564e6c38a866b185654fca5e404fa26e44bc0048f832242427ca52853d009d02961178087071a)) (q (ReplayFast.packedGroup 6 0x10242088351082a2d444e6954f163a2c8c59283670745028600582bb07c2104411980a1045e150cbbf8041254e4a0c03b832b082a4b4c28a85a528625894458887f284a4bec4d940a18016028415d853e8143102420880db00163b3cb54832b0812104420a8233045e2aac6e48e652bce2344af0935a801703841198411001619cc050859b229a16042be812a814308bc0058673082210541199651151208cc208800b0ce6166c8e4400b81c2036c77c8f8100560f8489d808f001645441f380c701424a9c3c08261027e2bc2005c3e701b6031c22680e11df23e048a4817d02d2020c8a6800b001109a62e185c516a909068e783992371087e2bd857f13b507ce077859c828316842a983430a6a1ecc0248343241a1d6428c81412d5d016e2b6805a82e302349fc92a482c34d9ca10932e82b703443c391ef24ea21f433a8c0c825f277418589c6825708cc5234115a87e28f2067c43d08ed02ce3a4851a8147017c05980a3046250343aa85450229028e05980cf0eaa017c09580e90b1e028c6a796e308aa0a3ca4194bc819f017c067812f113234fa097c05f0256028c22a40cf81661d5419f81971afa0bea059c22f025e100c2e38019025e163c067800d0256056c05182d505ae088cb8f805f0b22116425a84b3071a0aec2b881612b5e096c2cf832102e20ec40a3853d06b2206440e923d03e600ec474821f1e1a3e3c031916b22e6023c0e880e50165087e136862521c20bac82841f3843249340314147aeb208640a34171843e05c44ec8aff175e1034581417184821efc3e09275115607cc0b88a0a83e72cfc5c081f31b6d090610089f703b6277a10fc97f12ce25f44b9896f12f205c40ed87cf1b6d07ce59f81db16c905c639b91fb24ce170c59d41618a561d542ed829c82b700a42e3412f85ae0b54095805f01462a5c095805f01461d54118812e828f018c13a8fe6825f116422a940d0a8a171c83f964700320a1420b83270942068417a9745253904ae02f87550a8a33ec296833f2a7e06640cd85f325b6088c94392cd2cfa353c08a940d0b56056c1ed8122814703843aa85430462028c08a83b7281904164d689b3057a26ba02fd29500bd020e208812a80bf04ac0518ebf00be17cc041854125e603f4310812f2c8a036454d8171087a114c98c95cb03a60c4c0828235028e26c40b04147828e54420b8c253030226fc4d989c1135210443a2815d0ded04be051805f1b42028c14581f28147150402f85f325e603f454d82830146572cb6940a3814608bc02f85f31536166c1db854105064c6c0b88403043e03f4444822325e615c4a1c952d18ce57ac2e280af051a4a54ae5940704f60a4c09781bb099a03441f482530782082c0fb966d165e293a10fc05f0be6020c2a081d3122905c600b80fd0506222402f85f3263608bc2a085950abe166c1db82230ae2100cb0983d90146572c120827b02e22764a1c893b15ea116c2398a812a9a275a0b8c54100be17cc2cd85952636584c2018171025e57ac69c91ed078226fc5388a6919fe27c20b8c05f0a8217cc2ca8c671a7247b41e08941127a13a44a4412f80be15042f985950c2e1ccc98d96130b36100c1db857102e20fa41e089bb043e27bc57e812e843f1714057954d0866293a0b8c4b5087a2594a9685c524ce55344538a6d0b6e0e4451340a380be0a0c2f9931b2c26166c20180fd00122224111822f1d7e150402f85f325e615c494a817104d206ec7a0821f096a276405189d68507017c2a085f30b2a157c2cd83b703622a6c81080fd0e9e114c72c828525aa066469c8283004610e48ef428380be17cc2cd83b705050a4ea1e817083e717cc02f80fd0a820904468417183e626f2095c05f155d024600e80172a89017e2f9805e810f1cec19b8811115a1f7c8fd85c313d1017e07e857100be0244043822f111204ac0b889d7142e38044a78a6913de0afc2e28a050ab2190c93a8a6d114e1cdc93341718256021c02f822f012215c40b882930566286415f8647140d0ace2b8805f010e08bc0b88293012204ac1598941057e191c49f42b38ae2017c043822f02e20a4c048812b04de278415f864713bd0a4e4ec89c5127609be2e280af08dd09a694a92f082e304ac07e805f010e14b41178091259a15c40b881f3043e2764115c9c5194624ea10fc1f7252a3f2a0f9c939098e26fa0b8c0fd0d2e07cc234805f0122021c07e822f111204ac0b881f3043e1a5c19f819b259a1504565859716a21584200864707c241c4b0c421f8d2e0bdcad7841a83e71a5c04380fd067e066c0cb81b51112017c296822f0d2215042b88525281a0c449de821f28da08ac097891d03e5087e2e895da82e31a5c04380fd067e066434885411a72481423c412b8c8e03f40048697010e0cfc0cc888900be14b41178091259a1a442a08171268e165c09585611a7215cc971946d01fa00242a08acb268e0eec18792950d8a094c21e816082e303f40b8929502f905c634b869101fa021c2c584690622190419f8197111214b42a0822b00be024496680fd010e08bc29688890d2e0cfc0cb858b0c8211a42cf869106224ef4a578673071a087c0b8826f21ae452484d826905ca0f0c5b68b3919a625d2137c05f01224b3407e8087045e14b44448697067e065c2c5864108d2167c3488311277a52bc339838d043e) (q (ReplayFast.packedGroup 6 0x496208822f00fe051417081250d3a0b6411280dd01ae12fc09580ff1c710496117807f028a036c15d800b08b212d40928087082a10440b591e9262e01ecaf191e311ba57620b5c411045e01fc0a282d901b60aec0058459024a10741128087082a102426684e31c7a1434abd8a2e828b0494112822f00fe10540a286a51b42104400486a505de310419681832bb905160058459096a049420e8087045e01fc20a823302d6060c57c8145085e10442cd96e30e66138caf395dd07a905ae112832d028b1044095c00b01ae0374119872f08bd049600584548227149c2b1955c810f01fc04395ed2a71021eb4c864900fe08bcaf68da10226002403f822f2bda3684273841508221384043411380fe4a1a05fc41508220bba03fd28300fe02fc11789cc817f01fc4ee807f2c2602fc18689a8817f01fc0899613271e26a203fc2250226584c20a8233024a1d0c05f807f045e579c095863111ba204445697190dee5c0c35a86e313e904ae3a184152bce051420a95e7046610442048d8d1366085c25e826926e101fe05f81250226584c20a822f2bce2344095816b157e104420486cb1b1a26cc71589b1097a01fa0b5d6130226049405f822f02561054af38743028b141443e88ad13ca1ad451d412b859e30c4b8c93a4817f044cb09816b017e27d49d789aa817f05140b581250b8a584c20a822f2bce044c2088409017e55649d2857f2af2292a05fc2c3057612d44dd812b0c164dcc36583c125f650c405f8a12825704ac3ee416b828a584c20a822f2bce0494089816b147a104420489b3097a17143a185052ab221dc0fc857f24ea36dc5de416b845e27920a2c4112c2608bc08981250c8e05140b58743082a579c282887d115a21dc93a88dd032a2e445a48dfb08122ef20cad34513c905ae20a95e7001605ac25e84b7136658b420492e3152254f443a857f159905ae20a95e7147a07045254145ac26105411795e7024a044c169814502d6065451e81c183ba27d20cacbc9122258b4a0083ba82d7584c20a822f2bce12f42048a91136604ac43a4145822604943a19613082a08bcaf385051106205443e88ad2c6227949a2807a824b044c119822f2c26049451c82332e764e92092c233266226fa089c22f082a28dc20a8a6d0226584c20a95e70016036c0928a85061a051446788131092089457b87df0ae210442048b1d1646399c2864145882a169415d9613024a2a1418681130016036c2088409163a41ec5918c490ae21432095c57117e504960899613082a26f49c184110812204452284f9149d044e119841514d10416266937281ab50c4180849081430b940f94095891e598c54184b9151501fe2bf826926e2130a03dca4b136a098c517400b81c208bc208841500fe0024204807b0b06486483d95e12bbe0eec39d836106c6002c1f383e101b608cc0638095149e29a45228a590b5a0d9c7ba9133212a3bb4b9e8077044a00ac62a86e90dae08dc0ec89ef066610a440540958822105403f8009081201ec2c1921920f65784aef83bb0e760c640058233044a237492e86d71026202c4088849115a02545238a3f1482279c5a784db27310256119847d149a296c96e8b5080f7035403d8409082210545278a45012a29ac050822513dd028620a823314d2083c05b8e072d05025620a807b046629a43a28409149e170c2088a45142e0c6403f800b2bbe02845368a5906ce197c11289ef2732212c423881506aa1b649e8407b81aa01ecaef86cf0e8e01fc004800b07c2104420a94430e0a0d8c1b0928304ee139c62081250b760c2419a817d25ca204425c8169115a3ddc7aa9201240614d4a24407b81aa01fc00484090822105403d80a10e0a025451f8a49122e273a04ac411082a1c140e083e7090629cc48085bb03865854ad382250dce27cc10f87de80f701fc00480d50e8e070400583e70812104420a8233077602540e196152b4e089419792e50dae01ec23e89eb14b607744e9407b8466291c5088a4113fa28845a7807a81430f8411980a081ab01fc00483e1082210541198d8d243202861b191ed2e7e39e422081950d49025600482ef25c6577c48083ba810f094c2dd407f80fe08bc46883e715f259c4a188233082a1694a6a841125a60894204835117e615c414196152bce025490c8b5116c6021c28a40958a0e21ec43e8831115a0e8c0508c7080ff0f8403f809504661044bbf804129090286119955f2892571c4f440958a7e01fe11784110466166c2088415081241ecaf0800b07ce0f8406d8233018e2aac6e48e2b1b42087c21b8f27236646f4015969b07da5854089400b8812104420a80db018e002c15d80a104da01fc04a822f2bce234483d95e1236a47247948fb71ea200ac52284f326b604aa04ac00b057609b4050870f07ce11340c0407f84da002c15d83e70d4a08bc226807f19d205146eb8c4f0576191c31b825c80ff104400582bb04da1a9422680db08120f9c117807f012a4ac41f084150c8e110406a84ab20f649dc4dd91b91e5a05ac8e040d58882458c25589bb01a901fe15d94db25621f243a48d41174a3394143916300fe041204ac3e7030208bc0508409082a08ccaf384ef07ce025203fcfa300fe09040b4957c84db15c4117826d05071044119859b032a0f841b1973e84db028411989d90bc622c443f88ab1062) (ReplayFast.packedGroup 6 0xcc06d805711d210843e888190ff248249ef94a6821b14d4953826100870f8402140e786824b4402b4043a54e152c02083e71d463c0476a8f0701ce083c02182f31e19010e78083451d463b5494a828b00763a7477082990baa03940f680430371039e2d192a524021f2c904889b0b72237c25d8f0d17664a5401d40dd9daa076400f80011e1614d406e92a71d460234073823107c23c04923889b07ce104c904920d1e0e584c95296af24524a0c24785cb164e14bc15540e79e16037400f80e707c23c02073cea31e1614d476a92471136482490692a52452083c1f5850f013d037676a8ea30b46007c77e8539006648d433c889b071a03743f3920d1e025434b5440db8a6a15fc2ef8057001615643db40d7889a578a067d4df03d9032e1648d9680c301841188a2e80c301842098a4480c3018406585f32865032e065962d11ba12d403084fb0652510c20380da81970ca415d8e2b0be61d2a030c0010e8e292c27d832900c238ac46e962d096e510c203940117d226641568e8280c30ca43a8866700c20aeca7485f32925018652588dd096e290c33380e705a61d1c52588dd096a1d4408684fb0bba101c0659397147e035cad695c30d3e033cb2f89e70b9e07a4483925300c211aa086ca4b02134ebc4da40e78ea21a9c0c3858d0b1217ac361822881b7160cb3982e081af3a0c46e8901055a02ec4da40cfa4ba204c51f884927960f049c083e911c611049e440cb948e08cc4a3409980be1b82047c6bf099e1f1a03ac2fb05ea0a2c632406b8c0218140c5404782821dea00fc08f2302007c88e8001000a011c4999189006e01d2023c06b2bc63e2c784806b22b6461c6f180470c32429a023cf8b008e02348534047807601ac8ad8f8b230e02648358047011e4604019853d08424b140db9295087e462406d91748133007c88e808f230e3e2c035915b0a7a0d040ce90e903a2429c04685a301323c240678107252a46242ff917b2bc64a1447c8d430016108440c875b0db637dc06582c528aa179a067c0991e123e2c853806b22b6461c6f1803b2bc6186204cc01f223a0014a45954700ea4622047c06b22b6461c7c580d7011e00ec00f95752239023e8c38f8b00d6456c25a8669013101ae00f80e12239007e7c5806b22b6461c067803b006a0d6c411808f1e12578c3c28de3214e007c9f2408f819e00ec04782730ca64622047c08f019e00ec8bd806b22b600d48c3835b10461e84530917502220394874861d01be0aec8c48c93297a042422d95e32d85023e067803b230e01ac8ad803506b6208c3d08a6122ea5c9c21e866880d7033c01d88051e1200b4000835d230e3e2c1f383e1280e46043349171136a23d447b89390b4201ac04791750882462437e86e31385023e04780e727ee309a06ec38d16121f9a067d2952312461c15d80cf22b61124953918107c2098464982f322e1033e067918701ba3e2c853808d252a462478481071b364604086843f22e9043601593fd019601a406d40dd8576049206dd2ad103a48f440c810d214e023461e8d3d0eb6215413f8d1a819f20148ad92952312033c06d40758212447401d880522b600e403a800522ea0d5c06e80e3034e43a2084c03b100a456c916882304e6033c8c08f8b02d25c9a067c0cf025600ea067c80522b63e2c019810d0212033c87441098576188464994b1021104ae8c3880522b648b440e923d103e21844118785103248349a890e900ea45d47c58033057618841f191710b42023ca2294b328360f3c368848f03be54ec8bd8c9308b6122203ac10d00ea3c2440293ee821b14ec8c34075825601d204ccd3d214d01d6073915b166e4474002922d10322134a67845b10461de43d0802d00ce0d1c3108e97021a1b4c0ce906b039a011c3ac809900ea0e343f38ad31f16023c1fc9170813302647c5412b8c42038488e8c931b9d049694a80c681b7036c8c040dd900a0c5206dd295230e3e2c06bd52b214d033e7c5844922b6210c8c382e30eb6429a063cc930e0d02fe39e83b48177052c0f08087a82606649d14083a0ba560a03fd65d2b29008e011801711a901ee32b8192801700cc49140018016000494a9406801702fc03f822f010e01ec042815502a2068400080830016036c2a481d725560054951841116fa14341c48409070e0e1429280cf07920fa203dc0010106021c117807f0016105406d80c72bc601ec09280ba80f7002c000808301b6578c043822f00fe1054b6583bf00f502fe0008083010e08bc03f800b082a036c05f96cb077e143403dd4e900f502fe06e80d7035a00040418087045e01fc00580db018e152405f812b010a578c0928411139d04ae17a82fb0a9e0a9495841259b5e389cba993fd011a5dc205fc0dd01ae00040418087045e01fc00580db018e0b6412c8af905ea0214af1911f17ae41647749111223a07ecae740bb88221612000c0bf045e01fc00082d92d9649dc11280dd08ca035c09280f500164a2401e92b30a4202eca0b9728817f08bc03f800105c20b6433380dd01ae049407a928925661484b92842a800301fc117812b028a037406b812501ea0894005841501b6031c00486a5017e57cc0b584112ca224d474f928725664ff428f941701160f24000416b9df24534b1d870e817f04ac352807f045e02fc0a2c2bb0d4a3682095c07f2532))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc411f88de87930f8477743c3888e3bd21d5c033089a3baa019cef906a23b4c7508eeb006614f4956881d23ea010a160c5f305810e8e29a8805008615c421d8449088e445c0be912119265bc432d439d8cfa4a14aaa848c869f17442d542a18f161e1c3f79275054101e62d1808d005601e41a7876f0ee648243d991f51a76564a1ccc57d003d0e4e1e0843282c305841c5c3c12415026615d84e1013236821c4c6410e92550a1bfc70d10e90dce12f83e10dfd0d5e038825c86931d9c282431d8d521912168c5a90bd9057e0de8a2e829f0c340af40318062053a138ccab2da502e605c8270854f073403889dc80f71014153875300f628ea153d255054e28f439b815d025228c42068a2f0e422732153c07b2bda28ea03dca3100f61034517857b146204a41b28c8d1082229c153407ba4ee283c18e84d7081a28bc168841d0b8604a40588375146a0d240ae89b3027a01ec285819900fa11e451d86510af61cf4190934f076a112c45386b109260fdc51e83970726126c8cf407b86ea28d4399874d0ea628f451d86b100f61ff21a4d277141e0c742068a2f0b860dd451a84df28d2495451e8a3b0e661ac42bd856e80f7170c094886b1012211c646836524ee283c18e807a845708ac4eb41e983d208d21a3c34928bd0d1665796e719f10cdeb0d90ff23a21a048e140f981f253ba199c157094616ca195c60f19750ca618f80af06fd0c862e19632862f087411a413b8b6204ea000c0012e11056e000815a862b00041f7422b800208aa003c001000d0b9e00082e68627000436642f780021a62179c001130d09c6000827085d70004acc42e58002143a0f1c00103c50926000824885570004155409f8002027a062c00101890576000815c85a7000422b409d8002027215ec00127e50ae6000944a856f00046b64037800200da159c0012ead0a960009450853b00043cc41bb800206ea149c00115f90a3e000964e851b00044bb428780024b82142c00118cd0a0e000888e84ff0004a804277800259d2139c0012c0509b6000960484d300046974235800208d212fc0010835072e00081ca84bb00044a84259800223b2126c00111d5090600088f2846f00044784233800224fa117c001130908a60008980844b00044b442118002250a0f9c00112e10776000894883a300044c541cd800225520e1c001134107060008988837300044a341a78002264a0cac0011275064e000893c830f00044ac41838002253a0b5c001129505a6000894082ab00044a941518002269a0a2c00112b905060008938827300044b1412b80022692094c00112890496000898c822300044ca410d8002265a077c0011299039e000898e81bb38e4a214095812a2cb45418b2a81b7007c0fe804281a72a6c979931e816726a49f691a08133190405940598132097a028cbfd17860abc5fa40439e16010c77e8ea300a2007c29a80591e0e0f8478085a101a6036c78686e30b72226c221920d184e3c0a06dc0431dfa1134069c03b0baa016474e80431dfa0f8478085a11d463c1ca59877b0f0a48344518c2711be3c0c2208f0c80b3039c021cea31e164ab440e923d00a2007c29c8043246a3b52021c35100a2578c02c80dd1e1a034c01d80db1d463c2c0198051003e0e2c770819d1d8e04e40218ed481bb034c01d8ea31e164ab440e923d10361d7c06d803300a2007c29c86211e0a3b543ad95f71a7a21542ef80430bc205a41d5855128e5034e06e854901a5037678680dd1e0603e475180591e16001476a8d3d02b24aca06ecea300b23c2c956881b0ebe01441a895e301a61474782881f114a206490480db00660d0400f85fd0c522434763819d1dc23b5407785a307e2340a06dcea31e1600cc028801f0a724ab440e923d1e0a19f434186771e1a1524069803b1daa1d6cafb8d3d10aa177c0b483aa81a74a2402ccee91d4600cc028801f0a723c14342804b0252206440d8ec724121d7c02c85871dfe3c6c76a8b6f1e1501667518051003e037476a80431e1501462f980510146000402c82c12c8e5c24069845680b301443398059253200ec9538efd071a0ec402f8f0d07163b84060c1310e05014602c8ea3254e3bf494580192532151427692f30b3616540d88eff1d8e0e342a68f0500a23c2ca528819104a0dcc22d805f297901662b88c5104c2001477480590bba3c1402f8f0d1d463c2c76a86810b4603042768aaf1dfe0e341db8efd0066529407688e9103217e42fd873724120ed42e292a48183036c76a80051dd2017c7858ea30a8a01642ee93611e1a074c78280010146533411a845728965c2410780c1049a4a94a8c94310f963bfc37188211e0e5294073c3e71df9036e76a8f0b1d463c1402c85dd0a8a000457086a1076e0ec40518efd1dfe125c11a4059800a3ba402f8f0b1d463c341308f050d023b542d18d691dfa0f9c5008f06808714d42d181cf0afe15d42be805901ce3bf429a857101c24a9c77482610086394202cc5e10bbe15fc29a85a318a201642ff86090c06181c7868f030316234c94a803b0baa039406d810d08823bf2086c8e92e861bb206dc26104764a9c3ad8efc80b33b842bf8535011a168c06d80e1033a3bf4763803300ae23a4210800b10321ab40db9209254a529c1088059021d036e2be857f0a6a15c404685a31dd207e4728810d1dfa) (ReplayFast.packedGroup 6 0x8493b94bd006e0fa422784a901c602740994021a6d2148428f853300724a2c143809100ce0b7412d85e9001202341ef803709c61334132817d14120e8421c867d0afa013c01043df80120fa409f844f07be10bc6d544399efe003c00f441b9496106c2c0843888bf083c11a445d91de010a22bc0a30d4d0ca61f4807987a6097a022c7431ce621f445691ef10ee1fdc93a8883027a12e40df85c5015e0ca4448929b2d225b349d9947f2a9a01142aa853500f1114e9b283cb10150d5e10f843a8017002c1ab431780160c5a0f4c00b03d10dce005837281a7002c06944478016291a000c00b000101fe005807e82b7002c0ad443b8016276221cc00b0dd50bde00582f685e7002c179404f8016013a168c00b05a102e600580b885f3002c17c443780161832172c00b05c910ae005851683c7002c0f142498016092204fc00b013d10a600586a0818b002c062441b801619ea169c00b05a50af600582bc8563002c15842b980160ae210bc00b042d0ffe00583fe882b002c3184413801655fa208c00b0e5d103e00595cc8817002c55541b1801606c2204c00b1535101e00594d487f3002cb2343f7801659121f8c00b2bd50fbe0058bdc846b002c11a425f8016097a12ec00b04b90fb60058aa687cb002c51443d580162d2a1e8c00b13e10f3e0058bce879b002c52843c9801629ba1e1c00b15cd0eb60058a68834f002c0d343ab80162b0a1d0c00b140d0e160058a5a86db002c50c435b801626fa177c00b17b10b7e0058b5c8257002c09542998016298a13fc00b183109f6005891c84c7002c60f4257801628e2121c00b15d908fe0058a708463002c5f14227801630820f5c00b184904ee3a7813a8203040412141d78016028c11a40958b46025209bc64b2911042e35d8d84812b14f4920835a8107072c1044077800a1a92030c3f90531002e207800a80a30984327400b8be64d1c0859613250608c403b835100c2089c005841311a20b7c04685bb1b1a0474131805080ef4d1c1138d8e80c30184113800b0826020c1774061847e0184b09810a80c34d1c03b800b00c208c471583e70a19020e09b867108f2089c0414061a68e104c12b8061012a002c1188e2b03ae01de113960880c3095c2038061044e41ec286822707c2152c020937300ee07ac1188b0b0882031a12bc41304ae26ec030827d07c24dccbc780da84fb089c203859284af3b2c82e800b0462075c7154051844e014211fd2830215089e002810a823b0474b2883d0823b01c41988183278a04a2085c10b268e4a9c6c7410b8462002c1704021812a095a005c23100164d1c0108d8f2c264a9a028ca4b28620a9c0194021a68e17cc070800505b2018428685f30016001416c840715a61d44b4e9637280d002e08593471b1e17cc2f7800b044e19043109347047e042c08e8407052200141b686ab04fe005401484cd087a008428695a30709008620995e70bba01845258b7d00a24c4c010801f1ba657dc713400b8be6472c2f986a5000a1d4434f866102164d1c2038dad0a1a0aeca9493c92ec208fc08e8673082617745be822729e2007c7228dd304fa3d2462f8bf70016026c70b423fa68e17cc25a8387021617bc203823f1b5a363c148827f87d209fc25391de84ff0fa452b801706d908fe2f9810b0a1a018425a83e90826244411383d7047e191cb2f9313075908fe2f9822714960184085811d0ea2177435293c91c8a00145be956b1b5e010c00f8d431ba5075e11f95d4821703842f985ef07c21d44085411d8be617bc3a881d707c209fc085c6a5256204742a3810b1ced09fe13f81d70be617bc203875108260aec1d082d907a24f245a8811d08821f946d343878c82221a13fc413079a09fc1e741d78be6104c0eb83c908260eac13fc2bb07a1075e9a38d8f03ae17cc28683c283af17bc3a8840708265aa49a38d8f05b22b4c6b2822707aa0e1c28e928703ae09fc07f940703950f5620385f30ea24d1c6c78ad3002a0db4b4e43d1939a58b44eb43cf8be62fca1e6c5f308260f269318b50836734440d943c380c20b621d9c0711e4d09f655d8d2d159d08fe13e823f236d0eae9a38d8e8743523c170439b826655121cbc1cb04cd02b605680d0872b025419b433180e2055212bc2572eb90b8e409880b109249d49cc922f1b6d09f61d083951e3908fe7958397238504c613e91e681e3098461a408d80664d1c206823f225a00241d980392222424c046950f291244bcb4c92df0dca43540988daa811b08fc0198f732222023414393a9268e103c01c928303aa584c0788235057226c46ac92c081e307549418033268e0ef45f9823f2126444414380912752416c201840d225a00241d9912322560e3401c822305c603c422d92770d1e48bc38a871d0e4a20bc19f85ab0f9a065c1f194a905f612bc86a40f1847e36aca1c82852a5a1ba4372857d2d9a03c422e8c1285c74c1c1068dab28720a14a9686e90afa5b340ed8b9a841b3364347408d9ee64d1c1de912b225a14d488890930b46023491a889b114248243c1820d2952382c17190d5108605f211fc80500673be4750823f02fa00cc77583ab1dde0cc477d83c91de20e6c1e143c980663bac19884411df50cc61d58eef047e05f41988042875700cc1f08eea847f00cc77583c900663bac2248ef51d4216841d58efb0886)) (q (ReplayFast.packedGroup 6 0x3940b2967b0399059607780e5018e09740a481830e861ac425b816d08061f5c0ee8165044636ec0c981951bf605a20b2c1490306584c04c97050251039607281652df603ba0b2c14909ce07340c180c704ba1d0c35884b702ca23640b6c4e324160f049da41658292060c27381cd096e1ac4b09809902aa138c07281c50c4e0974957830525920842072d6130132055427381cd0c4e05240c1812904da1a24aa4816b01de021e0a584d1010e4eea063c149030609740dc816d01ca07343e4967b02aa120cb3c86212a26031a072c17b029206e40c196130132097445588c901ca055431384830d160b340ca40e59162212443f8165031205b40e28149037209740c18743030a13fc25a84b701de052c05d816b26c607741e980e4830b05b40b28185029206e40c184fd08fa05ac45387f711622024b09809909c602ec077933d083a489c0b48239278e08420b2c1490372060c0c3848308fa05540b5817b116221fca308164830f05240c1975510fa22b40bdc16d037205240c1825d044606549a2819282db052409482b302f605b40e6417b837205240c1825d0f9259ec109815482db05240dc81832c260264185886d2c564e940aa847d096e05ac0b2c0bb01dd05263ab8021039a584c04c825d02520c2ca34815504da4f4440888ad081a06e4190840503b9031e111819280eb052403a40998132031cab489fa818f031c4e38233037a02641d08745080a0e8411989fd0e4227fa0adc4b5039104ce1fe80fe818f103404cc233013208d409980c7141504ce0998099140a06fc1d087432bda28244e393b32d2a4cbca2f89f7096a14dc49b413b89c25a643248864826702644ef40c78132277c4e380c70d9e28141d081bf0e864ecc99796fb1405031e09980af0742171450281bf0e8629d4b4680c7153e1f5c458855924ca222c2f381fb03f22a6450482d5012904ce50281bf07421d0ca1293b3138d031e1d08a0510fe21249979425096a031c738409984460262063c0c724162a7a063c3c107a6031a04cc9fb02660264af68a05275e282a04cc1332bda04ec6948098827726b4a97832f13f604cc05d815b074228140df962b26de08b440994e9109204ea0adc3a1140a367cb168813045a21244fe813b813212d41d0840324160f049b389fe826728144fd83a1141236844e3962d2a3e245c20189fe81330e84502932f1106205411189fb1b3e368450283a1044627ec97e932f1106205404c8d9f05760cbc056942f02c902b6958805f2cf9026650283a1265e220c40a822313f602646cf406980d202b2072c17b01c712b422183e8818f061c1f69367154102863aa866708ad02560038032811b00dc0194055885e07840d084ac809f0c3c4da403981462aba01bc007268d00d61fd95e8805f16041ab4021881a1364320864b27720b8426c84dd09364ee4320864b09be1b3c0108ab105964d1c0199111223e4244017809480434d1c26c805f080a126c9dc86410c96143483d92b51d91001e1c68021000e013c0338933011a522c02f929504c200dc0be8819103a1f6c01c817d00be5ab401a825302ce10f47aa8f6101423de201ac0351d0e03947b090db23ea421201cc067011a00d41a08f7121a64244072862a800f0084499804f000e00e49d4839a800f001c010893300ce3aac444822301220154342809d058e10ec4e2826f032902761b6816904de278202ac02100aa001c755893300ce088c027827b013a0a54a03409d9d562224310864b01220a4c339820b0e12141c04e843b13521c9c25e871104490276163836d02d24ecc4f040918c66275a02ad48b0041013e9868020800f00849868021007252243258039004224cc2a492952912001c02f822327524eac1d780551112019c048852d13b629ac0aa8403009d024601c80211266152494a9489000e017c11193a927560ebc02a888900ce191c4ed8a6b05260554201815a80ab222425a81810276191c10589c1097a29aa027c1bf02b5001e01080391266001ca448549275208d402f82d3123209c4a6d88d0806f0234b56932302f900864028039075e0244143954500aa008400281d5006e0a5c22a861d08b252f41f186bd1902083201bc3af050e00e49d48021006e0ef40ea800504c20a2409080c70e3e4cb420680e30446027402740e38e3e1c941438091046a0e5c96083330c3d031e010800500724ea41448121075e0a1c01b83bd03aa098415c88d51112013c13d809d871a100c06380e307c610fcb72809c81c75a64aa28133050e0244033844f07d20ccc1e083d704ce06d4071816d0c36079417b815b039a0c1c117415b96a6056a0b6c3370d920d1464982ab056205b4372934115b9038e1ca89da818f5a64aa281330122019c106809d089e0f7c1f484a904160f0413381b501c6031c372870e81c7038c66a90c5048e07e42ff905481c70fc4142952d0d0236a42da8b96813b551409982870122019c25a84cd087e055c13381b5013a002466a90c50cfe091c4ed85fd0bfe07e4829409d87e20a14a1c952d1b525b3450b4037800a1a9426580a30571008601c954500aa0a1c1d7936925161484010807d006e1a92010d3690a4200e4aa28055050e0ebc01084e70dfa580461a84cf08f24c3a01bcdb3013a547401b92b325f25ca2010d3690a4200e4aa293a9050e0ebc1c6840d0806) (q (ReplayFast.packedGroup 6 0x28f412b8a3126fa0f0490082f1020a287a0c4c055091e0614203807b139a05640c482b3048208dc0d3810d2a5e08a418d86b30806000c0e8877b0a0e170c9ad8825241a21dc9b8818b0b5e16b456888410aea1ecc1a583f283130564015848f080e095c0ca81bf0b86508c9ad842715a101560c28193037206142038193037e01544e6850710f620c40c88abb075615fc0c483a88323095c03d825f0326061420381bf0a0e21f48f784d5046a052c0688191015221ec42b89cd0bb24e1c0d7841d06ca39a4236842f177d064e02a8185080e04340a28235034e061403d89cd0326135420182b303a24d6c01b8f250dd2010a0c9c1a7038215fc0e082b3032620ca02ac18500aa056414784cd006e3c9202ac185080e331403d8283139a141c43e91ef01a202bc02a823117a22d341e984030dfe292c1b2857f106501560c280550373101c6628195880628c20c6d52f1741015603d828302220614203850710fa47bc06880af139a21ec418818d031201542bf83a507aa064e1b2824880ab01e412f8b490bb20924266805526f61b7a0c6c185097a0444203807b0506141c43e91ef01a202bc662818d04be0a0c283887d23de03440c880a910f6215c1e981af06ca20cc22393710e1a11c45df84cd00a906362de954d079e17641ea418980f60d44266832882c717040b18769084a1eba0c3c1e306e611d203bc64700ed061603d8a368223095c088807b139a28ec2be83ef030a28dc0448a31175e112c25a838a830b100c088416d87164d9a0afc161175e323490e857102870d94033816c8223095c03d93471b1a085c55789cd028604441d98bc6828701ec51b807b07de0acc9a38d8d042e2abc283937110f61c34464868d1c5604a4793407b80f610345178129939a01c4094407b881a01ec0a1815f09ae4d1c0c28f2509e20e3c1768f1c830b273412b807b080a135cb448199030a51a40ae815f004228c40c38088830b51a40ae802106ea01f40c283651c5e28d41748bd0830f1c8471783670e6e2f520afc07b081a061c12b8021081a292c39b81c102be24ac03d81430682062429e85ad031a12d425d8bc106a610141ba8819177a2efc2e1921d1c5e0da43c387b3108219649b3839107824dcc5cf418d881a095c0c48021081a292c12b85ad00f6050c29e87370382057c49583410ce613ec26b8353080a4d1c7928c6d1032207c5de88610b864874717848523de118c1b4945b06a906260108a4b0e6e07040af9515080a2ef20c3d469157501ee51d840d268e103410b8aaf04ae3c9c517848100f628ca0c2c10d01ce12ec0a24143830a10340a1836106c60f843a98189031a061c0d5418d88824f24aca85ab1a4506263a9839f2b8a061c07086a2830f191ca444185978a095c20689cd030a050c9a4805f03e9050e9a4840d030e066c0c4814300e60b4a0c4cbc5030e1424789805f1e32008478b86e31479061e0c381c70a12062422680e10d4906265e28257081a00844e68f151e2615fc5258abb09762f04a97845c830f10344e68257178a5a2422481859e2a15fc51741838c7a093a0bdd613013105b61f383be82d700bc55780371e4d05a6271920a82cb00dc767414f8d7e01e49bf402f8ce600ba0a0c8351305043e1ee825e816f099405b40ef82420262063c0c304bd02de0748098814b028c5f94093831a0bea044c093025202940638141021e4a0c0e6830d01124e940c14089821e4a0c0e6809302520974063815d014a022407780b702821d4c20281dd0b860c3418c814e821f02dc04981290632031c0ae80a5011203bc0a0825d01320c24087818300421d4c0e6840503ba170c0a7d3ad055e114c9c1410f818e0504049812901320c2405293a4816f097404981290e8a02940638141011203bc0aa80b7013209b41848335029e073401092e5030502de04980b72506073205bc1550252031c04480ef0282053c9c140938126029604480ef018e050425c84bb030600840e64093812623940e680a52ad2060a052c25d0446064c2e2831f011203bc35880c7052609743a181411ce6077c43b841d03161944052815501461d54aac93530d4e0f2c16b93350131029632b865502d2489c0b54093818e0504ab481bb0422031c0a08093039a0974ab480e50305024e0638141250657b404c81552d320c0c12e805f07320652044c25d0112073439b80a50326171424780c70282093412c8165030655a4094815d061a4e0c9c987df1026202c2d785ad109249d43fb840503ba02dcab093cb012654bc9e182110d5a0e44301810e82cb097404481cd018e050414980e52a5e0842072d42510f2230493888770fee12f435983072ace4f7c16292af047a0262044c0c7028200840dd81830d7e097405281930b8a134c1c487c702aa04a4acb81b906ba4a0c136962d050a0224363953d0cda18ea052c0e5039a1afc26987c702520974010838902aa060c052840303ba245c0ca40a581ca073401081830d7e031c0a081b909a60e243e38155025202940a4d283013103960728183081a09740728183080a07742e180c7028206e4ab48129061a4d942bf819481cb031c0a093af044604a2063c25d02ca031c0a4816d01ca59ec0e69613013204a418581832a5e084420181dd0b8613543a1936b2c56204c4058849072202ec905816b078239720b6d6fb02cb) (ReplayFast.packedGroup 6 0x27ca037c74f027501a64ed838d155e01bc10f806880df098c12184b9097a09fc04781ea80d301bc3a184fd00d204e4b468a9480d31d0c25a84b9097a01dcb46806880ef054413b87c680df12d41348b5903862ba42e281b727ba1cdc6118e13003e2ed4181814880d7023c60b406996be023c5ab405593b6015411a8069043e0e34557934706623c9a034c26305be04ac0578071037e03448f7887d085614043a784b50df61afc13f84b909ce090a02ac05504c6088c001840b2c5901561c6806900aa088c0638dc903b2087c4ed958f10f61f040448071040501a6111831314d5015610f89db00aa088c08840558e8a0ce4b168913101e070c60587c100e20814061405393b607ac5ce841b184605449078b5e808f49740014031ac260b82008c0890006004401882bb11ba12d427d961505b2489c93b81810886043a018c00309ce4d1c27d96130132021c02382ad11ba00c497e40478132139c0018033008600c6164812e8023000c0089613013213eca21967b07764d1c18592fd0086097c05693750559004627d94432cf60eec9a380030576237425a961301320c2c0218181055a052c03c80e28007061404481bf0022101c4e68003096a00c4282887710fa21048f7804704ae057c5184047837e041490e8a308063000c27184b50062061404481bf0022101c4e683eb08060414282887710fa219c8f788ad00d20344066818f147a28d412b8909121628bc4d9862f26ee02ec2bf9625013655342d681632451000e0188185002208d40238403022a2734044810500f64d1c0018257145e15fc0c38f2b0aca043a023c07b04be00c40448011030a045412b8161146100c608884cd00a600c43329401048a0b64056403180a6011c04c84cd030a02240df8011080e000c03d89cd2432100c51882571212242c0b0920b07824d9c2258845109621042ba87e90f22229ca9780550aee48749f4945705fa287c31081fd0b5a09e4140823b00621eba02ac111030a022412b807b00064864201835d146213340238161097a26cc1ec9397271a56ccaff8435023e56bc60e959526060ae2029c003022201ec323805324321334323938d086a01dcad783d72415014e2668665286a54f412285652791011e0088a3c8007000c008d5ed0221000e02a8a3504ae011c0c2840700f6000caf38055157e140c43e91ef10ee210400883eb02be097a008c053147a011c0c2840700f6000caf38055157e140c43e88ad23de21dc433887b1062273403580c92c4a15fc03883a9255a02a440c801126f101ae1b28185080e01ec00195e700aa2afc281887d23de2734023806900d620a44128839103227340c2840700f6000caf38055157e140c43e88ad017601bc11a8353233e0d741b9406f87ce0f8c1a99197234648a4a328f9480d70dc444985570981014e51e807b0006579c0c28407139a015455f8503008e21dc4208c8d00a601ac8d891b507ce16b41f1918f1f3e46bc0a0946480d727340c2807b0006579c0238053080e015455f850310ee21046468a3d2766219c0358bbd15762d243fe841d2c42030a035c18500f6000caf38047080e015455f850310ee2104646819480a701c47344047800605140c2840700f6579c02a8abf0a0621dc43380e7021a1ff420e93790782069c43e88ad10f249c408889cd00a60fac20181c1268a58940f986ff06ca39a4037969b008d014e0018145030a101c03d95e700aa2afc281887710ce039c08687fd083a4de44e6811110fa22b40d380bb10f249c40e8809f0b860f149ad955b0aea08d4107804727fa380c035929f2159011e09e8adf02de0a3408386470355000e055815900aa0614203807b04ae014c11b810d01ce0a9427f887710fa210443388ad016a0f0420181d10b860f142f296db2ac60f9c1dc82bd1f663c948d880030056011a05ad377031e4df420181d080a728f402a8185287e015451a8257030a101c0558185139a100c02980b11461014ea2f887710ce21040df8159068e47c403689091462014c9ad8baf191a0f1402394b2815728bc03d815900aa06144e680b508260a94a2f857f00e221ec43e8347106247bc45680ab075203241fa9624816b28bc0ac8055030a101c4e684ff10f621f441891ef115a04941778bdb01ce15fc05d807101920d1c1d480ab016904960c2829d030a101c27f887d115a47bc5178159139a02a406481a7268a07cc094807b139a069c0c28e6906ca078c7d940c980e20332054c185080e13fc43e91ef10f620c44e680c9034e08c403886b1243a03441e780a9031e02bc055849f07aa0f042ec840106ca0e9c1d28579016903260c2840709fe21f4456887710ce27342bf93452c4a4dc42e180c9048208dc086800303e6074405d877b241a37dc9148499083a107c09295fd018503262bf93710b7e170c27f887d115a0f1c43d883100e20d1c1d4818f0156127c9e09221130502ee2bb85af0bc501564e6805501760324082c071145d032605d80550252070205dc055030a044403d89cd019204140c481450566069c03384d5080607442e193710ae207ec1ae80bb24163d3445e83be8317001404c4189830a0324203807b062a0652082ca3d030a0324044942d097a100c0ac8407031a47c40c79272819308d4201807b0312579c1078055091e0614203850710ee210404480c91366)))) (q (q (ReplayFast.packedGroup 6 0x92034c0770876022403489d7018e23f447d80e32bda277405889a9284a03944e582230ece026a058c07701c657b44ee8755139e4d1c21d806913ae1d0cb4f852d0446026415d803905aa1e3404d89c91396171418286b30fea274c058818101ae5a7203bc06913ae022421d80030166273c060963913b62fec2fa8076818302cc001806913ae022447e88fb087657b44ee93af13520044930962b057646840978179013650bc38f811704420b0403a40b38166000c03489d70182277409793af2c2626a2060c0b300064a0c04c8309019902ce03489d708760224001840301822742034d569081a10ec04489cf000602ccb4280688167000c01089dd061a02ca071c00b139d023e14a86a4808b192c04c4025881a0e3404d89d7004a23f447d843b0112023c4ea8045019b139c4d44025887610344eb80c70136277404488fd11f60094b0989a9284a03943b389ca804b277421d89d70e86031c05880cd038a5bec0b493c702fe2754b8b8a2507820092066c9dd087602244eb8743018e23f447d89a9163212f41a440b1887602244eb88fd11f612d429484e31631027627580888137271404e95ed13ea08d4ab480e70112038c1e889ef0b5a03ac997887d016247bc4f480ed019a100c9a389e70afe3cac27183e307ce26ac7918f150136299c4c140ed816227a402a840313cd02c611a956913de03ac063808907a21cdc07387210b8602c44f38e4d2666050c0b040e3846a0274ab489ef018e038c4d5852d2d3e5bec16a809901da27b45db89e281c702241e882352ad227bc06384bd1b964d4c2bf85c301c6279a076c0f70e31027604e89f281cf02740eb89f281bb2fcc04c409d813a03744f78055081a279a06ec23501ba27d407380eb897a12dc4d596fb13d9039e04e80e701110376044823509ce26ac07584b509720372075c09d01cf0f4402a89e70afa2ebc071c40313d103763e386bf13d9027633980dd08060f442be80e313de022407589e881230244163809c81c719cc20680dd8016279a064ced103fa07dc84040c7837e0222060d36b25fa204c25a884902d902ee2e280230ae2285caa684b5012f100c1f4959f142501fe0579265143501962e29275114e0dbcb6d8a6a808310340518235012e162c10d802300be01fc020858f039603d40329299007a54fc5fc84870646108c2668333089d019602f8d4f015a025c00e82db0e2a010403f8c2904c2028c11a83bd00464c9c00b862d0b160ec4b35821b2bda19cca9f8623056a0f8cb9485f7136226ec03240b585a6068c17d40978082163c051805f1a9e4a1c01e811b057101fe020807382424a62032d16522f246148ac80ed1f110106020805f004602dc0e980ad07621c0cb6e927700fa04d4631404180be02dc01183b10181008e1db805f0046010403280730b8e00e405b83f902060ae2032c023035500fe2af83250225008e0398aaf0aca075c1b98097089a01fc01c81d700461a5401f806528d20b640b991ea812f150c22680390aca0e7c11a95c528d60dca032c5430886101408084492d1206640cd8ebf012e048c5478064812f0f8422496890336065c04b40ab943a285c9d789ae815310ec1e482c706d9021e01995e5010e07ec8a7914d21b24b7c84e4087a0be413c82392df20c101ee1fc82c1044101c6b06852d29d101ae59e92f92aed014e18780da806305d4087402f852a0262005c089005e00c4029838d155e0154005821f13b601ac001873d004206f415380710bea05dc9c18d1f00d101c6aa8806880d700841118889003e38d415d800b0e7a015415389c513920c7cb4385c50cae22ac1da88c90da9014e017805311120014018405380a600bc0108003086e276c04483c9037a1c842028a5280a70e349a3802f0042014c15d88890086000c2fa85a7061a05da034c40513a1014e018838d268e00140194031871a2abc017934700a600c401982e105a2056c26b8f2a80a700c404c802f0042002c02a821f13b6014c0018089054e06f4313807080a755a40174031805e0aec4448da0805f0e345578031005e4d1c029806900f6026411180871dee0b34035408780a600c403d8223071a01a412f833d06760b740548483289e578406e8381010d02a61c6816a810f35cc099407b800a014c1c68aaf006200bc9a380691dee088c79396390906513c163832d142d01a60298031005e0e340058055044601a2029c38d268e014c018802f155e01dc6e4811d02a63bda03bc00309064f14b158da111a20b3c0bb830d05fe277497b89ca80e30dfc12a405580e20222005c00b0875014e0298223006200bc1c6808900aa01c4035c43b00d35944115405581122abc00f8223268e3cbc27384e31e561ba44fa8a6d04de08fa029c38d0bea4d1c08e8153006500c602980550062087c1e440318bea276c1c68aaf268e0cc40188ef680ab014c001838d00aa276c5579347066216eca2183c9043e29ac9d7806914e6133c0a74069a75e299453984b909c23caa029c22300aa276c1c68aaf046a01a40e293470662510c02183c9043e3cbc27184e72592584c79592910dd2014a034c3c900d2276c10f807704d22d640e18ae9063e171403881b71b5203449ee8b9b0f0e1c0439b8c2300d6219c0e181b7027a12741c1841d08c2489c60940778e8601dc09c8a95037e5a3203bd55b0b8a) (q (ReplayFast.packedGroup 6 0x479c02d927b1e3656ec00182e1004a139c64393e7041e0de404597210ce60bd4980859907b6116c9e68445054614cc39982b7101e1f040ff8089065e01b405296c300c60132052cf870842455a031c48b2d86216c85095811f09012ea038000802f00040c58261124100060c5826100020cec0708017007a088c9598209158e0baa01ac227061e0f0a00bc0e1031609840008017071a00d4339956905aa57b4012804b2912088c01480e3004a006c05a404b84c22a5c025403581c20efc000833d014a062c13082dd00c6522400a80c52ae600d2062c54905360f8c0d940638316005c000802501c2098419e833b0096018c06880e516d2507407f8ac70189039620680e38036035e536830f1379034601280e1002e0e34021801f20ce389c0fd906f00360e72031c2230001012e135804b0432018c13a974703f63aca025c04303f65d2c8374001802e08d40708001077e012c94a9289007a14740a9959501ce2352025c003014a12d415d80e111ba0efc1b280170002062c130838d02a619ccaf6802505b2199c02594890052038c05ad0672e16389a025c235041e000c1c682612b2a4f2402580b523d235e2052c18b04c2038406880e1031609840728017071a009407482d52bda088c06b84592912152400c80eb23ba484ca3784510c6e53c4052836a81d7072400d8ab281d3062c00b80e501c20e3407486fd27ae16c43e38e59026e1924ab2972281d3009413081c90446035c00295d1266d039600b818b04c2039417082d90cce2ec2073c0f924fd03960018017071a062c13082bb004a0b84af680e100020efc1b280d701c70c2c184840f04e6144c56e40d7803e00ec6d793552ea6389c29a819e802f005c06b8449077e10fc201859881af03841df8f1b044603841df8f1b041e4c0c643856d033a062c1308017096a0e3415d800311ba054c025843d2b464782025d5ed04d6519c5d48043007600b46d881472c16012c1ce88191f1e56048544005956600145dd401781c20efc78d822301c20efc8f382a924fa016c2b6818b04c2054c00b80d1a52a2e4a00bc0e10316098420682e7035a1164a4485490522005c00c832b0d86055a066d1f301d103061c6810f0a1902ce9818130815f015401240a98622597a052c71f086102860d880410821025e1f28301047d01e6054822301360244535826f02a9019e3a193ce803708d404d808d0b8a1d0c00280c7004a0224b4680af27664cbc25a801b1162229c3c7884924ea03442ac926503f6038403382d5012d019e1f483930141006e046808901360094063874327664cbc25a80af2d1a171400280a50fae212400d806707d24e840504067800a009404687430136031c044968d00360d74524401b846a0b5c04c808d0112009404d874324ce15c406393b3265e12d427d838705aa02943eb878f015e034403388490fa61fbcb4680e126260fa41e09367012e0a7c00d80790559006e044809b018e1d0c9d9932f096a0fa43aa83bf08060ffc526866519a20c4400d4097812e2842052c08d0112009404d874324ce51fc06393b3265e12d4057968d046a1714002855924ca07ec0688787108200dc07080430dd20fa41e09367014257b416a8a1c814329242018a52811b001401282350792023415d80a501320afc050836c814b0aec052408d800a0f2411a808d013f026416b80a4811b08d400283c92bda08fc3aa809f01360094059808d0a5a01541ad8447061e010467592b11c8a5792059d5ed047e1ce404480af070a09f416a836d03b604b432f829f0a461fcc3f687f10e16172443f88c10faa0854059835b061e13da059c0c72df6518414c40a78cca010435387550469027e04d8089015e00141e4845b018e00940598447013e0f3405380030e8e030419c936d0a22202c171806d24ea20bcaf695610f0a08fc9d794aa8183009415d82c3065a0db2053c005079202cc223809f079a026c06380252bda5ddc11f836d1bf61f5c43f80a68167026c04480af000a0f24063802500aa03448f7887d046a57b411f80a7a8c2509414c96fb06b5027e00283c90cca026c012923106ee1abcb2d812703320db411a8089015e031c3aa80a3067e1a7c15d82a10882502a002c0b10ce6026c27d8025011202bc2168447000a029c1f8832d2be602a41b6808d03b6417c20183cd013e59b4b1f905a814f00140448025013602bc21680b1018e376c004887710fa49d48f780d103ee36dc05983cc800b0224058873f0136031c01282bb01820f340028ddb198a21dc93a88411b6e37ec9cc81fb06da0d9405392770709001633984fb01620fc404d80c1079a172c04480af0e7e031c0a9800505ba4a4493b940111ca0d9414c823f096e3932060c0b10112009404d80af085a02ce2018446816302c4012857d0136171427d80c72ab224bc25a80031c264f1ca9789ba8163031c04d85c52b2e00942be873f0ce61ad49b89559125e22c4453847f096a000c42492750fd6022405780b101664a44520920b08060f042199710816712d404d8a11254e025a058c09b011217142ac81d9018e556425a84fb0162284450680bb2c2a59cc00f89af060e2872058c4b51b0e5854b3989b9097a297a035c4e3280e05a4201806b0a3e4a1a03bc24b2a96068417a407580ea053411a81d305e601ea034c2230135009603b80690446) (ReplayFast.packedGroup 6 0x6d40cc82f9064e12d4aac86ab14d62e6405f4009801217142b080410ae204fc8fd88ab116210fc3e08849273a080414281db0175003e01281cd14da031c0588014801b003c0064015ae32019a007c005000202840038041016e151467b80d9003200fc5c680d303420664049400d800a000402d804101b202dc01184590e060f8c8f68d38800f001c00080d10002017c0038005008202dc2a28429014233dc1fb801905a62e340d480d2800f00040028041000e003402d83f700c20ae2006c001000a010421440078002017c0028041004602dc035805b0852102422f80e901d6026a002c0050002028c0008005031633dc00c8429067a0be42a28cfb081203f401184c52542364a002c00119f6000407e838d000e062c0a9947925ea534c34e845f001a001405c400d8316117c0a9869d0ce633dc014801929a6009400680fd0576008c2b881d9033a03b4100960b028e1f0c29e8811008e5b0422d8d92800f00040a98105031633dc014800d01fa12cc34e86730006008c1c68459000a12d4b058147174e14f41ac8085103e21849d2848c800b00042c780232092536408380fb1afa0402000c01b0002012c00080ef000900060038005001e000401d400f80020014007801b002a0094a9f929527560384043401580020014007801b00d2039c0789233009a07c41df866f06be03dc924400f800a00bc000801b0042001404193ab001e0524064400f800a000401280210106021a002d407000e006c000800f0042007408180150a925bc403483bf000a1d5435381a5015a029c33194091f9a0d3a002c00f0036000401280212de2007408180191d3e01a407f800525aa065c96580b327560384066837b00dd0016012854900a202d495593ab000a0384b21401d804a000474f96f1003a02540be89352bca059c13a91511a7a427a00ec0f301b5003e01b801b0002003c00e802101164eaa010c35d004248cc1df401d80360004007802111120d7400e805b004a3a7c052806d008a037403f837b0a6200d40b280db04161ba4765843d07c647b46408476806b0e3404a817d126a00d4af2407f811a009406680db0416022439b809903f207dc048806500fd00761ae80e50041003e00080cb001e006c00e80bd06ba1c0a00ec021000e48cc9f1400f8292000406e8007004a007474f80c906ba5d8400740c9804a059406d820b0dca0322007c38d012a05f449a800f2bc9033604a817d001257940b3943c803b0004010805b019601340f7801d0a4e15ac1be80cf2a5e54ec6bc40998b8a0c7ca4a85590db216dc1a6408d811a0eb2010c0690037008400d801700774a543524021a80e0264010801b2bda005c1c6845f0062025401d802c81335bc4010403d806e036c01e403b8076575a010c01701ba006e00d85f5002e008404a801b09ce0e3420682b30806005c012800308be5bc420a802d10220c2c4568a55047e4ae4539401b8042006c0108003002e0e3401b80332de2117c016830902ba00dc1df83650806103420a8813109202241ad8c8d136d00860108098800b083c002409b819a0262046c20f01190246107809080eb01d404c403f84c200fa03dc07b0135029e10780a680ef01dc04c407184c201c2058c20f0161023e04780988217246404d410784c257c2082c20f03ad040e13094888203098418e40cf841e033a040c081013503fe10782e481f74b0404d40f984c2157207bc26102e5017602e809a81eb053404c40ed8832026a075c09904a2026a074c09b04e20262073c26118510396107971e81c7026c08b8098810b098404240e184c217a2068c2612531032e14b8098818b0984b0640c3a98a0262060d2ff013502f66c3809881734edc04d40b584c2153a059c26108cd02a6a2c8098814b18fc04c408b85160262041c289013101b6326809880d7075404c4063817a026a030c11b0131016e0e98098809b083c0f64021806e008201ad6ad001d00860108121280e00860128003004205dc46882cf006a036a010c1d303aa005c012835d00420a541448087077e4c0c9938061016500b67b8802b00b500861ae80170066074c0ea8235004a083c001838d02fa00b402d80210186013474f4021877e005c11a821d04364c0c993856d0c5a26c401081830396042cbc080fb0165016e7b89091003e447c88892a50a6a53aa026c17d02ce02244e0835b2cfe26da01ec01f002e00cc0be802d1ee2424488f83a30b46094c95b403585fe30c497b8a2a8063000c16480248037032c001401780022e1c00b801b2ad2038401884e3018100c600d80312bda002a018c01b002e062c13082bb001655a416a8025015e010c013857f040e15743e08ecd1156088c04d81db268a285a013c0350446023200dc01704460004ab4801b1489005e0c582610002005c0a9823528d2329c27182d9046a03848ec818123b60b4c08c811f0062079c05c8026802f062c0a995ed0006005c057804300770c2418589c2802f054c0c5826105b2199c11a8017252a00f45d895330436020a00bc00102a657b40c5826116fa010c4da8a4b05b2199c012800301c219cc01d802d275e291405a84d707d252843a981e90151000601b80170002062c025c26100d5005e000835d077e005c0258119023e01340a98235194e0ae2026c11f023205641c6818b04c20aec0ec83172606))) (q (ReplayFast.packedGroup 4 0xd0c02487cb02e2208406f80570182444403d808f0079002e057830d060226d49f68a208013000401b8005000e00cc057809f00062914af68a4b088e1cdc15b881310fe50940bd89b4800f00dc0028001004a00240038d67018a01c4af68039136a014c52540078002002400381491495001e02d8009004a00dc0028001000e222407f80031c564b4c33380771442020418080a901b6018c03d4007801200040038069013e291422380b11491001e0018e2b25a6291403b800714420044b754009804a00dc002800b00aa57b40218009006214b4ab48069004e022406b809d0e865a32004c00b013e002406180250016027c22f805b006e015402195ed000a00044d880f501ba030403d4009806e009402a8043001657b400280010006117c161800900ea038c06a800d03b2003c008954f10f61f04101857f012d003eb8a8a6c801b01ac002810b01d10026af689b100ee02aa003c109000500160008017004600e4557845f19f6171c1fc801300f600642b081a900fa105a000c00100be003400280d1000100160048005000e22240068001008215c40348025011a10a404193ab011201e40fb85c500ca1562004c007001a01a400280070002010421480832756222404685c5004a0c7c06c83f700d610242b880730012003c96a874f0dfa) (q (ReplayFast.packedGroup 2 0x3dc488f9091005a44442b880d10c3205f2005c037006602bc2238025155e29242be801f229a3dfc84e800b01fe02c4522400b806e00cc01592a50f961e0c410805722560f9ca6391468013016c01b8005000e00cc0578025000257b404f8a4b0006117c004805900ba002c7b8911f2122444c01581cf254a) (ReplayFast.packedGroup 1 0x37000a001c0198001004a02bc00595ed0012292c00180390a5a013caf28ceb01f1000eb7880370066000c22f83190616)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35871 : (runProg 6 (evenMask 217) (s35871,get4 s35871 0) p35871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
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
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h76 h82 h84 h86 h88 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3601,(R Z7113 u108 108),(R u1 Z3 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4973 u12 12) u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨(R u49 Z2926 49),Z6548,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3763,Z7396,(R Z189 u76 76)⟩,⟨(R Z1314 u18 18),(R Z5067 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2250,Z6028,Z2250,Z2250⟩,⟨Z3087,Z6691,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4064 u12 12) u76 76),(R (R Z7625 u108 108) u118 118),(R u65 Z450 65)⟩,⟨Z1504,(R Z5229 u84 84),Z1504,Z1504⟩,⟨(R Z2476 u40 40),Z6155,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3232 63),(R Z6831 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4838,(R Z7727 u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1809,Z5563,Z1809,Z1809⟩,⟨Z2667,(R Z6406 u94 94),Z2667,Z2667⟩,⟨Z3376,(R (R Z6980 u70 70) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7132 u108 108),(R u65 Z27 65)⟩,⟨(R Z1181 u85 85),(R (R Z4992 u12 12) u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2096,Z5870,Z2096,Z2096⟩,⟨Z2965,Z6572,Z2965,Z2965⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3816,(R (R Z7434 u85 85) u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1366,Z5107,Z1366,Z1366⟩,⟨Z2327,(R (R Z6060 u70 70) u94 94),Z2327,Z2327⟩,⟨Z3119,(R Z6719 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4116 u12 12) u76 76),(R Z7642 u94 94),(R u106 Z504 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5276 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),Z6246,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R Z6854 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4899,(R Z7760 u108 108),(R u79 Z747 79)⟩,⟨Z1838,Z5655,Z1838,Z1838⟩,⟨(R u49 Z2706 49),Z6448,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,(R Z7006 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3680,(R Z7170 u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1254,(R (R Z5015 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u106 Z2170 106),Z5960,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3003 106),Z6608,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R Z7467 u85 85),(R u79 Z343 79)⟩,⟨Z1398,Z5144,Z1398,Z1398⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6090 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),(R Z6746 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4738 u12 12) u76 76),(R Z7679 u108 108),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5431,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6288 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),(R (R Z6896 u70 70) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4919 u12 12) u76 76),(R Z7838 u118 118),(R u15 Z768 15)⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R Z6486 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3510,(R (R Z7034 u70 70) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,Z7342,(R u65 Z129 65)⟩,⟨Z1288,(R (R Z5047 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2193,Z5999,Z2193,Z2193⟩,⟨(R u127 Z3045 127),Z6664,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R Z7579 u94 94),(R u1 Z408 1)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5182,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6124,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3192,(R Z6807 u94 94),Z3192,Z3192⟩⟩,⟨⟨Z683,Z4764,(R Z7697 u94 94),Z683⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5509,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2623 113),(R Z6320 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,(R Z6959 u70 70),Z3321,Z3321⟩⟩,⟨⟨Z937,(R (R Z4953 u12 12) u76 76),Z937,Z937⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5750,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2870,(R Z6520 u94 94),Z2870,Z2870⟩,⟨Z3560,(R Z7081 u85 85),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7117,(R u1 Z7 1)⟩,⟨Z1038,(R (R Z4977 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5829,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2932 49),Z6555,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3769,(R Z7413 u85 85),(R (R Z193 u76 76) u84 84)⟩,⟨(R u82 Z1322 82),(R Z5071 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6038 u70 70),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3094,Z6699,Z3094,Z3094⟩⟩,⟨⟨Z465,(R (R Z4077 u12 12) u76 76),Z7629,Z465⟩,⟨Z1512,(R Z5246 u84 84),Z1512,Z1512⟩,⟨(R u104 Z2495 104),Z6160,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3237 63),(R Z6836 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4849,(R Z7731 u94 94),(R u15 Z728 15)⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨Z2678,Z6412,Z2678,Z2678⟩,⟨Z3393,(R (R Z6988 u70 70) u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7140 u108 108),Z35⟩,⟨(R u88 Z1216 88),(R (R Z4999 u12 12) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2105 u42 42),Z5882,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2986 u42 42),(R Z6583 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z300,Z3827,(R (R Z7443 u85 85) u94 94),Z300⟩,⟨Z1375,Z5114,Z1375,Z1375⟩,⟨Z2339,(R Z6067 u70 70),Z2339,Z2339⟩,⟨(R Z3123 u108 108),(R (R Z6726 u70 70) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),Z4135,Z7648,(R u15 Z524 15)⟩,⟨Z1606,(R Z5302 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z6254,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4904 u12 12) u76 76) u84 84),(R Z7766 u118 118),(R u79 Z751 79)⟩,⟨(R Z1844 u40 40),Z5662,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2743 113),Z6454,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,(R Z7013 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R (R Z7296 u85 85) u94 94),(R u1 Z92 1)⟩,⟨Z1260,(R (R Z5019 u12 12) u76 76),Z1260,Z1260⟩,⟨(R u106 Z2180 106),Z5980,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3008 106),Z6616,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z354,Z3860,(R (R Z7482 u85 85) u108 108),Z354⟩,⟨Z1405,Z5149,Z1405,Z1405⟩,⟨Z2377,(R (R Z6095 u70 70) u118 118),Z2377,Z2377⟩,⟨(R u127 Z3165 127),(R Z6774 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4743 u12 12) u76 76),(R Z7683 u118 118),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6298 u85 85),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3291 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4924 u12 12) u76 76) u84 84),(R (R Z7846 u108 108) u118 118),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),Z5716,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),Z6492,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3522,(R Z7057 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z147,Z3735,(R Z7349 u94 94),Z147⟩,⟨Z1294,(R (R Z5051 u12 12) u76 76),Z1294,Z1294⟩,⟨Z2204,(R Z6011 u108 108),Z2204,Z2204⟩,⟨(R u127 Z3056 127),(R Z6674 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3886,(R Z7585 u94 94),(R u1 Z420 1)⟩,⟨Z1455,Z5188,Z1455,Z1455⟩,⟨Z2401,(R Z6128 u94 94),Z2401,Z2401⟩,⟨Z3197,(R Z6818 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z689,(R Z4772 u84 84),(R (R Z7703 u94 94) u118 118),Z689⟩,⟨Z1782,Z5522,Z1782,Z1782⟩,⟨(R u113 Z2634 113),(R Z6334 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,(R Z6967 u70 70),Z3326,Z3326⟩⟩,⟨⟨Z961,(R (R Z4958 u12 12) u76 76),Z961,Z961⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5763,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6526 u94 94) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3566,Z7098,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R Z7122 u94 94),(R u1 Z15 1)⟩,⟨Z1141,(R (R Z4981 u12 12) u76 76),Z1141,Z1141⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5855,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2946 113),Z6560,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3793,(R (R Z7423 u85 85) u94 94),(R u1 Z211 1)⟩,⟨(R u82 Z1329 82),Z5094,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2300,(R (R Z6043 u70 70) u85 85),Z2300,Z2300⟩,⟨Z3099,(R Z6704 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4084 u12 12) u76 76),(R Z7633 u94 94),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1521 u22 22),(R Z5257 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2511 49),(R Z6164 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),(R Z6843 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4855,Z7738,(R u15 Z735 15)⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨Z2690,(R Z6430 u108 108),Z2690,Z2690⟩,⟨Z3399,(R Z6992 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7150 u118 118),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5004 u12 12) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2112 106),(R Z5934 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2990 u42 42),Z6590,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z3831,(R (R Z7451 u85 85) u118 118),(R u15 Z309 15)⟩,⟨Z1388,Z5128,Z1388,Z1388⟩,⟨Z2345,(R Z6078 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z6730 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4685,(R Z7655 u108 108),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),(R Z5308 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6264,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3263 127),Z6882,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4909 u12 12) u76 76),(R Z7787 u108 108),(R u79 Z755 79)⟩,⟨(R u104 Z1850 104),Z5671,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2774 u38 38),Z6472,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3465,(R Z7026 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R Z7321 u94 94),(R u1 Z104 1)⟩,⟨Z1267,(R (R Z5033 u12 12) u76 76),Z1267,Z1267⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5985 u94 94),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3018,(R Z6624 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3868,(R (R Z7488 u85 85) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1421,Z5154,Z1421,Z1421⟩,⟨(R u106 Z2381 106),(R Z6100 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3182,Z6778,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4748 u12 12) u76 76),(R Z7687 u118 118),(R u79 Z658 79)⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R (R Z6306 u85 85) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3295 127),(R Z6929 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4929 u12 12) u76 76) u84 84),Z7850,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5731,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6498 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3538,Z7067,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z160,Z3745,Z7353,Z160⟩,⟨Z1301,(R (R Z5055 u12 12) u76 76),Z1301,Z1301⟩,⟨Z2214,Z6016,Z2214,Z2214⟩,⟨(R u127 Z3063 127),(R Z6680 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z429,Z4005,(R Z7592 u108 108),Z429⟩,⟨Z1471,Z5192,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3209,Z6823,Z3209,Z3209⟩⟩,⟨⟨Z694,Z4802,(R Z7709 u94 94),Z694⟩,⟨Z1788,Z5532,Z1788,Z1788⟩,⟨Z2647,(R (R Z6342 u85 85) u118 118),Z2647,Z2647⟩,⟨Z3352,(R (R Z6971 u70 70) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z4963 u12 12) u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1993,Z5775,Z1993,Z1993⟩,⟨(R u88 Z2903 88),(R Z6531 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3577,Z7103,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z7126 u94 94) u118 118),(R u65 Z21 65)⟩,⟨(R Z1154 u24 24),(R (R Z4988 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2074 104),Z5866,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2955 113),Z6566,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z249,Z3800,(R (R Z7429 u85 85) u108 108),Z249⟩,⟨Z1341,Z5102,Z1341,Z1341⟩,⟨Z2316,(R Z6054 u70 70),Z2316,Z2316⟩,⟨Z3110,(R Z6711 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4108 u12 12) u76 76),(R (R Z7638 u94 94) u108 108),(R u106 Z492 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5266 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2522 49),(R Z6234 u85 85),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3251 127),Z6847,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4863,(R Z7746 u118 118),(R u79 Z743 79)⟩,⟨Z1828,Z5639,Z1828,Z1828⟩,⟨(R Z2697 u84 84),Z6438,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3413,(R Z6998 u70 70),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3665,(R (R Z7165 u108 108) u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1236,(R (R Z5009 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2135,(R Z5955 u70 70),Z2135,Z2135⟩,⟨Z2995,(R Z6596 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z328 79),Z3841,(R (R Z7463 u85 85) u108 108),(R u79 Z328 79)⟩,⟨Z1393,Z5137,Z1393,Z1393⟩,⟨Z2352,(R (R Z6083 u70 70) u108 108),Z2352,Z2352⟩,⟨(R u63 Z3140 63),Z6738,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R (R Z4733 u12 12) u76 76),(R Z7662 u108 108),Z618⟩,⟨(R Z1631 u24 24),Z5419,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),Z6280,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3267 63),(R Z6889 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4915 u12 12) u76 76),(R Z7792 u118 118),(R u15 Z761 15)⟩,⟨(R u104 Z1857 104),Z5706,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6479,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3501,(R (R Z7030 u70 70) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R Z7332 u94 94),(R u65 Z118 65)⟩,⟨(R Z1283 u81 81),(R (R Z5043 u12 12) u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5991,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3030 63),(R Z6656 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3878,Z7575,(R u88 Z396 88)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5167,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u106 Z2386 106),(R Z6112 u85 85),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3186,(R Z6785 u85 85),Z3186,Z3186⟩⟩,⟨⟨Z671,Z4754,(R Z7693 u94 94),Z671⟩,⟨(R Z1736 u42 42),Z5504,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2609 49),(R Z6312 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3317,(R (R Z6938 u70 70) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z917,(R (R (R Z4934 u12 12) u76 76) u84 84),Z917,Z917⟩,⟨(R u102 Z1906 102),Z5744,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),(R Z6512 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3543,(R Z7072 u85 85),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3759,Z7369,(R Z165 u12 12)⟩,⟨(R Z1310 u18 18),(R Z5061 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2240 u108 108),(R Z6022 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3082,(R Z6686 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4052 u12 12) u76 76),Z7604,(R u65 Z441 65)⟩,⟨(R Z1496 u94 94),(R Z5222 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6148,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3226 u94 94),(R Z6827 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4818,(R (R Z7723 u94 94) u108 108),(R (R Z718 u70 70) u94 94)⟩,⟨Z1798,Z5541,Z1798,Z1798⟩,⟨Z2663,(R Z6348 u85 85),Z2663,Z2663⟩,⟨Z3359,(R Z6976 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z979,(R (R Z4967 u12 12) u76 76),Z979,Z979⟩,⟨(R u104 Z2004 104),Z5783,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2914 49),Z6539,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3591,(R Z7107 u94 94),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,Z7114,(R u1 Z4 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z4974 u12 12) u76 76),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5824,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6549 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3764,(R Z7397 u118 118),(R Z190 u84 84)⟩,⟨(R u82 Z1316 82),(R Z5068 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2259,(R Z6030 u70 70),Z2259,Z2259⟩,⟨Z3088,Z6692,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4068 u12 12) u76 76),(R Z7626 u108 108),(R u65 Z452 65)⟩,⟨Z1506,(R Z5231 u84 84),Z1506,Z1506⟩,⟨Z2477,Z6156,Z2477,Z2477⟩,⟨(R u63 Z3233 63),(R Z6833 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4839,(R (R Z7728 u94 94) u118 118),(R (R Z723 u70 70) u94 94)⟩,⟨Z1812,Z5574,Z1812,Z1812⟩,⟨Z2668,(R Z6407 u94 94),Z2668,Z2668⟩,⟨Z3378,(R Z6981 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7133,(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4996 u12 12) u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2099,Z5871,Z2099,Z2099⟩,⟨Z2969,Z6579,Z2969,Z2969⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3817,(R (R Z7436 u85 85) u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨Z1369,Z5110,Z1369,Z1369⟩,⟨Z2328,(R Z6062 u70 70),Z2328,Z2328⟩,⟨(R Z3120 u108 108),(R (R Z6720 u70 70) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4117 u12 12) u76 76),Z7643,(R u106 Z505 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5288 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6248,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),Z6860,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4900,(R (R Z7761 u108 108) u118 118),(R u79 Z748 79)⟩,⟨(R Z1839 u40 40),Z5659,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2707 49),(R Z6449 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,(R (R Z7007 u70 70) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3682,Z7171,Z88⟩,⟨Z1256,(R (R Z5016 u12 12) u76 76),Z1256,Z1256⟩,⟨(R u106 Z2171 106),Z5968,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3004,(R Z6611 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),Z3848,(R Z7478 u85 85),(R u79 Z346 79)⟩,⟨Z1399,Z5145,Z1399,Z1399⟩,⟨(R Z2372 u38 38),(R Z6091 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3162 127),Z6747,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4739 u12 12) u76 76),(R (R Z7680 u108 108) u118 118),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5443,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6290,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3272 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4920 u12 12) u76 76),(R Z7843 u108 108),(R u79 Z786 79)⟩,⟨Z1885,Z5713,Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R Z6487 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3512,(R Z7035 u70 70),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3730,(R Z7343 u94 94),(R u65 Z130 65)⟩,⟨Z1289,(R (R Z5048 u12 12) u76 76),Z1289,Z1289⟩,⟨Z2197,Z6000,Z2197,Z2197⟩,⟨(R u127 Z3049 127),(R Z6667 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R Z7580 u94 94),(R u1 Z411 1)⟩,⟨Z1447,Z5184,Z1447,Z1447⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6125 u94 94),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3194,Z6808,Z3194,Z3194⟩⟩,⟨⟨Z685,Z4766,(R (R Z7700 u94 94) u108 108),Z685⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5515,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2624 113),(R Z6328 u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3322,(R (R Z6960 u70 70) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z940,(R (R Z4954 u12 12) u76 76),Z940,Z940⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5751,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6521 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3561,Z7095,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R Z7118 u94 94),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),(R (R Z4978 u12 12) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2061 104),Z5833,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2935,Z6556,Z2935,Z2935⟩⟩,⟨⟨Z194,Z3771,(R Z7415 u85 85),Z194⟩,⟨(R u82 Z1323 82),(R Z5072 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6039 u70 70),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3095,Z6700,Z3095,Z3095⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4079 u12 12) u76 76),(R Z7630 u118 118),(R Z480 u12 12)⟩,⟨Z1513,(R Z5247 u84 84),Z1513,Z1513⟩,⟨(R Z2503 u108 108),(R Z6161 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4851,(R (R Z7732 u94 94) u118 118),(R u15 Z730 15)⟩,⟨Z1817,Z5587,Z1817,Z1817⟩,⟨Z2681,Z6414,Z2681,Z2681⟩,⟨Z3394,(R (R Z6989 u70 70) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7143 u118 118),(R u1 Z36 1)⟩,⟨(R u88 Z1217 88),(R (R Z5000 u12 12) u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2107 u42 42),Z5890,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2987,(R Z6584 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z302 15),Z3828,(R Z7445 u85 85),(R u15 Z302 15)⟩,⟨Z1376,Z5115,Z1376,Z1376⟩,⟨Z2342,(R Z6068 u70 70),Z2342,Z2342⟩,⟨Z3124,(R Z6727 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z525 15),Z4513,Z7649,(R u15 Z525 15)⟩,⟨Z1618,(R Z5303 u84 84),Z1618,Z1618⟩,⟨(R u113 Z2534 113),Z6255,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z6878,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4906 u12 12) u76 76),Z7767,(R u79 Z752 79)⟩,⟨(R u104 Z1845 104),Z5664,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6456,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3460,(R (R Z7014 u70 70) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,(R Z7299 u85 85),(R u1 Z101 1)⟩,⟨Z1262,(R (R Z5020 u12 12) u76 76),Z1262,Z1262⟩,⟨(R u106 Z2181 106),Z5981,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3010 106),Z6619,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z364,Z3861,(R Z7485 u85 85),Z364⟩,⟨Z1407,Z5151,Z1407,Z1407⟩,⟨Z2378,(R (R Z6096 u70 70) u118 118),Z2378,Z2378⟩,⟨(R u127 Z3166 127),Z6775,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4745 u12 12) u76 76),Z7684,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5461,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6300 u85 85),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3292 127),(R Z6922 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4925 u12 12) u76 76) u84 84),(R Z7847 u108 108),(R Z810 u76 76)⟩,⟨(R Z1893 u38 38),Z5726,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6494 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3524,(R Z7063 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z148,Z3738,(R Z7350 u94 94),Z148⟩,⟨Z1295,(R (R Z5052 u12 12) u76 76),Z1295,Z1295⟩,⟨Z2205,(R Z6012 u108 108),Z2205,Z2205⟩,⟨(R u127 Z3057 127),(R Z6675 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3973 u12 12) u76 76),(R (R Z7586 u94 94) u118 118),(R u1 Z421 1)⟩,⟨Z1464,Z5189,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6130,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3198,Z6819,Z3198,Z3198⟩⟩,⟨⟨Z690,(R Z4780 u84 84),(R Z7704 u94 94),Z690⟩,⟨Z1783,Z5528,Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R Z6335 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,(R Z6968 u70 70),Z3327,Z3327⟩⟩,⟨⟨Z963,(R (R Z4960 u12 12) u76 76),Z963,Z963⟩,⟨Z1977,Z5764,Z1977,Z1977⟩,⟨(R u104 Z2891 104),(R (R Z6527 u94 94) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3572,Z7099,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z7123 u94 94) u108 108),(R u1 Z18 1)⟩,⟨Z1142,(R (R Z4983 u12 12) u76 76),Z1142,Z1142⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5858,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6562 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R Z7424 u85 85),(R u1 Z213 1)⟩,⟨Z1330,Z5098,Z1330,Z1330⟩,⟨Z2303,(R (R Z6044 u70 70) u85 85),Z2303,Z2303⟩,⟨Z3101,Z6706,Z3101,Z3101⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4092 u12 12) u76 76),(R Z7634 u94 94),(R Z484 u42 42)⟩,⟨(R Z1525 u22 22),(R Z5258 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2514 49),Z6165,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z6844,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4856,(R Z7739 u118 118),(R u15 Z739 15)⟩,⟨Z1822,Z5607,Z1822,Z1822⟩,⟨Z2694,(R Z6432 u108 108),Z2694,Z2694⟩,⟨Z3403,(R Z6993 u70 70),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,Z7151,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5006 u12 12) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2113 106),Z5942,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2991 u42 42),Z6591,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),Z3832,(R Z7452 u85 85),(R u15 Z315 15)⟩,⟨Z1389,Z5134,Z1389,Z1389⟩,⟨Z2347,(R Z6079 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3128 63),Z6735,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4701,Z7656,(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R Z5309 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,Z6272,Z2541,Z2541⟩,⟨Z3264,(R Z6883 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4910 u12 12) u76 76),(R Z7788 u108 108),(R u79 Z757 79)⟩,⟨(R u104 Z1851 104),Z5701,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2775 u22 22),(R Z6474 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3467,(R (R Z7027 u70 70) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3703,Z7326,(R u65 Z115 65)⟩,⟨Z1268,(R (R Z5034 u12 12) u76 76),Z1268,Z1268⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5986 u94 94),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3019 63),Z6627,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3873,(R Z7567 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1424,Z5155,Z1424,Z1424⟩,⟨(R u102 Z2382 102),Z6106,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3183,(R Z6781 u85 85),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4749 u12 12) u76 76),(R Z7688 u94 94),(R u79 Z659 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5486,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2597 49),(R (R Z6308 u85 85) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3296 127),(R Z6931 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R (R (R Z4931 u12 12) u76 76) u84 84),(R Z7851 u118 118),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u102 Z1899 102),Z5741,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),(R Z6500 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3539,(R Z7069 u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3746,(R Z7357 u108 108),(R Z162 u12 12)⟩,⟨Z1304,(R (R Z5056 u12 12) u76 76),Z1304,Z1304⟩,⟨(R Z2236 u108 108),Z6018,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,(R (R Z6682 u108 108) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4007,Z7593,(R u65 Z434 65)⟩,⟨Z1492,(R Z5210 u84 84),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3215,(R Z6824 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z695,Z4813,(R Z7711 u94 94),Z695⟩,⟨Z1789,Z5536,Z1789,Z1789⟩,⟨Z2652,(R (R Z6344 u85 85) u118 118),Z2652,Z2652⟩,⟨Z3353,(R Z6972 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z4964 u12 12) u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1998 u40 40),Z5777,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6532 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3578,Z7104,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7127 u94 94),(R u65 Z23 65)⟩,⟨(R u88 Z1161 88),(R (R Z4989 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2081 104),Z5867,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2956 113),Z6567,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z258,Z3810,(R Z7430 u85 85),Z258⟩,⟨Z1343,Z5103,Z1343,Z1343⟩,⟨Z2317,(R Z6056 u70 70),Z2317,Z2317⟩,⟨Z3112,(R Z6712 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4109 u12 12) u76 76),(R Z7639 u94 94),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5267 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6236 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R Z6851 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4892,(R Z7757 u118 118),(R u79 Z744 79)⟩,⟨Z1832,Z5648,Z1832,Z1832⟩,⟨(R Z2698 u84 84),Z6440,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3415,(R (R Z6999 u70 70) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R Z7166 u108 108),(R u65 Z65 65)⟩,⟨Z1242,(R (R Z5010 u12 12) u76 76),Z1242,Z1242⟩,⟨(R u106 Z2167 106),(R Z5956 u70 70),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z2997 106),Z6599,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z331 79),Z3842,(R Z7464 u85 85),(R u79 Z331 79)⟩,⟨Z1394,Z5138,Z1394,Z1394⟩,⟨Z2358,(R (R Z6084 u70 70) u108 108),Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z6739,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4734 u12 12) u76 76) u84 84),(R Z7665 u118 118),(R u15 Z621 15)⟩,⟨(R u88 Z1649 88),Z5423,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2546 49),Z6282,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),(R (R Z6890 u70 70) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4916 u12 12) u76 76),(R Z7796 u118 118),(R u15 Z762 15)⟩,⟨Z1860,Z5707,Z1860,Z1860⟩,⟨(R (R Z2779 u22 22) u38 38),Z6480,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3505,(R Z7031 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,Z7333,(R u65 Z126 65)⟩,⟨(R Z1285 u81 81),(R (R Z5044 u12 12) u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨(R u63 Z3031 63),Z6659,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3879,(R Z7576 u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1442 u84 84),Z5168,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u106 Z2387 106),Z6118,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3188,(R Z6790 u85 85),Z3188,Z3188⟩⟩,⟨⟨Z676,Z4756,(R Z7694 u94 94),Z676⟩,⟨(R (R Z1737 u38 38) u42 42),Z5505,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),(R Z6314 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,(R (R Z6943 u70 70) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z922,(R (R (R Z4935 u12 12) u76 76) u84 84),Z922,Z922⟩,⟨(R u102 Z1907 102),Z5746,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2855,(R (R Z6514 u94 94) u108 108),Z2855,Z2855⟩,⟨Z3553,(R Z7074 u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3760,(R Z7389 u108 108),(R Z166 u12 12)⟩,⟨Z1311,(R Z5062 u84 84),Z1311,Z1311⟩,⟨Z2241,(R Z6023 u118 118),Z2241,Z2241⟩,⟨Z3083,(R Z6687 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4053 u12 12) u76 76) u84 84),(R Z7610 u118 118),(R u65 Z446 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5224 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2454,(R Z6150 u108 108),Z2454,Z2454⟩,⟨(R (R Z3227 u94 94) u118 118),Z6828,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z719 u70 70),Z4820,(R (R Z7724 u94 94) u108 108),(R Z719 u70 70)⟩,⟨Z1799,Z5545,Z1799,Z1799⟩,⟨Z2664,Z6402,Z2664,Z2664⟩,⟨Z3372,(R (R Z6977 u70 70) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z980,(R (R Z4968 u12 12) u76 76),Z980,Z980⟩,⟨(R u104 Z2009 104),Z5784,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2917 49),Z6540,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3595,Z7108,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,Z7115,(R u1 Z5 1)⟩,⟨(R Z995 u24 24),(R (R Z4975 u12 12) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5825,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2929 49),(R Z6551 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3765,(R Z7411 u85 85),(R (R Z191 u76 76) u84 84)⟩,⟨Z1317,(R Z5069 u84 84),Z1317,Z1317⟩,⟨(R Z2263 u42 42),(R Z6031 u70 70),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3091,(R Z6695 u118 118),Z3091,Z3091⟩⟩,⟨⟨Z455,(R (R Z4072 u12 12) u76 76),Z7627,Z455⟩,⟨Z1507,(R Z5234 u84 84),Z1507,Z1507⟩,⟨(R Z2478 u40 40),Z6158,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),(R (R Z6834 u94 94) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4847,(R Z7729 u94 94),(R u15 Z726 15)⟩,⟨Z1813,Z5577,Z1813,Z1813⟩,⟨Z2670,(R Z6408 u94 94),Z2670,Z2670⟩,⟨Z3380,(R (R Z6982 u70 70) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7135 u118 118),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4997 u12 12) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2102,Z5872,Z2102,Z2102⟩,⟨Z2972,Z6580,Z2972,Z2972⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3823,(R (R Z7440 u85 85) u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1370,Z5111,Z1370,Z1370⟩,⟨Z2329,(R Z6063 u70 70),Z2329,Z2329⟩,⟨(R Z3121 u108 108),(R Z6721 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4119 u12 12) u76 76),Z7646,(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5299 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6250 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R Z6874 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4901,(R Z7762 u108 108),(R u79 Z749 79)⟩,⟨(R Z1840 u40 40),Z5660,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2719 49),(R Z6450 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3452,(R Z7008 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3683,(R Z7172 u118 118),(R u1 Z90 1)⟩,⟨Z1257,(R (R Z5017 u12 12) u76 76),Z1257,Z1257⟩,⟨(R u106 Z2172 106),(R Z5970 u85 85),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3005 106),(R Z6612 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z349,Z3849,(R (R Z7480 u85 85) u108 108),Z349⟩,⟨Z1401,Z5146,Z1401,Z1401⟩,⟨(R u106 Z2375 106),(R Z6092 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3163 127),Z6767,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4740 u12 12) u76 76),(R Z7681 u108 108),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5444,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6291,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3273 63),(R Z6900 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4922 u12 12) u76 76) u84 84),(R (R Z7844 u108 108) u118 118),(R u79 Z787 79)⟩,⟨Z1886,Z5714,Z1886,Z1886⟩,⟨(R u63 Z2815 63),(R Z6488 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3517,(R (R Z7036 u70 70) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3732,(R Z7344 u94 94),Z139⟩,⟨Z1291,(R (R Z5049 u12 12) u76 76),Z1291,Z1291⟩,⟨Z2198,Z6008,Z2198,Z2198⟩,⟨(R u127 Z3050 127),(R Z6668 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R (R Z7583 u94 94) u108 108),(R u1 Z414 1)⟩,⟨Z1452,Z5185,Z1452,Z1452⟩,⟨(R u106 Z2393 106),(R Z6126 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3195,(R Z6816 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z686,Z4767,(R Z7701 u94 94),Z686⟩,⟨Z1765,Z5518,Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R (R Z6330 u85 85) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,(R Z6961 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z941,(R (R Z4955 u12 12) u76 76),Z941,Z941⟩,⟨(R u102 Z1955 102),Z5752,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6522 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3563,(R Z7096 u94 94),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z7119 u94 94),(R u1 Z9 1)⟩,⟨(R Z1048 u22 22),(R (R Z4979 u12 12) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5834,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u113 Z2940 113),Z6558,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R (R Z7418 u85 85) u108 108),(R u1 Z200 1)⟩,⟨Z1324,Z5088,Z1324,Z1324⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6040 u70 70),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3096,(R Z6702 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4080 u12 12) u76 76),Z7631,(R (R Z481 u12 12) u42 42)⟩,⟨Z1516,(R Z5248 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R Z6162 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R Z6838 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4853,Z7733,(R u15 Z731 15)⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,⟨Z2684,Z6416,Z2684,Z2684⟩,⟨Z3395,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7144,(R u1 Z37 1)⟩,⟨(R u88 Z1218 88),(R (R Z5001 u12 12) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),Z5915,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2988 u42 42),Z6587,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),Z3829,(R (R Z7448 u85 85) u108 108),(R u15 Z305 15)⟩,⟨Z1381,Z5126,Z1381,Z1381⟩,⟨Z2343,(R Z6071 u70 70),Z2343,Z2343⟩,⟨(R u63 Z3125 63),(R Z6728 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4565,(R Z7650 u118 118),(R u15 Z531 15)⟩,⟨Z1619,(R Z5306 u84 84),Z1619,Z1619⟩,⟨(R u113 Z2535 113),Z6256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),(R Z6879 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4907 u12 12) u76 76),(R Z7768 u118 118),(R u79 Z753 79)⟩,⟨Z1847,Z5668,Z1847,Z1847⟩,⟨Z2755,Z6460,Z2755,Z2755⟩,⟨Z3462,(R Z7015 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,(R Z7306 u85 85),(R u1 Z102 1)⟩,⟨Z1264,(R (R Z5030 u12 12) u76 76),Z1264,Z1264⟩,⟨(R u106 Z2182 106),Z5982,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3011 106),Z6620,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3864,(R (R Z7486 u85 85) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1409,Z5152,Z1409,Z1409⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6098 u70 70),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3175,Z6776,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4746 u12 12) u76 76),(R Z7685 u118 118),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6302 u85 85),Z2594,Z2594⟩,⟨(R u127 Z3293 127),(R (R Z6927 u70 70) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4926 u12 12) u76 76) u84 84),(R (R Z7848 u108 108) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5727,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6495 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3525,Z7064,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z153,Z3739,(R (R Z7351 u94 94) u118 118),Z153⟩,⟨Z1298,(R (R Z5053 u12 12) u76 76),Z1298,Z1298⟩,⟨Z2211,Z6013,Z2211,Z2211⟩,⟨(R u127 Z3061 127),(R Z6676 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z3975 u12 12) u76 76),(R Z7587 u94 94),(R u1 Z423 1)⟩,⟨Z1465,Z5190,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z6820,Z3200,Z3200⟩⟩,⟨⟨Z691,(R Z4783 u84 84),(R (R Z7707 u94 94) u108 108),Z691⟩,⟨Z1786,Z5529,Z1786,Z1786⟩,⟨(R u113 Z2636 113),(R Z6336 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3328,(R (R Z6969 u70 70) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z4961 u12 12) u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1989,Z5767,Z1989,Z1989⟩,⟨(R u88 Z2892 88),(R (R Z6528 u94 94) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3574,Z7101,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7124 u94 94),(R u65 Z19 65)⟩,⟨(R Z1150 u24 24),(R (R Z4985 u12 12) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5863,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6563 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3795,(R Z7425 u85 85),(R u65 Z238 65)⟩,⟨(R u82 Z1334 82),Z5100,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2304,(R Z6050 u70 70),Z2304,Z2304⟩,⟨Z3106,Z6707,Z3106,Z3106⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z4100 u12 12) u76 76),(R Z7635 u94 94),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1526 u22 22),(R Z5264 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2515 49),Z6167,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z6845,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4857,Z7740,(R u15 Z741 15)⟩,⟨Z1826,Z5613,Z1826,Z1826⟩,⟨(R Z2695 u84 84),Z6434,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3408,(R (R Z6996 u70 70) u108 108),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7161 u118 118),(R u1 Z44 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5007 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2115 106),Z5950,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2992,Z6592,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z318 15),Z3837,(R Z7453 u85 85),(R u15 Z318 15)⟩,⟨Z1390,Z5135,Z1390,Z1390⟩,⟨Z2348,(R Z6080 u70 70),Z2348,Z2348⟩,⟨(R u63 Z3136 63),Z6736,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4713,Z7657,(R u79 Z556 79)⟩,⟨Z1629,(R Z5311 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2542 49),(R Z6276 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3265 63),(R (R Z6886 u70 70) u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z758,(R (R Z4911 u12 12) u76 76),(R (R Z7789 u108 108) u118 118),Z758⟩,⟨Z1854,Z5703,Z1854,Z1854⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6475 u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3498,(R (R Z7028 u70 70) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R Z7327 u108 108),(R u65 Z116 65)⟩,⟨Z1274,(R (R Z5035 u12 12) u76 76),Z1274,Z1274⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5988 u94 94),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3024 63),Z6628,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3874,Z7568,(R u88 Z385 88)⟩,⟨Z1427,Z5156,Z1427,Z1427⟩,⟨(R u102 Z2383 102),Z6108,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3184,(R (R Z6782 u85 85) u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4750 u12 12) u76 76),(R Z7689 u94 94),(R u79 Z660 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5487,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2598 49),(R Z6310 u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3297 127),(R (R Z6934 u70 70) u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R (R (R Z4932 u12 12) u76 76) u84 84),(R Z7852 u118 118),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u102 Z1901 102),Z5742,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R Z6503 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3540,(R Z7070 u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3756,(R Z7360 u118 118),(R Z163 u12 12)⟩,⟨Z1307,(R Z5059 u84 84),Z1307,Z1307⟩,⟨(R Z2237 u108 108),Z6019,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3074,(R (R Z6683 u108 108) u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4049 u12 12) u76 76),(R Z7595 u118 118),(R u65 Z437 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5214 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u118 118),Z6825,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z704,Z4814,(R Z7720 u94 94),Z704⟩,⟨Z1791,Z5537,Z1791,Z1791⟩,⟨Z2654,(R Z6346 u85 85),Z2654,Z2654⟩,⟨Z3355,(R Z6973 u70 70),Z3355,Z3355⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z4965 u12 12) u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2001 u40 40),Z5779,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6535,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3579,(R Z7105 u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7128,(R u65 Z24 65)⟩,⟨(R u88 Z1162 88),(R (R Z4990 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6568,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3813,(R Z7431 u85 85),(R Z268 u22 22)⟩,⟨Z1356,Z5104,Z1356,Z1356⟩,⟨Z2318,(R (R Z6058 u70 70) u94 94),Z2318,Z2318⟩,⟨Z3115,(R Z6713 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z502,(R (R Z4111 u12 12) u76 76),(R Z7640 u94 94),Z502⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5273 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6242,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),Z6852,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4894,Z7758,(R u79 Z745 79)⟩,⟨Z1833,Z5652,Z1833,Z1833⟩,⟨(R Z2699 u84 84),(R Z6442 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3417,(R Z7000 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3668,(R Z7168 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1248,(R (R Z5011 u12 12) u76 76),Z1248,Z1248⟩,⟨(R u106 Z2168 106),Z5958,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2998,Z6600,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z340 79),Z3843,(R Z7465 u85 85),(R u79 Z340 79)⟩,⟨Z1395,Z5140,Z1395,Z1395⟩,⟨Z2364,(R Z6087 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3152 127),(R Z6743 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4736 u12 12) u76 76),(R Z7673 u108 108),(R u15 Z622 15)⟩,⟨(R u88 Z1650 88),Z5425,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2547 49),Z6284,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),(R Z6891 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4917 u12 12) u76 76),(R Z7809 u108 108),(R u15 Z766 15)⟩,⟨(R u104 Z1863 104),Z5709,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2806,Z6482,Z2806,Z2806⟩,⟨Z3506,(R (R Z7032 u70 70) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R Z7338 u108 108),(R u65 Z127 65)⟩,⟨(R Z1286 u81 81),(R (R Z5045 u12 12) u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2191,Z5994,Z2191,Z2191⟩,⟨(R u63 Z3036 63),Z6660,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3880,Z7577,(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5171,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u102 Z2388 102),Z6120,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3189,(R (R Z6791 u85 85) u118 118),Z3189,Z3189⟩⟩,⟨⟨Z679,Z4757,(R (R Z7695 u94 94) u118 118),Z679⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5506,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2621 113),(R Z6318 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3319,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z924,(R (R (R Z4936 u12 12) u76 76) u84 84),Z924,Z924⟩,⟨Z1911,Z5747,Z1911,Z1911⟩,⟨Z2859,(R (R Z6516 u94 94) u108 108),Z2859,Z2859⟩,⟨Z3557,(R Z7079 u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3761,Z7392,(R Z167 u12 12)⟩,⟨(R Z1312 u18 18),(R Z5063 u84 84),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2247,Z6026,Z2247,Z2247⟩,⟨Z3085,(R Z6688 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4055 u12 12) u76 76) u84 84),Z7611,(R u65 Z447 65)⟩,⟨Z1501,(R Z5225 u84 84),Z1501,Z1501⟩,⟨Z2467,(R Z6151 u108 108),Z2467,Z2467⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6829 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z720 u94 94),Z4823,(R (R (R Z7725 u94 94) u108 108) u118 118),(R Z720 u94 94)⟩,⟨Z1800,Z5550,Z1800,Z1800⟩,⟨Z2665,Z6404,Z2665,Z2665⟩,⟨Z3373,(R Z6978 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z990,(R (R Z4969 u12 12) u76 76),Z990,Z990⟩,⟨(R u104 Z2010 104),Z5785,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2920 49),Z6546,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3596,Z7109,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3604,(R Z7116 u118 118),(R u1 Z6 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z4976 u12 12) u76 76),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5828,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2930 49),(R Z6552 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3767,(R (R Z7412 u85 85) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1318,(R Z5070 u84 84),Z1318,Z1318⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6032 u70 70),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3093,(R Z6696 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z459,(R (R Z4076 u12 12) u76 76),(R Z7628 u118 118),Z459⟩,⟨Z1510,(R Z5235 u84 84),Z1510,Z1510⟩,⟨(R Z2479 u40 40),Z6159,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3235 63),(R Z6835 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4848,(R (R Z7730 u94 94) u118 118),(R u15 Z727 15)⟩,⟨Z1814,Z5583,Z1814,Z1814⟩,⟨Z2671,Z6410,Z2671,Z2671⟩,⟨Z3392,(R (R (R Z6987 u70 70) u94 94) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3644,Z7136,(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4998 u12 12) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2104 u42 42),(R Z5879 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2978,(R Z6582 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3826,(R (R Z7441 u85 85) u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨Z1371,Z5112,Z1371,Z1371⟩,⟨Z2338,(R Z6064 u70 70),Z2338,Z2338⟩,⟨(R Z3122 u108 108),(R Z6722 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z512,(R (R Z4120 u12 12) u76 76),(R Z7647 u108 108),Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5301 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6252 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),(R Z6875 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4903,(R Z7764 u118 118),(R u79 Z750 79)⟩,⟨(R Z1843 u40 40),Z5661,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2738 113),(R Z6452 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,(R Z7012 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R Z7295 u85 85),(R u1 Z91 1)⟩,⟨Z1259,(R (R Z5018 u12 12) u76 76),Z1259,Z1259⟩,⟨(R u106 Z2179 106),Z5978,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3007 106),Z6615,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z353,Z3854,(R (R (R Z7481 u85 85) u108 108) u118 118),Z353⟩,⟨Z1403,Z5147,Z1403,Z1403⟩,⟨(R u102 Z2376 102),(R (R Z6094 u70 70) u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3164 127),(R Z6768 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4741 u12 12) u76 76),Z7682,(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5453,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z6292,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),(R Z6920 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4923 u12 12) u76 76) u84 84),(R Z7845 u108 108),(R u79 Z788 79)⟩,⟨Z1887,Z5715,Z1887,Z1887⟩,⟨(R u63 Z2820 63),Z6491,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3521,Z7055,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R (R Z7348 u94 94) u108 108),Z141⟩,⟨Z1292,(R (R Z5050 u12 12) u76 76),Z1292,Z1292⟩,⟨Z2203,(R Z6010 u108 108),Z2203,Z2203⟩,⟨(R u127 Z3051 127),Z6672,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R Z7584 u94 94),(R u1 Z415 1)⟩,⟨Z1454,Z5187,Z1454,Z1454⟩,⟨(R u102 Z2394 102),(R Z6127 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3196,Z6817,Z3196,Z3196⟩⟩,⟨⟨Z688,(R Z4770 u84 84),(R Z7702 u94 94),Z688⟩,⟨Z1770,Z5521,Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R (R Z6332 u85 85) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,(R (R Z6966 u70 70) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z960,(R (R Z4956 u12 12) u76 76),Z960,Z960⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5762,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6525 u94 94) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3564,Z7097,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7120 u94 94),(R u1 Z12 1)⟩,⟨Z1129,(R (R Z4980 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5853,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2943 113),Z6559,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R Z7422 u85 85),(R u1 Z201 1)⟩,⟨(R u82 Z1328 82),Z5090,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2295,(R (R Z6042 u70 70) u85 85),Z2295,Z2295⟩,⟨Z3097,(R Z6703 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4081 u12 12) u76 76),(R Z7632 u118 118),(R (R Z482 u12 12) u42 42)⟩,⟨Z1519,(R Z5255 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2510 49),(R Z6163 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),Z6839,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4854,(R Z7736 u108 108),(R u15 Z732 15)⟩,⟨Z1820,Z5597,Z1820,Z1820⟩,⟨Z2687,Z6428,Z2687,Z2687⟩,⟨Z3397,(R (R Z6991 u70 70) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7149,(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5002 u12 12) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2110 106),Z5930,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2989 u42 42),Z6588,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z3830,(R Z7449 u85 85),(R u15 Z308 15)⟩,⟨Z1387,Z5127,Z1387,Z1387⟩,⟨Z2344,(R Z6072 u70 70),Z2344,Z2344⟩,⟨(R u63 Z3126 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4680,Z7651,(R u79 Z550 79)⟩,⟨Z1622,(R Z5307 u84 84),Z1622,Z1622⟩,⟨(R u113 Z2537 113),Z6260,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3262 127),(R Z6881 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4908 u12 12) u76 76),(R Z7771 u108 108),(R u79 Z754 79)⟩,⟨Z1848,Z5669,Z1848,Z1848⟩,⟨Z2764,Z6464,Z2764,Z2764⟩,⟨Z3464,(R (R Z7025 u70 70) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3699,Z7320,(R u1 Z103 1)⟩,⟨Z1265,(R (R Z5032 u12 12) u76 76),Z1265,Z1265⟩,⟨(R (R u106 Z2183 106) u108 108),Z5984,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3013,(R Z6623 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3866,(R Z7487 u85 85),(R (R Z377 u24 24) u40 40)⟩,⟨Z1412,Z5153,Z1412,Z1412⟩,⟨(R u106 Z2380 106),(R Z6099 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3177,(R Z6777 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4747 u12 12) u76 76),Z7686,(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5465,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6304 u85 85),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3294 127),(R Z6928 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4927 u12 12) u76 76) u84 84),(R Z7849 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z5729,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6496 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3536,(R Z7066 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z157,Z3742,(R Z7352 u94 94),Z157⟩,⟨Z1300,(R (R Z5054 u12 12) u76 76),Z1300,Z1300⟩,⟨Z2212,Z6015,Z2212,Z2212⟩,⟨(R u127 Z3062 127),(R Z6679 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z3976 u12 12) u76 76),Z7589,(R u1 Z426 1)⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z6821,Z3201,Z3201⟩⟩,⟨⟨Z693,Z4799,(R Z7708 u94 94),Z693⟩,⟨Z1787,Z5531,Z1787,Z1787⟩,⟨Z2645,(R Z6338 u85 85),Z2645,Z2645⟩,⟨Z3351,(R Z6970 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z4962 u12 12) u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1990,Z5774,Z1990,Z1990⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6529 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3575,(R Z7102 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7125 u94 94),(R u65 Z20 65)⟩,⟨(R Z1153 u24 24),(R (R Z4987 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2073 104),Z5864,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2953 113),(R Z6564 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3799,(R Z7426 u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1337 u94 94),Z5101,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2313,(R Z6052 u70 70),Z2313,Z2313⟩,⟨Z3108,Z6708,Z3108,Z3108⟩⟩,⟨⟨Z491,(R (R Z4104 u12 12) u76 76),(R Z7637 u94 94),Z491⟩,⟨Z1553,(R Z5265 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z6168,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),(R Z6846 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4858,(R Z7743 u108 108),(R u79 Z742 79)⟩,⟨Z1827,Z5630,Z1827,Z1827⟩,⟨(R Z2696 u84 84),Z6436,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3412,(R Z6997 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R Z7163 u108 108),(R u65 Z63 65)⟩,⟨Z1235,(R (R Z5008 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2121,(R Z5954 u70 70),Z2121,Z2121⟩,⟨(R u106 Z2994 106),(R Z6595 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z320 15),Z3840,(R Z7462 u85 85),(R u15 Z320 15)⟩,⟨Z1392,Z5136,Z1392,Z1392⟩,⟨Z2351,(R (R Z6082 u70 70) u108 108),Z2351,Z2351⟩,⟨(R u63 Z3137 63),(R Z6737 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4731,Z7659,(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R Z5312 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2543 49),Z6279,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3266 63),(R Z6888 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4913 u12 12) u76 76),Z7791,(R u15 Z760 15)⟩,⟨(R u104 Z1856 104),Z5704,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6476 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3500,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7331,(R u65 Z117 65)⟩,⟨(R Z1282 u81 81),(R (R Z5042 u12 12) u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u106 Z2187 106),Z5990,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3025 63),(R Z6654 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3875,Z7574,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1433,Z5166,Z1433,Z1433⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6110 u85 85),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3185,(R Z6783 u85 85),Z3185,Z3185⟩⟩,⟨⟨Z669,(R Z4751 u84 84),(R (R Z7692 u94 94) u108 108),Z669⟩,⟨(R Z1735 u38 38),Z5501,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2606 49),(R Z6311 u85 85),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3300 127),(R (R Z6936 u70 70) u85 85),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R (R Z4933 u12 12) u76 76) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u102 Z1905 102),Z5743,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R Z6504 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3542,(R (R Z7071 u85 85) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z164,Z3758,Z7361,Z164⟩,⟨(R Z1309 u18 18),(R Z5060 u84 84),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2238 u108 108),Z6020,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3079,(R (R Z6684 u108 108) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4051 u12 12) u76 76),Z7596,(R u65 Z440 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5218 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6826,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z710,Z4815,(R (R Z7721 u94 94) u118 118),Z710⟩,⟨Z1796,Z5538,Z1796,Z1796⟩,⟨Z2660,(R Z6347 u85 85),Z2660,Z2660⟩,⟨Z3357,(R Z6974 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z978,(R (R Z4966 u12 12) u76 76),Z978,Z978⟩,⟨(R Z2002 u40 40),Z5782,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,Z6536,Z2912,Z2912⟩,⟨Z3589,Z7106,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7129,(R u65 Z25 65)⟩,⟨(R u88 Z1165 88),(R (R Z4991 u12 12) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2095,Z5869,Z2095,Z2095⟩,⟨Z2961,Z6571,Z2961,Z2961⟩⟩,⟨⟨(R Z269 u38 38),Z3814,(R Z7433 u85 85),(R Z269 u38 38)⟩,⟨Z1364,Z5105,Z1364,Z1364⟩,⟨Z2319,(R (R Z6059 u70 70) u94 94),Z2319,Z2319⟩,⟨(R Z3118 u108 108),(R Z6715 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4112 u12 12) u76 76),(R (R Z7641 u94 94) u118 118),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5275 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6244,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z6853,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4897,(R Z7759 u108 108),(R u79 Z746 79)⟩,⟨Z1834,Z5653,Z1834,Z1834⟩,⟨Z2700,(R Z6444 u118 118),Z2700,Z2700⟩,⟨Z3418,(R (R Z7004 u70 70) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,Z7169,(R u65 Z70 65)⟩,⟨Z1251,(R (R Z5013 u12 12) u76 76),Z1251,Z1251⟩,⟨(R u106 Z2169 106),Z5959,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3001 106),Z6607,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z341 79),Z3845,(R (R Z7466 u85 85) u118 118),(R u79 Z341 79)⟩,⟨Z1396,Z5143,Z1396,Z1396⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6088 u70 70),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3153 127),Z6744,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4737 u12 12) u76 76),(R Z7678 u108 108),(R u15 Z630 15)⟩,⟨(R Z1655 u94 94),Z5428,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6286 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),(R Z6893 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4918 u12 12) u76 76),(R Z7817 u118 118),(R u15 Z767 15)⟩,⟨(R Z1868 u108 108),Z5711,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2808 63),Z6484,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3508,(R Z7033 u70 70),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3727,(R Z7341 u118 118),(R u65 Z128 65)⟩,⟨(R Z1287 u81 81),(R (R Z5046 u12 12) u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2192,Z5996,Z2192,Z2192⟩,⟨(R u63 Z3037 63),Z6663,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,Z3881,(R Z7578 u94 94),Z406⟩,⟨(R (R Z1445 u76 76) u84 84),Z5178,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2390,Z6122,Z2390,Z2390⟩,⟨Z3190,(R Z6792 u85 85),Z3190,Z3190⟩⟩,⟨⟨Z682,Z4763,(R Z7696 u94 94),Z682⟩,⟨(R u106 Z1753 106),Z5508,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2622 113),(R Z6319 u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,(R (R Z6945 u70 70) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z936,(R (R Z4952 u12 12) u76 76),Z936,Z936⟩,⟨Z1923,Z5749,Z1923,Z1923⟩,⟨Z2860,(R Z6519 u94 94),Z2860,Z2860⟩,⟨Z3559,(R (R Z7080 u85 85) u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3762,(R Z7395 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1313 u18 18),(R Z5065 u84 84),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2248,Z6027,Z2248,Z2248⟩,⟨Z3086,Z6690,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4056 u12 12) u76 76) u84 84),(R Z7624 u108 108),(R u65 Z449 65)⟩,⟨Z1503,(R Z5227 u84 84),Z1503,Z1503⟩,⟨(R Z2475 u40 40),(R Z6152 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6830 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4825,(R (R Z7726 u94 94) u108 108),(R (R Z721 u70 70) u94 94)⟩,⟨Z1808,Z5560,Z1808,Z1808⟩,⟨Z2666,(R Z6405 u94 94),Z2666,Z2666⟩,⟨Z3375,(R Z6979 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R (R Z4971 u12 12) u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2015,Z5788,Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z6547,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3598,Z7110,Z3598,Z3598⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35871 ok35871)
