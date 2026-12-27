import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s28965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 909830483788398640) (lf 57349)) (node (lf 6715398561535624495238) (lf 864791188308672536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519691862294538) (lf 860278797688422412) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323209264) (lf 1044957723190165586) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 2885787659) (lf 95668450738200) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622097) (lf 1116978477548830748) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433477) (lf 1044957719029415956) (lf 7852433477) (lf 7852433477)) (node (lf 1153058410315284712) (lf 765688905688498188) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10470203538) (lf 10939662414) (lf 10470203538) (lf 10470203538)) (node (lf 1515577) (lf 837769591886659638) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 860288695306485802) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056415) (lf 7231925398996240449556) (lf 2056415) (lf 2056415))) (node (node (lf 6936696433977169445004) (lf 95663954444304) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551351550108) (lf 136347495694420) (lf 138551351550108) (lf 138551351550108)) (node (lf 7986798631) (lf 1004411580903374904) (lf 7986798631) (lf 7986798631)) (node (lf 3391789) (lf 945863679390810148) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3309929) (lf 1098993765584617520) (lf 1335443)) (node (lf 7181033515) (lf 136347495546904) (lf 7181033515) (lf 7181033515)) (node (lf 1613965) (lf 882782499154460684) (lf 1613965) (lf 1613965)) (node (lf 16846315731) (lf 6936606350433440595976) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246859) (lf 819744752848519196) (lf 10537246859) (lf 10537246859)) (node (lf 1089971177395601554) (lf 102265856589882) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116066455) (lf 103358321360932) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 6936804511016068513804) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 117660831187030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780456) (lf 981886979388637242) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843877) (lf 105015306240048) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 9003001981259928535060) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 105559559241744) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 138546787516512) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621361844068098148) (lf 990896933999181884) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522871) (lf 801731996492890150) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 9002857885863061717048) (lf 13221601413)) (node (lf 4093992973) (lf 7516979224) (lf 4093992973) (lf 4093992973)) (node (lf 50033618231379) (lf 1098983321835044876) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105316) (lf 6789167505832317108232) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 26939175837705) (lf 11275624560) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825508373) (lf 11275206740) (lf 3825508373) (lf 3825508373)) (node (lf 1549304248956272724) (lf 120952655151140) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139105067245789) (lf 81367081975828) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361555) (lf 100059182202896) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 963875879816708160) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 120959097602096) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 1044928579017981988) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 119854284357648) (lf 2214830097) (lf 2214830097)) (node (lf 1459212463387459588) (lf 122604673597448) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846266603) (lf 1004423676336767044) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 1062942977795948586) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 11275624515) (lf 9003056050843736145988) (lf 11208417415)) (node (lf 26941189349415) (lf 8043645193033766928412) (lf 26941189349415) (lf 26941189349415)) (node (lf 981902380672499858) (lf 828743701672427540) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 747674506507878412) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 100066497790006) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 837765195719196718) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956382669815962) (lf 1004406082137194534) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9335178535360133824700) (lf 6789167512429386874900) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384569869) (lf 95668786282512) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575901) (lf 117654187327566) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 882810542271004722) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 882803388063301668) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 1134992876326060056) (lf 1400995) (lf 1400995)) (node (lf 1630405) (lf 1004418174752014344) (lf 1630405) (lf 1630405)) (node (lf 138554371817700) (lf 1044957722384859206) (lf 138554371817700) (lf 138554371817700)) (node (lf 3359055) (lf 882803388063301680) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 90119) (lf 3473761) (lf 1062952873400696880) (lf 90119)) (node (lf 8486322024707295297670) (lf 102260219002904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 1004396184787566604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679219) (lf 1062970465587028060) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 10939432984) (lf 10403029131) (lf 10403029131)) (node (lf 7583834161) (lf 981880387553411118) (lf 7583834161) (lf 7583834161)) (node (lf 51132995510293) (lf 1098983322371915796) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315186360) (lf 8707628891700623392780) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 117660831105108) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 100062001217590) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 891817740988891178) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 9002839851673342902292) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 864791188308672528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 1135043453861691476) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 1062972119954849848) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 1098986069003108388) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1099005860212703280) (lf 1409359877)) (node (lf 837765199679471754) (lf 6443139096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906611397) (lf 909804096918732812) (lf 15906611397) (lf 15906611397)) (node (lf 68727597867123) (lf 666607514862911496) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 89620667432988) (lf 3154255887) (lf 3154255887)) (node (lf 3825623077) (lf 981890283158061120) (lf 3825623077) (lf 3825623077)) (node (lf 1108007568553853078) (lf 107764957872164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 7305757406889440149516) (lf 2072701) (lf 2072701))) (node (node (lf 1677893641) (lf 1135026963804553306) (lf 1677893641) (lf 1677893641)) (node (lf 136352328261800) (lf 102262098362426) (lf 136352328261800) (lf 136352328261800)) (node (lf 942183) (lf 122608163455024) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 91262686642212) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 5637783568) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 122607492390962) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712016101) (lf 1044957721713770556) (lf 16712016101) (lf 16712016101)) (node (lf 3473723) (lf 891803990382477350) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 8707755018878469062716) (lf 1006706695)) (node (lf 3288637453) (lf 138546787516440) (lf 3288637453) (lf 3288637453)) (node (lf 63228026216531) (lf 860278798225293332) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 882780298319101960) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035244966473436872712) (lf 864786796906020910) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 7852236837) (lf 117659019378774) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278219) (lf 127558314950692) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 882786895388770324) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 5637341200) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 9298140903429819285568) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 127558314950704) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 101158828245028) (lf 3326221) (lf 3326221))) (node (node (lf 4362346521) (lf 136347495694352) (lf 4362346521) (lf 4362346521)) (node (lf 1876165) (lf 74773166424072) (lf 1876165) (lf 1876165)) (node (lf 16040943787) (lf 1062957277017636932) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 6936804527508742930474) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 95668450738192) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 85768350056476) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820755) (lf 882810540257738772) (lf 6241820755) (lf 6241820755)) (node (lf 66528306077753) (lf 828739301008506892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 102265520914490) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 95663149400110) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 1004418176765280294) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 828743699055116308) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 11274977296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499741) (lf 138546787385422) (lf 499741) (lf 499741)) (node (lf 16443580645) (lf 1004411580500721714) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 846777889042399268) (lf 3490077) (lf 3490077))) (node (node (lf 10846928735012479320070) (lf 11274928152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630345) (lf 1044957718224109576) (lf 1630345) (lf 1630345)) (node (lf 7584210991) (lf 1099000917913403462) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 1044932977064558640) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1044942872669356080) (lf 1106053)) (node (lf 128105521160329) (lf 963875879145439256) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663117) (lf 801717705861644300) (lf 1663117) (lf 1663117)) (node (lf 8255332403) (lf 1062977062656868447) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 10939531288) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 100066833104950) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 105014769303588) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 846753699786522636) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659603) (lf 13087014996) (lf 5838659603) (lf 5838659603)) (node (lf 8120705081) (lf 100063075106870) (lf 8120705081) (lf 8120705081)) (node (lf 778331) (lf 1004423674591936554) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 7748515297854340235284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 1116992771199516688) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 117655261151318) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 882808887433527356) (lf 16577781959) (lf 16577781959)) (node (lf 3375413) (lf 1062970465587003428) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 9002839868166017318962) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 981902372551442456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062970471896088716) (lf 990868890211549196) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389566549) (lf 765686706262540296) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301985295) (lf 95668787241006) (lf 5301985295) (lf 5301985295)) (node (lf 4094058517) (lf 1135012670488936512) (lf 4094058517) (lf 4094058517)) (node (lf 5839167513) (lf 108858027065380) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366109) (lf 8707709956493916209164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84626873552489231146975240) (lf 136352529055840) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 105558754050112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 108858027065392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1062940778772611108) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 119852807913488) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 134155384815679) (lf 614467) (lf 614467)) (node (lf 1117020816129425576) (lf 1099000917242314812) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 6936804525309719674918) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 9003002003250161090620) (lf 4764917767)) (node (lf 7315267597) (lf 92369446633500) (lf 7315267597) (lf 7315267597)) (node (lf 102157552558725185994768402) (lf 1004396185324437524) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 9002812823478508863496) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 95663149309998) (lf 5570207763) (lf 5570207763)) (node (lf 11363716799950966112292) (lf 11275206752) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 67626072694859) (lf 134153237332004) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527069) (lf 1062930883167944724) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698373275) (lf 136347495104528) (lf 14698373275) (lf 14698373275)) (node (lf 4362575931) (lf 1116998268758130752) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 129757338239024) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 111055640854564) (lf 3490065) (lf 3490065))) (node (node (lf 6510092321) (lf 1135043453861691408) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 860290892048072712) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 1099000917779185732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260743) (lf 8707709972986590625834) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188959098322862084) (lf 10939432976) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 855780147877691534) (lf 85769423847452) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 1004411578487455764) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943288) (lf 990868890009763852) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5704425491) (lf 105564055650368) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669479) (lf 95665028497454) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 1062972118746890278) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 909808493555744788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 11275206672) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 117655261069396) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 1044957721042681906) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 1098979471933243428) (lf 3440927) (lf 3440927))) (node (node (lf 100617059377319) (lf 11275075608) (lf 100617059377319) (lf 100617059377319)) (node (lf 1908873) (lf 1098983321566609416) (lf 1908873) (lf 1908873)) (node (lf 131407344877742) (lf 1044946171204460618) (lf 131407344877742) (lf 131407344877742)) (node (lf 3342675) (lf 882806686598234160) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1062960569982206000) (lf 1138823)) (node (lf 127555698237576) (lf 1116998268757737496) (lf 127555698237576) (lf 127555698237576)) (node (lf 14832722061) (lf 846753699987947532) (lf 14832722061) (lf 14832722061)) (node (lf 16443662547) (lf 1099008066416705644) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957195) (lf 136352529055768) (lf 1140957195) (lf 1140957195)) (node (lf 133603213631667) (lf 1135007172930797622) (lf 133603213631667) (lf 133603213631667)) (node (lf 5839052823) (lf 105015306240036) (lf 5839052823) (lf 5839052823)) (node (lf 16980599003) (lf 1044912086343614476) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 136352529055828) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 864793388674187322) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 1062942977796333610) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 9002902902068126203924) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 1116994970222805008) (lf 778263) (lf 778263)) (node (lf 96718788228421268288241696) (lf 119854284406874) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 1004411581171810364) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 1099008059235991588) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 9002893911361545863218) (lf 4630814725)) (node (lf 7315267627) (lf 1135024762163740696) (lf 7315267627) (lf 7315267627)) (node (lf 12322920488879339945998) (lf 1044957718492545036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982863588) (lf 846751500763168776) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9346855575561) (lf 11275624532) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852154901) (lf 138549740404814) (lf 7852154901) (lf 7852154901)) (node (lf 8120967253) (lf 115461539381284) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658288700) (lf 8707854071681992327180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 1135043456478969976) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 105559559405632) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 122609103093808) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 846770192460890148) (lf 3326211) (lf 3326211))) (node (node (lf 1826959) (lf 138546787287056) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 666607518017028104) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 1004413780731969604) (lf 7449960523) (lf 7449960523)) (node (lf 3506497) (lf 828755793683021866) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 8707809066472044118084) (lf 11208302727)) (node (lf 7315365901) (lf 819740899725983772) (lf 7315365901) (lf 7315365901)) (node (lf 133605361377491) (lf 860285395295158292) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 666609713886167052) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 1135002774548742190) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 138549740404848) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 860285396503117862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 8707610881700160389140) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129505521685) (lf 85767544340496) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124061) (lf 6443139150) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 860288695843356722) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 129749620228132) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 981870486713761816) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 1004411577682149384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389533805) (lf 1004418178912763974) (lf 8389533805) (lf 8389533805)) (node (lf 3195211) (lf 8707908131370195288106) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11342520455) (lf 136350381572112) (lf 11342520455) (lf 11342520455)) (node (lf 8781505959233624260750) (lf 9298140883638609985564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1004418175557320724) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283625) (lf 6272640659568023879692) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5704491029) (lf 105564055928896) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 95665028595758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861204) (lf 93464864096298) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105567) (lf 1062930883168043028) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 837765192095219728) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565801365660) (lf 119854284357716) (lf 105565801365660) (lf 105565801365660)) (node (lf 7986815079) (lf 1099000916571226162) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 990895278289027108) (lf 3162407) (lf 3162407))) (node (node (lf 127005875314855) (lf 864786790262095896) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081278475) (lf 1004384090159480844) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926084153393) (lf 1099000918181838922) (lf 70926084153393) (lf 70926084153393)) (node (lf 3178845) (lf 1062950674377408560) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 945859281344233520) (lf 90117)) (node (lf 8486322024707362447522) (lf 100061195714584) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 747674510333100044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132188991536) (lf 1062972121699680338) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 5033271307) (lf 100066497314840) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446959) (lf 1134992876326748188) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818709) (lf 1062954525352886292) (lf 5704818709) (lf 5704818709)) (node (lf 9445854497302812360888) (lf 6567806579146423091212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10000416900) (lf 138549404860494) (lf 10000416900) (lf 10000416900)) (node (lf 4362543159) (lf 864791189650931766) (lf 4362543159) (lf 4362543159)) (node (lf 16980353243) (lf 1004403883382341674) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 8707664924895688933396) (lf 2056383) (lf 2056383))) (node (node (lf 8117288054694580748428) (lf 95665028186128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 138546787385428) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 1004418177973239864) (lf 6912794663) (lf 6912794663)) (node (lf 3457325) (lf 990899676335603748) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 1062970465587003440) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 138546787237912) (lf 102816082649227) (lf 102816082649227)) (node (lf 1941725) (lf 1004410478438940684) (lf 1941725) (lf 1941725)) (node (lf 16846315699) (lf 7231754255613330292744) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 837759151358033948) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376418857106) (lf 105564391194688) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553951430) (lf 105015977410596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 8707691942095406694412) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910037) (lf 117658683834454) (lf 1677910037) (lf 1677910037)) (node (lf 136352328261814) (lf 102261024522298) (lf 136352328261814) (lf 136352328261814)) (node (lf 876645) (lf 105015708942384) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 8707908119275567382548) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 105560632983568) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 1135043453861691488) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712016103) (lf 990895278490615868) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 828753594659766310) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 8117450201319434911804) (lf 13221666949)) (node (lf 7315365931) (lf 136347495694360) (lf 7315365931) (lf 7315365931)) (node (lf 63227757764691) (lf 1099000914021089292) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023543) (lf 8707628889501600137224) (lf 2023543) (lf 2023543))) (node (node (lf 26940249612297) (lf 138549740724348) (lf 26940249612297) (lf 26940249612297)) (node (lf 7852204069) (lf 136350717116500) (lf 7852204069) (lf 7852204069)) (node (lf 1549291054145634328) (lf 122610311200804) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139105067245757) (lf 801722100888141844) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361547) (lf 102258473893904) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 963875880890449984) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 120952655151152) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 1062942977795899428) (lf 3260681) (lf 3260681))) (node (node (lf 4362346525) (lf 1117012562409111568) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 1004393985495842824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 1044942878508122180) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 1098971775351783466) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 10938941456) (lf 9003074066341757288518) (lf 13355901063)) (node (lf 25841409253391) (lf 864776896805077020) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 1004403881905946644) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147497) (lf 765688905285795852) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 864786791604420654) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 1004410480183771174) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 8707628896098669903892) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85835946946058649289785356) (lf 100066832859152) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389140541) (lf 119853210615886) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 882803389875388466) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 990889780730806308) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 100066832859160) (lf 1466531) (lf 1466531)) (node (lf 15637995717) (lf 990866691188293640) (lf 15637995717) (lf 15637995717)) (node (lf 1957999) (lf 1062958370959122502) (lf 1957999) (lf 1957999)) (node (lf 3440975) (lf 909824986230177840) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155655) (lf 3490145) (lf 1098981670956531760) (lf 155655)) (node (lf 101716168335497) (lf 102262098051096) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663173) (lf 105012756086796) (lf 1663173) (lf 1663173)) (node (lf 7986896979) (lf 1062972122370768988) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476770955) (lf 13086916632) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 95668786823214) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045589) (lf 1099000914557960212) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410180968632) (lf 9002776796880513089548) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3691192343) (lf 119852807913507) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 963870381587464246) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 891806191083634730) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 8117414150532183326740) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615890572) (lf 100061195714576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581247) (lf 981902372954128470) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 1098983324787834936) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 1062958370958917668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 1099008059235991600) (lf 2483101701)) (node (lf 1053944579064422562) (lf 7516880920) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832672909) (lf 1004413776973873164) (lf 14832672909) (lf 14832672909)) (node (lf 8121131123) (lf 6567707497755597504520) (lf 8121131123) (lf 8121131123))) (node (node (lf 5301739535) (lf 89620667564060) (lf 5301739535) (lf 5301739535)) (node (lf 3825623061) (lf 105564391342144) (lf 3825623061) (lf 3825623061)) (node (lf 9076798001593970114710) (lf 107758515421220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084829) (lf 7453331359479384997900) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3825410069) (lf 10939662432) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1116994970223116346) (lf 1531963) (lf 1531963)) (node (lf 843843) (lf 107764957872176) (lf 843843) (lf 843843)) (node (lf 17249018049) (lf 828753594659684388) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 6443089936) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 122608834625599) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899561) (lf 1062954528037240892) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 945847186716229670) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 8707809062073997606972) (lf 1543577607)) (node (lf 7315267621) (lf 1135043453861691416) (lf 7315267621) (lf 7315267621)) (node (lf 50033618214931) (lf 747678908379611156) (lf 50033618214931) (lf 50033618214931)) (node (lf 113038991888536552793096246) (lf 1062924286098276360) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10035244966473436856328) (lf 95668451000366) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 7852236821) (lf 1135024765116842070) (lf 7852236821) (lf 7852236821)) (node (lf 51133398278171) (lf 129755190755364) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224719037) (lf 945837291111481364) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 119852807421968) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 105560633245760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 129749620351024) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 103358119936036) (lf 3375377) (lf 3375377))) (node (node (lf 6509830169) (lf 138546787385360) (lf 6509830169) (lf 6509830169)) (node (lf 1613957) (lf 122604673695752) (lf 1613957) (lf 1613957)) (node (lf 16846250187) (lf 1062957271447494724) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 8707691958588081111082) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271623) (lf 102265520603152) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384971431) (lf 963856087936303132) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 882786897200971796) (lf 5704933445) (lf 5704933445)) (node (lf 8121131065) (lf 846753699786424332) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161436819) (lf 102265521045562) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 963865983540953134) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 1004423674323501094) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 846758097833033748) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 117659019165712) (lf 86322065875085) (lf 86322065875085)) (node (lf 1024061) (lf 1135043453861691470) (lf 1024061) (lf 1024061)) (node (lf 15638241477) (lf 1004413779524010034) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 882806686598234148) (lf 3522845) (lf 3522845))) (node (node (lf 10847144912193109418018) (lf 11274977304) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15637995657) (lf 1062954524547579912) (lf 15637995657) (lf 15637995657)) (node (lf 7449731119) (lf 1004418179181199434) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 1062947375842476080) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1062957271447273520) (lf 1138821)) (node (lf 101166412513416) (lf 981890277923356696) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906463941) (lf 1004400582834143244) (lf 15906463941) (lf 15906463941)) (node (lf 7718199347) (lf 1062977070374420584) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 13087014936) (lf 13624500363) (lf 13624500363)) (node (lf 3959873587) (lf 963870387090407478) (lf 3959873587) (lf 3959873587)) (node (lf 7986667603) (lf 122606955348004) (lf 7986667603) (lf 7986667603)) (node (lf 8255135803) (lf 882782497342357516) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659591) (lf 10939662420) (lf 5838659591) (lf 5838659591)) (node (lf 8120639513) (lf 1116992771199860790) (lf 8120639513) (lf 8120639513)) (node (lf 778327) (lf 1044940128319766570) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 8117450179329202356244) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 102260219002896) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 1117010363385905238) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1004410481660166204) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 1098999263142838308) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8117414167024857743410) (lf 4630618117)) (node (lf 3288686629) (lf 117654187327512) (lf 3288686629) (lf 3288686629)) (node (lf 61028197556295) (lf 1004423672578670604) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389332) (lf 74770012209160) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222795) (lf 102265857007674) (lf 11745222795) (lf 11745222795)) (node (lf 7852236851) (lf 11274977358) (lf 7852236851) (lf 7852236851)) (node (lf 8120967255) (lf 122608834625572) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366077) (lf 9002857861673805905932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 138549404860512) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 105559559356480) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 122608834625584) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 93461709930532) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 6443139088) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 860264503768612872) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 891820484734795844) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 8707709970787567370278) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 8707908141265799938108) (lf 4765048839)) (node (lf 4093943821) (lf 1134999475544096796) (lf 4093943821) (lf 4093943821)) (node (lf 102158438002440724053245970) (lf 105013292957716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 8707691939896383438856) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 95668451147822) (lf 5570224147) (lf 5570224147)) (node (lf 11363716799950966112276) (lf 136350717116512) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 50033349713947) (lf 134155384815652) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527037) (lf 1098959680723779604) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 138546786795536) (lf 1286173) (lf 1286173)) (node (lf 499771) (lf 1135012667536048192) (lf 499771) (lf 499771)) (node (lf 7315726437) (lf 134153237332016) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 115454224236580) (lf 3522833) (lf 3522833))) (node (node (lf 12953329821) (lf 92369445945368) (lf 12953329821) (lf 12953329821)) (node (lf 12027664488512300269574) (lf 1004406080123928584) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 909835982755938374) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 9002857878166480322602) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188963496369373188) (lf 119857706909712) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071961176664260774) (lf 1116978477548601372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 909808494965243924) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554793) (lf 1044912086343516172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946361877) (lf 105564055699520) (lf 1946361877) (lf 1946361877)) (node (lf 100617327796375) (lf 1116988373153251374) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 1098983323579875366) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 945837291111579668) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 136350717116432) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472891) (lf 1117010363385823316) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008067021611204) (lf 1062954527366152242) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473695) (lf 882808885621522468) (lf 3473695) (lf 3473695))) (node (node (lf 96218610196615) (lf 11275206680) (lf 96218610196615) (lf 96218610196615)) (node (lf 127556637982856) (lf 1099000913752653832) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129856946281) (lf 1044957722653294666) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178841) (lf 891813885987192880) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1098989367538040880) (lf 1204359)) (node (lf 1400875) (lf 5637783576) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 846753702135431180) (lf 15906463885) (lf 15906463885)) (node (lf 16443662515) (lf 5460866824533992112136) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957189) (lf 138549404860440) (lf 1140957189) (lf 1140957189)) (node (lf 133602945163411) (lf 864793394311331898) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 122607492284452) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 1062926485121531916) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 138546787287075) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 9298023806540972556346) (lf 136901614297257) (lf 136901614297257)) (node (lf 8657838173) (lf 1062972119015325738) (lf 8657838173) (lf 8657838173)) (node (lf 8658067521) (lf 8707809040083765051412) (lf 8658067521) (lf 8658067521))) (node (node (lf 778255) (lf 105558753935376) (lf 778255) (lf 778255)) (node (lf 96718788228421268288176160) (lf 1117012562409160794) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1621357445551800420) (lf 1004413780195098684) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424567) (lf 765703199339659302) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 9003001997752602951730) (lf 9463472261)) (node (lf 4093992997) (lf 119853210615832) (lf 4093992997) (lf 4093992997)) (node (lf 12322920488879339913230) (lf 1062954524816015372) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138555110105330) (lf 1062924286098178056) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 26939175854093) (lf 117659019796566) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094107685) (lf 117659019165780) (lf 4094107685) (lf 4094107685)) (node (lf 6510256153) (lf 115455096930340) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672121417788) (lf 8707908114877520871436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644179) (lf 85763786211344) (lf 3959644179) (lf 3959644179)) (node (lf 103916399583387) (lf 105560633147456) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 115454224359472) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 882798990016725028) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 117654187327504) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 1004384089891045384) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 945863680263340100) (lf 8255266891) (lf 8255266891)) (node (lf 3522881) (lf 846770192460939306) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 9002956971651933814852) (lf 13355786375)) (node (lf 11068316686594471133196) (lf 837755298235498524) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 120410953375891) (lf 801722103908155412) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 6567707499954620760076) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 837769597188259894) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 819750795330633774) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131196) (lf 9002758786880050085908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537050976269) (lf 85768349646864) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107771) (lf 7516880974) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 1004403883919212594) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 134148203610148) (lf 3326229) (lf 3326229))) (node (node (lf 319523) (lf 85768349646872) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 909801897895477256) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 990900776048754758) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 9003074050948594499626) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11342520453) (lf 138549404860432) (lf 11342520453) (lf 11342520453)) (node (lf 4362477615) (lf 85769423945756) (lf 4362477615) (lf 4362477615)) (node (lf 6241820741) (lf 990873288258060308) (lf 6241820741) (lf 6241820741)) (node (lf 141303956283577) (lf 747674507178983436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980732527781374738436) (lf 1116998271643877440) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 1116988373153349678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839366271999406669852) (lf 122606955397162) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105535) (lf 1098959680723877908) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 864786790262095888) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551351550138) (lf 1117012562409111636) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047274567) (lf 860290895269298232) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 1044938474622779428) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 95663149137944) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 105012755988492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 111225898279995991999184944) (lf 990907373118521426) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3244381) (lf 1098979471933243440) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 990895278289027120) (lf 286725)) (node (lf 8486285992611741450374) (lf 100063074762776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772377291) (lf 1004393985764278284) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 1099000918718709842) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 102265520603160) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 864786797241565230) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852433429) (lf 1062930883168428052) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315284664) (lf 6789167508031340363788) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85771907383428) (lf 117653516222499) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655833) (lf 864791191529979958) (lf 3825655833) (lf 3825655833)) (node (lf 14832853149) (lf 1004406082405629994) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 9002812830075578630164) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 1116988373152940048) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 136347495825492) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 990893079467360312) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 1044942872669356068) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3244397) (lf 1098999263142838320) (lf 1089541)) (node (lf 129205167055019) (lf 117653516222488) (lf 129205167055019) (lf 129205167055019)) (node (lf 1810573) (lf 891789698409218060) (lf 1810573) (lf 1810573)) (node (lf 16309182643) (lf 8707493781512778776584) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771370446980) (lf 864780749122306076) (lf 85771370446980) (lf 85771370446980)) (node (lf 8929061901273685835922) (lf 105564391243840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 103360468844580) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 9002839847275296391180) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910025) (lf 1117010366271782998) (lf 1677910025) (lf 1677910025)) (node (lf 136351858475176) (lf 1116994970223018042) (lf 136351858475176) (lf 136351858475176)) (node (lf 942181) (lf 103358321360944) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 9003074038853966594068) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 1116998268757737488) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 1135043453861691504) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915945) (lf 1004423675799896124) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391803) (lf 846767993437683750) (lf 3391803) (lf 3391803)))) (node (node (node (lf 882786900221427845) (lf 3187075) (lf 8707746011679214305340) (lf 882786900221427845)) (node (lf 7315218445) (lf 138546787385368) (lf 7315218445) (lf 7315218445)) (node (lf 63228026200147) (lf 105013292859412) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147447) (lf 801715503818473480) (lf 8121147447) (lf 8121147447))) (node (node (lf 82208726765350394861289480) (lf 819750800632234030) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7852204053) (lf 138549740404820) (lf 7852204053) (lf 7852204053)) (node (lf 1549304248285167640) (lf 127556167467044) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139105067180253) (lf 828743699055018004) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550643867) (lf 105557411430416) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 981890278326222912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 122610311200816) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1098971775351734308) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 1135026961187029008) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 860280996443275272) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 1044942872669577284) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 6936777505910978658346) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 89620666875920) (lf 9003002015344788996178) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 9298023790048298139676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089990970752647314) (lf 860290892853379092) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295481) (lf 76969035464716) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161207443) (lf 864793393975787578) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 7896071250339426730030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 1004411579695415334) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056879) (lf 9002776801278559600660) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 102265856147472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575901) (lf 7516979278) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 1004410480989077554) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 1062947375842476068) (lf 3440925) (lf 3440925))) (node (node (lf 303109) (lf 102265856147480) (lf 303109) (lf 303109)) (node (lf 13356277897) (lf 1004423672310235144) (lf 13356277897) (lf 13356277897)) (node (lf 7584211047) (lf 1062972120894373958) (lf 7584211047) (lf 7584211047)) (node (lf 3457359) (lf 945853783786012720) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 945863679390810160) (lf 155659)) (node (lf 128105521160359) (lf 1116994970222805016) (lf 128105521160359) (lf 128105521160359)) (node (lf 1810635) (lf 122604942131212) (lf 1810635) (lf 1810635)) (node (lf 7986896947) (lf 1099000919389798492) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624254603) (lf 117658683621400) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 864791195288076342) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 105014500835364) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 801717702841729036) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 6443139107) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 100062001266742) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1004411579963850794) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 8707709960891962720276) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 100062001020944) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 9150566962934502342742) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1099000916973879352) (lf 16040911047) (lf 16040911047)) (node (lf 3522863) (lf 990907372917112868) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 6936804531906789441586) (lf 4630585349)) (node (lf 1053937981793255562) (lf 136347495596056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906414733) (lf 945832893937762316) (lf 15906414733) (lf 15906414733)) (node (lf 8389599349) (lf 8707529810309797806088) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301723147) (lf 1116982328255512604) (lf 5301723147) (lf 5301723147)) (node (lf 7852204083) (lf 105564391473216) (lf 7852204083) (lf 7852204083)) (node (lf 6510272597) (lf 122608700391460) (lf 6510272597) (lf 6510272597)) (node (lf 68727732019293) (lf 8117414146134136815628) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2214797321) (lf 13087146080) (lf 2214797321) (lf 2214797321)) (node (lf 94902964506261946789871642) (lf 1135009369001033786) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843811) (lf 107758515421232) (lf 843811) (lf 843811)) (node (lf 3162371) (lf 846767993437601828) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 136347495546896) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 122609103093823) (lf 565315) (lf 565315)) (node (lf 15638241449) (lf 1062952873400983612) (lf 15638241449) (lf 15638241449)) (node (lf 3522875) (lf 1062940778772693030) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 9002956967253887303740) (lf 2617319431)) (node (lf 4094042125) (lf 92369446404124) (lf 4094042125) (lf 4094042125)) (node (lf 63228026183699) (lf 1004393986301149204) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 1098953083654111240) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 95663149137955) (lf 1204243) (lf 1204243)) (node (lf 7852040213) (lf 119858042503258) (lf 7852040213) (lf 7852040213)) (node (lf 67626206978123) (lf 129749620613156) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653533) (lf 990873288056274964) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 6442647568) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 1116998268757999680) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 129755190755376) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 107756703318052) (lf 3408145) (lf 3408145))) (node (node (lf 4362346513) (lf 136347495825424) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 1004400582565707784) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1062972120760156228) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 9002839863767970807850) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13745036271621) (lf 105564055535632) (lf 13745036271621) (lf 13745036271621)) (node (lf 131403384971407) (lf 981870486714220572) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852433491) (lf 1004410478975811604) (lf 7852433491) (lf 7852433491)) (node (lf 8658034793) (lf 882782497342259212) (lf 8658034793) (lf 8658034793))) (node (node (lf 7748434236364146507923) (lf 1116994973108994106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 981880382318870574) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 1044957720237375526) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 882786895388868628) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186389) (lf 119858042454032) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 981902372551442516) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 1004418177570586674) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 1044936275599491108) (lf 3359007) (lf 3359007))) (node (node (lf 10847144907794593103878) (lf 117659019165720) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908933) (lf 1062924286098661384) (lf 1908933) (lf 1908933)) (node (lf 16040943791) (lf 990902975072010314) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 1098976173398310960) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1098986069003108400) (lf 1204357)) (node (lf 127555698237606) (lf 105559559241752) (lf 127555698237606) (lf 127555698237606)) (node (lf 13624713357) (lf 860288693293219852) (lf 13624713357) (lf 13624713357)) (node (lf 16577896691) (lf 1099005865245966440) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 10939662360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 100066833203254) (lf 7717969971) (lf 7717969971)) (node (lf 5839151127) (lf 12818186276) (lf 5839151127) (lf 5839151127)) (node (lf 16980599027) (lf 891789696731316236) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 136347495596067) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023577) (lf 1116992771199991862) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 1044957720505810986) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 8707745989688981749780) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 102261024309264) (lf 221199) (lf 221199)) (node (lf 96716463925156082222497824) (lf 1135024762163822678) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15503777959) (lf 891817742196850748) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 1062977062656868388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 8707709977384637136946) (lf 2483200005)) (node (lf 4094042155) (lf 117655261069336) (lf 4094042155) (lf 4094042155)) (node (lf 43435743043599) (lf 1044940126306500620) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028083) (lf 801715503818375176) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 105564391891008) (lf 11745222791) (lf 11745222791)) (node (lf 3422855189) (lf 11275075662) (lf 3422855189) (lf 3422855189)) (node (lf 6510272537) (lf 111063492804644) (lf 6510272537) (lf 6510272537)) (node (lf 68727329235005) (lf 8707745985290935238668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946378259) (lf 136350381572208) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 963875879145603136) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 111063492804656) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 801734195516096548) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 7516880912) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 630578720997998600) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 1004411581708681284) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 9003074048749571244070) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9003074060844199149628) (lf 9597689991)) (node (lf 7315365925) (lf 783712102706954268) (lf 7315365925) (lf 7315365925)) (node (lf 102158438020455122562727954) (lf 81370236190740) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 8707709954294892953608) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422773267) (lf 95668451278894) (lf 3422773267) (lf 3422773267)) (node (lf 11363716799950965997588) (lf 138549740404832) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 121510733439179) (lf 1004396186532397094) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 747678905225494548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237069845) (lf 92369445945360) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124061) (lf 117653516222542) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 134148203995184) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 120952453464100) (lf 3178773) (lf 3178773))) (node (node (lf 12886220956) (lf 864776894657298456) (lf 12886220956) (lf 12886220956)) (node (lf 12027736546106338197510) (lf 882810539452432392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584194667) (lf 1004413780866187334) (lf 7584194667) (lf 7584194667)) (node (lf 3342663) (lf 8707746001783609655338) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188963496839159814) (lf 10939531280) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1071961176664260750) (lf 1134992876326518812) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 1004413777510744084) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554745) (lf 1062926485121433612) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46731190542357) (lf 963875884313002048) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 1135002771931168814) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 1099000915765919782) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 990873288056373268) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638221) (lf 138549740404752) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021021) (lf 1135024762163740756) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 1062972119552196658) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 891816085010481188) (lf 3490079) (lf 3490079))) (node (node (lf 127005338443943) (lf 136350717116440) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 860268902083624972) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 1062960569982378058) (lf 62129856913457) (lf 62129856913457)) (node (lf 3211609) (lf 990893079265738800) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 990907372917112880) (lf 1204363)) (node (lf 3959808043) (lf 119852807864344) (lf 3959808043) (lf 3959808043)) (node (lf 1810629) (lf 1004406080392364044) (lf 1810629) (lf 1810629)) (node (lf 16577880275) (lf 630578717038575624) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946296333) (lf 92369916755996) (lf 1946296333) (lf 1946296333)) (node (lf 837769598262853778) (lf 102265856360506) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211661586583) (lf 105015708942372) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 1098955282677366796) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 138549404860500) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184553) (lf 102260219166778) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321697) (lf 1098983323848310826) (lf 6510321697) (lf 6510321697)) (node (lf 8658034801) (lf 9002956945263654748180) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 963875879145439248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268019740704) (lf 1135026961187078234) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361843598311524) (lf 945860937725395004) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473719) (lf 6936741474914936373286) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 9003074055346641010738) (lf 10000343173)) (node (lf 2885984269) (lf 119854284357656) (lf 2885984269) (lf 2885984269)) (node (lf 100949364644899552838074382) (lf 1062926485121916940) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136355885498596) (lf 1098953083654012936) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 26939175854089) (lf 119858043052122) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094107669) (lf 119858042454100) (lf 4094107669) (lf 4094107669)) (node (lf 8120868889) (lf 122609640030244) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792886373586534460) (lf 9003074034455920082956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107127827) (lf 11274485776) (lf 6107127827) (lf 6107127827)) (node (lf 138001394393259) (lf 1116998268757901376) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 115455096930352) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 891806189405683748) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 117655261069328) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 105012487553032) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 1004418178778546244) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 882798990016774186) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 9003002007648207601732) (lf 11208351879)) (node (lf 11068532865974057385996) (lf 837755299040804892) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 133605092909203) (lf 1004400583371014164) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 6789068428839538032652) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 963870386754863158) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 819750797209681966) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 1004403883113906214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 765693303735009300) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237020685) (lf 85769423388688) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 136347495596110) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 860290894866645042) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 828760191729549348) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 85769423388696) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 1004413776705437704) (lf 14430036103) (lf 14430036103)) (node (lf 16980484331) (lf 1004423676470984774) (lf 16980484331) (lf 16980484331)) (node (lf 3260747) (lf 828760191729549360) (lf 3260747) (lf 3260747)))) (node (node (node (lf 92368171745412) (lf 89620666875928) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288719377) (lf 1116978477548699676) (lf 3288719377) (lf 3288719377)) (node (lf 7852499029) (lf 1004423673115541524) (lf 7852499029) (lf 7852499029)) (node (lf 136905641238713) (lf 6936723446222775697420) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85771907383428) (lf 1135012670153392192) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 1116988373153480750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105181121531399715726983196) (lf 860285396771553322) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056439) (lf 6789203541226405904404) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730837) (lf 95663149137936) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898730652) (lf 1135026961187029076) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 1004406083345154104) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 1062952873400696868) (lf 3309863) (lf 3309863))) (node (node (lf 127005875364007) (lf 95665028186136) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 76972189581324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577312605488510992432) (lf 1004423677276291154) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3277149) (lf 882808885621522480) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 1044938474622779440) (lf 548869)) (node (lf 8486322021408760414342) (lf 1116992771199516696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 860280996711710732) (lf 14698504331) (lf 14698504331)) (node (lf 7852679251) (lf 1044957723861254236) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 105564055535640) (lf 9597722763) (lf 9597722763)) (node (lf 4362477585) (lf 95668786593838) (lf 4362477585) (lf 4362477585)) (node (lf 64327672045637) (lf 1062972117538930708) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521933496) (lf 6936741460621285212172) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10470203524) (lf 117658683621460) (lf 10470203524) (lf 10470203524)) (node (lf 8120639543) (lf 9150449851752004452406) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 882810541734133802) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 8707691946493453205524) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939724) (lf 1135002771930857488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 138546787516500) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 1044957721445335096) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 1062957271447273508) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3260781) (lf 1062977062656868400) (lf 872488965)) (node (lf 129205167022219) (lf 119852807913496) (lf 129205167022219) (lf 129205167022219)) (node (lf 1941645) (lf 1004411577950584844) (lf 1941645) (lf 1941645)) (node (lf 2007157) (lf 666607514057605128) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 89620667285532) (lf 1171471) (lf 1171471)) (node (lf 4094107699) (lf 963875884648546368) (lf 4094107699) (lf 4094107699)) (node (lf 1108007568553951382) (lf 122608163455012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 7231970430594467725324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 119857707090010) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780456) (lf 9150566947541339553850) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 876647) (lf 105015977410608) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 765703198936973348) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826977) (lf 1135012667535654928) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 122606687084582) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638257833) (lf 1044940129527726140) (lf 15638257833) (lf 15638257833)) (node (lf 3440955) (lf 882796790993518630) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3219847) (lf 9002893916859104002108) (lf 1105927)) (node (lf 4094042149) (lf 136347495825432) (lf 4094042149) (lf 4094042149)) (node (lf 50033483997203) (lf 122605478903828) (lf 50033483997203) (lf 50033483997203)) (node (lf 7986798647) (lf 846751500763267080) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035244966473436872716) (lf 837765199141748782) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4093943829) (lf 117659019247702) (lf 4093943829) (lf 4093943829)) (node (lf 1794139) (lf 127550328922148) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 846758097832935444) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 5234688016) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 981890279399964736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 127550328922160) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 97859890708516) (lf 3326217) (lf 3326217))) (node (node (lf 2214797329) (lf 7516979216) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 105012487651336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 1044957722250641476) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 8707664936990316838954) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 11275624464) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 85767544750108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 1004406080929234964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131113) (lf 801717702841630732) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013756563) (lf 102265520767034) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 864786793483468846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 1004413778718703654) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 801722100888240148) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 105564391079952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389140541) (lf 136347495694414) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 891810589130145842) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 1098976173398310948) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 105564391079960) (lf 1368103) (lf 1368103)) (node (lf 1908935) (lf 1044909887320743944) (lf 1908935) (lf 1908935)) (node (lf 7584211023) (lf 1098987173548294214) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 990889780730806320) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 990899676335603760) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 105558753935384) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941707) (lf 860285394758287372) (lf 1941707) (lf 1941707)) (node (lf 8255332435) (lf 1062977068226936936) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476787339) (lf 117660831105048) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333678096) (lf 100066833055798) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761367) (lf 122606686879780) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 828739301008605196) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 6443139139) (lf 3691175955) (lf 3691175955)) (node (lf 4362543129) (lf 1116992771199762486) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 1004413778987139114) (lf 794719) (lf 794719)) (node (lf 1827007) (lf 9002857866071852417044) (lf 1827007) (lf 1827007))) (node (node (lf 270351) (lf 100063074762768) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 9298140915524447191126) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 882810542942093372) (lf 16040911015) (lf 16040911015)) (node (lf 3326257) (lf 1044956066809085988) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 8707691962986127622194) (lf 1409392645)) (node (lf 1053944578863022218) (lf 138546787287064) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15906611341) (lf 1004418175020449804) (lf 15906611341) (lf 15906611341)) (node (lf 8121131093) (lf 9002677715489687502856) (lf 8121131093) (lf 8121131093))) (node (node (lf 5301723143) (lf 1134996726765027356) (lf 5301723143) (lf 5301723143)) (node (lf 4094058533) (lf 1116998271979421760) (lf 4094058533) (lf 4094058533)) (node (lf 8120885333) (lf 108864469516324) (lf 8120885333) (lf 8120885333)) (node (lf 70926889492573) (lf 8560136003903971360780) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3825410057) (lf 136350381572192) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665770) (lf 1116994970223247418) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942187) (lf 122608700391472) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 990883183660941348) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 117653516222480) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 127558314950719) (lf 581699) (lf 581699)) (node (lf 16712016041) (lf 1062972120223285308) (lf 16712016041) (lf 16712016041)) (node (lf 3350935) (lf 1098969576328527910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3473789) (lf 8707854098070271393852) (lf 4764803079)) (node (lf 7315365937) (lf 92369446502428) (lf 7315365937) (lf 7315365937)) (node (lf 102158438020456222141603906) (lf 860280997248581652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 8707664918298619166728) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 95668451049518) (lf 3422724115) (lf 3422724115)) (node (lf 11363464596172407341076) (lf 119858042634330) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 51133398212635) (lf 129757338239012) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224653501) (lf 1044916484390027284) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 7516389392) (lf 14698111115) (lf 14698111115)) (node (lf 4362575931) (lf 1135012667535917120) (lf 4362575931) (lf 4362575931)) (node (lf 8929278100447367282850) (lf 129749620613168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 108856349163556) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 138546787516432) (lf 6509830161) (lf 6509830161)) (node (lf 47834057990151) (lf 1004403881100640264) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 1098986074036666436) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 8117414162626811232298) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 10939383824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384938639) (lf 85768350105628) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933397) (lf 891794096455729172) (lf 5704933397) (lf 5704933397)) (node (lf 8121032761) (lf 891789696731217932) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 1135009371618508858) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 95663954755630) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 1062954526560845862) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 891794094777827348) (lf 909407) (lf 909407))) (node (node (lf 103914386186381) (lf 11275075600) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 117654187327572) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 1004423675128807474) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 1062950674377408548) (lf 3408159) (lf 3408159))) (node (node (lf 10847144912192639614982) (lf 119858042454040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613961) (lf 1062972116733624328) (lf 1613961) (lf 1613961)) (node (lf 16040911023) (lf 1004423676739420234) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 846777889042399280) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1062958370958917680) (lf 1335429)) (node (lf 127554691580040) (lf 105560632983576) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906611403) (lf 1004403881369075724) (lf 15906611403) (lf 15906611403)) (node (lf 16846332147) (lf 1099005867393450088) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 136350381572120) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 100066833334326) (lf 102816619585683) (lf 102816619585683)) (node (lf 7986667591) (lf 14965669924) (lf 7986667591) (lf 7986667591)) (node (lf 16980599019) (lf 990868890009862156) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 136347495596099) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 9298276005921082507318) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 1062954526829281322) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 9002893894868871446548) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 102262098051088) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241712) (lf 9298276023513268551766) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266164902) (lf 891816086688284732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 1099005860212703268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 9002857882564526833714) (lf 4630683653)) (node (lf 3288686605) (lf 1117010363385823256) (lf 3288686605) (lf 3288686605)) (node (lf 12322848423038629232654) (lf 1044912086343999500) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028069) (lf 828737101985251336) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95667109314694) (lf 11275624526) (lf 95667109314694) (lf 95667109314694)) (node (lf 7852154917) (lf 11275206734) (lf 7852154917) (lf 7852154917)) (node (lf 8120885273) (lf 122609103093796) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658419772) (lf 8707754992490189996044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 138549404860528) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 981890277923520576) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 111057050353712) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 828755793682972708) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 136347495596048) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 1004379691844468744) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 909834883244310596) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 801734195516145706) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 8117513256112264724548) (lf 10134560903)) (node (lf 7315169293) (lf 783712104586002460) (lf 7315169293) (lf 7315169293)) (node (lf 102158438020456222074355730) (lf 122605479002132) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 666609713080860684) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570256915) (lf 1116988376039227438) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 136350717116528) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 122606686961702) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104127525053) (lf 6936723450620822208532) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237069837) (lf 783712100156669968) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107771) (lf 119852807913550) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 134155384815664) (lf 7047258181) (lf 7047258181)) (node (lf 3227925) (lf 127550328537124) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 85767544340504) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 882780300131205128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194661) (lf 945864779774967878) (lf 7584194661) (lf 7584194661)) (node (lf 3162443) (lf 8707755008982864412714) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188963496839159812) (lf 10939662352) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1071961176664227982) (lf 981870487116922908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 945837291984273428) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 1098955282677268492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704458261) (lf 105564055797824) (lf 5704458261) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 963865985285799982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 105014769352746) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 1044916484390125588) (lf 2105583) (lf 2105583))) (node (node (lf 121508719763613) (lf 819750793317302288) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472861) (lf 119853210615892) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449944167) (lf 1098983324385181746) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 909830483788398628) (lf 3522847) (lf 3522847))) (node (node (lf 100616656707719) (lf 138549740404760) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979639883) (lf 666609717040283660) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722695729) (lf 1062972121162809418) (lf 62129722695729) (lf 62129722695729)) (node (lf 3277145) (lf 1044936275599491120) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 1062964968028782640) (lf 1335435)) (node (lf 3154468875) (lf 6443089944) (lf 3154468875) (lf 3154468875)) (node (lf 1941701) (lf 882810539720867852) (lf 1941701) (lf 1941701)) (node (lf 16577880243) (lf 630578717843881992) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 783715955829489692) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322978) (lf 102265856458810) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164759) (lf 122607894986788) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 8707664920497642422284) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 117658683703382) (lf 14429905047) (lf 14429905047)) (node (lf 105565532897448) (lf 102261024473146) (lf 105565532897448) (lf 105565532897448)) (node (lf 12987084341976450695200) (lf 97860763140144) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 8707854076080038838292) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 981890277923356688) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 136347495825504) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621361844068098150) (lf 1004418178241675324) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506487) (lf 8707628905994274553894) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 3277175) (lf 8707709980683172020280) (lf 10000375941)) (node (lf 7315218469) (lf 1135026961187029016) (lf 7315218469) (lf 7315218469)) (node (lf 1728595) (lf 1062972117002059788) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 765686706665242632) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 18143082815497) (lf 11275624544) (lf 18143082815497) (lf 18143082815497)) (node (lf 7852236857) (lf 11275075668) (lf 7852236857) (lf 7852236857)) (node (lf 8120967193) (lf 120959097602084) (lf 8120967193) (lf 8120967193)) (node (lf 139105067245805) (lf 765693303332306964) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 95660598820880) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 1135012667535818816) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 122609640030256) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 945849385739436068) (lf 3211529) (lf 3211529))) (node (node (lf 2214830105) (lf 119853210615824) (lf 2214830105) (lf 2214830105)) (node (lf 1459221260487139394) (lf 74773166325768) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040960235) (lf 990899676537126980) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 1044928579018031146) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 8707908145663846449220) (lf 13355835527)) (node (lf 1433647) (lf 864776895999770652) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 860288693830090772) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 8707529812508821061644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 100066497658934) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258007) (lf 837765193840148526) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029609626) (lf 860290894061338662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513899808129212) (lf 6567806583544469602324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51131384569877) (lf 1116978477548142608) (lf 51131384569877) (lf 51131384569877)) (node (lf 532541) (lf 138546787287118) (lf 532541) (lf 532541)) (node (lf 7315693605) (lf 1004406082942500914) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 846774590507466788) (lf 3490073) (lf 3490073))) (node (node (lf 1368227) (lf 1116978477548142616) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 945830694914506760) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 1044943972181205062) (lf 16980484325) (lf 16980484325)) (node (lf 3293515) (lf 846774590507466800) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1812045835) (lf 11275624472) (lf 1812045835) (lf 1812045835)) (node (lf 7583703087) (lf 1134992876326617116) (lf 7583703087) (lf 7583703087)) (node (lf 6241820693) (lf 1044916484390510612) (lf 6241820693) (lf 6241820693)) (node (lf 141303956185273) (lf 8707610877302113878028) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 10939531342) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 1135002771931398190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 1004400584847409194) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056431) (lf 6936777493816350752788) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730829) (lf 963865983540641808) (lf 121508719730829) (lf 121508719730829)) (node (lf 138551150198940) (lf 7516979284) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986798663) (lf 1004410481391730744) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 1098981670956531748) (lf 3326247) (lf 3326247))) (node (node (lf 127005875298439) (lf 1116988373152940056) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175328513094792527882) (lf 122604942032908) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242032) (lf 1044950569250971730) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3342685) (lf 891816085010481200) (lf 3342685) (lf 3342685)))))))
set_option maxRecDepth 524288 in
private def p28965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee4204464183c6190217cc38f05f10bf61c782fc85ff0e3c17f445f8776117a1a5c38d06950d161c6834486870e341a1420783be081a101c1df040508260ef8208845f07841175083811e420a14ec1e305390a860f182a088cf0eec233446187761182100c1df040112ae28c84aa8953146425444a78a32129a17bc38f05ed0bee1c782faa1130e3484442a583c60a9214fc1e3053d0a8e0f182a28463078411843df876e0f7a232c3bb08c9128e28c84a2894b146425243a587160e921d3c38b074d0e8e1c583a289c3145c27044dd8a2e137226dc51709b5137e28b84dea2c30edc8b05139877644e2894c1e1225144260e99108a15f146485750cb83c6432a85ac38f2169429e0ef90a6a2df15a431c475d90861d7213ac201040e163c13a516d84e202d403e476f8ede06728b5c03707891e6e421879aa2d301740dd51678f8e20ea8b2c1d307511a2e02c868aa2c71c4413781baa2c301942ca83dea2bf02d40598022878b0eb41e2515d9dea40140ad8e969e2311b424284811e21118e1dd8462a2b7071440781650ed71ef43b55159850e0a244b84f818d360d12765cecb1f023b2423a8f82a2af12f425c84af146545560a08022a2a7016401e807ca2a33c5c237905aa29f1bd437e86d888c71894231514d8a3219641ed84a8a297322c70284791ba14136787904d08f2411a231c0eb08c545261dc85cf0a9d0d1e1c68346a28f016403e5145946e41bc2208b92a28703842325141a26e44ea89fc01b00f944f66618469197944ee02c8206a273145c28c845ea26f164c2c78710a26b093c12c8e649f1b0eec07084629d9b1a6c1a34ecb9f1a3b2c2388ecc9f1b122423c8f8ca2671ca41d351318776118a897c57b009e42862ce8073100320843a2c8010e8920660ef858b04051e1685087848b0302a413342dd8b02183416e853103de1cec40c4349871a0d22896c38d0d360d22895c145030d44a62e78093045d09de1c88276a24f0e2c0e983a2a24b155c2ce51238bde17b42a743c1875a0f02890c3df07e5447e4e4809d14f944762ab83c49c8339040948ee0a2371bf43798688a23300cc1e3c55d078d1f1e40087c6a22f1b5431d51158f921d6e3d7875a8d4f14d429b86a6a1171654845511381f20592888c5670b16438a887c7290dbd44362f48389050a02a4132510b90962134416510986ee1ca41d4439b8e320e0c0e883670735441e2f485d90bfd441638d8398a207143c390851ea203159c7c350ffa1c61c9c38850fd876e14641ef50fb8cee19fc38850f982523bb287bc0eb08cd0b961c382e480df00b41e1806f0e7f1cfc3e050d38706434a87ac02d078543ce1db805f07bd43c625690ef896a28ba14dc023022e0a6c17d50ed8a32423c0118141037543ae3d890e990ae1e12873c8050ec721343b150e5a1421f82871c6970d2a153a870c5c70be108160ef8204a117077c84543ab87161cac18c83aaa1bf0e2c1d550dd8ad219f42d850db832a031a86cc6990a0e1b7a86bc50f03a2434c28f90d58f72202e406880aa1a707441ce50d1807e037401150cf8d2604fc19850cd8a2e0e343528710a197189407582a0831718542a7864f0c7906260c4819f031543262c1805307ad1cfe423873ea18f037c862c03f02f203f2345c06507e51a1e34586f50d0d430e39787bea18317dc2cd50bf814a05ac0b881baa17b015c02a8011217242ee19d81ba904b20f441250b982ea029285bc16f037542d632e811f05f51f5e3eb88450f7d42ce0bd80fea163158401b848d078d42be32e811f094d1d664148758a15b19cc33c8710a157068c0d082770e0a0bf2083c69909b90406083801502013896855824b04923892855ce1d04a238ea854c08b0149429e2c5820d05de018410350a581fa037606e80db0375428e250865ea13715f484f90798b3a1de684d87788dc70e4413a46e18dc21bcc371477f83c641e239dc73b0efd1f4e40087d2a143215c41547cb908a1f5a397c72f0f95427e00280010afa07b284ec7cb2137211440d47ef8f9a1f6239ac7350fdd20762bd83d48e671ccc40e50998b3a14a431947cd8e661f323efc7db107a1fb23bdc8470ef509c61c882708e6f1cdc3ef5097908a1de284ac57d0b39424e0708104a12320243a7c8330e9d423e08c811d0045045e08d811700450ea61c583a8a11b1a640a384dca1170194103508986e2074c1d44b078f46215c4244a0787060e6a320c0df054118ee32085370c7528065038b0706260c1c5004b07940e2c1c1828a18940f0c44181830f140d421e7448e8104ae3f02744c24b049208cc74450859cca3d641228f32a107077c1348228a1033e647ad82511ced41fe12b824b1d3928de25d84b9095a28da83ec353163141ee4db89b3096626ba83cc0df0c360a8283bc1a10352061a820c1a30356061a818c2e906453d767ae903120823dfc15490369ebb3d7415f82a705763d9a839d073057e0aec7ad50758df61bcc0a28346a0830ab41618f5ea06341047aed03105660b247ae50319ee20abc81850739e920b247fd50419ed240b415b9040a0e3017403081baa0df41bc25c84af171541be5cd84ad171941b601f8104a0d70eb424183c09c3741ac70d80270056395a70dd06b1c4e00c470d506b805200bc01a8e1c8487096412782431d0141a6121824f04aa3cca833c1d10731) (ReplayFast.packedGroup 6 0x103c27884eb02da137c5cd4b27964a45d45794afb89c6141485c8b2723922bea8fdc6a90c7647a414585d9158618c48158423204a13c456951f9973e47de52384bb170928363d0883e93ff28348ba89fea31b1c648c641fb84ee07cc0fd8324a3eb457c13b51e385263faa8a2c2931fbd447e10e910d23c60cca86dc64905c929f686d8a7d21b6272486d911f228947ce20391f1829e137a88fc6a90c762e0427b911ea3df1c5c0e085d923db027487a51eb8ece0322593c6910d1e2c9a8f4c31721be479e37a86f723b1447e1458b810c62409488f8e9d0bb210bc81551e58ed21eaa8f1c7a50f0d451686d8b9ea173176414587192206451440486eb2171478601f90a8a3b700fc05250dba1b6476c540828b12bd476e8ed91df92a2477625d89b6a3b707148d488050ec613d48ce809d02d203e45c2518583e209cc138870523091cde21d84390af61cdc20051d983e209dc8c2c1b105f9436e86d8a8112be46142788a72a30b073c38c851f100a202441488312309436e38c81c509ea46a440288090ec620a43a7883121b5475e3a487c8a1b7436c4e691858bb2461286dc09d21b547562ce91d38e661f0209ac1350e59474601e91110045473e2b4863ca2fb07448be51cd8a6a151431e51cb845a08a42e79190a393176438b91511099471e05580c6a38b179c05590f4a387068c1d441418282050c01151c1828e061a3b9c74f0ee546fe41585fea25b051489651bd830a06ec08b877e8eeb15c431e47538bd202a43f487e10ea61e344158774a37717a40548803101243a43a788310eeb44343ba80c6a37308747dd51b78caa1c428dac5eb0871187e30f8710a36717ac13251b183a644aa3bac2450bfd1cde39b8774a35f02a42f490f4a35b185431e51ab8e0a09e28d4c4f50e32147a8d3c5c50455192e3258530a34b20a43d947d58ba610c2323c10b070a0a2c0e787210a1e179c05590f50bfe026c04c883510561d443d7819d1026032421d813b0c92191c035800f0faa0f5a8a2c721228a440a8d0c09d2341465614487232329468e13882770bda08ba8d0c28b01520874063910d233f43a43a5519d89ea45fa270c6a509c145fe0e2828b013a440c8bf8809032a1d3c063519b851a45f28bdc5e722f546665039183018d465e2f48283232b46248c9d1770bfd46460a884de8edf1d8c3b7476b8ed6214a8c7c13f0d260cca7cdc23f1f3546368a2851ea1b7436c0b3518b828e137a8bfc1c522fd45d6348884d0bd2087441590e90f4645d413246e582a21a9426f460384361b8a2fec6030dca17f28c4c1c3230f1c8c50351858d761bac2ff51838ea21ee28c0c725140d45fe88190e702cd45f63928a0721ab435428f517b815610e28bcc8310c0145de3dd8836a2eb065419951738a3e45c640588348ecf1f843a540cb81961d3c3b351638e6a1f128a8d10b0d75451635d91419052201289ad1032122032288ec1d321bd444602a80570375441e2b385b0a20b067440a50f5818e17fc3a98836a1af006403e50bf8156032285ecf4d0ac23d6a85cc8310bfd42ae07590998c4a0a8a835c39122c5419e01f90be90bf0ee4890429b871e0a6a42ec0192179216e2aa909884eb077c13a4859a2ae451216ec1db05b9215e0ef914080df0eb403748559e224542426c717220d212e1c190d6908f00b488e484584aa44d22c0c3890b01210e0ef9110907b0e0c88243c7875a0f1a419c3ad21e906960d290aa903b0ebc40e480d807642e21cec383073909961c4826488070ec4201451f8a1e147a1e8c3af07a10f5e1d783d685cf0e1c17341ef83b607ba0f5c1db03d507b60ed81ec83d3076c0f442678712099a1ffc3b107fd0b8e1c382e2865f0e1419747e78706419a1ccc38307310e5e1c18396872b0e0c1ca43c3875a0f0a3dec03720d50efe1d683be88a70ecc22943d3875e0f4a1eac3af07a90f661d783d8889f0ecc22744578766115a228c3b308a110e628a84388ee31ef43b847bb8f7a1eea3d6c7bd0f591e863de87a08f1b1ef43c647538f7a1d4a0cec80d03391da640687688f5f20343f34751901a1d423afc80d0ebd003e3d7800e8f1f1ebc3c747498f5e1d223a3c7af0e8d20c641988308fcb20cc3f2478990661e223c1c8330f051e5642187949053213442547a5909a1e923c9c84d0f251e0642687809027215c409473990ae1ce23f0c8570fc11e8e42b87a28f2f215c3cb464b9052192a41cc82910711ff641487fc8fef20a43fb47fb907a1fea3edc83d0fb51fd642387f48eef21143bb472d908a1cb23f5c8450fd51bc642d86f0907f217c378481790b21bc240ac85d0de1204e42a86f08c9720fc3254531902a14c2408c8130a611dde40885308eeb205c298419d8eea06723b9c77303391dc63bb819c8edb1dc40ce47398eda0672007c739001d1cc6398800e8e5b1cb4007432d870a0cb2198c38506610cce1c28332886f145421b443d8a2a10f221dc51508750ff61d883fc88030ec420043fb87620fea22ac3b308a93e061c68f80820f145c0835133871644ca89dc1df227545260f091489d9b0e3476651438776450a880c56b2201440e0e79102a1a71c9486950f78c4a43da858c3ad2161433e1c290cea1930ebc864508d8a0e4232139c39104e509e61c8827884530784114422d83c208b2115c1e10455136628b84d88813)) (q (ReplayFast.packedGroup 6 0x49b412482332536301c2168d1698bf4a5494c8c5f056a356294cc2c125314a8630c91309b2b0e3c60083910b16365294fc039005a2ef294ec6190a9d4a6e119926d1a0d4a66154929518b14a5e155929519314a2664a80c117f549e601683c50e7e01c2680c23324da34026b0c0271ac149b61c6838f072208ac93c82289b87370c2ac85571951370e6e18565198949761428a7d0f0a160270ac28d050a2b8a6d3d27d195e368633792689b3b013c0394d61818201c25f8c5450c712f4694a8bd11952358494b82af056a373c6c78c690ada1b4c6ce4bd1a52a0e3c1c58bd11932368464e8de7177a00b45f88cd10c120acc6518da70d521b5c65f8487078a1f1441c926d0c65369e1c6838b06f52fc65e892951932368464e838d0716369c62282b117e1369e2b6927d195e379c5de804f005a33142bd81b30e1212a46ce86d1197e11ec1e287bf0e5e0f5c2488cb90c323e326d0c38d07160ab41538cd117e349846514bd1871a0e2c94c929b055e0aa45f8856d1b420dec5e84d9d871e0e4431f853f1b2b08246bdc0110036040a5e8c03924fa369c6ca8d7b1bce2f4469183c508d618fc30c8d9c9b4300e493e86d30da2369c6ca8d7b1b4211ec1e28d2317a2379e105925a97e300e493e8de71c2a362c2bd925d04162fc4027928907854a6e94a8d77071a0e2c6468cfd047649846ae5299a52a0adc6908233191a33f292ec38f0716497294bcca925030adc6b0527f871a0e4494a8c991ae64a0429e823f24fd4a061c6838f0722082400c823f25014a561c6838f07224a4e14f829d0a7e006c1045291811608c2947c703071a1c341c78391251a14f42e88209003208a2946c38d0722092c11f822b19ed348e015857b009e0e3c1c587c90f821d1c39980710b361674154828b0cc20c8c691528b851643d261dc38d071608f415a82af1876320c66c8daaa5130e3c1c587c90f821d1c39980730b3a0c4c33083231b152e2e25f8b8aa50f1cd43e85285896a2e6a4ddc4b7097e26ea941c51501620672940c22919f949fe1158cfca4fb0e3c1c8927b8b2a019410452798a7a49de00c8208a4eb15ec1e84cf3810a16f42004cef871a0e3c07586250549337e1c6839124dd32361c68391234d30066008c8c99b305e41bc4c498c360a7a600ccef19b20adc67982af19be0ad4624838d07160de41bd81790da63002939c7c7078549c60bd906ca4df022c114526d8cc20c8a935c57b009e0f5a934c57b2249499e30980d908a5499601e926381c2040a677c38d071e0a7c8fe861b18920b346794c0199de095c600525da4ba0c82930c6d306f5497e30c9142a4bb1bec1c7870907160c7c341525b871e0e4402c820094fb17a453e483d86c620f292cc3850d22204a92bc723039a0a348cc525583c2077c139462388ba12aa30fc6230c3d46d605891b48a631cd42985253809a00b4039873f078149460a886a509b9460e8c1839ca49f196c17f524d8e32139c28f51c7839e471a925c31d2479492613b91a30dee4222923c79b0f4d49163d28816a48727dc2ec89f2a48313d4562523f8aca0f1235ed1410d7948f639590de972f12fc25a8b96a477179c2ff50d181160784868523989de13b45c151e5838a4792173c30d021619141735237a46e095c1288f56a46f3a641258e72a46b48d4747824b1cd148d612b82511e913a8e75182491edd3aee7ca902704923aea919c4b7097a2dba918c5d90d79278627389e0a45f1a3c8c6522d81d203940dd522b84a23e42914c1c906c61c6c1878398a44f051c20284dea44b1c842ec868f09ce1aea8b3c5610786459c3195223847a3252910cf4b1d2208f47dd43e387ca0f8c10b50db822a436a90fc333243a281a8c0c21d06a21a4c09f9181066648763d287b2a437022c90c51d5a3aa0f0a90cc5c5045943ae8758264a25b0dd4896521783a2460290ac5090dbd484e0a28ecc8eeb186c3ba52118c3618f2907c13909da444a1a4d1f302a2472c1a4520d8d26447a8f2c1370d2613a419991e502cd46fe40991bea41702ac0e09209a352424684880c6a38b1c840e791c4a40f0454324819d0f3e0b92902c73508a91dce3b980c68edb00ec05240cb8196058a05dc137070a07049028163017603043b6875d026148163b287610eba1ce405e8130964b2c940a5829ca40715b431c5201809a07ba8ffc27103620bfa592d0cb164a0a7a8e4c5cd045d2d360b2819302612cae07981bf02c92c9e34786ba94fb0a142ff464794fa191c50c4b258c46137250ccb3d143212ec5a64b138fca202248ac2931fb9191e32389b7122a25424ffc293219d245e1498330922b12ec4e446478c8e0dc4354863b23f22454318828b201524565c0828b0bb242e480484e3084e44aa323c9ff0d5218ec8fc828b164e47fc3238b8116562c4c31880f705263fb48fe8efa8c8f176485c91c909e21a3448b8915164a191c58751ff862e2b4c85c84f1158547f606f829ca3f7047c25451c98516176485c91c909c613c42738b25161e2dec14981471fd6103c26f51c9a172138c27884e716f6051c26e80eb08c6116415149ffa1be0e8c354863b23f227fc8fd828b164e47245c08b130c620c147fd51c98bb242e42788917122a2c9458786910c8f191c5ae4b27948628b457dc4f1217127fe379828b0bb227fc57d8b270c6203dc81590251df6) (ReplayFast.packedGroup 6 0x384a41dcd8702f230e41ba86a91c0e037c15190990c0a186c7008e1708e633242b1803124fe1984319883b0f8e0f146e392898086040a93fce071c2e38042398a3124e728a42598a2c9b0f069c0d78da91b0e49cc0c3803f19920abc6b8927d81be040a939c1011b0d45e61d483229b0f36a464082c7199128ce8bc8e171466361a4ecc9d924e628ec27a8a3ea4e713a42778a44a4c3289c51484e913ad45e66c3917919920aec16082a91b5232046b881790c36037c61c82a3066a08f468a52458c3618fa8bcd179199146ce86f8a00a2f3361c1608101190102c605891b294670b0c6644a31a2f2491470385190a2e28c42728a32a48b45e420e8dc7211a3204230846b1c0146062b28cc8a2f3146451251718e42027c0e282511c1f383c28f51638a32145c27384f116d92e3e28c851716ea13945c75115a22a03ea875c4c30feb1fd43e050b3816217ac875508d891a11e470b8e359a3a3802715c7230bce07346d3cda70739388e39091031c1f45c43004de78d2649144ff4dc38e460e5a6d3d1790f6d362e0e887250d1e139c1b1883d1aef469435c4cfd99fa2ffc2b68c0d0466091c6048c1d1ae717146aec6d30bc135662358461185d33f661c8c430902199c67e4d0181c2119a67ec55719fa20843e38d010789348e939882088c3146428b84609a3b186489c446181c2118268bc3bb21ed344e36b817d0a1530062cd8c0100e1342661391611809340601c8bfe99fb155c28c9269184e458484a8c0499df29d4668c4e714d927860ef821493b327644f089da998b474c2cd4cbf80a607b265cc58b192132d665a82b70572389a65ace2b059a38d2657c33505d20a72651c69909b101fe03f872c993b0cd41514c99810616d41ff4c9185d2081a644c57d24011dee2bd859c8e631dec3984c8385d20a82634c0310056388a632d1630789135626a9142989f00e491f4c0f8e4a147a5fac38d071649825eacbd50e062c846278c0f056a2fd262cc7390f61313e66f8c59189e337c15a8cfc98b331946348c59059a35da634cc65056e0ad46444c65871a0e2c632823f06f61b4c6414c65847e0ad41c6838b24c235ca62fc0d90c2611525eac70316422f546ae82b518c931163688c3b8ada18fa5eac70316422f5261ac12900e5300614281ec97f7159401c83c297ab0abc1638c588e072c8464c870317aa31141588ca297ab2c846548bfb0e06328c64c838f07162f546008293069e2c0a600cca917aa300260ad12510421f1c1df4c01871a0e441c58adf1632264c1408c9497ab00fc235847b1829149629283c48e072c8464c8ca9180232e406c861317f630d41c6838b19be0dec1bc8c9102fe1c0c5ea8cca8e071c0c37d85d318761b62620c179020130065fd8c0117f630ec15c8cd098770e341c58cdf06f632443698ccb0472325261ac46b19720e341c58c35197e05fc1be86d519a2123462280e120d930d62448c01988a00fc6004c15997232fc07090b2980f14d45f84c0182f2424a5f5c4c908a92ece39f80728e771cec3e44b2197662c845fd47558e5a1d525eac42f083632fc65a80850b7a132422a87df08012c86677838d071e0e441c5829d23fa0a7c00e85450c3608c46488bd506f632e46548c4508f21c0c1c6870f0df60e441c5837902fe423465f86d9083632d42648b21043a2bb25eaccd1188a0b2c6514bbd8f7e425c0f64bb3977a2ecc5ea8bc518812f565de8bb3059a2fd25d9cbb3059a2f146a9823319be34725d9c38d071e2ecc14f4bd1878a458c2294bb398a615145d98233189d2f161c6838f18912ef61c6838f23f92ece1c68391252120661668c68800b300494a8819000a3004607842724fd001e04184c90801001600383bd000a300440c8bb31779001e0028c01000e49b440c8c070466302a40ccc0124da0014124823d19ed110e25b859c800f0014600838f0722110c02c8de7041214f4946800705523402003c005000e156440c8c0117a23532221c44317aa30049368005000e15641e18c15178a08fc2138bea982b30049368005000e156440c927d1a4634245e8823f18752f566008005253634aa5decc0124da0014603823f1a2d2ece2168415251e345a221c005005600c401c8c0105520adc2218bb308422f525d9c81918021bec1c78709072201646f382091b1614cc29f86890c79110e5d98de71829001e40c8443000e109c707481184f64602003c0051032300411f80068887206461a80051032300411e8007a4da344a002c00718be00145fd803307de32a2003c00518be2ef40138bfa800b001462f929f1b4d00166d38c01192a327440c8cc50bee154c1c7839100b208242ba853f24fa32bc62f80070002001401b8c450b36206c41087330e5e1f1c1eb83bf091e3e3465c844308e2204465f85b5083232d264ecccb084e317c6658bfb0066327262fcd5918be369e2108ca895cf09f41438ae69b2b15ec2cd4d599ab22fec6658d95048a32426cad26d1801356662f8c9d883e32a262fc3bd1032300462f8dc3198a0f0c3e087331bce369c64e4c5f877a2064600927d1b8633146578c95177a15ec02788330f921f043a3873300e2166c94485f7084e332a40ccc01071e0e4440c820d1b2a317c64e92971889317e6ca8c01071e0e4440c820d18bd345e600926d1a2e34ac6a68cf7085a08f46054d179802))) (q (q (ReplayFast.packedGroup 6 0x1fc40078047079e43f46da40d38a2e2d5c5bb8097086215b42e980ad0106189c0d381af0a1a155c01983c50f7e1f243e287cb0fd61d243fe8007190214bc2dd845501a6035c24a8a6d09fe027c0c386a90e3202ac0e7834d0d6e18fc428861b1752067224ac0ad0b7a145c5bb8097086234740a9816109ea49cc3698ca710763412056cd1d1bd637bc6dc8557006611c41e287bf0fd6183c6fb856d015a317c6b5861b0e8218fa056cdef1a3a37ac2388df70066155c1e287bf07661464265851d16de2d64486844b015a2d6428c8b6f175a143424a84911baa10dc1f487e913662f7405f87708a3b34746f58def09960ecc5d685190a1a139c3a08b7512362d7c22580ad092a124428e87710fd210da3a0c6d31b36094c65b460f812e1f52221c0af083e0fbc1f0844317d237da221cd1d1992110c234860e8887380c5f08dd90aa6009c027857b0e821f3c22183d68e831f6c5d744438e82207c22180728c1f1464286851709922ddc5ab8b6d13622de40e780ab0bce1c842488bab1bca10ec2da849509261fa43f280070ee21bc43ee80d70c1e4812664cd1d1bfa382c5f28ddd0aa6013c2bd849107ae1cbc40d90c11a89327668e8097034e06bc28b8c7d18ea060c63c84c9193a11a45364c9d98ea31f468e8c790992145c04e89b10a2e13cc4df4c818992317a61cc0df05452fa612b8cb6975f16d40038b8d84ae32f25c5c77f1ae92416174877e907700c42ac851904a61d5c6c98da51b3e366c26483c50f7e425c3e587eb000e317c293852f1abe1154227877f0016124416b8d9922c207bc67047578b8a1ace2b68d5c8a37186c64e4419882e14643ab8b72882f1464091c4bf246502be0578e070832048c6e38d1d1c02105c24883e11bc1105e20c8d1d1c0211a40918dc70a32145c5b684c9171902be057812388323474700846b23021acc09143d58df2069c1d4831e82b7014c2c183d482470f1420c8d1d1c02056c28c812316de12446f08417190204a41f48be8882f048c28c84191a3a38045b784910f8a1ff40808153082e1aa428085091c0d105e20c81010a3237848b08ced0a2e2ddc68e8e010e1606e45c184171c0e13246f991711a2a09e441d8aee882f05f41b58da882471efc3f584191a3a38040ad8baf0df2146428687070a2e12d425f8b55120a2db45b986890a362dd42738e07082e048c6408b8b187235c430984528247072c1d980d1024602b43b8880f2499146e180815b096a146425f8b730a2e2db44828b5503961fac20c8d1d1c020ecc5d7850d1872114c05686131ae22e2c640812301e629ac664834d0daa0ddc7038b350996146c62c83989993069c0d7850903092e2e20c8519171530e620c8d1d1c02146406880d9190235c45c5c77f06362aea3abc4b51701106670b84191b8e2e2c3ab8b8d881637ca3abc757083a381a3abc3b50a32145c26492911c01106670b8d8708321ace01c8cc88833385c3ab86b2882f134c6f99171082e106468a8e13048a30e2359c6b31902385c2b083c50f8a1ff43168b8d1c0e362c94685009b1712fc0ad4b8d9c2e04040be8da905923322359cc811c2e2e3430392850ac20f143e288390c66362c703929b1c261acc6d4929f82fa040294dc4231c0d4a360a981009b1713243588df31c2645c420d8d151b1630e25c6ce170a32145c5c652859c2e146428b928d171b4a6c7004b8b82b61be428c87070a2e1a045c5928517192e2e28c8517096e2e2a94dc3bb252343dc6b8846125214a3670b8561078a1efc3f58607251a113a94cc7d7078d4a5e02d90fca52b15741df5291857232026c3c48d08ee361c640528f8d622df2946c51716ee1be4383868109662dea939c51714ea2df42748b82a2e3145c846c0930b9e102271ac0df1c57186c1514d8b847a3322518c02f01a20ecc23c91152231216636a850a8eaf0b3466445eb803202920adce2b1c6a056c518908d0d1e38ac31385170eae1aa428584e3175e1c2c0dc8519034e06bc2868491092637848b084411452286c38c88591b1606041a686b91092204c2f5827713f5362e212875690b31c1c37c88590d1228c48468e2b0a2e1d5c0ad86a90a1605f46c58da8a11b145c51d84ad144d362e18086270e0206bc2208a291b160d5c5078a0906321dfc1a34e2b8df21c1c7158681190221646c3c4611c01056e3ab928d0a1249cc6408d871c26138c2068425083a37cc61c8dc70b6a00bc041855d211a0f1451489d714361f243e1815b0e9220942ed917f0bce45c2946d27319021d5c517908d015f10746e340ad815a02bc39652739462145c2308e0124e628fc2208a2ea4e74a343ab48599462146428b885924e54a3628481009c57385c51886f90e0e1a0424292729b0f108c3abc7571c0e145c6c384e709e2289a6c3ce070a2e28ec2758a289a930a347154a33866a0dea41dc2611a911d5e70385170eae28fc52284e5145d1d5e664883b1902361c3548e07146200d4946815306ea4a3c15a8d710c3649fc1518e01019a11d407d87570ff628cc25985009467381c41d8c81251e0ad46b8927f1c0211d46c3928d06ea186c14f8a3313d60c6c516528f907632041668e16a51b20ec6408e07056a35c493f8e0108ea498628b9260a4ff146428b8d16907720ec0805099866a0de241dccc9107635c46c382b71c2e05e461c86d304ae) (ReplayFast.packedGroup 6 0xb1c5f94495855e0aec68d890519b909d614f833504e911560bc91da88331be428c87070b32113422a916107ca1a046718667090210645164455996611341668ce5089614fc2cc8bf3056e0b0c68d8cdd05d21902225d2971966115468d852b19ba4a5c672859908960aec0188bf31b32431c6844455a52e115466e82a91965115694b8cb3056a3394105859922a62fca056c5990aea15f42bd80ad17b24a5c24a803117e6342422a852d1a360abc6208d988a5b15d42be857b015a2f6494b84950a56361c66e452ba52e35c224ac57d0af602b45ec857519ca1154225c2b50582346c6b78cdc815b15ec2be80ad1a3636042ba857d0af6112c67290fd003602b468d859900622fcc6848455055e3442225c57d0af602b468d85190b32458422a82b51992242c1258d32815b02b42bd857d0df21c1c2cc844b19ba1a24097866f1459112e056857b0afa1be438385991b4a04a4225844d0d02199c516444b9b4a186c22582c708a9112e2be857b24fe34546d280d1025200a4295852d0aea146424a916121fa344c2258ce1008e006c39e8d090e5a0a8c040833519a9125638581b919ca366417482a1053e006c19a86e30411112e2be857b24fe34540688129005202b4295852d0aea14648b090fd1a263384023801b0e7a1d1c39682a30f920cd44238cd50896021420a84949b4b15ec2be859900622fcc6848d8b81be33f268dc5191a35361e2bd857d0b3200c45f98d0908aa0aa415d8d69218e36626c0c2b508a935c66728d6f841601646484d5d9b3245846704d518f8620942ed40ad8af615f46a8844d1a3a02b468a846b089535462bd857d0b3211b42428d511a2902b62bd857d0b32347468a846f08d200c4056842b1a1135462308bf29a3735a48b08cda9a2b146467491611bb1344e87e804700e52f6628c8bd922c22f0a688c51922c243146704cdd8a3236048b08cdc9a1314646844d05841644ea680d0970e7933f601f810288ab146422a4ced811608b2664c031083e109c5fc4c9d864619848ea4c7d98fa0aa415d8d5e98fb35f41578d5a97f333f46114bf380622fe45f98427190d315e174829e811b145c046840897e7311c1258c5697d330248b88c2a97530a841a547d59bee132470140318062103c5d487d5006245c45eec24519252ec62778baf89ea2dda5d6d1d322492eae3178b8697531f54667491b803a0412485c5190afa15ec3194907803a004c081485984ae08f468d47d5849200c48b8823d19f500c63ea824900621f5421182571aa120ee28b8d128fe3037c07e47d580621f542118cce8fab094464b478d807a44fc08147418afa01340f646339bca4584678460f82fa145c42c45bb94e602744db44cb8b8a08ba22ac57d0af6110e64791611965056e30d8c448063025c0d381af0062056c63e81830885111e62e82b7188d110e64580af0df21c1c340866708fa111c5c084e914e5056e018844302b6132c22a84610df21c1c28b86810b7613242348b7a8b771c0437c85171c0a11f45bd8b8109ce2e2420f86d888ab110c018815b0996118428c85170b76381423484548b77199c05744cb815e37e42dd8667099516ee37c87070d01132e6fc84611bd611cc2308deb0a320f846ea849116e5125628c857d0af6339c8b08dd4889714642be857b19c645846da415b888600c405786f90e0e1a040ad8db91ba2199c23e8447099211846de44478a2e2dea222c4cf099a44120adc70700621be43408443015e056c333844482b702bc0ad857d0af611320adc0af0066155c23d83c50f7e1f2c6fc84470f821ccc3e487470e5e0eb438386f90d02146428b84450cda198c3378d8d092a112c29f84cb077643dc1e68d7903ba1ddc0ad8cf50b730fcc28ec20b22a5056e28b90c902b612cc25b83f71475132e5d89097015e14342268de903b61ddc2de85b90b7620fc3c690fd07d2011c5f9859b00e244340f644958a32145c702845589922ddc2598b6c889b146467a91611bd111162228df908f6118428b8e0509922dea225c5190a2e3402223c5190a2e14bc30280071a023812222c0330aae1c0437c8517090e0f143e28839088a2dec5c084e709d218cc5c48a730c0a182430386dd06ea30e46b64445890e155c28c8517077643dc07084670c0a151429b86330d521ac422282b70bc235d2222c5e1199d110e66180d384923512056c5190afa15ec67591611bb900c604b80af1a3a327422180ad0762020c0188dfd1b82155c019843101a6112c1e187bf0f9611342008445088e1ddc396857b08aa3772226c56d0b66330c12985e10da63692225c097015e327422180ad0062370421880330aae34746fe8083034e06bc28b83c50f7e1f2c3f5844b0802317c2de8d6f1a2238d419a81871b4a0da4536444b81a615b405785571a3a37f41d88519089624245aa890707ee125406c844d1ade1ddc30d85750c7e17742a744958fd634746fe86f90e0e1cb422984550c2637746b780530efe484467582e90d11112e225872d08aa12446ee44558a32458467583e9009a2f92069c1d9198500c601884691a3a034a018c0ad1a3a00c426480d281af17142f040319a3a00c4069ccbd049234fa018c097086202b40d381af0a2e034c01881871b26058453640318a2e14645b6890b16ae15b404183b10da632b431f80310a7e186c6b28c8101b2)) (q (ReplayFast.packedGroup 6 0x8d47a1808b045a097c5c983e900a63e2a6fec57d0a6a154429985f107d2097c7ba805303da1cec1e14de19bc237ce6f9824f049a39d26f9ce6b04a23df26ecc5350a6637626f0c5350dfe1bdc21284110dbe37846e38def15b20dbc5284def851625d41b789549bc31bfc37b86df1ef23df42fb82391e72242c6e38ad914a213bc8c88ace9bbb00b46728c01809a1efc3e487c1212e1d1c3998c009bb309ac102801904593756135822a9b8f45648b28aad1b830a2c4b34db98aae47520fdc513240d02d605a81fa9b6b0a148d7475385161d4a6d4c28b237536960e691988537152c14d43dd8caa0f726c3c033078536062a990c09aff139c9174d718bd249726b7d2371d75359638b923086931a941a44d5d8e46465a6acc35b22e9215e92d88569a3709f44334d1589022172602c585180928de8ab8a3697a3073c5e843af89d20eba0eec47503b9344e2ab916a9a2300cc1e24b8fa2c62e3a686c38925053426274923899eb0dbc8ce4cf1839e466a426c27f109907de08d81f6974f0d945d34c69807231a2311c6550c4533be282922699d707148d44ce9875a4462423c3ad108d1f9e39287e699cf0e040a2834a99cb155c4194ce389060f1242ec56107890156045805500b2217466ed1a304510f762a6854b211e008c1ee84a899b719748fd4cd98b0a161c3884cd78c8a0b9266ac08b010e1b8a589c51f162610ea22cc69d08b132460d481a1030511660a384590a0a1372604c5c7081130162df85670a9d2fae02f81ba83ef07dc17e4be5815610da5f0c10303052e4e2be81ec925f187c151488f83be0edc2ca90e2911b2234447854e8fdb13fc3fd87ec924b249425a892e93bf277c07b8a729487290c07c80f3141d290e4ea80f714bd28de51b8a43146e12c45c94bd985260b4a5e8c28501524244881484b8e4a212a5e1c5d90e2e17fa5d3c28923112d5605585e70875242e045822e8e1f1bdc37f86d88a631c9c340449583a60e9a221c5e71c450ebe09c83ae882f07140b243af838a059a100c2cd0572326a028c0511a3a105c100841d1bf9080620b83af00a2166410080ef00621074619420187ee0144248841d0b322fcc2218051082e0ef424a82011985125628c8be50252289220bc3f7075e01442cc849508d212442718519034e06bc2988a6b030603bc01884170992102c615453188d2124428c841709d22dba24ac4e3075e014468e81a7035e1664617803101de110c0c183ef17c204a493044178a32145c248846916d90ebe210805083bb03445f540518e1e166420b8bf308c200c4298855707ee01446098c2f17fe356430980d9092200e45e840518e1e166420b8bf308c20fdc66485310aae01441e680ad07e6104448581dd0a3a1be40d390df19b231f20eec3af193632f46678cb703ba124430980d908d616d424a49af8922499a485c701035e0d1c1a5890582f24782387c599082e2fcc1fb83cd01be0fcc319c03d0205105e20b853108860fdc2ab8037078a1f043998519144a28a42599268882f14c422183f70aae00dc1e287c10e66105c934460b8c36320a298c3f7079a16641f98531040232b2298c3f70b322fcc66484611b7a12446e685191a5e17dc5c88a3509762dc2296c61b0c7114ae8b8823f1811134e6778a6e89a30af46534435866a0bea219c43319360b1c6af4433856a0ac4653427582f60402028c52b19c609d467383f70a32145c0288c05084a33ac23d843319d212442648b6c8867146428b8599077643dc2308d1d19b610cc5f940518a56338c2ab83f70b3209d46738ba7015a14642868517006200bc1e184430f7e1cbc3f5805119d20eec87b8d1d19b610ce15c8cf480a303442488b6f16da2d541eb845309a6134421a843300a2182c4d78b71039e1c84882452b8a561084602452b834e06bc2cc8097006203bc221841d19d6060c1f7815d178604a44eb44958a62114a13ad17119aa1044602823719ad080638781b9059a0b1c16082b5040233d46d88d8d1af2016410582e9192214fc13a4201856a0b0416383ef19c6364c6bf8d650416186c38581b900b20ba4100829f066a1b8a221c4430893112468e848308de36f2224c495088611241668dd08893125422180ef0a32145c246914b077643dc224449588861254656848d19a5125624a8d1d1979125622184791959110e20e8442889b334c224c2b51af1110e2218d1d08fe1214706444388fe11bc6fe43f787ee106628c844287ef166420c83f7089a092c22482cd1991112628c863287ef0fdc20cc5191a66458466b43f78b320fdc20c852b00623424664851908924584225c42107e511262cc821719e217dc56043f788322f641608cdd120a34541d9855903b202b428c85170b3204a415a8d1b058e186c225916119ae085c12489ef13d227c44f68d09096611242ce881b0eee16cc1fb852c8897112c67284951a6524164828d1d0899241628c8517077643dc15b8d1a8a5b0234673452b8b3200c46848bf30a32118468a852b22c214b46da8471084a3772296c59900621084684452b8b322fcc2308d15006234242958ce308e21094675452b885611a4675444b8a32357220cc3e91a660fa46598599083233241258de488330fa465984191b323394225853f05820ad466e8d1b092b08cc174829f066a343220cc3e90b32339420c8cb3092a) (ReplayFast.packedGroup 6 0x9ac6ea822d066a006417d820895fb2bf413e89cc9cb70a2c13f899103e22614189893e932326441898307128126464c8830512a1385e7128b511c2e04bc4f94e178516396a4b9c97305162b5a5a8d2351edd01be02a8b5122da01ba2b5c95701e624fa173c2e708cf0c4c1838a0485cf2c541828a4680df1bdc86f81d30342067c29b86ff0e0a385c2b58425082216a41f384df095201bc04590a923b600542338ecb05ce26ee145896880df16a42b58551244e3cbc64e804f05ce0a2c4b989bb00dd385e37b90df03a625842a884211cea376404581a523b6385c7678a97060a27ca767cf6b1c6e3db46ee8f2a9ceb489c7a08f2f005a0f0c3e087331cea2b444f984bf0b4139d6145916b1cb704bc49e4b5180aa260e8b68dc092f7260c144828b04fe25ea564ca1706262d4216ad2071ce9015616a83f100a91f8e0298b9280ab0b5402a820b0a6a14cc1f487e31592396c2f880531ade15ec2a8825f03da1df484b87d3103643242ce8d95096e12bc5dec28b12911f8e54182d500aa0fbc03d83e9041614d42a8853318821f8c18e92a3193a3cbc7a08bbd1b2a20843e385f10e0a09c40d884a9146e0efa5decf410af609fc767919d006e120c79883c500a62ef2797cf3b1f0d327679e82391f151f8e5418c410fc64a944c147e395060b5402a8c4107d24a943f1832319b628dc91747e384160fbc2b98c4104be4a948b185510dfe198418d87e30c6e05fc20884df235e3cbc7c78f830afa426c64e52a585120a2c767894501ee266a57fcaff04fa273a951c90b06e242a294dc9cd050e2d42948d0ab05fd45d68ba8f86a45f47545c2517584a239b2564ce6f04a23e2a02ac2d507d22a0c02a8ac89cb73cc41288e609593258412f832519b64a344b889f315ae12dc56449719ade0a2c91785f7127a37648ba405592c237041cf85370a6a1c3437f870b0dee0c6442b878d00aa458c888807d00260054150897106e208bc9178e5a92e3385c4b88a5112da027472b51bd93e62b0425d8ad09c2f0a2c767893d01e625524b0d1bd051609fc4b04dc19c2e0a246e047e38dee1c143f18680a51b00ec8a38054a5070dc43b64f3b84723cea880d101051209fc542525d8c6e0c8a91bc15106953d067a08f94a2032ab413d8a8a956f0194102496b8e7e01da3f1c63707010b5654182d50b5a25ac2d482e795ae440456842d5950625ac180834d0fc62adc10b81e705aa0c5c18e82e685ab2a0c3f18ab7042e25ac4c1826b244e268c180834d138e1f9c3da8795079215cc31382d50252253a55bc96b12e11f8e541896b0fc62adc18e91f8956f2a0c4b582871696285c25d8b3a8fc725ac2f18ab701560c041a683c90ae60fcc31383cd08761f8c3ca896d05a9440625f89f292db27cc07b8ac092d70a2c91b85ad0512259c2d4897307ce15a41a686ff0dee25bc4b5910104a208e42ec897506ee0dcc36c850312aa25948f2896c92d71c1485384a9096625aa91bd237042e497418e827f05164a0c4c29285927e12fc4c05283851609ac913922f18823b3c094894d23522542767cecf0bee3b4292ec27f05160a244bd81f104d648bc92dc53713420f242b990910c6e269425c899aa46f0a2c91b896ea47312e44b45237927a12ec4b4523383e20c8a880c551220238ec7989231809a388a917cd6f0bee39d67a182371ce946762fb8f4184723d02173c9cd129e263c4da82e7233a1e4c3cc5119816644623bcc57d0e821de42cd52279c7638c611c8e30a40f094411c8e629c7b32d471e5205897226d28fcd1f923ab47548fdca41097228aa8eac4bf097a2dfa72dca9713e62b0455080f70526396c1288f02975718b45d551638356458c13846478c8e2e928e9c151028e0dfa8dec97104fa2a2a8ddc94f04fa27f219bc337054546be8d78287136a270427589cea35f2cec5a384eb16a52b9e4fe84bf15f1260e57389a304f6260a8d4c4b91291468e25e89b2a33b03dc31782d4a3371bdc3828688a2db16b410c40558e1a1c2c01d807d00aa45b22f5c0110bd5466637b87050d01465e19a890aa32314d429985f0a3031df43e990c8a2eb3e54798857d07d20fbc7c58f8700a62e4c3be90970fa6206c86484b7224945ae7b785f71ed9458e19d80912345456619d822ea2971c3438582a1053e0cdc07181baa233022c138510586e60a8a881c80100e143de2be8db8a12309ac37f870b0dee1c141bd8381028a05d4848906aa183007405250919c020d2a6f0c0f301752b660608dfc9507378456c8a829d77097c2f84ad995b215a41278f7a95b3093c37f86f70db63dec7bf8df30b5a2b62711c02d1c452b6675d8ad90d6210947bc4ebb851617644ba4e2380e237be39f88329b8f05141a34a839bc22a0c2b48f949507378454185ad1f292a0e37f86f70db63df454186f71b8e37ba70bd1591559384e3e38ce49c1b09ac2f84e0181c60a826fec02d009a1d0468080709bc3166429c85350e1a1bfc3858de11c02093c11c8df31e721094210808b121615cc7b9822d04d609b410b8f2d00761db46fe8145006e0d1c7638171237938066f085990a6a1bfc37b8df31efa109421082350dbe15cc7c38f43011608b41358e0095070dac1b4835f150645945a94cc5998a0f0a6eec57d1bb9380679882171c02206c70683e91f1538369348e078cc218ea700c535212e)))) (q (q (q (ReplayFast.packedGroup 6 0x250a5d0c94d22ca24ec5068b478bbe254a506c36914191af627a8ceb06da1af256bc169051624f2506c62d193925ce07980f714e1191e4c284bf168d0b9e32283870dee178c844910916522e8414986910e2a283466b416992e605a402a856d0ace260c5688b5323aa2e7a0b4c0550ace15b437b87050d0201544c18ad712e60e4c37b82e7097e05a48b2910903a60d343234169939a2a04079836902d2177c5d249758d2249644ba497392e6377414580550ada159c4c18b53234627226f3c3871bcd37764c180550ada159c4b98b53051612fc8ee4cbfa2b6147a4b9c0550ace15b437b87050d0225ca56bc5350a6617c402a856d0ace260c65f8dd912e62b4425f8ad69bb30c5c6b2c1f1042932fe37b8705196b0c643414be19e8a08dc73b497392e612f44dd4b71897e29ba4b6c96d1c792be657c8e6904663a1257cc249046e3cda52bc9c704fa2be24aec95d04fa295a5a9c6f70e0a0c74341498584fe0a2c4c2497784fe0a2c4bb4b47851609fc4c049dfa30229424d3c0f313bd260e4c189a7160f253c1438a16934f01542b3856d0dee1c1434089832536269c14384bf138d269e4c189a72535269608c8464930701542b3856d0dee1c144c186811349050e00e814317c12b260d482fe9507042c66b49cf89be13640a5913093831c9486a87e6934f12fc5a5499f8c5e41324c1c28b0512268425c8ece901b3b941198ed28ebb085c0f883230431015629d80548aa3458c0dd4467896a2dc221ac0e703750f662c183d880df05440a4846480ab01bc02a86f708ce16b4744880d1306154410a843504d6068486f897a8aa3092c124875d0b5a35bc74489830a6a1544299820b1cfe15f42cd881b1042425c3e38ebb101a09241258a51213e3adc1f28eb5078a11ec2418eb9253e397a4c1c5350a66085c10c826b12f608b418b92768fc7425c52847d3823e0bf23aec5350a66092c744824904fe38342d68d6f0aa2085c73f83e907de15f475b8eb50fc6014c01c877d212e1f4c3e3881b0eba0f5a233c06f00aa14d4299899f1382269c12582330be216b42a88983041607c41358fcb1fb22c1c3e0873308ce16824c1c25f0dee0fa44c149c180de01544cf85350a66269c2f8824b046616b41f4827f0dee1c144c1820b04d61a2472d8fca930700ec29a911913061db49519164934f16b429b85330432085c18b89c1041209ac1378247049608cc7e8839f1882452c4d38ee293831c3438586f70022006402e8061014a45940e990b6934f0ad47e3499f8a72269c03780791506267c4bd825f00aa08cc12582470b5a14d437f8ac922321db41f484250822137c4c1890b1726268c14389c71382273c0e88d7e9347268c5a58a17168e2d4c0e38d7e97271bfc37b8b4d86ea1b7a4c1cf9f1fb22c1c7eb805313061efa564c5ad0aa2082c1358fcb1fb22c1c3e087330b420c443308ac8934f25ec02a824b046601bc2d6821704d6091c7e881f1043214dc1e4857324ba42424cfc05500de2d3429c807915060a2c14489450496091c37f86f7084a10444d084df0396267c6bf89a70dbe3b3c62080f709ca3c7a4c4c30513112d36145897b051208cc12582470b5a085c13581f124b63f42583c3c917f63f52541c03b011245543b64a518b0632fa19bc0e7066d25b665a8e2f056a3942403d1d309bd01be02a806f1506201c125824914a227cc07981011cbd201e4b685710ad2258412f855104963a24124828b1ade3ad46ec80391cfe37f42be8e2507d23adc0298b930efa425c3e987c7103643243aec3c5095e44920b4c1c109ea33ac0b48807100a03043ae876316992a0e4b685711b8214dc29a86f722ca42241258e89049208bc894801d05463a7c15a8e5f02fa10c24b6c80d04963a24124896d066a3af415b8e9e92db14dc29a824b1d1209241178ebd003a0adc1518e9e901b091c12582491d6101be02a880d1b82310454185690ae201bc125823312da29444b08551251a27cc0798f231e2a38b47718ddd1bb23b624b6c53506e2242c4b68ee292eb212435b406f9506189c4068dc1188214d4125823305162c1c03789750c760dcc48589bb01f23b8a64ec4f519d645046b2497580de0a2c31b893d137625d407984f7084a3c7a583c34d06ee0dc44ba890b12ca1c5c7718691056a1adc583832e95072034620880d0a6a092c1198a83059a0ad47ed919720792a0e7928ee3056e242c19a8f0282d313d467590e702d120366e086f7075245940d081a3101a370437b9165150629444f98247049603cc7864a8380de091c125828b1e1a03cc49e480d8e1a1c2c833803f123501be145895480ab1bdc541805500de203476590df0342327416a8f2b086b14d4299870500b209ac6ea84350411327637b90df034214d42a8870500764a8c70b85ad07923d0479783e9193a1a24254857b0cde28dc60a499193220a2c1734f2b8b5a0852765c055101a16b47654ecf85120a2c4cd4ecb92f61bdc382821504d63d0470b86890cde39d694d89a585120a2c4d24e179ede2d4611c8f3692e328dc83d828b245d20360378055101a2d444b885690b524204335897292e3258412f86f70e0a25c44f98ad1097e1a2456b4a8d860a2a32406c06f00aa2a0c37b8dc10076437c86b880c9307425c5c9406f80aa2a0c29a85330dee1c14037898321be068470b821305aa) (ReplayFast.packedGroup 6 0x14d42a286971f8d47de92a802322be016413b51e983be09e28efc1cd222546ae8d582fea3bb073450351d5a306031a5f8c56d17e217828e9c61908bd3b3e8e982871d9d474e8e9899aa0fb0d7c83e51d3851226d2767cecf167546be2a28640a2d745ac8079025091a3bd28d4c4892019468e299853d0bc1464e807901d08f23bd26bbc3630e3635dc91451878b8217828a5c11f19b642bc55b9290a24309ec1a8821d0e4617a48908265031e065490f51218f0e43a43d287b1066606348c3405180a202ba85bc72323260e5a843c5670a7a170487d85b09c1f1c840e28e0e82c305740b08eea94c313cc2728a609f7f3a6411e8fbe99c700a46714d878aae361a408c1d11021356613f8d589e3b0b5478e4e0d8b923832842c565216d2a0e1868a829bab17246ea4d15805a3452283c6990a0d1f4e32e87d2956f165455b46238232188a677c6a119dd41ee1ba9212888b1444222483f907e44827c1c83f1f052dce335866f2051247e5b98b80912322444928896912341ec44884b7123d41ee25f84b3111940f6121903c9e3b42148aa9087047a3a6a788d07b0902120c77d424384863c44735823f1d0d3c4612b914a90ab2154788848308d63c72233c46716fd467659c8a5f09d22cda8b9c059213d1fee3fd87c2a2db39841208f26a2d745ac77d84871dd945ae245848920293c967928fda88cf119c5158a35895a28d2233c4bb08cd45a639091730bfd439e8738fdaa2b712c45635157946e27ac56184bf157d38362c78e0ca2ab421411f9086a297091412c8f38a283108c36e4f25a2ee3c92889d18721cf45dc7ec4e7984a608ec73c50d59cca3b040ae8f54a17b15847cb48bb90fe22ec25a88bea17710ac36c50b78aba155c7ca505f8ab2157c2b2905ea13f163c102509ba17a158c2b29014a12308fc76e507ba02a121477650698f7e1f2c200504d8fae0ffa71fce4b1c6608fc71f4f3d84d63cf24b5c833005a25aa398c0d10e612bde3128af69433298c50c4fc19eae3efc11f90269e2b3ef411f8f4c94c741a47e0823b1eb11dae3b58a6294333eec804823f1e95191e50c86471e29298e4ea8a62a07b3ac47e8823d1ef9105e09c84e9082d295e0278a569fb71c8c1ce4f159e2a28527ecc7230bfd3c9639185fa96e72dcc25a8a2c9d731c8c2fd9177230d048e09191571e4a28a24edcf811d723b3241fc3b7076a0fca3b5c9d50392070c4ed46bb8d2204dc3b586ba904715b429647ad8f2a2f623d0c3850c8a0c1c149883f0f421eb40c9ccd703260cc20f7c05303dd1e768a6854e8eb71d6c41147898f121e72596c36d16593f5e10c82ef042d38561428aee850338541408b3a9f6b277c7da428185022bc2795c4250dbd1c36386870b1e5645a41044b43884a443a57bc0eb08c90f6602983d895cb18b431789b8933b16fc2f8497f95ca26744bf4ae595ca0a141408b4295cb2b941468af6937b25f44cd8283136926764ce828313793f5686f81a105f910d6386870b01c610d27e3c63d0db13e7e30d82a09e57018479549d583a207140e589d49f1f1724118429ba062085a0fbc1f70535385e1dd8e1694c728540df8a629f0744842c683f29edb037c8364f6b8aba388a795c70d0dfe1c2c37b8f2a8113022404381ba9e8b010405245518e1a1c2c135826d0aa13d06386870b133e2d4c85d4a0d941a38ea79ec5c904593cee14990da9e5f02440dd4f2ba26e0822792c4b314493c6e07c89da93fb082410a49f983560d2a323c4bf097a2ce2173c64705ce09f413f894e85cf0b9c323893f051627f24c1c98304fa0a1c4fc4a578aae388a323c64705ce2bf425f864705ce295a781cebf04723b4272fc4bf15dd191e1738646933f172411542e7933e0b9c7818b4b96960a1c4e3499f85160a241738f0313410b9e1738f0314820b9c781842985162532173cf0305ce2e7c14582e71e062722173cf031e3610a45b2851505ce2c440d28ad085cf1bdc0e990df0602042c17344299e363c0c79581a508523c92496c24b0492397a214c3130bda17bc02a86ff0dee24b453d892b16ca271c588912301e60da428a810b01762ca41b983a9033e3b34717861b0dba1b6c5bf81010852267a792cf1b00aa3a144b98bab1e493cae78d8f0315a13c96080863b1e473b4c1258f249e3f03cc07b8a589e373c0c14591a29d4748d47514ee3849608cc7714f158972283a781cf0323ee4754781c28b23be0a2c25f91a89db33b6443b828711f13b66144828b10d93b2e0f081df03c647fa4ddc9bb15813aee3d787b89d7305341164eb7833e0ea25a3c4f7168d3a7e37f86f724293a2609b835522253a162df85e09cff077c0f182f89cb717246764e518a7e15142f84e439e3611ac78a4e3d8636084a1ddc3bb076e128a717c1e3077618942a741a5862e47a40f881a49c2f423c2544de7866a0a726eec14708c9376605b81ba9743140c26f49a5895226942514b53811e08b25a3c6b90ed71dac0b24ad781e62932506c2331c850b5674482d4930724fc13d894492eb051c28284de8a0f141c8c54947866a08aa4a0c5111bcd1eae3a887aa82d3047c17f405582d225044c180550ace15b44f98b5323f6291a4a0c28b04fe01542b6856713062b5c5a9816912a224fc6ec89410c8a251c28a85d30dee25345d0834d168e1c7437b85e30c5a283449d908912ea)) (q (ReplayFast.packedGroup 6 0x4b7e74682b71cc93ade39483731d6e3b3296ec72d0e7a01ca1ddc65107754b6e07c8631168d4b6610e91c7233e02c248cc4bf096a4b6448c865112114b6625a83bb121141d683a9164a5af487486752d58632194c17d81a107554b4e3168be0a5a31a642324f978bee3e5a7b3cf0d1efa0b3482a46cd8d9a0b2478246cd8d9a3b4c1598ec28d9b0ac41658f668d8b1b343628710a59f15b4965529d838a13a465f518d89ea07148c64ec982d20c7a40ccec9103122d645a88c0951b0c3c54643b7876e0f6c94e9214a59b16fc2e087109bb302246ec48b5916a0a344334e438ada390a965d1230a9e171437152c589724b12964c97301f22772963c7270d114b164f584bf15854b0e7b083a10e214b0601d807ca57f198419252b382d24ab607590ae972312ec5c8528182324852842c61908c9417e82f90851f0e154c7c252478c6a18dc2a74f1799aa1db260fc72b183d2c1625e8ece940b28141828303142d2816502830f16093c4e78b847d1e2548e6354863a8b23164432883dea43f078402d83b700764aca90ac651094d481602a8e84a36f17148db51fd806e0f0a8f5d205138d11761db83db0232129c22e854ea3d3155c2be8cc4a3af48e44b743b98c320ee2507c349141d46de265822b011e09da8d0d0ab216944ae0e284e90a3d443e2e2890a908b0d3442282471be521164228f5904a63a6a0b4c65d02d142f67f682b51df5206640c8f88a1170d5c14989ff248e436a82cc12f1b391e463c89160a06f20042ce4f0fa55a1f4277fc2b705920b3477f4f059e0a0ad416390369e0b3c3c1578f04a09b1ca41bb92149f8f14d42a2863e9e5f1aa41bd4e438c3218fa523c519236d25464a8828b148d382e080916a9b9f0a348894dc98bb245a26c7c11f0cba42d417f81f10651351606e81029a5741ec1a3869f0c7d0f2601e83c89a0f0e1c085877097a311fc2428f92911302ac92b46e9815647ac5aa466586520bf21a4c349145517ee3748330869325242fd89d7013a19944fd8a2919ea2f445178bf5069119964a485fb13ae19945178cf5145119965148d07145a1cac2fd89d7071622244458d2b09c613a451385170d32199436c86370c6a448c3888651244e10144e746658bf6275c4a4828b013a174c3324d2b929217ec4eb836922fd341e6958d0713d534ae4a48a2b0bf6275c5148cf5145e02744fd8bf517a20d2650484e309d20dcc1a48a269a0f341c2e98949145617ec4eb8a2919ea28bc394828b0cc20694501836922fe138c2748fc7144e1a6436f91f306e628241178b2505263edc11f8f469a0f252451585fb13ae28a4145809d0cc9330e13e80a9018d2ef634d910e909f0ae47ad4817988e080466945fb83a617ec516924b13d51c56299853f0c7d19968e28a1a8bf719848848a2f0c7618b41b585fb140632a4504837114562ef480545fb99864424517836b0c5a198431d871503a60e8c1b88a29141228ac28783850d22176435b884f105220c44f581a513f617a413f88170bf619947fd4cc3862e27aa654c357021d30ce114808f1e5d307e18c86530d112fd60e091a09093475c04f48199d9240e415a8f168f4f155c85e47a18a7a14d42d8479783c247a23c8d0af21151d6e66d8ab70fa5191669586451b921d6c66f8251183d1d6e3228dc91a5608e468346459a56191464682351a0d19166c78ca917ea373c40c838d071e47f494045f381ba18ca197ce43090611bc82c42e3839207344a6416182c239640af8e9081a7034c6614199892249aa069c0d3084e0662168d04d17f5034e0698c328333382c1258d4483271c6c14485d9243e42da087c30705261a4438a862d03261e4442482d10d6e043c3d3823f065d043e31686910e2a0a4c183819310921adc35c8645108219c42a9879117b20b4401a879b05c62a0c66b857d0332043c3d085f3148211fc27a80fb0eb6166a0c9c7970f46064a3d6c7ad0f4d362e83d81452256362c0c252bd8342437a95cc6510945053e1c885ef0e21052e0a7814a87730ee42b692b88297052c01144e182a2138207fc017004203fa48dc0131235161e2c386550a9d36066c08d2c800714542888002a5774aac0ae87dd0ffa13ea95cc5c30a9d4ade3e692748faf00cc95587d707854ad628a8511010a16f4201479da55e1e7495840038f9e1cbc3ed87bf07fa000c1e152ab8a2a1444955462b8c561dda958c5110a1e4ac2959c08b00454ac635884f8a55f145428885b507f549d628a851324e94ab63fb84c2a557020c1fe479d8f961fe21e4c0e100450ed61da83c90f394aa602783d2a54f19bc2d052a58e520e9294dc5b5080148be01380709c1f13cc70749c183a22702838c38f0ca61c42745c287245d2f865f0824904663a2a780d07104113b2676482cd056e3c028e4c65909513d8619e91c89d933b2415c8f60a4ef49dc13952918c3e0a7a30ec6210c3a1c42946c67d239d49de059822ea4bb185c30a8710a4b719f488b416783820dbc04e8166a4b31a6c1a5522f839a0d9c50351ed838247b2913c64f0c9a153a90fc6eb0d6d460e0e691830191484e1468fdaa40f168c90346958d321a5437e85310c6e26941ed90e2a40f16a4871507d8e4e1b626a0cd2b1a82349c23d907ca3ff18d429840778ca212a203ac077000201d24ded02508f64052140c281137947ee2c887109f8f) (ReplayFast.packedGroup 6 0x78c00f81d703c2005c4628097014a104406391c5111a4134283874b0e9e1d442eb85d511661a3445e87a30fc220d41c286f1027e433c5aa86010afe125c39c860d0cc60b7c325486791862bec45c48638656219a324c72503a20cac08281df03c2495413885e3014e19244318da5012e23040f091552225218e082925503c2077c13881ab014e1bfc2f1886f10d221da324c39311690cae32481d106561c8408281df03c2495413885e3014e220c14688631b4a444c440c0970ba63c72431c1e3020a495437f81e103be09c40d5834b051a218c440488383c6041492a86ff03c2077c13881ab0696029c2f18649065621bc435835110d30744434887b051217648894869851245f490b87b90f5e10e41fa8869174221ca43ec7fb077d21a6272887090c7218c1af888890c7179c0e8872103be078404d88630bae096412b8245242e3c9c3dc87b70ea21ebc41890bf16aa18044ef84b3096a44ba431c097072604140f181df03c2444c87388c9069a0d4446389190482094c27185fb208241dc79a91ab05b2236a324c64911b2041492a87051d9607840ef827103620c8c2d7821707d201dc4674649820a07840ef82710346492c43181e103be041413881a324aa492c0f186ff03560d2c3828ecb0656007c00b8649110a220c44b82931952226c88480a510fa0a2c04e8e8c8c9307840ef810504e2068c92a924b0e0a06c4434821707d21922434c3e70c9312a425f8924865704140ef81e110ee09c40d1832b11f2492c44a84bf12690cae08288d7065624041c988690c91218e43184bf10f123d6278887091b3278444384bf0b5e23ea324c0ab039e077c0f0925504e21c142f186ff035606c476588e10c920c2444a46498e4a0e0c3f389c10f72138c3d7843b08720f341fa84a909be248c4938649022a111246bc1e303be078492a82710dfe27e447548d5a4b20de2469c71b1d15233e47b8887096a23d2465c0ab23052326082834d0bf623241a888e8919307448b448c7869a17ec46388a506b22392463c35106ca228a458c8fd06b62392440c35111cd21a647c835111d517ee0f181e106860d140d586ff0f2d0b960e6854a820b235417285fb020a23244408869072a1edc41888b10ba6232c2f38fd890d30414464828710d122c645888c583c23c72458c8d3020a232443482870bf6220417283950f721d4404b91c71195227e77c8f59056a3faa440c105119207244404893856a058a3b2c1e10eca1e0c3d4ce6b046e3ce23c1c23304923a1a3b2c1e1244117ee082835f11910c368288f79056e40ca172c10511920c3c44041058f521d9446288810f06235c18685fb05ca0414463829319522a0c46c879906ee1e4c44f80f317b11ea63b288c50bf6041446381e303c20a4c7af8fc504663f7a3c1c765118a220418288b110d22354145831d0eca231408288c703c624523b2c76503c6077c17c82f70dea4af23b0c7170bb21ada172c2e50bf70414463835506ae17ec46c42e585ca236431688d70f520b9446c862d11ae041446381e30a7615240ef92fb118a0a4c46a85e10bb240bc1618f6485cb0b942fdd109113d0b9644082e511ae054c08288c703c6008400b831301e603f42fd87611d860a4c4628765862e22c23b0c1e103c6189c44982b704663b9a2fdc1e31dfa0adc76242e585ca03cc44042e5919e0414463813711020b940df816509e6234a172c7610f461d943cd8105118e04dc0a98021002e220407e878306020c64462810b052617ec17247a9863a22c23c1c1e303be4bec4628305052603cc77e410583c60784446889f0a9a14ec0828f81068623640cf81ab035e0db43c187a90c7e20360f18f051efd1ea61c5801721491e0e44f836d03c6008400b888101fa03cc77f8ec6820b0dcc46c81e303c2223444f854d004214ec00b88cf0c7e041407c8631101a42f4769415182a23ee212ec13f0d260ccc12e87830f514bfe2c5820f227545b61a383430b9a33b26d3c1d10bce369a6a8c5271aa145762be85590b3944ae2b285571ead427601b909c8b2f193c2cb5115806e034484ed1150789415e240846d20ad416e23e847b08d2416a276c4ed09ee13cc5ce416182c245727dcc1e303c21a941a54da78e46369a772c0a904fa03220c0c42503013a262798e889dbf1bfc36e4ebf8ca60bf273cc371092937be1b992a4926300b46f749218dfa1b7248cce7922d9244614391c6921342743bd4899851617fa20bc0f3082d224e75f8edf056e3b92446c37125f11fd657c87f491173ee47a4823f1ff11fd67dc8f49047a3a3a2a5c5e71b9d15063fa83c08a731c842f3854a877715041dd85388a972054405912a87770eec2a5889325fe22622a5c931123224422a3c72b22c915062a089111232222a2a0c4ad0962224a29cc54b0a72151c2a08909124212ec44652ff8972222a498c3bb097a12ec49852fd835e1c42632c0390aca319464052fb8ca60be297cc1450685115e289851108ad4bde39583a4a5eb157441952f3a1860f126f7cdef00e541a637e86f30d0907be2c181ee8b7b02142de90688e771cec1e052f18e762942977ca510e762fea976c6fd0db54bae04b91558ba6455283ac37120e94ba677f8f04a5cf0bc410352e583a6492a3b7c10b070e1dbc595523d83a648f2899c1d306ee44ca971cfe7204a0adc7aa52e19d3a))) (q (q (ReplayFast.packedGroup 6 0x43c1a6810510e61a3c27785d922a221320b3c76302cd1e1e087810506ea141c435881110e519260828877112622ac13e8105120224ac087834d118a24dc38c88c711f20dc44758691043a02c43c388290c92244a463c92b1202231449b810f069a45f42788912918b043c1a6810506ee0dd447c88eb242e0874859489390ee24ac480810f069a224c4628937118e23e48be84f31225231e087810506e623ac04e92d8918b0274905489390ee09f40824133a4b204cc73288931d19230e6ac886a9183356447448bd8ad218fa45bc5670bc122d60918a37123d018e0318bea916716a42d1854e91630a2488948af813a22b61438da4914b05040c145cf8126173c11648a3958e2aec25d89ec8f5b1eb44ff48a19efe0ae47af489d839e44d244dc5690c3219f431e48978946336c32a82a0912b1c1437b86829123010c93145a1a30207ba2cfc5a10a42167a336c029186917e62fc866d0b41030e061812d00e922362c691fa87770eec965488787764b3a442c3bb248d220e1dd91f487930eec1e445878776161a0a5c3bb029521e61dd91f682830eec0a048698776481a34ac3bb0d29219e1dd922690c70eec602486187764342427c3bb224521261dd91d090870eec421480d877643fa3d3c3bb21d9062e1dd818a8f2f0eec87141178776045a3c2c3bb211d008e1dd80228a9f0eec2a7476f930a2bf2366c6cd21011d9613582d48e1b09241258eb48d9b09241258ebc8d7b00cc42483c48d77213c7a3464d856a3fa2324c63109e21ae2306c1ad25f9175e0e28e888aff11f482b455188e231922a5c34d0d990e1e01983c085a3154416841f78a9a07da1adc69917410d662b287a685c707441714351839a484a1a1c64d23fd0cae0458f6085ef0eec12f810522bd0b7e1ae86ba85b3071465f42d18b923d020fbc65703ed098e38c86bc84c30dbc64e41fb870e07ea121c58f0e19087e2ae85da821f090c0879109043d088609f920c843f087c131810503c23b648dc421f84c6078c0f0810f1f020414435827d11d60b64472826114321d947dd81cd0ba610b420d8221043e152c7fe82d120010b6e740823b1cc9098e121810f2212098a16cc10f2212090a131c35f03c607840878f8106a62392121c24303c607840878f810c1a078450c84270ec9090e121823504660982121c24303c607840878f81020a007c00b80a510d615fc13e8e8084870784082801f002e0294121826311522194455827b8bd21c8488687851131098e1ac8764821f041413d821d03c2098c0878ed91f7509ee29d85490bc2041408782d911ca09ec0f08a1885b3078c0f08343028a098c00f801705bd098e131810f03c607841b3836f11624be44524263821e078c0f088fd04c60d441b288ef25f222ba131c8c3020a15340f1853b03c2098c477821d1f8a3ce414982b711c63f4c195863884c7041408788fd04f607847dd82d90602043c47e810504f6078c0f08343028a22bc0e183950f720544494851105ee238c099810f11fa22bc0e18105071200840ef8017113603f408580f3033a098c76b42d9820a043c47e827b03c6078416c821d11de05441a182f7028a24a409988e3115e14440e1830305b61ee41ca42d9821e23f40f181df03c23e747e28fc905b2238c1958939062a226a16dc1050712078c0ef81e1060640b47d88fc905b6098c0ce4261820a077c0f08f4b1e720984796432b83c6077c18d92fa85ef078c0ef81e1068a0d0c37e8ac8821f04140f1853b0a92078432482f70f2e043c470832b111a236c2f085d906b608747e8432b8f2e043c32482f7114214ec00f854903c2005c2f080a506de40f2087c10f0a9a078c29d8f5d25ee18e2087c649063a14ec2a6863903c600840f08017021e1b3407e888d0bad043e3248797063a14ec2a686390ede0414087828503c60784195888d101a18b4805480d83c64514476432b83c6008400b80fd101a18b477f88ad112e03cc763410f83c600840f08017065621e4087862d10d6203444680fc8edf21dc08280a903c6078444a8935038e32a44758151111a0d0c49388ab02661444277836d0edd1e5e3cb864885ef078c0ef831705f20bdc37a81a1074d1e5e44d8663127212fc4994663863a4bda325c1d323811926082853b0a92078468d85e1143115fe451809d10d50cae0f181e106ae0db4435888d10c90b7e0528764820b0b7c082832b11ee24ac0f1801f03be078400b925504e215fc38286ff03563b2c1a588df11d2192c3248427014a0ddc49985d923c5192e16f8875051624aa324c2df03c607840ef810504e206ac92a86ff069623a43828ecb11be19241498e8c8c930b7c0828875065623dc2bf853b0a92078478e809d0bc217ee1bb88a886570cac08282df11fe078492a88750bc624ac0e6828711124bac6e7432b85be04141a685fb11d219241a888f685bf0cac16f8649820a0d342bf460d86a60da445145d786d60d4c477457f83be078492a82710dee470a2a1c1e303be05a42a6853b0a92150c97d889086570b7c2bf832b020a0d342fd835111650b7e32482df0aff221c25d88f285bf0cac460886305161c8408281cf0656150c45b80ab0bce219c39482df0ba6109c211841f247647b441a889d0ea21ebc1bb9133217e2d548208069079a1e5c1f986ff21ba1b7216fc5e70156218439081cf0a1e) (ReplayFast.packedGroup 6 0x145c5ab89b116fa02ac1bb8b370d1f1c944564649831e10f463c841309c606bc0d381830e021be428b8c8b0a5631d42648427190e1b64947452b831e138c0d781a70822060a21ec18f0a32145c93f91d30401104e0c785190a2e11a463c91d308fa322a1d5c51717022dec2738b88831f061c230817901de063c0188bff082610f429583ab0ea514ae2308c2f0a32145c5b6849107c2309a21ec4e30c9210c42958c3e8827118407787f8831f063c20987dd095a2e3a209c18702f2063c21e8413171e11841f384b5088234fc2488d3288830d24767443d89c63c748b883ed0861104e0c38377031e11840bc834d0a2e174c2098b57166e18445bc44139d9e34fc64b8c0d099208f469c917119f50eae018874d0825063e2208187031e2ce41b88b23087a2e0c28c8b6f0a2e2ddc37c81a721be0c048458b0d075622d2209c4e3006219242098c2a831f145c2208b77030e118421e8b830d1e14645b78b59069a1c6c0c78b7e89270e0c05588d3039a31620c7c3830a1a179c144818e887b14642208b6f0a2e2ddc5ac8461030e0d34286837506ee2c8c59c83850d262dfc2f382890e46063e69f84c90922124c40986f10f621f94503818f087911063ee84408ff300c42348c2e8fbb11a4230818702f230bc23e8e050da62e34701444188c2061c0bc80ef0fba11046178031102e360c4158461117a32f430d82a91ad91f7623081870a2e13ac31887f906e220543ee8839063a2b3240ac461102a11a4702481588c2138c71a913d055211a46b647f98a2e13ac0c38179168a205427587f8907311a46c1482b88fa381240bc519172a12bc23e8ba30cfa381240ac30f14751fe6318846101de1f742348d83185e381433e80308fbb146428b906e8f0f43bc5ba4187835e138c0d38187030a1f743c387f9102a13c427286f9034e145c1af83a9169120560d784e3034e061c0c287dd0f0e1fe437c881509ce0d7c1d48b3e902b145c1b58b7c8ff3118428b8d9f084210442138d931b3636bc23884c916fa17645bc4787835e138c0d381870a2e1fe440a84210822364c3c38d9a902b1f743fc836b08811fe63ee84e3034e06bc0c28461030e367c3fc8411084e1f5412a8cbc8ff3145c1b58b9c8883146428b8b95173a11045c147ef936213c44e247dd89c6069c0d781870e021be421386de8f0f13242388b7685070a0c88947538ea61e1c8b8885917ba333a3c3c7d504ae1d2a3b1cd9b1ad605e415a8c748ea730fc5ff8c2f047e13245f4474d899230ba3a5ccb7099232f239bc5190a2e118493f91d3102d19260d381af03062fe40778030888f38141668cbc840308042238c8a8c23179c226c1d111610806100844c87ef013402783f68c0315542ac8cd28bff17742ef88668bf7004c86b45b78b6e4b142ebcac3097627d22dbc9f115a612f455f45a1956e336a2a4c4bd09762d9a29dc17521511266484926a892f225c08c84a485c315a433e852c85bb199c1df827b8f8a1f0441c873310b5099e86584e0843b027490441d789e22272099cffb1e920adc7ee401f821e0d3408286490bd204cc10e82850152031c00f91df24ae485c3d890e9048a4432063c1cf0e421d4a00fc6490a76087413d917b16aa007c2638133043a073c32487210a1e04142a6802103c236a428f84cd099e132406381d704ae09142328f3e83af0f3408282850bd20e240f181df1ae217fc8df88350c86125c686810905c20bfc25488dc818f073c08280a9050a1c8428785e90712471c3b9874b093243a4409826705c2168200fc21d0c9214ec13d917b0266073c08280a9050a1c842f480c70f1620d4886826714fa18042be8553003e33cc3ee87d91b521ff4399851f09fe12e42ce401f820a0a1405485e90f16099c5aa8053221a45ec0428721106a29f41d88153020a17a439088350c02154c2db878b04ce143c1c481e3003e075c00b8245047e029439b8e670c220b7440a427b821e041448188f106ee0dcc4538bf511cd031e0e7810501520a140878751018e09ec48188f106ee0274453427b839e02a41428751018e0324390880b0a3e143c1c4917b16aa020c2a48499095a06740ab84ff0ff21f2c94d8cf304f5152605482850bd2152441590e9221a099c67987ef2191152614285e914fa180494d87ef24d5087629d86490266043c082886f10f61524436837706e62194435827f043a02c43c587690bae21c22a4c53b10f621bc09981050c92043c1a68283242e1ee43d887af21d246d405883f50f0e219443b821d10d514ee3248133020a043c1a6853b0a920a0c47a917c8a930414436874d10ca33ac4048831109914ee09981cf0c921c8408285d91b6a025c354853b0a9207842f08f1c8267041432485e9021e0d3443a82850bf604cc47b89330bb2477a099c5fb026619240878105126622a41b888c08bf704cc08785fb10ea192408280a9050a17a4087834d03c223dc8ef888124ad1d36087810506e2230a099c8750c9204cc0e0810501520a1404e80c70e9643a48868105043a23a20a8cefb1dce0adc76041338c9221cc43b81c1020a0a140a8810f069a0274661874d0ec604cc494920f123904ce00f8153002e0294087834d03c60784099487782a6043c1a68105003e078400b887b06e6029476c886d22aa3572439c64902a204142f48873050a02a48f748738e2e)) (q (ReplayFast.packedGroup 6 0x310a12cc447089a35e210fc50100a215a404680d31a3a0c040da85190e0e087c17d825901de0b042688cbd08321b54095860884b30c0438381b5043e0bec04680d3054e311c30780df02b6329c9388ccf04b22ffa153c51906021c1c0da821f05fa458417d861b05760a9c295808d01a6347428c86d51b32367c24888a2854f0c0438381b5043e0bec28080510ad216bc908421f8a0201442b4808d01a634741808519054e134436a85bd22c24bfc10f8c79188e31c45dd82a9092204bc3018c5c843f140402882a70b7a4bfc04680d30602134436a85691a3a146416082ab197a106464d821f0c131244301c52d0b5e27b22decc4d0582323a280c301011a034c28084d10a1a1b542de82c105522fcc62e8569248916f62808c470a1a0234069830109a21b541558c9b0c3614aa2c4c66f1b7114ae37c87070c7622f4344450d8a1a334c1628c468a1b0b041618c8a8a030c0438381b503ce0bf415386f90d0a0c0438381b503ce0bf418086f9034e46ca153c301011a034c3bf860f18fa326c1538ca689a313442808c630576319a280c2c1058e35f2268cc9f09a2311a20ac519082911361618c9a888f0ab41548cd2882b16241ef4413892206bc943926687f300f407e4187830e36c41578d78875731c415a8d6883f7380c6f281af892243220c3c2b70592357a088c5170a32080468b844718f103c63038609197a49fc64d408d830e03c4046851903f604045f980f314de12d453540f181e216bc0d740f18222473c078411181e2044428c863511690cce33e825d8a3222d210fc12902562f3a0fdc187011a49820fbc0f314dd06be0c3808d0a2e293455f84e91579061e23480f11a3a023423f810118f103c637c870109c6044436c840f01e104460468187022249ca0c3c51709da061c27284eb14fd061e28b84ed14f213c453b40f181e207dc0c3846108fa322c24481ae83ef11cc23881af883e37420c3ce05090e107c6de40f18ba6023427187010df2069c28b811124e61b741a680f1030e29bc5338a710bce11348ce8a4d2496283c0c7cb7114e5061e0c384e90a2e14645b684b5144d061e38086f909c6023408892730dba0d342e9851716b22ddc5bf84cd099e179c0c391951671061e4d9808d022249cc38086f909c61b741b98b2316fe145c5bb834d0ba61c2c0dc828b013a447c12e860315dd044604685170222334453741118a2e2ec2078c08d1bf2044461580f1022729bc04e89b2822332dc16682b718ea3db46b540f18ba6145c07884e916ae2de406289b081e3174c0468a7114ce2564062c5e70e4245ec8728898811b0314046852b1bf2104c1668cb6811b031420984e3035e069c0c781831a3a023423a84891bd610546de408d89c606bc0d3818f0306061c062834d011a106c3698c3b196e186c3b1408d89c606bc0d3818f0306061c68e80c50826028c04b80f102221d3408981f7011a10443ea408d812e1d3411f824b03f63f1c59f808d2546343a0fdc34d06ea0ddc58c899b16621a4c09f83330f56471a089c4e3035e069c0c78183018a104465b4111818a104c27181af034e063c0c18097030e0d340a9851713662d645bb8b830a020dd41bb87fd16462ce44138693027e22240898cb7199e023420a85b3043e32b2078c4e3035e069c0c78183030e03141a686a91f8e023465b8df7047e343c8cb8762818b104c27181af034e063c0c180a3012e061c1a68517018a04440fd83ab01e22d5c4d8874d01561aa438c8fc7115a10842138b37195a333c95180370aba0f142de8c928757031439b81fb018a04441fa84e3035e069c0c78183012e061c669874b0e9a1ac42138cce83f7031408884130a2e2ddc26480f10e6e111a088c47f082503c606283f51a3a1d2a062c4130a2e044406284f109d603dc51d40c58826044427181af034e063c0c18097030e07ec06280f101ee2912078c37701ee2852062c34d0a2e0eac0e68287018a2d8c5b4837505820ad458f92d70729031628b8889173202ac1d8850d099e0fe414381cd070600d40ec82c101e203dc1ca87b90ea20674062804b25b90eae07b894c83f7104c088851709ca07ec07b894a83f71394209851703f603dc50e41fb89c606bc0d3818f0306025c0c3834d01561a3c27284130a2e03dc50981870a2e0ddc51f411189c606bc0d3818f0306025c0c38517022207ec3a68b7683f7044420984e3035e069c0c78183012e061c28c84c9099a133c08981f703f60ddc5ba84b3158a492c1d541fb8a322cd4598899b059a0b0415a81cf015607ec55284b316062cf418d8d8d1a3a360a0fbc34d05820ad43f387b90f621d443d190cf03ee24444dc8375132507de5af83751639044e1a689b317060b0415a837506ee2c8c59c8331050e073490e83948223104c01a81d90762138c0d781a7031e060c05180a1030e054c28c850d0a2e19244d98b5916ee2dbc16084c907f2133c55f81f71672124c086811302221d5407d41f78a322dbc28b8b7706e22c8c8458b0d062e07dc89c8d828c931aa427181af034e063c0c18097030e0d3428b84e70e322e3c5ab89b1015612cc55e83ab115a492c59b443d8156179c2ec928a8827138c0d781a7031e060c04b81870a2e2fcc209843d18f21924623875318ea13245bb874d0d522af43eec5af0c751d4e8b8841b18a208fc643474d869a) (ReplayFast.packedGroup 6 0x11be1f484a880c7018c09781291d89018e71b812b1c4d00c6018806288db00c4446445380624a42226c0311bb1112601892cc888f00c4362443f80624b0a219c0311a8910660188c32829f00c40a74415806217ca1fbc031125d0226018808887ab00c430e43ab80624972199c0311e010cbe018908685c300c483842a78062336212ec0310c3d09660188860843f00c4916420380622122100c031222107ee018906a83d300c483341df806244da0ddc03110ad06e601890fa834f00c44064187806242b20adc0312149037601880dc824700c43884111806206ea069ca15095a2842068c0d101a62afc078c4b51575034e25d915a81a327ac4f684ad13e102be018816b214902b601881df0d7e1b242ee91370a9d023609c929c80a314dc2d8404785ae4afa018c05103d200c40fd808d008e03446698cb31782311c014812907ce02bc05686010cce4282068c1fb0062048c1f3805101a102360fd803103d201440468123082a034663882cd1bd102366698cb3188e43f420a8575015e18043339037043d00c60288031011a034c068929f02210346018808d01a64a7c0f480d101e210fc0288dd1059a31b2078c491079a14641de846b116a0fcc2d78aba81a3069c0288031011a034c66980f1197a1244236815b0fa21cd422980d1253e311a0adc1e91782013c0d38cbd0922061c64d803102b61c2c0dc81af03320f5c64780af0aea0ba4106844d0406006c6f386e283f70a9c01841e987e2048e02886f90e0e1a0412e40518062056c04680d31a3a1b5409181e903f6080417080af00a202b465e8cad08f200dc2ab83c50f7e1f243e0872f0e8e1ccc0d78cb3043e4a5c2998258843f2f041fb866c8403061c0f48c9a83f707a4018808d01a61b540c385710c7e186c64d41e983d207ec10f80af0ab200c404680d30daa183c0c385710c7e186c1ea8bcc83d3087c0f4808d01a63474018860f024602bc02881fb04022fe4124841884031564100832f176e04a4671873f08c10cbe12b8bef065e04a492942019846095c6e641fb83f608040f48c23049234ba100c031011a034c10f80af00a2156405686d50c1e34740c391170ae20f94330863f0b3a186c40d8d6d07561cbc0d741fb877a087c02880af0ab207a409180350062023406986d51a3a11241e287bf0f821cbc399915d0cc20804411852d0a664a5c0fd8257185e06bc613420183d200c40c38c1304ae08f46ba875719fd07a6018808d01a61b5428b817f0a15048e018808d01a61b54307815b030e2fcc1708c5c8063061c04680d302460ccc10081e9058e2fcc018863301be04040bd8c1283d307a41008daf049634a20f4c33303d2023406986d1199210cc30d8c3a84b314b4330859c840307a409181871936186c1998201034e014404680d3188a096421fc08d083a034a12cccbd08de0fa465e8cb3199e32b40d7855d006e4bca091c1e902b6061c04680d302462f4c5e08bcd058e186c5dd80df24e22edc946803082470ccc05781e9030e023406981231936080430d80ef188a0f542a98cce82470ccc05781e900a202b40c3855907aa03bc12c8cc90246167440d909719120b5c12a8b8a8247146409143d5815e0fdc056851917e619b40919036866707a410fc33302b507a60f48cd31b62091c6ab41e9887e061c6af8ca7059a319c06f8633087e023406981e9083a364a0f4c43f17a6087c223815b1a2a1efc39781e9041a33840d783e71b3107a621f8ca717a634543df9097043e11b42b181871abe056c1ea82d705d2338402681e924f209f469443d587aa056a230c02b009a01ca223c1871abe329c1668c6701be0234069803124e2307221fc187011a034c16482cb1936311c06f843f006249c45ff443f843e0b2421f8cad08ee0b2c62381871936056c26887bf0e5e1184647844d0022111a268c561030e326c04680d31a2a2f0401e87f102f634445ff44618592087c2238011082a06bc659444d841a32e2223c2c90596311c0c3927d193510fe16482cb188e061c64d82bf81be4a2210fc1a7197a38141648d9e834f10fc68e84610221056e10f815b1b1a069c6be82c9193d069e10f82bf1b12069c6818447048a305a223c21f193e061c6ad815b1b1a0b3463180df011a49c406942bf843e0234069815b1b1a327c166883b18c5069e10f815b1b1a327c1668c63030e356c19a808d01a605f437c81a721be0de20dac01d045d056e10f81871ab6023406981b50e0e186c0ad805103ce0bf43bf829f09a2327c36a83351a0649142b6823f1b11056e10f81871ab6056c2b4861b011a034c31f86d509a1056e10f81871ab6023406980df02b649c46c48c9f04ae305a0c3c21f030e0acc15882af19a6327c1998201811a034c5f9803104ea2ffa0c3c291030e10cc0c382b5043e327c0c382b5019e03bc148808d01a6145c15f82011a3a1b540288cbd08de104c2238bc100520134094866d0e861d6407d81530a15111e1f48cb2883302bc5e58d2f009a155c671873f0cd90afe0778291011a0afc06941878522087c04680d3030e0a9c6318bf3057f496c10042a7811a4a7c0694187854e061c65342a7843e35f428c82590cfa22d212ccc67011a034c01882751839087e04680d3043e143412c8cd3057e4a7c6534259843e143412c80df05860aec6d8808d01a620ec9388e1904ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac2a740fd8022052410889608023076407e8df302920ec43148235049e00447a146298762076407e8df302923df411c8f39002325ec67685450a7a022c1148961042e0c5c1048011003642a464190748763076407e8df3029200ec4bd896104160c743b783b1046a093c7a18f9519da42a433385350a8a442431c8f98876303f43b781d91ef63df42fb81d901fa37cc7bd8f7d1e5a154c11c81db0afa3ce42cd85cf19da42a440d881f1eee16cc29a8545221220941d886390bb61ddc3148f7e8b63123c864442f8aae331220dc7a9046a09347314237883e39b207ec1d9029203f411a824d12f6109c7398e632432171400c801d045608dc4b08317042e106c33443a5809a15f40168557074908de90c842703b205242fd831d03d61dbc2b686671ced03f621381d91cd608dc79c85c50456486400e8013029225ec4b0831703d614dc2b682a11efe3d7c83a80fd05723b1a0f5c5c50456486400e842e83b3092c123814912f607ac35d85b104220c7410683ed07ce109c82290491caa3ecc2c182330496091c7e88ced0b9a16cc3b781d920aa2d0c60341d98aca0eb40ec8d150c561efa2d8c14912f607ac35d838b049608cc12384271fa2396c676853d0a6a17340dc85b08d77092412582470f063ac490c85c50ace0074115842f81ae258420dc31d062e0b9c20d41eb92f6092c11982470292258418b842f03d6085c2138fd119da022c29e854504520824008801b054241d485441eb8496091c1f7842703d519a68d18208885f25ec0a48961062e0c7417382470f06092c1248eb1243200742e2822b08363abc125824704923ac43c1876f01ae199c2b68eb288370e2c39486071d6d0e963bc859b04fa440a113c41f1d4d052620d82270d7625842178149043216b42d7897b224e4a9406b8df319da022c2a291db1d8e18e41628f7e829310bc4b0841b00f605242d6897b224e4a9485480d71be505264b0807900f610bc20d82270d763dec10a81491be625ec1d292a50e56035c3b7856d0cd23dfa217c9610836089c35d824b049210bc10c85ad12f6449c95280d71d62022c8ed82c11e1910be124824b12c2106c113807b085e16b44bd9127254a42a406b8eb0885f258403c807b0492092c20d82270d7608540a48eaf1d6225ec2e283a5254a1cac2f0876f0ada19a4759414999da022c29e81490451106e20d82271e7208dc7358239084e3df220dc2270f06092c1198fd10d76106c4bd912707460e94952819f0de61cac217876f1f9e137c18989d8844f093411a8247044e398c12784271e85089e11385c52436093412386bb12f60e94952872b0bc21dbc2b3856d1ce619a473b4227844e25820a4c10f004608240a4829722d9089e422808b19da08a438c86bb021e1cdc39a876d007605148b68079044e280239ac737108a022c1148ced0a7a093c1238ccb0d76043c1098e3b0e6a260c0938ed123b600fc0b5916d00ba089c1994735908a022c1278247199606840d181e90e691cde422808b049e091c35d912723b61cd615e8ed08e334bdc4bd46bb8d76091c11a824f049a3cdc7b7921b1cd11c4606f80228d773da4119824b04923f2481f921b1d411a2634486ba8e171c2c07b80f912751c2e4a480f312b11c1e3cb86d88e030b041628f5a844f0a5c11380228df73d6c83f902a8df339c49158f548d8b052c26e468f81c60482344c2cd217919267518633a46a3fe2312c7850949187e3fb84c08c3b1c2437d86848c0f097415041dd8c0e0772307c2c705923bea304c40709b5180e7a482bd1d8118061638ee88be70aec1548fde868b339c1a245bda5d222847634575866a42aa02ec06100ba0442296c0eb0c4a320a28ec4891a250f962aa909483d7414c8228557084a413c23d83bf0f821ccc072cf7d07ca414c2ac857b1b2a1674829900904fe0fbc822866717f641543df80e5212e3c34528851d1f65039607281eb1f6503962418f7d0aca00dc1e287bf0e5e039482581af07cb0fa482441eb9efa0ad481a82e90a59039607292651e1903962f9889b20a60394192860905ae0bac0f58601208907ae075861919063ecc2be8f7d0ab200d424183c50f7e1f0484b873303d503962f9889b20a6198433d867501ca0f942b88603090641121f2cf7d0ab218646d5810f0c7e1b04091884f22e63ecc3078483208a0f94824915d0b7a15d2307c9eb056a03cc81a8a4d21b22bda072c6750cf6413c23f86030c32039431f46038cc23df42f9889b20a6156401a85330ae241141e287c10e6645747d98059040e0ba430140e58c32043c31b86df25a21a6434b8015003a03948e983b71c2d18263018f7c8c0318642b883e50c7e18f428c872723a61a6428186de8be73df430090450be603ac301c2b52069180630c8f7d0422414c2ac857107ca18f48248661063615d22f9cf7d006a082c7d99009090648fc15a87bf049208cc81a90971d623f44865921f05ae07bc82441eb83d6166c13f90088b7b0b5c40d909703de0b047d982b5207e0ba481a45758af63df42ce82b50582206c81a903f0e5e432c296904b035e3eca296cf7d1a0a14fc02c820b056a40d4641801500f914ae2be8c008a3312a403b91ac8a2f129c08c81028a1b1a6c1b986dc8a170e2c17882ef087e1406048811089a3194c65a40af815e0442256c5671086461a248c6510d11) (ReplayFast.packedGroup 6 0xcec04884ca848f097c08283910d9e17742ef83d50a9d08e6385828b12e64b241a442378d8e1b3c09142359e0e04a472941eb85120a2c25d89a083d3022c8b6822882af17bc0ab41498b264b9a096c27b0bc1030650280bd05120a2c4c440bd817a0a2458340bd928a0a2c50b40718dfa1bcc34140118182108405e81e902920304038801104be07ac1278e391ee63cb4016855d10661efc29590971ef60f9c09641eb9f0e38ec798802d03d60f9c2128f8b1f2211ec39d8a5083d73e1c016905f1f2a14ac41941e9884e030205ec0c1084202f20afc4830252338c84e87c900161d1c33640bd8292030403880110722109c21280bd046a093c7a18e3b1f0e3e44134802d01863b44244815f03d20f041f387c91f161d1c0948d9c83d33e1c7ca905f19ca1f243a381290cda002c84e40c3811607a48ed40bd818210942088427029201c4008825f1c723df47b98f771ef2157401685b525ea1efc3e487c10f861f2c3a3878f0e66209405e8f7b07ce162c7ba804f1ed60a2c2ed90590d623da47bf820d21b902f62da8ca1194a17dc2cd8d950bb615e42bb86af0d5a204c37887b10fca030c9538399051e02f421d8b6509ce0fea03ac1290f7a1cfc03a41498292093c11a80c100e2004412f83f107de0fa42138f9520be3e1c7a18f8b084a3e4423d83bf0f7e1f0484b873324d2198433782e71ede07ac5288f3083d7022c01d88790036082c96041578e0a1bdc02a82e70b7e3a144428682829301c41f88f7b07d23dd42bd83ef1ee60304008825f084e3df411c85f71e7210947bc847b02924a549788f2c8293030401d90a900e200441c8826903d23b1c01b842e825b29447ba40c180e203041268df3025a159c20d85c5084639c420f8e6d0bc200441c8825f07e20f9c70e8e6f005a11ec1e087bf0f92425c3a38a5120b23984734826b0b1612b41068148825b043c00880711be6106c060824d1ce604b470e824d046e093412f8157074a39820abc5c504d209ac2ab824d19ca1f0439981571cde013c6ca828b1c45055e2118e710b2a039473b86b503b103961c880e4825b01c4060824d1ce637cc008825f07de0fa47368e6f0aae04b47308a5102ae1df2096c0711be603041268e7307de39b41f48e6f03d60a2c2ab8423025a39c43e0873324d219bc734820b0b72395c0c4815f12a907ae03880c1049a39cc1f78e6d0aae0fa47378df31b2a20840abc7c7025b108c1df847b1ce103962b6888703d61782060c12d00e2039479680111cd6097c1f883e71c723dd402680c1245e3404528412d80e2039479680111cd63dec12f812d1eea294402989df0efa425c3a287c71036055c6b08e3882af0fbc7b98557006649a425783c4825b0f841f48f7315b238e2072c071083600441358df30b8a0e4408780e50ace162c2a784ad0bc2108c0a4827b03d61b741068f7f0e523da43358e7481cb01c40088e6b1be603941238e3901823dec52b8f7504be155c01380c1079a103c7bb80831b0e25ac711812f024a04b43df87c90f8201243e587490f1e1ccc04f85f90106328465284231ef2055c0ce87710f721fa41cc828f0bea10ec1fe84e9135503960388df301ca091e20f8f7281cb01c47bd8df31cd600cc1f48f750af60394145842e81cb0fa47bd8f750af600cc2ab83bd0846103c6dc8f791eee19bc23d80831ed21af42dc815d1d8d01c6072824b048e08cc0388fd104923ac4008825f08563ecc210904507d6395401c83e7209229444ef877d0e8a1f1c23084b1247d0fae1f592ef209110ae1c88269088a3954210904507ce4124027808b17f61f24215874703d219b478644458076083c8a340e580e2092c12384451f66004482982491d62097c210904501ca39541d2c3a5051637f2222c24b048e01c41248eb104663f442109045002209a41c880e51caa414c2ac808b084a413c215815303d23c3424482c1056a40fc81a852d209604a488a41e9811607a40b8806104b110ae05291db002a3c347b382c1056a40fc305903481cb092c123807104923ac4210904517f61f04399905307d203948248da1207d09ee43381a6844f1784447854f0e52291a0f5c6c9075505266e0910703724a92038c42700e2092412380110722097c0a483f107da0f9c7108c691d4e3aa45fd87bf0f92425c3a38a5120b239f4750826b095a162c10681b9220d052612482470292089a0ecc667090209ec68a4149848e0924757801104be2fec3df9097029239f43a08a5103d638820a4c24704923abc0a48e2103b22fec3e087330f921d1c3df87cb081e3aac2118ead0ab2306423d80c30bf226ec10c831d23f20a2c2fa8e2300ea00240258049085644942938579088a1002215c4bf136505265fd87c10e661564124824707d205247548d9524d20a2c8eb41eb87d23aa20ecc2470492108c756847b1d9d0526124824707d2082c7548da11d4103f601c857b085d01c612384270f050046008897b01fa07640a48961041a16bc18b876f03d637cc3148235049e38ec7a18f3119da022c114854508563e1c01683e71f1601c413e828b15cd01c6026807123d61cf413f87e28857010485481d320ea05142158641030918a60f5801112c2052410680fd03b238e47968f7d009a0fb41f38f731eea4bd47b587bf04fa1f8a0f5c01112c205244bd85ad03b207ac213841a8763)) (q (ReplayFast.packedGroup 6 0x162a311c0a5024f1dbc30483131d4502963b7897b0022049c18b8c410bea188c052856b04ff44241b8827f0c51188e0088c410ede25ec676926f0a6a15141b883730c7215ac314862d1e45049e00886090c46310409346238c121dbc4bd801104c233b4937803f0a6a15141b883730ad618a431c862d06263c2222ec94b231e250a1eec3dd08ba188a337c9e7096a2a9a335c6a30d3e22ca153c2a721b9106e5cc8b110f5a2ca21a5c34b0d3e106a32cc569075618e2317c855069116e60768f20846b018c12582510469049e2dc832d024e02922f7c7050dee1a122edd2ad2169172e38781a6874b11242f0418d8b9a18ba098ca4101e629ea05ac6a5246d01060208961031a01044bd85db25ca04c405a418d8bb617bc020897b25ca01ec098856b03190cb61968fcb04663dba196c24b16a10986854808b06e208a20c6c011188242a405241318082258400882610da61b3c2f7804100f204c42e5831d09a21a0c10a864f041104c62f780790022098436386cf003e010417381310b960e2c091821503be196c10441318022098418085cb22120dcc18b85ef00d20104008834d0c121dbc2b585f5021609f41498a830f3e1e643af87930f4a04c4167818d065909862f7804112f6468c4b0807904c20c7460f89fc84c3004421385ef00822584304897b071618a4902876f062618b41d2820b074219645f091b706e209848fc43a58fea0e942b680d68cd31cac248465b8bbe177402a46598756480a32bc963060a24f2317c33d045518ae18e821884ff32a413ec27f132e09f4570427f851609fc4bc432d84660cb22fac9770be918a657f828b04fe261a310c973259228aa304d1bb051609fc49f45f9a34242ba2b5c56b237603cc4ae4261851609fc130862d130d17d64c7827d15b90986145827f12ae261c13089808ad70a2c13f856a8bdf01044b085cb04320c742edc0410bb61dba268c72b09a1176e2ed91eb04fa2b9a2edc28b04fe4a122e5c04112f50cce0ef83328b7328341258e308b6b49b40d18b530a7a0cca2c9c0550245162e31686cc8a73022c3b64041808212be29c84af097626ea285c39f0a1515ce39382e08a7324f414589f28a570c2454c452783be081a257c96f05162b42256d0cb092d121652386590a9d11862a2822e81a7034c222ca0f166a12d459c40d381a612ec2588b40887726e44db898b1952264a215c7ef09ca139c4dc44298396251220dc6a30a9d0a26894843084a304bc0958e2c843f087c89840ed8906121423f905c80ab196c32b854e808302f402a80ed00824b9405a40418082015407681f39d4602f40d2899081db010410c807b042a07cc05e81a500aa0044076924b25ca14ec080825081db0b9c78b9109132203b431d828881db0b9c66a825f020a3c5c0e9839104d21e9c45a404180aa02f40d2801107420c74173804104160e441398277016610fc076841b00aa02f40d2801107420c74173804104160e441398277016610fc05a80ed85ce09dc0d882730022458c1c8825f0076310478b82f725460dc4884853d0a8a114c603865f01da123c24d824723f208e41258f9684733ed48314041817a0c7402a80410836015411c8041817a0c7410b81f5034a015402091090c761084008839105ce0e841b8845302a63354620905f07e610a4052896d02be2062214c37102de0e7c1c88269087e242c08885452145106e884863b048e1b3211cc0b50179052e0a584de816b08e40808226808302f418e82e719aa00446208217016a0154020825184720292090c429148102967718f0280830294020801503ea0e7c18e83a1034a0e441958269087e0944212812084a30eac12841218ae6453c090837e829f1c9c12f81050cea053c44243eb8b96048a1eac70d22e9094631d863d06e614d4485412184be04141c882250676153c0888a470241089e4968e5704a23b420f5c6750cf6048a0abc5df044d03968db8272818317142a7405584be0414213805503d608540ab81f503e20f54060924b03461b8c2e280e487ab097c08281570fea171413480e581ca1a1a0f5c31d017b02f476781eb09762d2a02ac42704be04141738055042a07d40f8834513221fd42e2826901ca0f061d28247221208e40808ec5049239721d2cea504923dc202ac2e700aa01ec12f810507220044105916304ee09cc44191b7036202cc19a8345034a0dc421f83732346035c29b856d0cbe123c08080ed093608e41238f1913be3b6a1a2ce75160a02f2147c63b13220a26123824d9ee208cc7e64055883e0152113c25f020a0e442e2826b02590156213821703e607d410c825f020a0e440088055063a0b9c1f9824d04d243cc14485df0bba089a144cbf1048e2f82126c3f3073e0e44371824d022220fc12685c508460e8412f81050722089c250849d087e048c30485df04461a9a13dc28b133226b44e189c912be0e143498538849f26ac4c68995137e179c4a04247849e091c4db828b1709093e318862f13a20a2c5d2424795ca0a2c5d54055884e085c0f981f103ea086412f81050646091c02a884f06863a12123c01108460fcc12781b104d243cc90a90cb034606ac207824707020dec0c183450dca18848a1424f84be041437185c501ca103c21185d3107e02f4008834d0ca214c434083810de6462c76781eb13460a1c25d89c6849b) (ReplayFast.packedGroup 6 0xf0405581d68f4f3c7419a81f2832720a40c947a5856a3f7a3cfc329048e19221c3c38707d20fc43cc868701a2124495c87271c851e661f4831f0e9b336c06846018ada1d322d8c5e321cd0e1e21183e907de0ca41238ff51fe23a3c7f9847b070e1efc397860122a63e8c2d891568c031fd430084ca8d071c9c34140338aae49a40198d228f2718ec3c7c6d325491e0e3698e428ce31c04338476da3321db21f5c5c707d51de622d92148813102434c863e805f00bc01b80331cb11dc607b8ad68e031c0476082c31df51dbe7a882cd1de10b2e1658f5a8edb181c0a843d586b61192189c3d51ead091e123830f06262aba3b1c6c10e7d149e17085268ebf3d447f182b72035182639586530c111d562e685c903d51d4e76a82b51f411d367e385e087ab0f5477b474b871e194c224415189e605423a2c7270db9164e1c785928e87269445a452b8a562ac2371c0390dc51d063a08a3514811d062588b908e7f1bf437986808e7b173c78e40518a7e0142184c9e9151e0c2455144799daa3e9c23c8faa8e773d347a984791d811cde4de848108fa403a39aca6f14d612d44eb471f824208dc113471b8a6e178238ccb731fee199c7fd470d909e09da017ce93005e3bb2378ce991eae094c80346e38066399216fc4f705bd1b3600a913e8c9b3bdc3268f568c130c647ea46019e923ba430083350c11030e93680c28d7b1b3437d40ad8bbe02b2249c51509251aee1b288ae8777007c1dd46b780223f022dac2690b691abe92a88828d2b21a434a46ad8022298a353c01114311a960088bc284b7004412d450d8e521432351c07b00f2007c011439b80220e6a0efc1e703bd0ede1db807686db0db496d443f871610fa34fc1451a55064e1b381928d270dd46c546898cba452a197c5bf065d19c67748f49059a3fea11ecec11dba08f472c466fa16a07f471746019fde18047a44659816e044231ccf4d2026095c749462d80223b0477c82571cb116e623d85b881db03b478941af9f5a405c0d7901e8c533bb47a682b51fc116e624085b88c473d247748609856a3f722fad0151e9a0b3477645a7826e2caa159c2c905663d8a2d0c2fb1cfe045a2c5c311061e28b22c3c0e702210d161a289ea829b00740a68ba88a5714ac4fb456b8f0a129a242c485024513ce0778688886b10d414e420580ba0812272c3ab239d12be37f86de88bb23541c041df800a077a22ac5a102d1110638d86b7234a48a214cc299063d10ee530919c883749045264419871e045c011811101ce0bfa1eac2cd20510f064f88aab06122a521a2caa506122a42196c66f15550b9e56589f7096a2b5216dc4f309e2294a16ace9d1eb608f47e142cf9e9a405415b8fe0851f0e34088428b80223a4c7a6823d1f7909fe2728a7884fb00447cd8f2884f700e48f442618aca48c20adc01102b5093e2e6822a849b1734091424b9fde3d2412a8ff8849300446058d4d04ae3252123c9e7062227d20adc15b202509060088e3e84733d2c80582cd1dd508d60088cf704763252119c35f06d20dac53242278022089c119825304823cca119c01105b504866468120844f0044910422580223fbc74782531e9107ce00888451e963a4412b900882b7004478a41278022222a090c01119ee488c60540bd8aae154c80940a5806e3b02008c011095d01060e3895a802301040528567002216bc173815b017a0484106827301ca0dcc06b412182b602f40d280410b5e0b9c09086e30346437c394828e8243010405285670022035c6b98373221e26441e040bd82b60e2c02085af05ce02942b38011069a18243b78121017a0c041d083170bea049c2b581f3044a0dcc13e845305262a0c3cc8793059e08cc1248e82844b004405280410ace04843b78bf125a618a20f9c427014902f600880a50082159c09085af0ede18240ad80bd00220294020856702421dbc3048c41062607cc2b5910917e218a4316824c83e73b841198ec48243048406b415b808216bc1a24121a34e0dcc4bd40bd86262be2059c09122b1029625780410b5e01041f6815b00820294090820d017a16b42d3801105ce09cc13b80b31ec20e444b883450742291c8a4929f0861056e0208121017a084411383d51c4a04a4241844082630cd414f8545121502f60528391002204841738041041a09cc13b80b3017a10fc32183a1034a16b42d38455012e3d8410d91630602056c48591290a8a197c24783e7084a137c0f991090db2189c112813113920a2c5cf413180220d34098828b0e3a093a098c13108350896008834d0a1e08944a8827b162a27345408b2f02163782112c0410b3200441a684bf0e3e19c442087a308ba0a2c4ee8a0b23ca28f20f9c0410242083417380a50722097c32c824723f208e4145824b08762f44769415b814a0e44008812105ce0104106827304ee02cc21f801f044a161c4b84121824207cc052412180820fc4052801105ce335422a823512a2048425c8440824f25ec13f8010814b01042d78041014a08440938041014a08444bd801100760984196876f06261822052c97b014a0c74304815b1c4a04bc751415b92f602943048041063a16940088213046a1154863801925aa0822052c97b071600440528623073e0e8416a858b22120dcc20c82290362004c0ad856b044d162e3b782e712f60e2c02086290cb2))) (q (q (ReplayFast.packedGroup 6 0x442277c4f509de2e645a28b6305ca26fa36dc6db02451db637b8ede8ec71bd449047618d4a129a39dcaa5156625a46a48ac08db7077c2f8454ba1ce17a42f38ae8812b02543c242b38db6152c15946db8e761b6a1a0c111068216f23adc2e516b91d4e5388a5f12b20b94533474d822e0bfa2b1c3590ac615648304741967e2e1c5af82e5137115fe82d857e8a9711ec23e854b1f111ace3598fda8837106c55f473b88f611f48234327864e1c6e85788b48aff15fc82e846b20c91b6e828848120851b360a384da861b29fc2758a7685670acc18646b3a2ee17f21abca7f06ae2972159c2b31f260abc81d46a58dfa1c143848484815b02b4150468588da153a318c17d229d0c46318831106062c3a318cb03060e2cf227bc4f7149d08760e7821c8c3f33bc22c854e8c3b1e5c36d4501811e14022fdc015218117be06f83f681c7006c05b80e2830306040c245db8b9e10c2126ccdf049a242a217c3c31aa210ba2e0c1c1129916e60e781c51275127e51c8a450966292a033c1ab00cd08160ef8204843f127c10f45a9a0e616e42e0900a8a87384c3be4541824611b432f452ba1e228e2262c541098911067258e3304ae387a1cdc5dd0a9d0cb63728af685cf1f14333861e851f2e8c25b8b9484c7179c5ac4251a47643945aa419381f227aa031c5b700c61a1c0e8862703260a3c12889f113e6279c4fb839b0f661edc41488310d4909461878aab09762a920e8c7270a55064e03186870c4e0744128819313e109460e880630d0e09448de84bb00c6098c17385d915890b9e0088ff884c7180434342518022189c5688aab15aa17641af81c908821bac87341d1851e018e031825103a2098c4f3830313c60e3c2ed4263951a0c3c1c78543065907462cc90690bde098c4f3830306be278c2b981d084c72a34187832d07ce336a128c72b0716018c00885a30b52166412891330e8219cc06891bd0a86098c43f863113e1098e1828a9109762a52128c72b0716018c2d4859905ce189c33983a504a227c44f989f70bb21b3413186910e35094609785db0bf6094471d877f0552393a2edc54301a10b9e39590690bde1a14170865111760b9c433836b0bb627c44f9873b106a20b4405882919d648944e98cef13dd176e1828a95096a2a4a031c0110b32187403191bd0bb612ec4f38da713d1176e2cc8aa51b4e2aca0c9c9f313ce064c4fb40638c3a176c33980110b4616a42cc838b00c621fc4f986b3226618c60d389eb13a6178c7074063871618742ed86790ce6168c2d484bb0d6644cc45c8101149a22140d3806301e611242e486311dc11ace8de85db0b521acc1f392b90c3222f2359c38b0ce619e41d280110d660b9a30ec5db0c4e00442cc89f115a21874555835f03923f6c3da87950e9a2b540688abf01ee0b4c14890b5152a2f6454f907b02023ba23a6c1c906be00442ec84410dd63c9230ec8bf13e2176c33c86730b4616a41c5861d226622140d38abf020211242e480f700c63904318c23f1e0d18761c58ad113e2176c33c86730b520e9456a85d91ca604a478380d10a861dfc54a902f05262a7c73c81008bb7176c39587408bb718742f785a30b5216642ed887f13e227cc4f3863113ee19bc0d345db8bb61c9c3a0c6850cdf194406845db8bb612ec8de8aa5002216646d38ab90c63004486987b710621cea2edc0110b322aac5688ad506be07247ed85d90f663c9441486eb0ec218c455f41938022434c0c987b28a8716a42a187d30eb642d42ed90af0cde38ac2f6866b030d1c6e4f28e7913a51a961b5871b0d491cee00885d90bf91c6e37587608d9b00441b585d90ec2442c2fe43af813a0eba359c5d91ff1195e1568f468bf717ec18292428bf72a5c2ec8a9883a300444fb89f313e227a44f385d903a2179c75c45c185863d2a2dec0e30545092e008824a8b7341cc7f744958e561252278c2a121964a0213fc4ed09e209fa076c5b901d9164e2a2871a8b0f2e542588a44825b159c2d1812c8a970abc81c453f8a9616f2299c787170511e639087171705119e36486bf0b251066865815084fb09f47d6407d8ca6106202dc17502de044202bc4891ea900be017803b00fa016c2db805700ee0342204c2b11fb90f061518e5107ed0b2e1658ec081c7038c2c34309896a2baa147c72b0a55075e2b684490d7e17820ddc74108cd00be00885fb005d039e77684711de502b607380e3051e0a7a017c78d03ae0fc418480ad07821b347cf84790e5619841f7905f005e0fa40dd84088a57124406844098c5219341e187c10e6636e4934857d1f5106ee89d81bb0a5614cc29e853f081210c2295d13b037614cc29f87630c7d11e6192863b0e523adc95290df0d86068c0dd8cdd1e390f0618481d707e21b341e043879dd23fec15c8fdc815b0c241f7802f03ae0e2c1f483f10d9a103c21183c11f3e14ac33083d50c5219342ab83c30f821ccc1c38479226230ec39d80ad22ba1d4a23cc53f0c3244ec23c915d0e750e1e29583870d6606240b0873487ab01dc95c81a90c320f5472145bf858e1e92295c3250f250f061c583c10e561db21e0c3250ce10e1e1c585c10b7e3f1c0f5878e868b3d3c7a989af1e8d0c261f48cdb03ae0fc460f88b483af1e341c3879f07d20fc436680690f321a1c3a68f9f0c4628141a280d109221c9c184852b0cae) (ReplayFast.packedGroup 6 0xb8c2d840ed800e021410888b50e7e01ec033831b063a0d0c39386610ba645041a68423029615fc93180ec82970c0476782cf01a606ec85b8dc30bca1edc41887e30bf9019e003808500f601e410582110ba60c0400f8593116a0c6c18e8427081e108c61d873f0296117c2bf8ecf00ce034c0dd82e30a95063e2a2861902d21d840d09178821308d4693409f855e3b9a033c73f2332174c1808067069a201c3a08785013e1944340871302122c9c42987bb072e2ce40e78d7e82131e143a0842b09ce2dfc4098b38813f034c0dd81c9216e35fc13140678b26019c48381010c82410413c8dc70995019e0c48232800f019c0038109010a174c180809f062e00440c741098da21afc36486d30ada021400f85af063a19d431a83f300221a141c68d40813f001c03383230ada18f430c85450d921b4c00f83a903421ef204ac5dd0909019e042800700ce16bc1f985310ca2193c10b868b07bd019e0038301012a04048848066812b0c0404a80678022019a04ac8b5000e02140b086cf08460e2c18b850d073e00440a8849704de0f9c10b40078b2630ec211840f084e468c2c980850ba6001c04a85af0636085c04f8253069a0dec1c086e50e6e1a2c41f87410f0a099c3209143242a0424971875f09ce10ac2678b3909262d62133cc9108324852129c007084e108c04a80850b5e085c04f8359063619848d185930ba61cdc1f9868b107e164424782cf0d021b8c1e184c50e261f143e087f70e66094c37884c10b3e167416e85790aee143c0e591690d6a1aac69291be813f021418d85af0846103c2c98ecf0afe1cfc86582b3100e450c07640958022001c18080678ba6063a003c423081e109c8d18593010a174c00f838b062e0c740b083a100ce1904214890702021fe4008828b21361b8c1e187bf0f964b843af92e30fae020c04a82170b5a22dc33583a50c3e16cc8fc86432286001c20083ff08f234ec26685e7237d02560428427063a058403381010b260c5c32089070ff2004414586e302a6174c207909b07861f243a492e10ebe020c04f820d0cd60fcc8fc8349079a11e4128881680cf021418e8161073e0e8418b838b0846103c21391a30b26007c022842904ce16b410683e701ae019c04a837f219601bc1a54267808a007c10b868b002222948b5837f06921b943ea82671de910a68d185930cbe0e942b387ac839307240e68948839f073c214432f8fa6181a042c02f0b6e19bc18085990cfa02146e084230e6e1cea152d01b204a132481040858b6e007c337867d0cee19fc04288690b46159c1c5832f0a9e181433f80110d5219f4330842708461b741bb8e0b02020d2470d87c722ce39340948efa810b159c45b8593074a035c2e1874b07160e441c680050c8a25ec0ed83ad1aa62f1c67b8d35009a345401680850f7e1cb406682a51a420adc64a466f805e16dc337871706861afc36986750cf615b400f83f30d0a0e2c1c88bc52202349c69082af19291a1622486848e2f164c61d866e87370d0c298864f0bbe0e6a238c48708e24082337c5b70e2e19bc29847178ba6108c3a98dc1005e1cdc1f983cd0e2d1d4e2db872b0cde1a0238bcac1156625a423c82508737007c1cd47118da62fc2033c0451922060c03388a48b2f16bc2cb4497a156125a2c5c58b0c8d13de28785130a2a2d8216dc2db09ee2b52386c1df041110267f784091dd118e67fe8eeb09124012109c21507e2084a2cbc3e90416165a2dad01d08ee409204ac095094914fe2d78686847b004411e44ef802218e221ec71708790876008821c89a7007c38644b986e246c2124c1190ef104860908248886b06ac2da426d8b9209b21eec1e30e2103060f080c0861b14dc1ee40af807e02ba13fc4d304fe0c32133c42b09a6342404e8b5716fa482c5bb42338a7e174c2c9823304ce13bc3a9418fa3f210d42f388190a92288425c8a1e82c3207c213841f0846004439b8349044e20840808161031d20860c491b1120e132a40fc0110846107c40f83010ba61cdc8fc84350bce206240fc0110b51206650d881796b212fc5ae4095835206c404a481584ee03940d58ecc84a70044129481385ca2d621ddd1a30b260eea406c0f306911fe683a84ca86a70d7c1a9836b16350b762aa848105b91fbe2e289db234d1286250811084a73d6c80582531d391fa62758fae8b73072c2dc426d84da2d4a352c6f50d490c2e52c8a730616297a3a9cf0b1ef20b34828432d865a42aa277c75309de1d02275ced5059a3ca2215c42b09d5104e7ff8fa52006104c7ef47e581c218923d2c211005d158e77587a51e950d662b183591f1215547c247e38aae305219cc2ed0672048a3eac0f316e2269a3e9c38d05391f4648d90930ad510d68fc84350c8d0b3e2fa8641059d1f1e87c8e4884cf099c14f47c38ad622d2335c737253e3c421a3c66b068d1ef63b088b4886b0b8c873426fa526114c137843485b70b6c20d42f785ee09c23d6c3f322c2085a275c4eb13650d5e1ab8355165913ae4e584eb137d11ce806901508e6403a3d5d19308ea46a22dfc217063649ea158c2b10b7e3d1a3d4cb1906aa297a3cfc2f10645196602e82ef0cb11e66194879383e2085a3c6c68901a11e1e23d846920191e165ab89b1166e0b945bc477d842e0ca2306c9070206045c06f82fe86830bac17683410c1a)) (q (ReplayFast.packedGroup 6 0x94404b83f5079a060c26f86cd1af6241c1e488910dfe10c409683f281372bbc0078ae312fa026c1a6837715ea42e4578409b8b06003c2a38ae281331c84578400f95de0d7c00785d315d21844578400f93f60c244be89fb038e0d7c1ca87b910961ebc3a887b1001e160c27187250a1e0e0c4be89fb038e2ba405591c7217e1aec04b812514aa1ce404c837d00ee2bb41e684cf17c902664be872515d202ac35d8a5503421a4c1b38af0801f25f44fd81c706be0e543dc884b09c6143c3d787510ed21ed43ca87b107060e4c46688d115be0a9c0a98ae90156471c85f80970132026c03581250e7204ec09f800f15da1ffc1be84ff1e5e41da1beccef0b0625f4082845900ee0ed41e68ae908620fd45f242a795be0e4c4fd858312fa295408084b501e6105c2bf8aeb09522bb4271837d0d3241f43138bd915d22b6c5788b55079a336a0f7c7270b320fc42d185af10d2110c0f78063054e138c4ce870e8b0727ec72f8af283ef07dc514436795ea2ba41b385d90c21116e011845b0d890c0e1878303140515fe1aa85a68af300446e445779df2159e7ac855f859a40aa198d0cf066204dc53645018a023d822accab315822a94444896884bb04042544005800a097210fc005043d14060028500891f00142474095800a0252134c00504d102b600280ac812300140484541800a172a0ebc00503ad0ce6002833889db00143424415800a1052272c0050db50a9e00282a689a700142f744cd800a1392102c005040912c6002854088db00142de418f800a063a229c0050ea9016e002805a87d700141f5412d800a04b211bc005046d0cce002833283d700140f5405d800a0172018c00500611136002846c889300142294447800a1132219c005088d0fde00283f68113001404443ab800a0eaa101c005040508060028200837300140dc41a7800a069a0c3c005030d037600280dc824700140914111800a04421ebc3ef00c50f0610c83a58fba018a13fc27f1a1213b45d78b7c860f49bc2ed40e3800a0f0400e80e28513242c1444295a4ee134a05bc0051af602dc219427b80223d5c12a902683df00142664115802a0a5c2d040b1800a159c33c86730b4a112444283a480a7160c029803903b615741d68bfb04f636e43df85d5047e1cbc84b8777103a0f5c52881ef01620c1c14a81150f12335a254c0111dd512862bd858887c749ac6ce84b70ef50e462be84a08717157c2ac902684fb004413e43498aca3d620d9c2a12196006c1868f8282430d24084c0f913a500160848577000a079c0d9870907220e2c09083e30952260c14084b112fd04862bf81098af2042409045778aee04822bfc391071644022bbc0970aed15e66298579178a354c1668c948af3348415a8c948aef04245ea456f809a19b4333880107c90c3694090af054106de2a2830c815f0424057408f836e023a239c1e108e50966084825885670acc8e5432f8e0a0cba2b5c31b005d04661b98bbc80f7046403d4085838a02121c7c38f0cb110be2a9842e81ff03fc3e84017802e18322a6c5bf0431152e38f8f1c861b15341864347821e0d1a158c34d0561119e2b684668a6f1e641914527866a0542286c56d0bc113360dc806285970aa416544c58356068c0c144af9c2a2dfa216c17b0dc1042604b8421164204243818011085a354a22ec4df228510b615b8d20835b10b400341098022337c1c7877f0212337c0d6838b02f21172256c0110df23a5c12b9022894341e464444638296118a24bc2b51d190ffe241847b1de9023e04783fe892726cc8be899a84bb128409140ad84ba02b2197c6f505da0cba247d11b2336149a165c0111fd908e611c860f05951216846843088f3473431e818b0c3215aa239c84f1f1d0e7608787270b4a16ac30e42e385c60e72238c6f525d911be34d8b4c88c314f429a91cd0e0d10ae0f380050d86473436d44298ff60f1220dc47308e216d220cc215005d08a611782290a7a17241c881a6880301c436c43ff9ec209b409143b38ade001c1d9421f843e0442065c1c1013a032a1d9c56d07660f560808340876715bc00385670ada0ecc211840f07aa074c343853721be1bd4379918b07d21d0a1eac56707610ece2ef856f0ada159c2e9842300221a1c38c8737136e2e2459e8b8506ce1d6a1a0c0110ce102b61a080ac876308640314397a1964944592429d8a7e00860178062802f005c0108102836b3c743d381b505390e3614e829f003a11821acc6f7095d0b6e16d841a8697082c017426982460bb422940c384d2030a1a1c50903110cfe1f6800685a3107c00342cf8a121b82159c5cd04590abe08b832284f30ecc398414583d20514937426f885a42ea133c2630dc9025636786c70129098e2c690e084a7052c34741d78ae219ec3aa83b0839f05a492783de83931a644e741bf821e1e5c3a2409181220cfc23085bc831f1bf437981d682330b8c0e7407b85c601ec0e389a0810b06fc2e0407b85c6073c50a406785a23c72003c01f010a001c105806700f6063c32883e908de046420783d4831f15b45f892110c7a1b4c364818e80f700440338085000e01ec00f83e9039108d68958f4d0ab24042119cfbf1ead07260a58151120e498c312414b99b612b2076c7ef044d019e042800700ce22d4076831d0022174c180801f0bba221406981bb0b2e) (ReplayFast.packedGroup 6 0x103401e84f707b60094584851116c6101447f8b5901f2032c50f811f110a2da4182813b02d22ccc18e8ab482d3032c31386ed08f635da09dc47b1b0900f628785150a222d8c2068405080e23fc5ac84f701f20ef406581ef0c32287c08f86511166385c01e83f2823f14542a4402589ee336c20784f7023e05a4012813b04c638343b28d4f048a33e209dc5150a1e14445b180cb09ee047c85784d7216a2d640f5813a83df144428784a32572129437e81a909ba2ddc5cd84bd147504b61ae8b46823f1034065877f1c6a04b430d8f8d24be118c1f3811f229a0a440f180ef0c4e1454373850f027e10145b289ab0276307c4428b3316d20a341b191dd0f6a1e5450f830f05a504ee287851516ce12f450f412da4a203f628a85110a1e2d8a07cc0fd025a03e463585150a2206440cd86e70a1e2d8c0a389ab0a0a06240c18b65069a287c0e98b33051a47743dc87510252032207ccc6b0a2a143c53485150a1e03e2096c0fd025a04ec2718c9101960f8427b85710a3104ee20e80251982107c12b8e08825b009420e812d026a05740088d42826b14542878a68825b04b42058c7325561f643e6809b07c231ba096c12d07de2ee2096c41d08160fbc5f1847f027503e607c8b5881fb009418480cb0a2a144428780fd1b66102c20e8b6309ee1b9466d8e35163e2c241498d6681fb03f4096820f026a07bc6e5420f81360fc45eb413581fa0d9a096c0fd1b8a49d43e787db255636dc397881b0af6103c6c08dca81fb1454287841f08160fb41f78b6501fa1f3c3ed92ab1be237d42fb8d3681fb49d404d8be6804b0094610841f187a102c1f083ed1852309461b8351255d00960968c25004a30b410780fd17ee032c28885130a1e0f9c1f48c37176a211c3df87c50fd61fdc62f84c11822198438d877e804b032c07e8bf7041e1444289850f24c60404012815317fa15941e287bf0f8a1f2c3fb87fd026a13046188661247213f2107c0fd17ee032c23d846b186230b492f8505020104b607e8bf70196083c3e787db054e11ec2358c31025a30b2153c20f0e5e1efc1ca420f81fa2fdc173809b24ea300c5da8c37041e454a09ac0fd17ee032c096c61909aa30a495784231879036630980d908ad04962ab83c481fb03f461885130a1e11fc09a8c21006e04b461b8557078a04943e28c250fee130c09483e9176904b607e8c3108fe0fc41f38bb5025a309209ac0fd186211fc1f78bb5025a0f8461240fd81fa107461040fd890603f2092c1351a2503f620e8c21006e10346148423076a30f2065c429024a0a9c07e837d187a032c20e840b18621e74614442986fa049415380cb083a11f4618437d88420492096c5130a1e04a4787809a824b0a9c065837d025a04946108dbf091631ac65582c9188236421ecd2af1b6d0496096837d054e0494065412d86fa11dc096802d087a0f6407e8411085238241da8dec8853032c2b083c50f8a1ff43df87cb01fa1444287842909f237d435a92b51b5a241468c43d986fa11dc096802d01960f6407e80cb18f610a4642447786fa0a9c07e80cb1842372c2438dbe825b0df415380fd019604b46108dcb1b7e11dc243c79d082236da23bc12d06fa36fc23e80ca825b032c240848706fa03f40968e09198200e41da8442825b03f4065847717da333401c812d07e2384223bc0cb0ac211da243c0cb0ac20df415380fd187a30c4243847790fa4ac2092c48708ee04946188dfb007e498a221c4111bd910a62b08428887b032c2b082a701fa30f4618842988524ac220bc02d006e2ee21ecc48d0a26143c68a812921d50ed694c92ae86fb0a9c07e80cb084a103461e8c2118524abc3e587bf21620df45fb4395989e2ff21bec2a717fa0a9c07e8c3d04aa4a7c60d4351a56e1f62173c5150a260f62153c2a701fa032c1738dcb07c20fb46f18e1124ea1554333890885cf0a9c28a851305ce0d441b383ed07de377c5f3804f07a61f3c3ed8c99081637c21b3c25719550d461f083e71b890b9e15382e706130f840088d2c85cf032c15386670a2a144c28782e71b660c2426087f30f9632642058dd28613032c23e841d1bb50b9e333855b121249d2153c0cb090204fe28a850f16b103f6065841f027e15842e985150a1e103c211801101fa1f5c6f6848716b104fe21385150a26308409f83f107ce2f5c6d9804f07a607be3e787db081e4aac6db413f8196371433385150a1e001c3438b66825b144c287812c827714442878bdb25762f8a09ad0c324e904b6173885c824b121c2468c7a81fb1bbc28a819103361b9c28789ab21ea2d92065c0111aa9026e28a8513255102662fb80fc80db0d4475d8b5480d707348ea400f8022003c4fd806b13f6003c180806d22662954079810112fa0da4254837315be04dc09780ca80db160c395800f0602447452a8af515e22bbc67a897c80d70c3c571400f95de160c0078ae30e5627ec4be81050132026c52a8ae915e201ac27a8af503de12d45438aeb063a1242035c5e712fa02ac577850f001e2b8c4fd81c70b06198446688d10a3e110c44e91691626200c404880f0b3215ec2a9806d00d61f843a78c1f0b3a45ec8e38adb1036020c09a8d068137160c0078ae30e56459404d84e3001e2b8c0e9858315de02644be89fb038e04141bb8af509ce2bb4677814715e21764574843d018a)))) (q (q (q (ReplayFast.packedGroup 6 0xa6a043d0ab036212ac45a408180be020202dc07d00ce017c884805b06460bac040c01102a101f60d682ce80df0284157406780de0e6c033406f8b5e0022033c009003e019c2d585a50cee14242a040678a6214248a7405f8012007c168806700de017c298406f85a20b3c1ba850900160034884832311221c6a033c63108e1017e1ce85ab0b4a19dc0be85408013008402f910900de1c1437b86ff00fa0dd40bc817302fa05b403381b1010209b40d88705063e0ca417f80df187242ac30286610012004435492890516106c3719166810307ec102406780be05cc03380dd2512001a03ec06f0a121db2037d10906521c9c02f831f0ae61a6c26980670ca608dc03781a102e20bfc11380ed03fa055a037c0670bbe4424194872700be0c7c2b9869b09a6019c3298433046e007c0df806f102a0bfc07681b1023600fc050807c80df07f40d680ec80cf017c884800b00420b3c0b9817d0e1e3c7418f83290ae61c9c28082ef010d017e00886710022442418f80ad01024424194805f00ce05dc0ba833f0e4e1c3c36c80871e39019e04091090652017c33b806f0e4e007c04d88690db2048c0bf806681370cfc040406fa2120ca4393805f0352068403786d70d8e060c137800680df020488483290e4e007c434806e81030044338910901021c9c1944081814e026c008805f06ea44240408509192202bc06587051baa14c433240cb8996007400c86c7046e15cc8db83f70292091c1c340af8a12020404d801100be1c3c36c80ad010d0206053809b002208cc017805f047a002416b801106ea386c0a880ad059a13ac8558e651e6638cc0ed857d1ea6020402682792401029e04d801100be0dd4884817502fe029c056c15105d219c2053c09700220d34057870f0db21a3434c832b04e605443388701052202b405380cb12ce2a6c5568aa904422a12065c0cb159e2b4455088111515032e0088dc30f621e8c065925712c9032e89090cf151102be00881ad0ce1026e0089109063e19c2043c6fd031a023c13b406f8a121b6202fc2392212370201ec7ab01ce464a012c0630b5e0ec2006c43122523c72005c1790859002600882d4800715ec7d4400180020f9c001800b198d000e000800b01fa000c1f38be68007000c0048483025204ea005c0fd0006002c09480111791002e0018009090600dc289850f21d60492000c00101350026000802506120022001c025000603d4001800b001a0f84012803f24c61fc46dd8d63007a04b2006c00b004a00fc28a850f02f6498c1f08dbb1b7e11a45ac400b80020094004c4211b65000e0018009004a0384006800b02e241b2006c025003e038401f8001010e008c09f805f08f610946ed400b804a002c0d480ae8017009406586191f1a00fc0008111043e047424e80ff04b232c40bc8d0b0476365a004c025027e109403740038002000c63783e900060004637800907ce31fa004c0031772105c63b846b023e00240978c608013032c2888513108e1efc84b87eb08a203640668c5b1f3e0b5c17480f88007000c012846b0011000e00181350002144c2878c4f0f7e1f143e587eb0fee1ff4260866100160f9c6eb400b8a2a14442898451089e0034066852f0c0a100c01280cb0a22143c13a906d22de054c35484fd0885000e09a8003004a14442898dff08d6002a09dc5130a1e43ac627411f8a26143c235811f098504d60018001198e0f9c658411f8a22144c3f987f70fd61f14292844e8007000c07ec00107d2026e0088d3080070094288851300062f7c2358bbf0017313c3df87eb0135000e2ab802d00060f143df87eb0016009428885131976026e22880cd19f9002e2ab802d078a1f0439987c50ffa1efc3f58025012e1bbc288819103361b9c289850f002234f4228844f001603342949279218a41b4938859b02a643d427d82551b45000e012846b08f610946fd40018002000c0088d468007000c93a400988f609d46fd40038012009409d84250822000a004c001023e371409a92748003047c000812d0fb21f3407e4001804a1044212813b0002000e39787bf00121f3c3ed85150a22000c29183fa801337d46f6855d08f60efa000c02508221454288851301360f4c1e88009000214841e187bf0f960ff41f88bda8277109c01241358f9e1f6c096c025084e10441ec8dca823f108401240fda4ea083c6e240f99912312a07ac42118d501be241811e804b01bc28a850f14d2287c09f8011004a03d462a406f8a1e1454012806f081a03e45ac80fd023f11ec63d40fd8a1e14545ac848301f101be288850f0a2a2d8c0a380f9077a032c283850509b6390c2184025826a032c08f86191f1a03f401280ef01f20ef428a850f16b223fc5b4806f025a1b9421884df163e174c2b6878324061a8409d8a6920ee0eda09dc1910dce0b7a096c50f0a2a2d6407e86ed032e0644373850506da29a2037c50f0a2a2d6406586190c4e1bb40cb81910dce051c0378a69025a2c7a09ac0cb023e18647c680fd004a03e41de869906b6140c0d484310ada1e0c36485dd021e1a942a784ed2391047e01280fd01f20ef4065811f1946136421886171875047e07e802509c2141409a80fd0a06138c07780cb0c4e1bb428a819703221b9c287811f02ca1da442886b916d1047e07e85050a06143c1ab403d8fbe0362012c5150a1e) (ReplayFast.packedGroup 6 0x2ee3f581dc815f28c47a982ab0aea3d1a053c01108810296079836109510166818877c804b186c00d81e30daa1b2c3698461239e02ec003802500b2029405382a1072e032a053c0a7005e35944a38f1c814f029c18b802e814f1e9c1bc4059804a1c1430d801b239e02ec1f983b100b2085c05382eb0cca186c00d91cf0762009438280bb07e6016410b80a7220a4acc45a40a798920dcc190405985d214b48b08e01094d009630d801b239e1b2c361805f004a0ec4176826906e60c8a012c02f00be186c00d91cf004a0bb402c40258da6009200dc6cb0da61b0c00d82e1004b02bc624401b8da61b2c31b81e30c361b0c36a80bb004a198442780cd0022034c18680a707e6006c8b082d7046a090435b839104f9029e30d83370daa1b4c31b81e30d8602ec012884f01a6041c8cd80cd0ad60294624814d0181009630d80a70cfa00bc012401b8542006c8658e01242a078c1f9844d0a9e06cc42f85d081771b4c05d40d381d642ac231826708c9033630d83350a36007423940cb803a0306604843081771b2c30d80af053e1b0c2b880bb05c218f205dc3ed0c3602bc14f85710d96001c0f1884f01c618f460f81d4815f0cd40528f1c814f16bc8e740a5814a18dc2108007014e17ec836861b05420dcc19a80970daa1b2c1a680af05d20bd421591850022156401e846508221b92057c6370ad217ec836861b05420dcc19a80970daa1b2c1a680af00be09cc19c865d12f60854898803d0ab102be2b485fb0e0a464417b8271007606c410b8664814b108430d8007014e17ec2f58373066e1b5436586c3069a0044208861b03c60a8431e82e1109e41b43728af7007a02bc17980a4815f025c057802f0ad6084a057ce3d0ab1029e003861b0bf60a8a052c1d5088d016617a8214802700c42c8400b84be041442740098026050a003d109003e0024003802f00c60c7c19486750e4e18dc31a800b014a048c0d3869701a21a240fe829480174424003802f00c60ca4005872700b10296052800b1d3d02960039109005e018c1948009003e18d431b8675063e0dd402f884f0f190166284846e8017002436986bf0d921b44003801f2212109c0c4907700b20c7c19485730e96053c4428d7b0016427c71a924e80b3001c01040559d823be412a84a88033085410c80590e19001e00480190ada1b4c368801f014a062483b82270b8a029c30d877f01be030423380552512163c00382fc814f00642e2907b120e08ba052c4270031028e624805a813f121478e4001800246fa04dc0010ee5025600080ba80fb00040ce406f80021ce202fc6cb0d86048a00cc01100fa14240378009003e442404a80a30026006400e80a5011644a40c488a50a0e1b2c36190850756017c091809b0cea0b84248809e8137473431e822b0ae2026c6b2803d062218ca052c0a11e39028e008807d0a1201bc004801f2212028c78e86a70d961b0c09180a5031615c431b815b014e049c191865d1169029e1ff858a814b10442e840a3812a004403e850900de002400f9109045e44a429e85350a8a1a5c8e684530a0e069c39382e10ca2112422f86230022034c18180810079027e25686490c5a11fc18180d2812b14240378009221241ec896837508de1a4c3d3808b0e4e4734116809b23ce2804125407d8a1201bc0049109120e01f404a91cd013e08bc116809b0d25027e78e81790d4d0256004801f0e4e18dc33a81eb08de08a436186a680fb35ec284807d03e61a9c0b882590d26420c109407d920e0024037910906ea1b2c361817902e6048c02f8f1d00fa085484180dd0d4501f610c821703d61e7a037c06f0b0a00242b486f70e0a007c284807d07da0f9c2d7843107d6153c30c8087894622d203ec00900de15a400f85af0142028c23c88b480df021c03e806f043200ec10a86f70e0a4424706912d024e1a9c50081751aca028407185a0810f01bc38292c680fb01bc10a85091726375478e406f8a122e4c0378f1d2252375421883ef042d01be28486ff0e0a002400f9109172601bc2f6814f06461d740f8803b22321d34855871a80df0d640ba816f00de085c03e824280df2e4c1ac81750dee038c72d816f02f20044884820b00760804223806f064619841f780670c9a18a46dc857d04f901be00f831b00dd01f610b8fd701120e3a033c067014a3d32033c039006a3bb202fc1870999016e2b182b1013e3b02004c5090011002e89689072431002603e80670012016c02f800b0dc20dd4040914f0e1e0c1c2a5408187da0fbc10c406780ce1a6c1ba874502c1019e02f91a700b6002400f84270426089c2ee86cf02da05cc36384e50cb60cca02fc05b0012017c0f8821280bf016c004821300b6017c00480670b5e2252033c05f04d61424387805b2212280421387f480bf017c284805b001247640f8914f0ec60dd4072405f8a12016c004806700be1c9c2d7840080bf019c02f9109140201f40bc805b0c9101f602d834080cf019c02f801f0bbe025445a406780be08dc00f85fe80bf016c28480090dc21d8c0b085af0d05016e04082d100fa016c033805f00124424284870f010e026e0d1923304ed021e0c1923322c5020603e806722120c8c4bd837500be054485582ed05d6129c45a407d80b6017c1a1405b80fa0dd4040805b035a05fc8a780670012442404383e707d2)) (q (ReplayFast.packedGroup 6 0xb9444480ab11962d5421c83cf0aa6020c013806f0ef6206c3e5872d027a4a6a004c06b00022ce439189b302ae0b8c3dc87af0cc206445ac82e511962d542a984988003000400d873500020e4c50780410012006c011810101e601ac1c98a0f00620c74078403181a203d41c98a0f0062003c0d2808c806303d41c98a0f00e21e2c018808d896a0c14585407181520a143a8812f019100c603882850bd21cac2c081e71d7e4bec0d083a70062046a038c5af09a100c62d58c1e804704041c98a0f00d629bc079802301ea0c1455f8b0d034a003c25785e901ca04045378393141e03cc01180f5157e0c1458681a5001e02a41c4865316de0434395878b00fa04dc09c8b2316ee045486685af09a24a842708def0b8e1c542f8401b8036053c55f4023863a2afa00dc0010036008c3318a4c8047006c0008663020200c4087401b80d60004004834d00360dcc011917f029e0b6a011ca752172176427180ff04fd006e080801b029e293200dc01b0726283c011834d00d61c841c98a0f026e03cc16c808d09c601c40a78a9080e30e4c50780f3069a0c14085829301ea025418e8ee7072e2af2011cb0101e60c1407a831d1539006e18c85f8801301ac00089b312b200240bb89b8801300241b9800112b20404385810e801300044c9895902021c2c1aa84a90022002430492d503ce006c05640098726283c4c5830501960c744b44001828e007c0b1806b0726283c0e381d300460d341b8837724962b1400085d9217235fc168860109c62af4038918b15660fd4062400180d61c840088a9d158a0e1434885d92172138c55985e7018a4714128800107ea034404b83cd0c86002421883cb1c2d008e24a831d000e2b142ec836b217235fc27180231579058e9728abe828f4b944b440ff8dca0fd40628a6680d746f40358a71136a027400881c116fe03fc59d83650e4a47743dc87690c42058c0ca8da480d728ac5bf806b237a03fe8fc814f037501ae59d830f237a1c944da8b5b0156071c0038b8706c648a44e084bf0f72138c2738b8503761ebc5bc85af028e03fc677850d02d601ac465809700d2059a0b5cb3b050e26d20b3c43107e60fd41e68be4829f16bc18e8668828f28ac0e580ff0ae2001c5c384e716f2116431f40ff8a7e0c0418e8b3b0b5e001c5c3883d0f721ebc40589b506c61cfc92689c116f2138c4ba824923e62d6c1fa86a3015610dc1e680fe810b1b948c58378808302142dc80408197040438580f480330b440a3801921be1cac5f8834100320e8c86f872b028e3104080817d09722fc42c980110195006600c81d30201006601081a3028e0d0401e856d17e2063c1dd872b183e00620a3c0070f1e0f52065c1930ce102c61ff80cb201d00f62d78bf10e22007c058833f0f1e107c0a3814f10c6004430c861b007a162c204414f8b5e2fc436484cc828f16bc04d8bf0824313d40b34117838613a4607410f86d212a2084c7710211036e2f4828280bb26cc4ac84e9136100c63b881208047074c0a3864b030a004e08b801301b608340b8816b00ba082c0bc810f007e0284011926300620c8c940814f03ea0f7c225414f8a9a112a018c03f00260c6c0184117802605e40b883a90dea0c7401f92630a2e22d206dc0a101b6045c0b58171040200fc21083e902f2043c0bd820307ba0f2400e801102d211141af8412822f004c0b58171040200fc0bc810f063a0ea437a80a107921f0a06dc01301b60c5c18e8179021e05c401f82170752109c37b86a7022e1abc1f3801d1169045e045817902d607a48d7822c81b7004c10b80130b5e00fc1918031a4c61c6a009c17102d600bc0a78013084202840bc810f007e49f41f98031064a498c08b8791039d004e0a7802f089605ac0b8803f006249f467e926301b64a041ef87910026493c18f872b0d02001c38a414f884e05e435381990f42242c01f9263029e0c9a0ccc179021e05ac0b8867f0266242c1d488b305320d1a0cbcd8f0645007600e87e4832730e407e419196fe2d646a48b38831b00b41e2413586aa04d209dc1e10275062e01691e8831319540db4115803a0452048c1ab0121061e0f081d68123067c04841838bae2b4a0b3c21d19d606540b3880482ff1d9c8e3417786de071427a85d90af21bac8c640b5843602d20bac08b1e8905be1bd800706f105b616082bb095105a63c3901d08d6403a0b2c4271e5504ce2e485cd037103f609980fd0cae3d6a0abcb7f051a2ce20a7c08b007e476c93e9074829b1c9c2ff8122829304040a1c0071f8d04fe2a18c888277114c4424135826e245a056c0ad0fd104b6008827b200d04762f480a91dca467c132411b8c36009431f409b800e0402025c1250cce2eb2024c0490096026a058c6d101622fc2088c101148603d2082cf59056e3faa038c0710d421a74459406180c2041417983e704a5041608281110236429c2d786490e22089208dd0a7023a036c08d411f8e16290c1468620823b33f4853811b8022188a088c02f214e018a082d0a7002204ca07fc40b07e503a60748ddc81fb0b0c16540f9898e13fa07ac0111dd103b6484819881d719d402f86350c6e213a051c0a30471039e4fb8315156103962c081e70c11038e06f8cae81b34584032845a81a74ae430c89a4819b1dc40c989d281970ffc23f8eec81830044815823f1f85) (ReplayFast.packedGroup 6 0x1a481387c10e660f8c80b80211f5a01942ca803f003a40ac78e81f3225205bc8418dd50a16081c31580fe8043404c01f8e9b005a3d64813802104c1009e3d38e34803b3d648098bfb0f821ccc01f802d1e3a07cc8138029020a0074013403f805200fc7ac803718823fe493e85f2808f00dc0f98f1d0f4e05bc1c68c39062e0c64028402d87da16641f3802d202d00de009803f188242a4353402980ba00a48138f5900fa3be2014cef90ace3d6403f803720263be402e8e4b113e186c03a80290c1617ec0a980c880533be401b8e4b005201fc05e901323fa1efc84b859900ba3eb410b90f7008e322203ac07500fe017401b8e4b1d361e9c0108c571f5902263d38c5680eb3be403f9013006e01d4725407f9eb23be4166902b058e4024062889e80fb01042af4037913e00dc2bb8775006e15dc2b88009248a227a01bcef92026120c2bb8ef9006e3fe41608f58806f00bc77c80370422082c8138f591f5a0494163889f0f82402430d8733004a45743308c0700e201dc1c0837b0646028414b86a280ef0c5c1cf8e01053e022494140718f4e06d4031c31702dd01767ac8ef905823fe2016c02d204d013e1618f58805b404c016805d205615841e187c90e8e1efc397804f12620f3409490591df23fe47ac81050592037c80490c51e3a15d407181ae80bb013c0208ff9025e0d24498402781c63eb2010c57d017202fc013804d03b6352c05e9013075a36e441991e912621c743df9097191207b40858a7d105e20d43cd807d1506035403f401f80820082001c57d0005006e0808173016d003e1e686e8801705fc5aa40098012010400d85af00c5002600d83b1001e002c00c8119183e026c00880a3001e0c7400886750016006408c809b0012001c075805f133e042476090911df1003e04d800b0012006400786c3002207cc21080b0801f006c00c8727001e007c10c821703be108409d8f1c803f007c00580190e4e1b7c01281d1063e1154068401f8016006c00c87270dbe03ac1d8400f8136002c00780088037001c080800b00120fbc007c0110161002e36a86c10da21c9c0b281f28013001c000801f0016138c00d8727001200040f582e1000e03c408889c10155002e00d87270012000417080f10002006c00480190e4e1b7c0128007024619440f582e1069a040408880ab01961cd407a87e701e603a43da87b90f6628943cd87690f02436c79d82b501ca0ebc04e8a27016a096a004c6370c6a006400d872700e2138c36f834d0002002c140806b001e178c003876b00121c8403b805d140e036c4ac87b10152495c874824504c901761a6872109c646243dc87af013201744d491b507ea021204cc0a90d7501de31a863700d6002403884e30002002c0078019000e266c21d8b31018e45ec5aa83f5079a01dc0e44071800218d431b800b050201ac0388099001245fc249409980e20004035800712b2297c6788a6e80e30004003801f86d20d7c52f401b8d360004003801b01ae1ea200dc0070d860974000800700361e8c3d8869b0d8601c400f811f242d006e3618001000e038434d86c3000e006c00fc101003d006e003810113aa18dc09b86990d361b0c34686fd0e4e1c9406b801b06020e643dc880b0132045c0528a268133001c09c87348037040425480e50662026400d80e99e3e280a072ca0901e6296a00dc29105560be400d81f903fe123a070cb3914de04040528a2881af0d3c1b08a5a813304d44ff8a6c803b199c1f24015802a0072029c09900a50156008805480f7001c0a4863b045e3eec2a38352807b0adc74640339cca3d5c7a680331e9d00660088423083e01ec00c81690e6e02c407083f905a2018c01e83b0803301ec20f842705a2174c03580d701ca14fc074859907ce0fc407e80190bfa20dc3dd81130b762754259810d14be29ac3598cdb061504365d3809d133503f67498e8f1d3a3a5470f8561025e013c0c6802d176503a638c89b714e62e04090809d1d263a6416e8e9c81cb0b4403183f101f9035e06b8019084e0b442c5810c81af0b44010818f05a200f48cd81470c0101ee003860105a2108c2138007003201ec20f80e500d60ecc2e9829d02c20d3406b84c50776003c06d864681af0b442118427053a001c1d985e119de006406b8593083e03948a187f50e360c42072c0070b26468c0b48737016203a40c7814108b9034e2e780e480ef194403b8139035241f426f80d2829b074c1bb802f249618ea00fca430f5212a200ec01f0039051e00f814c81d7007c07540d9803e03620a0c01f077104f600f81408273007c34a4137803e1e5a00bc653002d045648585c90499043e04185a8821b1fd43248757044903ee01b80fb0eb21f1468983c7204d03fe88b843081fb1c64343818281ef004472340f18606283c1828b0281cb1b94159824f23e103262b2815e818b15c408d40b7920e02da056c57102020524483869f046102ae08080f500e301c40fb4095893e2e5c147408d8a66161c25d852a810f1fb462f401b80360be2041c671218e03f2038c0f71e3501be4a989cb097e2742030d0911d81010633e85690c7a186430a83e7010d00c63168129014d008e26384848037018417d400980022ce41af806b00022ce439189b302ae28a418782e30f721ebc3d881cd070624344878661001204340c88b590bce))) (q (q (ReplayFast.packedGroup 6 0x3400a80090c923c7400380210d7a0ab47a387a718720dfc2a2817d05110086008800d1cca00542778005004233a43e487470f7e1fac0048027004649941f48344804713bc00886490dc6029c1d8905907ce3d3a010c01509de11ec2418025095900360048649058218b4008800504ae0aa41618e8d004e1af2004c011000a003400980410c5a002412b80290056125a004c01509de00447328007001a004c3168483001228bc31d80310cc200ca006c6bd00220014010800d0022095c01e400d804200440068f468043005400486bd09de008400380231e3a011c5198575006218ba006c6bd001a0ae4012d29f0c59008e27780a703b235ba010c6bd0f4a008a004c011002a13bc00280210d7a12040044021802200142ec80130c5a120c035400d8022005427786e3000a008400980411ade00942ec800d069647a473d82571e5100360088005002a13bc6b7862d1e3a029c1f980450052062c12b8f29001a10c404f833d01260362012c0070022001400a84ef004201046b780130c5a1b8c256847b078e1f0439987c50ffa0094014815d01f2027a012c34b07d2000c70391248043005400880210c5a00343d384f28043004400284ad0d7a1ac400a84ef0042008e16e8d6e8043004400284ad0d7a1ac427786e308f60f1c3e287fd1e3a001c02392df004602740104023804613fa010c011000a12b435e86b109de11ec4dc401587de0044002800707c200842ec841d079612b404680150c5a00c40124015802a040a010c021083a12b4035847f08fa18b400986bc804b11fc00e402181020f5a00eca2f001317640354007802200e40778009003a00e400480070842004407780210036104421281511e9a1dbc7aa832d21623d4c05d87be800f00e4004801101de08e401c80ef0022002400d82c500423d2401c8007019a002401c80ef000e00440a88f1d00e21e9c84c85450059002600380250012107c353817503e50026008803901de009402d803f000e00247a48f4b1e9a0b44020827b0d5a211429c85fb1c663e7c30582d7027e3ca2004c011007203bc012805b007e002400382c71fde0b4402086a703e614e42fd80591c561ca434d8164804b004401c803f01de001c35486d5004a1b4c311889f008219342a9804303ca095c11f82b51fce3edc68f8e8d0a7205d42fd8e450c5220cc24487c50ffa10447f1804909fe131c26490851fc9012641987c90e8e03cc0ac815512d601240394043800e010c2fd86d500223d540128f47007203bc01f86230082193436186a9082210847a886290a3a12243df87c50fd61ff46408f53210a131c042880d09fd010e01c802500223d1c06786d51eaa03bc01f862300821b4c00480071e3a399486a91cd0166010c31e857109de10c4144848901f61cf41b985bb032e12dc53540438daa03bc86a8f55004a3d1c36586a9075618647a9810708ea021c2648f510126302201fc2ab057a0b047a580251e8d00e600381010072004407a803f1d820aa415d8ee7004a12a201fc3410073001c00882d10136001401c803f0bf63b040a88055047e0cbc76e9099066a1ca408a403f85a218b201cc2d1013618b404d801105a200e425480251dce1b5477a86c30d9600140208ef70aa6002400385eb1d82079411f8edd0a7205d47148eed19ca1efc3e487c10e5e1d1c39984111de2154477983e31dde11341ef849b00be045472d83730a6d00e61a68054806700141f783e907e2025c12b8032801f00e4003803f060a2c5c5d281c7012a04bc5b5800f19b500fe1808007247a00fc1878b4e807f0c0491e8007061e12ec59f4039800e272c25d89b8805b0c5c14f40138202004c02082d1004e3c740f98101000e05cc4838d7b0c7605247b0867b0cea07ac116808f1e7a492406e8415042e4a247648f8280570b440f987a7004a05bc0a6837e80533a6470f8039005a39ec015856f0e8e3a743e4884700523a4a01cc4831d2611fc20e8e96805b399416082cd056a3a3c74e80191d1a186c044402b9cf6013433640298ae2107c0f98e650236125a010c2cd0035007616886708037006c0a882390ce2007416880051eb6095c74e8425082245ac060832b012215d426f82a5157900763388f5b04720544168800504ae3a7416880c102620cd4031401b8ce20b4421086fa800b006c809800507de392a00dc01d1ff2006c8158f5900520aec15490091fd63104013401d9eb20014725802924ca0d2c80f846b189e1efc39783e9035d006e7ac8039000a392c240801b1f5a013c7fc87a5204e15f4025401b9eb20014725834b05863fe2002c069005a0ec40169027003640ac3338029000a3d641c58891203e03b400e401b800a00fc01680690052006c78e401d87c2405a00dc01b0042085c04d87150c76061c135801c80430c94229867b0202241c18f9089045d006e44890af0036034200ec453120e08b200dc2bf00861e4c00d80ac800b00fc0168f59071600ac034902720262fec0f98f1d0f7e1f243e0872f0e8e1ccc1f19017003a40ac0108fad00a20cec19e800500ca2adc2a6805d222e408a032c2f1067a088c13581f1087e07ac194405d89c600a40138feb1e3a3d64069873d24be40642a8901e800b01942ca8207086a082413581eb0eba0e841cf83ab000a12c2028cf59005600b41c5901317f61f243a387bf0e5e) (ReplayFast.packedGroup 4 0x29240128a2307e629141e6800a8037000402a8011000a04b42a98009012e095401a8d2501ee00942128ffd200a0124064400d80121084000805500220014212863904aa015c7a64003801200440018037021d000e00080110471000601280090002310400884250161000600480110002020c0068003001231040008011062616bc1f388b502960542006c02f001231040088005000e0034010824102520072006c0110002000c00680091882006c293890a803704cc3d0400d8012310400883128007002462080010022001421080030022019c1e387c10e66006c333800c800700442fa40018002007c1f783f10052000c01780091882001c00886b7004e1932014c02f00123104003801102b618a4013c61b00ee28ca001c00900020fa400f834b0022000c62083ef00ce001c7038db8803f00440028007003a0024000802f0426004462083ef00ce00ec1f883e9003e04ac7768ef709423bba00fc0091882004409386230a760cd430d908308d9000600380010fba007a000c0250022001400383b107e60f34180863b00d600042ec8b3f137201b45af402588420022010c01100c100560f991e10d4d00362cf85d905b9002600c81f3002a0044002800709de3c740048649001a3994010862d025602bc04e802392a617644a740218022)) (q (ReplayFast.packedGroup 3 0x1c00980c30496449c31d80171409002e001800900021a9c045821b000e0044005803b005e14e403c800f07ba04f400981450c7601ec06183470831003e000800b00060044002800f04aa0fbc7fe816d049601041a5812d1f4a014c1f48ffe801f00242108009001600ec00086a70a7200bc0088005000e01e409e805500d2000c10d80671e9a15748fe87bf212e003c020834b025a3ca421790f707d206043308f4f037a01bc08e8a50801f004400086031e95002e0018007001601041d2400b8016000c000800700220054009824b224e0864073800f13ed002e0088005000e0004004809700aa006c71981290046) (q (ReplayFast.packedGroup 2 0x26008800500161764006806a8003000c00480010d4e003c29c814319d9003e0088005001617648fc8001002a002401d86a70a7200bc007808b0022001400585d9063606ec0c484f100b5005600480010d4e14e40178011000a002c2ec824b224e084c0f88a04801f0044002800b0bb2000c00480010d4e) (ReplayFast.packedGroup 0 0x640008011000a002c2ec8003000e002400983c12379)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28965 : (runProg 6 (evenMask 217) (s28965,get4 s28965 0) p28965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h44 h76 h82 h88 h90 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7514 u88 88),(R u1 Z3 1)⟩,⟨Z964,(R Z4980 u76 76),Z964,Z964⟩,⟨(R Z1896 u38 38),Z6038,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2884 u40 40),Z6664,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4062 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1190,(R Z5190 u120 120),Z1190,Z1190⟩,⟨(R u44 Z2150 44),Z6160,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3118 u108 108),(R Z6932 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4638 u103 103) u120 120),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1394,(R Z5591 u106 106),Z1394,Z1394⟩,⟨(R Z2374 u38 38),Z6302,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3255 127),Z7097,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z718,(R (R Z4809 u72 72) u112 112),Z718,Z718⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5848 u106 106) u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2609 49),Z6460,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3528,(R Z7251 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7556 u88 88),(R u65 Z31 65)⟩,⟨(R u22 Z1027 22),(R (R Z5034 u76 76) u103 103),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6063,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2955 113),Z6720,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4138,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1285 u90 90),(R (R Z5255 u20 20) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2235,(R Z6189 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3164 127),Z6971,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4680 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1442 u90 90),(R Z5688 u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2509 49),(R Z6350 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),Z7169,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4855 u72 72) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,(R (R Z5870 u112 112) u120 120),Z1645,Z1645⟩,⟨(R (R Z2673 u20 20) u36 36),Z6518,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3579,(R Z7307 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7642,(R u65 Z68 65)⟩,⟨(R u22 Z1084 22),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2084,Z6098,Z2084,Z2084⟩,⟨(R (R Z3017 u90 90) u106 106),Z6781,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z365,(R (R Z4242 u20 20) u120 120),Z365,Z365⟩,⟨(R u26 Z1302 26),(R (R (R Z5295 u20 20) u106 106) u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6219 u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3209,(R (R Z7039 u82 82) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4738 u72 72) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R Z5739 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R Z6386 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,(R Z7199 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4895 u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5964 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),Z6556,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R Z7409 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3907 u20 20),Z7767,(R u65 Z128 65)⟩,⟨Z1130,Z5143,Z1130,Z1130⟩,⟨(R Z2131 u106 106),Z6123,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z6901 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R Z4458 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1361,(R Z5451 u120 120),Z1361,Z1361⟩,⟨Z2347,Z6252,Z2347,Z2347⟩,⟨Z3228,Z7070,Z3228,Z3228⟩⟩,⟨⟨Z691,(R (R Z4769 u20 20) u72 72),Z691,Z691⟩,⟨(R u26 Z1512 26),(R (R Z5824 u103 103) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2549 49),Z6410,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R Z7217 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6008,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6592,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3680,(R Z7491 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R Z7520 u88 88),(R u1 Z8 1)⟩,⟨Z969,(R (R Z4995 u76 76) u106 106),Z969,Z969⟩,⟨(R Z1923 u103 103),Z6044,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2921 49),Z6695,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4094 u76 76) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1197 22),(R Z5217 u20 20),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2154,Z6166,Z2154,Z2154⟩,⟨(R Z3122 u108 108),Z6944,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z512,(R Z4652 u106 106),Z512,Z512⟩,⟨Z1400,(R (R Z5628 u103 103) u112 112),Z1400,Z1400⟩,⟨(R u102 Z2394 102),Z6314,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3259 127),Z7117,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,(R Z4827 u72 72),Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5852 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6488,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3540,(R Z7256 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R Z7565 u88 88),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5038 u76 76) u106 106) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1967 102),Z6071,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2966,(R Z6734 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),(R Z4174 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1290 26),(R Z5263 u20 20),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2240 u108 108),(R Z6194 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,Z6983,Z3177,Z3177⟩⟩,⟨⟨(R u44 Z580 44),Z4706,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5702 u112 112) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2515 49),(R Z6360 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),Z5902,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2687 100),Z6524,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3594,(R Z7311 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,Z7703,(R u1 Z89 1)⟩,⟨(R u22 Z1088 22),(R (R Z5055 u76 76) u120 120),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2095,Z6106,Z2095,Z2095⟩,⟨(R u63 Z3037 63),(R Z6796 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z378 u40 40),Z4326,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1306 26),(R (R Z5300 u20 20) u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2300,(R Z6224 u82 82),Z2300,Z2300⟩,⟨Z3214,(R Z7043 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,Z5746,Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R Z6392 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R (R Z7203 u82 82) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4899 u72 72) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5975 u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2739 113),Z6562,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,Z7423,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R Z3990 u72 72),Z141,Z141⟩,⟨Z1167,(R (R Z5168 u103 103) u112 112),Z1167,Z1167⟩,⟨(R u44 Z2137 44),Z6130,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3086,(R Z6905 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R Z4498 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5481 u103 103) u106 106),Z1369,Z1369⟩,⟨Z2352,Z6272,Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z7083 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,(R (R (R Z4777 u20 20) u72 72) u106 106),Z697,Z697⟩,⟨(R u26 (R u22 Z1517 22) 26),(R (R Z5834 u103 103) u112 112),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u113 Z2569 113),Z6416,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,(R Z7227 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z4929 u20 20) u76 76) u103 103),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6020,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2815 63),Z6600,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R Z7498 u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R Z7528 u88 88),(R u65 Z19 65)⟩,⟨Z1016,(R Z5006 u76 76),Z1016,Z1016⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6051,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2930 49),Z6703,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4106 u76 76) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R (R Z5240 u20 20) u106 106),Z1235,Z1235⟩,⟨(R u44 Z2191 44),(R Z6174 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),(R Z6948 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4660 u106 106) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1407 26),(R (R Z5647 u112 112) u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6336,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z7131,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4836 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5857 u112 112) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6495,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3563,(R Z7288 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,Z7577,(R u1 Z41 1)⟩,⟨Z1075,(R Z5042 u76 76),Z1075,Z1075⟩,⟨(R u102 Z1975 102),Z6087,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u26 Z2984 26),(R Z6749 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4194 u20 20),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1294 26),(R Z5267 u20 20),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 Z2246 44),(R Z6199 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3194,Z6990,Z3194,Z3194⟩⟩,⟨⟨Z586,(R Z4716 u112 112),Z586,Z586⟩,⟨Z1470,(R (R Z5725 u103 103) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R Z6367 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R Z7186 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4884 u72 72) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5950,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u120 120),Z6532,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3614,Z7332,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,Z7729,(R u1 Z103 1)⟩,⟨(R u22 Z1092 22),(R (R Z5070 u20 20) u120 120),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2105,Z6112,Z2105,Z2105⟩,⟨(R u127 Z3050 127),Z6817,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4343 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1310 26),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2312,(R Z6230 u82 82),Z2312,Z2312⟩,⟨Z3220,(R Z7051 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4749 u72 72) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1502 22),(R Z5750 u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2541,(R Z6396 u88 88),Z2541,Z2541⟩,⟨Z3397,(R (R Z7207 u82 82) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z768 15),(R Z4903 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),Z5986,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,Z6568,Z2750,Z2750⟩,⟨Z3647,Z7442,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4022 u72 72) u106 106),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1176 u88 88),(R (R Z5175 u106 106) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,Z6136,Z2141,Z2141⟩,⟨Z3093,(R Z6913 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u26 Z469 26),(R Z4522 u103 103),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1376,(R (R Z5491 u106 106) u120 120),Z1376,Z1376⟩,⟨Z2360,Z6288,Z2360,Z2360⟩,⟨(R u63 Z3247 63),(R Z7087 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,(R (R (R Z4781 u20 20) u72 72) u120 120),Z708,Z708⟩,⟨Z1529,(R (R Z5840 u106 106) u120 120),Z1529,Z1529⟩,⟨(R u113 Z2575 113),Z6440,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R Z7237 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z948,(R (R (R Z4933 u20 20) u76 76) u112 112),Z948,Z948⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6026,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6619,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3706,(R Z7502 u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R Z7544 u88 88),(R u65 Z24 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5010 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1959 102),Z6057,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2946 113),Z6712,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4116 u76 76),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1274,(R Z5246 u20 20),Z1274,Z1274⟩,⟨(R u44 Z2198 44),(R Z6182 u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3153 127),(R Z6956 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4668 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1427,(R Z5656 u106 106),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6343,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z7144,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4847 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1629,(R (R Z5863 u112 112) u120 120),Z1629,Z1629⟩,⟨Z2647,Z6500,Z2647,Z2647⟩,⟨Z3574,(R Z7292 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,Z7596,(R u1 Z45 1)⟩,⟨(R u22 Z1080 22),(R Z5046 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2001 u40 40),Z6092,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3013 u90 90),(R Z6753 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z354,(R (R Z4226 u20 20) u106 106),Z354,Z354⟩,⟨(R u26 Z1298 26),(R (R Z5291 u20 20) u103 103),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2254 44),(R Z6210 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3200,Z7032,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),Z4730,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,(R (R Z5734 u106 106) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2528 113),(R Z6372 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7191 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4888 u72 72) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5959,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6540,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3618,(R Z7399 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,Z7757,(R u65 Z117 65)⟩,⟨(R u22 Z1096 22),(R Z5120 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2121,Z6118,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z6887 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4366,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5311 u20 20) u120 120),Z1343,Z1343⟩,⟨Z2342,Z6242,Z2342,Z2342⟩,⟨Z3224,Z7066,Z3224,Z3224⟩⟩,⟨⟨Z684,(R (R Z4761 u72 72) u106 106),Z684,Z684⟩,⟨(R u22 Z1508 22),(R (R (R Z5819 u103 103) u106 106) u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2545 49),Z6402,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R Z7213 u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,Z5996,Z1791,Z1791⟩,⟨(R u22 Z2768 22),Z6580,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3663,Z7486,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4042 u72 72),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1181,Z5186,Z1181,Z1181⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨Z3108,Z6917,Z3108,Z3108⟩⟩,⟨⟨(R u26 Z478 26),(R Z4542 u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1389,(R (R Z5503 u112 112) u120 120),Z1389,Z1389⟩,⟨(R Z2369 u38 38),(R Z6295 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3251 127),(R Z7093 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R Z4801 u72 72),Z714,Z714⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5844 u106 106) u120 120),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2596 49),Z6448,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,(R Z7244 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z952,(R Z4955 u76 76),Z952,Z952⟩,⟨Z1886,Z6032,Z1886,Z1886⟩,⟨Z2877,Z6628,Z2877,Z2877⟩,⟨Z3742,(R Z7510 u88 88),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R Z7516 u88 88),(R u1 Z4 1)⟩,⟨Z965,(R (R Z4984 u76 76) u106 106),Z965,Z965⟩,⟨Z1897,Z6039,Z1897,Z1897⟩,⟨(R Z2885 u40 40),Z6668,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4070 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1191,(R Z5191 u120 120),Z1191,Z1191⟩,⟨(R u44 Z2151 44),Z6162,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3119,Z6933,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4646 u103 103),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1395 26),(R Z5601 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u102 Z2382 102),Z6304,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3256 127),Z7105,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z719,(R (R Z4810 u72 72) u120 120),Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5849 u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6472,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3531,(R Z7253 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R Z7562 u88 88),(R u65 Z34 65)⟩,⟨Z1063,(R (R Z5035 u76 76) u103 103),Z1063,Z1063⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6064,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2956 113),Z6721,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4142,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1286 u90 90),(R (R Z5260 u20 20) u103 103),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2236 u108 108),(R Z6190 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),Z6980,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4682 u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5689 u106 106) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),(R Z6354 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),Z7170,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4856 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),(R Z5871 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2681 100),Z6519,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3589,(R Z7308 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7693,(R u65 Z70 65)⟩,⟨(R u22 Z1085 22),(R (R Z5052 u76 76) u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2086,Z6100,Z2086,Z2086⟩,⟨Z3018,Z6791,Z3018,Z3018⟩⟩,⟨⟨Z370,(R Z4250 u20 20),Z370,Z370⟩,⟨(R u26 Z1303 26),(R (R Z5296 u20 20) u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6220 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3210,(R Z7040 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4739 u72 72) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,(R Z5740 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2533 113),(R Z6387 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R Z7200 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z761 15),(R Z4896 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5968,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),Z6558,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3635,(R Z7410 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3974 u72 72) u76 76),Z7796,(R u65 Z129 65)⟩,⟨Z1141,(R Z5144 u112 112),Z1141,Z1141⟩,⟨(R Z2133 u106 106),Z6124,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u44 Z3079 44),(R Z6902 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4466,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R Z5457 u106 106),Z1363,Z1363⟩,⟨Z2348,Z6256,Z2348,Z2348⟩,⟨Z3229,Z7080,Z3229,Z3229⟩⟩,⟨⟨Z692,(R (R Z4771 u20 20) u72 72),Z692,Z692⟩,⟨(R u26 Z1513 26),(R (R Z5828 u103 103) u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2550 49),Z6411,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R Z7223 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4924 u20 20) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1847 100),Z6015,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2806,Z6595,Z2806,Z2806⟩,⟨Z3683,(R Z7493 u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R Z7521 u88 88),(R u1 Z9 1)⟩,⟨Z1004,(R (R Z4999 u76 76) u120 120),Z1004,Z1004⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6046 u88 88),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2926 49),Z6696,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4096 u76 76) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1198 22),(R (R Z5219 u20 20) u120 120),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2155,Z6168,Z2155,Z2155⟩,⟨(R Z3123 u108 108),Z6945,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4653 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,(R Z5632 u106 106),Z1401,Z1401⟩,⟨(R (R Z2397 u106 106) u112 112),Z6315,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),Z7124,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z723,(R (R Z4831 u72 72) u106 106),Z723,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5853 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6490,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3542,(R Z7263 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R Z7566 u88 88),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z5039 u76 76) u106 106) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1968 102),Z6072,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u26 Z2969 26),Z6735,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4178 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1291 26),(R (R Z5264 u20 20) u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2241,(R Z6195 u82 82),Z2241,Z2241⟩,⟨Z3183,Z6984,Z3183,Z3183⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4710 u112 112) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1447,(R Z5703 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2516 49),(R Z6362 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3297 127),(R Z7176 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),Z5918,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2688,Z6526,Z2688,Z2688⟩,⟨Z3595,(R Z7314 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,Z7721,(R u1 Z90 1)⟩,⟨(R u22 Z1089 22),(R Z5056 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2096,Z6107,Z2096,Z2096⟩,⟨Z3042,(R Z6804 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z379 u40 40),(R Z4338 u103 103),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u26 Z1307 26),(R Z5302 u20 20),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2302,(R Z6226 u82 82),Z2302,Z2302⟩,⟨Z3216,(R Z7047 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4746 u72 72) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R (R Z5747 u112 112) u120 120),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R Z6393 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R (R Z7204 u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4900 u72 72) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5976 u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2743 113),Z6563,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,Z7432,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z146,(R Z4002 u72 72),Z146,Z146⟩,⟨Z1168,(R Z5172 u106 106),Z1168,Z1168⟩,⟨(R u44 Z2138 44),Z6131,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3087 44),(R Z6906 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4502 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R Z5488 u106 106),Z1370,Z1370⟩,⟨Z2354,Z6280,Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R Z7084 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R (R Z4778 u20 20) u72 72),Z702,Z702⟩,⟨(R u26 (R u22 Z1518 22) 26),(R Z5837 u103 103),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u113 Z2570 113),Z6420,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3458,(R Z7228 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z939 u20 20),(R (R (R Z4930 u20 20) u76 76) u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u100 Z1854 100),Z6022,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2826 63),Z6608,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,(R Z7499 u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R Z7529 u88 88),(R u65 Z20 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5007 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1956 102),Z6052,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2932 49),Z6704,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4108 u76 76) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1236 26),(R Z5241 u20 20),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2192 44),(R Z6176 u82 82),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3140 63),(R Z6949 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4662 u106 106) u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1410 26),(R Z5648 u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6338,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z7133,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4842 u72 72) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,(R Z5858 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6496,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3564,(R Z7289 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7584,(R u1 Z42 1)⟩,⟨(R u22 Z1077 22),(R (R Z5043 u76 76) u112 112),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1989,Z6088,Z1989,Z1989⟩,⟨Z2986,(R (R Z6750 u82 82) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z340 79),(R Z4206 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1295 26),(R (R (R Z5285 u20 20) u103 103) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2248 44),(R Z6200 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3195,Z6991,Z3195,Z3195⟩⟩,⟨⟨Z618,(R Z4718 u112 112),Z618,Z618⟩,⟨Z1471,(R (R Z5728 u103 103) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z6368 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7188 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5954,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6535,Z2700,Z2700⟩,⟨Z3615,Z7351,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7730,(R u1 Z104 1)⟩,⟨(R u22 Z1093 22),(R Z5072 u20 20),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2107,(R Z6114 u88 88),Z2107,Z2107⟩,⟨(R u127 Z3051 127),Z6827,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4354 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1311 26),(R (R Z5308 u20 20) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2313,(R Z6232 u82 82),Z2313,Z2313⟩,⟨Z3221,(R Z7052 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z671,(R (R Z4750 u72 72) u76 76),Z671,Z671⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z5751 u120 120),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u49 Z2542 49),(R Z6398 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R (R Z7209 u82 82) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4904 u20 20) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1787 u36 36),Z5988,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,Z6571,Z2753,Z2753⟩,⟨Z3649,Z7443,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4030 u72 72),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1177 u88 88),(R Z5176 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,Z6139,Z2142,Z2142⟩,⟨Z3099,(R Z6914 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u26 Z471 26),(R Z4526 u106 106),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1381,(R Z5492 u106 106),Z1381,Z1381⟩,⟨Z2361,Z6290,Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R Z7089 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,(R (R Z4782 u20 20) u72 72),Z709,Z709⟩,⟨Z1530,(R Z5841 u106 106),Z1530,Z1530⟩,⟨(R Z2593 u82 82),Z6442,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3464,(R Z7238 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z949,(R (R (R Z4934 u20 20) u76 76) u120 120),Z949,Z949⟩,⟨(R (R u100 Z1868 100) u108 108),Z6028,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2860,Z6620,Z2860,Z2860⟩,⟨Z3725,(R Z7503 u88 88),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R Z7545 u88 88),(R u65 Z25 65)⟩,⟨Z1023,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1023,Z1023⟩,⟨(R u102 Z1960 102),Z6059,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2947 113),Z6713,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4118 u76 76),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1277,(R Z5247 u20 20),Z1277,Z1277⟩,⟨Z2229,(R Z6184 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z6957 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4669 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1429,Z5662,Z1429,Z1429⟩,⟨(R u44 Z2466 44),Z6344,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3268 63),Z7161,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4852 u72 72) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1630,(R Z5864 u112 112),Z1630,Z1630⟩,⟨(R (R Z2670 u20 20) u36 36),Z6504,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3575,(R Z7293 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,Z7629,(R u65 Z62 65)⟩,⟨(R u22 Z1081 22),(R (R Z5047 u76 76) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2002 u40 40),Z6094,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6762 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z356,(R Z4230 u20 20),Z356,Z356⟩,⟨(R u26 Z1299 26),(R (R Z5292 u20 20) u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2255 44),(R Z6211 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3201,Z7034,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4733 u72 72) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1481,(R (R Z5735 u106 106) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z6377 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z7192 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4890 u72 72) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),Z6547,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3619,(R Z7400 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,Z7758,(R u65 Z118 65)⟩,⟨(R u22 Z1097 22),(R Z5131 u106 106),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2122,Z6119,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6888,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5436 u106 106),Z1355,Z1355⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨Z3225,Z7067,Z3225,Z3225⟩⟩,⟨⟨Z688,(R (R Z4764 u72 72) u112 112),Z688,Z688⟩,⟨(R u22 Z1509 22),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2546 49),Z6404,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R (R Z7214 u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4917 u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1799 100),Z5999,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2774 u38 38),Z6587,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3665,Z7488,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4046 u72 72),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u22 Z1184 22),(R (R Z5187 u112 112) u120 120),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u44 Z2147 44),Z6155,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3110,(R Z6918 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z481,Z4546,Z481,Z481⟩,⟨Z1390,(R Z5504 u112 112),Z1390,Z1390⟩,⟨(R Z2370 u38 38),(R Z6296 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3252 127),(R Z7094 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,(R Z4802 u72 72),Z715,Z715⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5845 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2597 49),Z6450,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R Z7245 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z960,(R (R Z4959 u76 76) u106 106),Z960,Z960⟩,⟨(R Z1892 u38 38),(R Z6034 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2881,Z6659,Z2881,Z2881⟩,⟨Z3745,(R Z7511 u88 88),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R Z7518 u88 88),(R u1 Z6 1)⟩,⟨Z966,(R (R Z4988 u76 76) u120 120),Z966,Z966⟩,⟨(R u102 Z1905 102),Z6040,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,Z6672,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R Z4074 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,(R Z5211 u20 20),Z1192,Z1192⟩,⟨(R u44 Z2152 44),Z6163,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3120 u108 108),Z6934,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4649 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1397 26),(R Z5605 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2383 102),Z6308,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3257 127),Z7106,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,(R Z4811 u72 72),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5850 u106 106) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6479,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,(R Z7254 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3813,(R Z7563 u88 88),Z35⟩,⟨Z1064,(R (R Z5036 u76 76) u106 106),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6067,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2958 113),Z6729,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4146,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1287,(R (R Z5261 u20 20) u106 106),Z1287,Z1287⟩,⟨(R Z2237 u108 108),(R Z6191 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),Z6981,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4686,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5691 u106 106),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),(R Z6357 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),Z7172,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4857 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),(R Z5872 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2682,Z6520,Z2682,Z2682⟩,⟨Z3591,(R Z7309 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3866,Z7695,(R Z87 u82 82)⟩,⟨(R u22 Z1086 22),(R (R Z5053 u76 76) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2089,(R Z6102 u82 82),Z2089,Z2089⟩,⟨(R u63 Z3025 63),(R Z6793 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z374,Z4318,Z374,Z374⟩,⟨(R u26 Z1304 26),(R (R Z5297 u20 20) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6222 u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3211,(R Z7041 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4740 u72 72) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,(R Z5743 u112 112),Z1495,Z1495⟩,⟨(R u113 Z2534 113),(R Z6388 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7201 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z762 15),(R Z4897 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1736 u36 36),Z5970,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2733 113),Z6559,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3637,Z7412,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3978 u72 72),Z7839,(R u65 Z130 65)⟩,⟨Z1153,Z5147,Z1153,Z1153⟩,⟨(R Z2134 u106 106),Z6126,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3080,(R (R Z6903 u82 82) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z447 65),Z4470,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,Z5458,Z1364,Z1364⟩,⟨Z2349,Z6260,Z2349,Z2349⟩,⟨(R u63 Z3234 63),Z7081,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,(R (R Z4772 u20 20) u72 72),Z694,Z694⟩,⟨(R u22 Z1514 22),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2551 49),Z6412,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3454,(R Z7225 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u26 (R u22 Z881 22) 26),(R (R Z4925 u20 20) u76 76),(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨(R u100 Z1848 100),Z6016,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2811 63),Z6596,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3684,(R Z7495 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7525 u88 88),(R u1 Z12 1)⟩,⟨Z1005,(R Z5000 u76 76),Z1005,Z1005⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6048 u88 88),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2927 49),Z6700,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4098 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,(R Z5236 u20 20),Z1202,Z1202⟩,⟨Z2156,(R Z6170 u82 82),Z2156,Z2156⟩,⟨Z3124,(R Z6946 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4657 u106 106) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,(R (R Z5634 u106 106) u112 112),Z1404,Z1404⟩,⟨Z2401,Z6316,Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z7126,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4834 u72 72) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5855,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6492,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3543,(R Z7279 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,Z7567,(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R (R Z5040 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z1969 102),Z6079,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u26 Z2978 26),Z6746,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z315 15),Z4182,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1292 26),(R (R Z5265 u20 20) u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 Z2243 44),(R Z6196 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3185,Z6988,Z3185,Z3185⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4712 u112 112) u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1468,(R Z5704 u112 112),Z1468,Z1468⟩,⟨(R u49 Z2517 49),(R Z6363 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3317,(R Z7177 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4881 u72 72) u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5922,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2689 100),Z6527,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3596,(R Z7318 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7722,(R u1 Z91 1)⟩,⟨(R u22 Z1090 22),(R (R Z5066 u20 20) u106 106),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2102,Z6108,Z2102,Z2102⟩,⟨(R u127 Z3045 127),(R Z6805 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R Z4341 u106 106),Z406,Z406⟩,⟨(R u26 Z1308 26),(R (R Z5303 u20 20) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2303,(R Z6227 u82 82),Z2303,Z2303⟩,⟨Z3217,(R Z7049 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R Z5748 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2538 113),(R Z6394 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,(R (R Z7205 u82 82) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4901 u72 72) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6564,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,Z7433,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z152,(R Z4006 u72 72),Z152,Z152⟩,⟨Z1171,(R Z5173 u106 106),Z1171,Z1171⟩,⟨(R u44 Z2139 44),Z6132,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3088 44),(R Z6907 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z455,Z4506,Z455,Z455⟩,⟨Z1371,(R Z5489 u106 106),Z1371,Z1371⟩,⟨Z2355,Z6284,Z2355,Z2355⟩,⟨(R u63 Z3239 63),(R Z7085 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z703,(R (R Z4779 u20 20) u72 72),Z703,Z703⟩,⟨(R u26 Z1519 26),(R Z5838 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2572 113),Z6428,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R Z7235 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4931 u20 20) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6023,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2847 127),Z6615,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,(R Z7500 u88 88),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R Z7530 u88 88),(R u65 Z21 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5008 u76 76) u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1957 102),Z6054,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2940 113),Z6706,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z244,(R (R Z4110 u76 76) u120 120),Z244,Z244⟩,⟨(R u26 Z1239 26),(R (R Z5243 u20 20) u112 112),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u44 Z2193 44),(R (R Z6178 u82 82) u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3151 127),(R Z6950 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4665 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,(R Z5650 u120 120),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6340,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z7135,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4845 u72 72) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1627,(R Z5859 u112 112),Z1627,Z1627⟩,⟨(R u113 Z2636 113),Z6498,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,(R Z7290 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,Z7586,(R u1 Z43 1)⟩,⟨(R u22 Z1078 22),(R (R Z5044 u76 76) u120 120),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1990,Z6090,Z1990,Z1990⟩,⟨Z2992,(R Z6751 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),(R Z4210 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1296 26),(R (R (R Z5288 u20 20) u103 103) u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2249 44),(R Z6202 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3196,Z6999,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z619 15),(R Z4722 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1478,(R Z5732 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2526 113),(R Z6370 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R Z7189 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5955,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6536,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,Z7397,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,Z7732,(R u65 Z115 65)⟩,⟨(R u22 Z1094 22),(R Z5095 u106 106),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2108,(R Z6115 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z6837,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4358 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1314 26),(R (R Z5309 u20 20) u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2326,Z6236,Z2326,Z2326⟩,⟨Z3222,(R Z7054 u88 88),Z3222,Z3222⟩⟩,⟨⟨Z678,(R (R Z4751 u20 20) u72 72),Z678,Z678⟩,⟨(R u26 Z1506 26),(R (R Z5817 u103 103) u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2543 49),(R Z6399 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7211 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4910 u76 76),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R Z1788 u36 36),Z5990,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u22 Z2757 22),Z6572,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3651,Z7451,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4034 u72 72) u112 112),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1179 u88 88),(R Z5177 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,Z6140,Z2143,Z2143⟩,⟨Z3101,(R Z6915 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z472,Z4530,Z472,Z472⟩,⟨Z1382,(R Z5493 u106 106),Z1382,Z1382⟩,⟨Z2364,Z6292,Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R Z7091 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z711,(R (R Z4783 u20 20) u72 72),Z711,Z711⟩,⟨Z1536,(R Z5842 u106 106),Z1536,Z1536⟩,⟨Z2594,Z6444,Z2594,Z2594⟩,⟨Z3465,(R Z7239 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z950,(R (R Z4935 u20 20) u76 76),Z950,Z950⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨Z2866,Z6623,Z2866,Z2866⟩,⟨Z3726,(R Z7508 u88 88),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R Z7553 u88 88),(R u65 Z28 65)⟩,⟨(R u22 Z1025 22),(R (R Z5031 u76 76) u103 103),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6060,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6714 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4122 u20 20),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1282 u90 90),(R (R Z5251 u20 20) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2230,(R Z6186 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R Z6958 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4670 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1438,(R (R Z5680 u103 103) u106 106),Z1438,Z1438⟩,⟨(R u44 Z2467 44),Z6346,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3269 63),Z7162,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4853 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1631,(R Z5865 u112 112),Z1631,Z1631⟩,⟨(R (R Z2671 u20 20) u36 36),Z6510,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3577,Z7296,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7632,(R u65 Z63 65)⟩,⟨(R u22 Z1082 22),(R (R Z5048 u76 76) u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2003,Z6095,Z2003,Z2003⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6763 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z359,(R Z4234 u20 20),Z359,Z359⟩,⟨(R u26 Z1300 26),(R (R Z5293 u20 20) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2258 44),(R Z6212 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3203,Z7036,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4734 u20 20) u72 72) u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1482,(R Z5736 u106 106),Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R Z6379 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R Z7193 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R Z4891 u72 72) u120 120),Z758,Z758⟩,⟨Z1712,(R Z5962 u82 82),Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6548,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7401 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7765,(R u65 Z126 65)⟩,⟨(R u22 Z1100 22),(R Z5134 u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2125,Z6120,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z6889,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4446,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R Z5440 u120 120),Z1356,Z1356⟩,⟨Z2344,Z6248,Z2344,Z2344⟩,⟨Z3226,(R Z7068 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z689,(R (R Z4765 u72 72) u120 120),Z689,Z689⟩,⟨Z1510,(R (R Z5821 u103 103) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6406,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z7215 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4918 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1800 100),Z6000,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2787 102),Z6588,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3666,(R Z7489 u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4050 u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u22 Z1185 22),(R Z5188 u112 112),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u44 Z2148 44),Z6156,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3112,Z6921,Z3112,Z3112⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4550,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R Z5506 u120 120),Z1392,Z1392⟩,⟨Z2371,Z6298,Z2371,Z2371⟩,⟨(R u127 Z3253 127),Z7095,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z716,(R (R Z4806 u72 72) u106 106),Z716,Z716⟩,⟨(R Z1549 u90 90),(R Z5846 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2598 49),Z6452,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z7246 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z961,(R (R Z4963 u76 76) u120 120),Z961,Z961⟩,⟨(R Z1893 u38 38),(R Z6035 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2882 u40 40),Z6660,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3746,(R Z7512 u88 88),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R Z7519 u88 88),(R u1 Z7 1)⟩,⟨Z967,(R Z4989 u76 76),Z967,Z967⟩,⟨(R u102 Z1906 102),Z6042,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2920 49),Z6692,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4078 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1196 22),(R (R Z5215 u20 20) u106 106),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2153,Z6164,Z2153,Z2153⟩,⟨(R Z3121 u108 108),Z6935,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4650 u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1398 26),Z5606,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2384,Z6310,Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z7116,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z721,(R Z4812 u72 72),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5851 u106 106) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6484,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3538,(R Z7255 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3814,(R Z7564 u88 88),(R u1 Z36 1)⟩,⟨Z1069,(R (R Z5037 u76 76) u106 106),Z1069,Z1069⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6068,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2965,(R Z6731 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4158 u103 103),Z300,Z300⟩,⟨(R u26 Z1289 26),(R Z5262 u20 20),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2238 u108 108),(R Z6192 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,Z6982,Z3175,Z3175⟩⟩,⟨⟨Z579,(R Z4698 u120 120),Z579,Z579⟩,⟨(R Z1445 u76 76),Z5700,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2514 49),(R Z6358 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z7173 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4858 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,Z5890,Z1655,Z1655⟩,⟨(R u100 Z2683 100),Z6522,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3593,(R Z7310 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7696,Z88⟩,⟨(R u22 Z1087 22),(R (R Z5054 u76 76) u120 120),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2090,(R Z6104 u82 82),Z2090,Z2090⟩,⟨(R u63 Z3036 63),(R Z6795 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z377 u40 40),Z4322,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1305 26),(R (R Z5299 u20 20) u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2295,(R Z6223 u82 82),Z2295,Z2295⟩,⟨Z3212,(R Z7042 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4743 u72 72) u76 76) u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R Z5744 u120 120),Z1496,Z1496⟩,⟨(R u113 Z2535 113),(R Z6391 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R (R Z7202 u82 82) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1737 u38 38),(R Z5974 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2738 113),Z6560,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,Z7421,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3982 u20 20) u72 72),Z139,Z139⟩,⟨Z1154,(R (R Z5165 u103 103) u106 106),Z1154,Z1154⟩,⟨Z2135,Z6128,Z2135,Z2135⟩,⟨(R u44 Z3085 44),(R Z6904 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4482 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5461 u120 120),Z1366,Z1366⟩,⟨Z2351,Z6264,Z2351,Z2351⟩,⟨(R u63 Z3235 63),(R Z7082 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,(R (R Z4773 u20 20) u72 72),Z695,Z695⟩,⟨(R u22 Z1515 22),(R (R Z5833 u103 103) u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2568 113),Z6415,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3455,(R Z7226 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z917,(R (R Z4926 u20 20) u76 76),Z917,Z917⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6019,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2814 63),Z6598,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R Z7497 u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R Z7527 u88 88),(R u1 Z18 1)⟩,⟨Z1006,(R (R Z5005 u76 76) u106 106),Z1006,Z1006⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6050,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2929 49),Z6702,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4100 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1207 u20 20),(R (R Z5239 u20 20) u103 103),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2189,(R Z6172 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6947 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4659 u106 106) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1406 26),(R Z5636 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6320,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3262 127),Z7127,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4835 u72 72) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5856,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6494,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3551,(R Z7287 u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,Z7576,(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R (R Z5041 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1970 102),Z6080,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u26 Z2981 26),Z6747,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z318 15),Z4186,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1293 26),(R Z5266 u20 20),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u44 Z2245 44),(R Z6198 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3191,Z6989,Z3191,Z3191⟩⟩,⟨⟨(R u44 Z585 44),(R Z4714 u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1469,(R Z5705 u120 120),Z1469,Z1469⟩,⟨(R u49 Z2518 49),(R Z6364 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7184 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4883 u72 72) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5942,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2693 100),Z6528,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3613,(R Z7319 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,Z7728,(R u1 Z92 1)⟩,⟨(R u22 Z1091 22),(R (R Z5069 u20 20) u112 112),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2104,Z6110,Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z6816,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4342 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1309 26),(R (R Z5304 u20 20) u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2304,(R Z6228 u82 82),Z2304,Z2304⟩,⟨Z3218,(R Z7050 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1501 26),(R Z5749 u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2540 113),(R Z6395 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R (R Z7206 u82 82) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4902 u72 72) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1783,Z5984,Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6566,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,Z7440,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4018 u72 72) u103 103),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1174,(R (R Z5174 u106 106) u112 112),Z1174,Z1174⟩,⟨(R u44 Z2140 44),Z6135,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3091 44),(R Z6908 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z459,Z4510,Z459,Z459⟩,⟨Z1375,(R (R Z5490 u106 106) u112 112),Z1375,Z1375⟩,⟨Z2358,Z6286,Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R Z7086 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z705,(R (R (R Z4780 u20 20) u72 72) u112 112),Z705,Z705⟩,⟨(R u22 Z1520 22),(R (R Z5839 u106 106) u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2573 113),Z6436,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3462,(R Z7236 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4932 u20 20) u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6024,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2850 127),Z6616,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R Z7501 u88 88),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R Z7537 u88 88),(R u65 Z22 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5009 u76 76) u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1958 102),Z6056,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2943 113),Z6708,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,(R Z4114 u76 76),Z247,Z247⟩,⟨Z1273,(R (R Z5244 u20 20) u120 120),Z1273,Z1273⟩,⟨(R u44 Z2197 44),(R (R Z6180 u82 82) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3152 127),(R Z6955 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4667 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1425,Z5652,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6342,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z7136,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4846 u72 72) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1628,Z5862,Z1628,Z1628⟩,⟨Z2645,Z6499,Z2645,Z2645⟩,⟨Z3572,(R Z7291 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,Z7587,(R u1 Z44 1)⟩,⟨(R u22 Z1079 22),(R Z5045 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z1999 u40 40),Z6091,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3002,(R Z6752 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4222 u20 20) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1297 26),(R (R (R Z5289 u20 20) u103 103) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2252 44),(R Z6204 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3199,Z7007,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),(R Z4726 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,(R Z5733 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2527 113),(R Z6371 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z7190 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4887 u72 72) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5956,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6539,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,(R Z7398 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,Z7755,(R u65 Z116 65)⟩,⟨(R u22 Z1095 22),(R Z5099 u120 120),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2109,(R Z6116 u88 88),Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z6884 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4362,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R (R Z5310 u20 20) u120 120),Z1341,Z1341⟩,⟨Z2338,(R Z6240 u88 88),Z2338,Z2338⟩,⟨Z3223,Z7057,Z3223,Z3223⟩⟩,⟨⟨Z680,(R Z4753 u72 72),Z680,Z680⟩,⟨(R u26 Z1507 26),(R (R Z5818 u103 103) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),(R Z6400 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3415,(R (R Z7212 u82 82) u88 88),Z3415,Z3415⟩⟩,⟨⟨Z811,(R (R Z4914 u76 76) u106 106),Z811,Z811⟩,⟨(R Z1789 u36 36),Z5991,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u22 Z2766 22),Z6579,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3661,Z7459,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4038 u72 72) u120 120),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1180 u88 88),(R Z5183 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,Z6147,Z2144,Z2144⟩,⟨Z3106,(R Z6916 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u26 Z475 26),(R Z4538 u112 112),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1388,(R Z5496 u120 120),Z1388,Z1388⟩,⟨Z2367,(R Z6294 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z7092 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z713,(R Z4800 u72 72),Z713,Z713⟩,⟨Z1542,(R (R Z5843 u106 106) u112 112),Z1542,Z1542⟩,⟨(R u49 Z2595 49),Z6446,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,(R Z7240 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z951,(R (R Z4936 u20 20) u76 76),Z951,Z951⟩,⟨Z1885,Z6031,Z1885,Z1885⟩,⟨Z2872,Z6624,Z2872,Z2872⟩,⟨Z3729,(R Z7509 u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,(R Z7555 u88 88),(R u65 Z29 65)⟩,⟨(R u22 Z1026 22),(R (R (R Z5032 u76 76) u103 103) u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6062,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6717 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4130,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1283 u90 90),(R (R Z5254 u20 20) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2231,(R Z6188 u82 82),Z2231,Z2231⟩,⟨(R u127 Z3163 127),Z6969,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4678 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5683 u103 103) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2478 u40 40),(R Z6349 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),Z7168,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4854 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,(R (R Z5869 u112 112) u120 120),Z1644,Z1644⟩,⟨(R (R Z2672 u20 20) u36 36),Z6512,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3578,Z7305,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,Z7641,(R u65 Z66 65)⟩,⟨(R u22 Z1083 22),(R Z5050 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2083,Z6096,Z2083,Z2083⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6779 u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z364,(R (R Z4238 u20 20) u112 112),Z364,Z364⟩,⟨(R u26 Z1301 26),(R (R (R Z5294 u20 20) u106 106) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 Z2261 44),(R Z6218 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3208,(R Z7038 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4736 u72 72) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R Z5737 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z6380 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z7196 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4894 u72 72) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5963 u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6555,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R Z7408 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z7766,(R u65 Z127 65)⟩,⟨Z1129,(R Z5141 u106 106),Z1129,Z1129⟩,⟨(R Z2130 u106 106),Z6122,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z6899,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),(R Z4454 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R Z5447 u106 106),Z1357,Z1357⟩,⟨Z2345,Z6250,Z2345,Z2345⟩,⟨Z3227,Z7069,Z3227,Z3227⟩⟩,⟨⟨Z690,(R Z4766 u72 72),Z690,Z690⟩,⟨(R u26 (R u22 Z1511 22) 26),(R (R Z5822 u103 103) u106 106),(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u49 Z2548 49),Z6408,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R Z7216 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4919 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1817 u103 103),Z6007,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2796 102),Z6591,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3668,(R Z7490 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4054 u20 20) u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u22 Z1186 22),(R Z5189 u112 112),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u44 Z2149 44),Z6159,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3115,Z6930,Z3115,Z3115⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4634 u103 103) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R Z5507 u120 120),Z1393,Z1393⟩,⟨(R Z2373 u38 38),Z6300,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3254 127),Z7096,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z717,(R Z4807 u72 72),Z717,Z717⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5847 u106 106) u112 112) u120 120),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2608 49),Z6456,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,(R Z7247 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z963,(R Z4964 u76 76),Z963,Z963⟩,⟨(R Z1894 u38 38),(R Z6036 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2883 u40 40),Z6663,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3749,(R Z7513 u88 88),Z3749,Z3749⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28965 ok28965)
