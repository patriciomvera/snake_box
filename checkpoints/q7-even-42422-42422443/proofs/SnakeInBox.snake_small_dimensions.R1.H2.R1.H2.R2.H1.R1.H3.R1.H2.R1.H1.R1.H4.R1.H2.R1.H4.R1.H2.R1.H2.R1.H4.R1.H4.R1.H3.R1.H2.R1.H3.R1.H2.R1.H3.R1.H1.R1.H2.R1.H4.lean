import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s41390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248821441) (lf 8707773011286746021908) (lf 57349)) (node (lf 1269903) (lf 837748699420852240) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385855918146) (lf 117661435084876) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355080093924) (lf 1098979471933300792) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 79174032212100) (lf 3424565) (lf 8560118010396182773810) (lf 79174032212100)) (node (lf 102816082649227) (lf 8265123215508996046876) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429406352) (lf 9298276029010826690656) (lf 131956429406352) (lf 131956429406352)) (node (lf 70926084186217) (lf 1099000918718709842) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187983) (lf 3408225) (lf 8560199086184591867974) (lf 1187983)) (node (lf 7852171285) (lf 1080987063388209192) (lf 7852171285) (lf 7852171285)) (node (lf 136904298930391) (lf 1004411577950584844) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 7748515291257270468616) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139157) (lf 1335336) (lf 14564139157) (lf 14564139157)) (node (lf 16912957596) (lf 12482723892) (lf 16912957596) (lf 16912957596)) (node (lf 1925349) (lf 1004413778718703654) (lf 1925349) (lf 1925349)) (node (lf 70926889558125) (lf 7969876222341210996748) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335435) (lf 3293449) (lf 7231925408891845099558) (lf 1335435)) (node (lf 12953329821) (lf 9664364560) (lf 12953329821) (lf 12953329821)) (node (lf 42336231399437) (lf 16107044948) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1044942878508122180) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 9002920932959310135346) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 11677319208) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222074355730) (lf 1004396184519131144) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17248952557) (lf 6124949611188743929864) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570453523) (lf 3178861) (lf 9003074068540780544074) (lf 5570453523)) (node (lf 100617327796375) (lf 113254932578348) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846119067) (lf 1098983321835044876) (lf 16846119067) (lf 16846119067)) (node (lf 70926621122665) (lf 8707836055084459556872) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361555) (lf 119857706909740) (lf 10537361555) (lf 10537361555)) (node (lf 17248559289) (lf 16643981364) (lf 17248559289) (lf 17248559289)) (node (lf 860261) (lf 882810541734133802) (lf 860261) (lf 860261)) (node (lf 17249050861) (lf 8707836057283482812428) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 8560172046994641551398) (lf 10000343173)) (node (lf 1368103) (lf 85764860084252) (lf 1368103) (lf 1368103)) (node (lf 1679501) (lf 138555109113976) (lf 1679501) (lf 1679501)) (node (lf 110016824881924623630630988) (lf 1044943978019749958) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 702640716170477700) (lf 3342663) (lf 8560181064089500958776) (lf 702640716170477700)) (node (lf 16174669969) (lf 1135007169977434152) (lf 16174669969) (lf 16174669969)) (node (lf 12544308436063486623812) (lf 1004418174752014344) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443662547) (lf 7305577260705321746440) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 3252619) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 1116998268757737516) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553499271324) (lf 1004410478975811604) (lf 138553499271324) (lf 138553499271324)) (node (lf 141303956283577) (lf 9002677717688710758412) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1279038238836817932) (lf 1116994973108994106) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953940561512599404548) (lf 1135026961187029044) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 1004403883919212594) (lf 7986815079) (lf 7986815079)) (node (lf 2105591) (lf 8707628896098669903892) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 7231952432688632627242) (lf 11208302727)) (node (lf 2751782921) (lf 105563585773596) (lf 2751782921) (lf 2751782921)) (node (lf 131405532717199) (lf 981897974504915022) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 1044957722653294666) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3342675) (lf 7748524331441874059332) (lf 13892706443)) (node (lf 11289920815357093109778) (lf 16912449576) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 135804116066455) (lf 860278797688422412) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187077582389332) (lf 8707628889501600137224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 3359103) (lf 12282159251) (lf 12282159251)) (node (lf 12550758555) (lf 123151745450028) (lf 12550758555) (lf 12550758555)) (node (lf 12987084341976450662432) (lf 1044957719029415956) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8389615707) (lf 9002776796880513089548) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286285) (lf 702640712344371216) (lf 1286285) (lf 1286285)) (node (lf 127008023109831) (lf 138550948364346) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 1098976173398679602) (lf 62129454243881) (lf 62129454243881)) (node (lf 8658067521) (lf 8560117993903508357140) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 8707809040083765051412) (lf 155655)) (node (lf 1564823) (lf 927820693310439440) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 136353133035596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449976939) (lf 891820491177246788) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 3506487) (lf 7453367409167124955186) (lf 5033271307)) (node (lf 837765199679471754) (lf 102258474057768) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63227757764691) (lf 122607895044152) (lf 63227757764691) (lf 63227757764691)) (node (lf 1657395039200723052) (lf 1062972122102333528) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10805715085) (lf 3514795) (lf 8560262136579375169606) (lf 10805715085)) (node (lf 31339772796951) (lf 1135039055815114792) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354476007638) (lf 945832893937762316) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130791) (lf 9002893888271801679880) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139145) (lf 138549404860456) (lf 14564139145) (lf 14564139145)) (node (lf 516151) (lf 12885426228) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1044940128051331110) (lf 1925351) (lf 1925351)) (node (lf 1711438235534573676) (lf 7453376395475658784780) (lf 1711438235534573676) (lf 1711438235534573676)))) (node (node (node (lf 1089541) (lf 3293453) (lf 9002812839971183280166) (lf 1089541)) (node (lf 15100813457) (lf 131951059927056) (lf 15100813457) (lf 15100813457)) (node (lf 1679563) (lf 123159664394326) (lf 1679563) (lf 1679563)) (node (lf 15772246187) (lf 1062957271447494724) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3547567) (lf 9002983983354093436978) (lf 24740957921293)) (node (lf 11745452199) (lf 426024) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970752647314) (lf 1004403881100640264) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974505) (lf 7305541231908302716936) (lf 1974505) (lf 1974505))) (node (node (lf 12013707411) (lf 3285391) (lf 9003074072938827055186) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 138546787024940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101288653) (lf 747678908379611156) (lf 15101288653) (lf 15101288653)) (node (lf 66527500640313) (lf 9003074032256896827400) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 105564055535668) (lf 12550627475) (lf 12550627475)) (node (lf 17248559289) (lf 1080976068271767604) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 1004411579963850794) (lf 7852564549) (lf 7852564549)) (node (lf 2072821) (lf 9003074034455920082956) (lf 2072821) (lf 2072821)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 8707755006783841157158) (lf 13221666949)) (node (lf 56628540203047) (lf 85767544438812) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 8265069198701746569292) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824868412175078228012) (lf 1062958370959122502) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918820095354028164) (lf 3260747) (lf 8560199078488010473528) (lf 918820095354028164)) (node (lf 16107552912) (lf 918839882200645672) (lf 16107552912) (lf 16107552912)) (node (lf 65426915254343) (lf 1044909887320743944) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315731) (lf 8559955857719852957704) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981059645553156100) (lf 3449251) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953526455) (lf 14362001452) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1004411578487455764) (lf 1826911) (lf 1826911)) (node (lf 141303956185305) (lf 7231871351402665394188) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361557) (lf 13691543628) (lf 10537361557) (lf 10537361557)) (node (lf 125358017388738) (lf 7527109351664846848054) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040927463) (lf 1004410480989077554) (lf 16040927463) (lf 16040927463)) (node (lf 2056439) (lf 7305712375291212873748) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 9002839863767970807850) (lf 11208417415)) (node (lf 57727112241161) (lf 10469670940) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214353) (lf 9298167932724164952142) (lf 13893214353) (lf 13893214353)) (node (lf 16175194347) (lf 1098989372571549770) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3408215) (lf 8560199085085080240196) (lf 7600842263877932630150)) (node (lf 1089973376620322978) (lf 1080976068271767592) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061472918) (lf 765688908842614796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 112434676557187076642734132) (lf 7453286321284087955464) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429905047) (lf 3473791) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1117010363385823276) (lf 138001260109995) (lf 138001260109995)) (node (lf 2105569) (lf 1062972117538930708) (lf 2105569) (lf 2105569)) (node (lf 16980599027) (lf 8707664920497642422284) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 79168327188496) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 117660629778496) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 882806688410271800) (lf 66528037642281) (lf 66528037642281)) (node (lf 8657969249) (lf 7748515297854340235284) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 9002983966861419020308) (lf 1106053)) (node (lf 2214830097) (lf 1080943082922737680) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 119860592590926) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960491) (lf 909834883244310596) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403029131) (lf 3359035) (lf 8707746006181656166450) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 113254932512808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 1004379691844468744) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194349) (lf 1062977070374420584) (lf 16175194349) (lf 16175194349))) (node (node (lf 1319057) (lf 3260771) (lf 9003056051943247773766) (lf 1319057)) (node (lf 93696104730989123407757334) (lf 837765192095219756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765570287405265141786) (lf 1004421473555382284) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16577880247) (lf 7748542312855034740744) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684649324680) (lf 100066497314860) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564855) (lf 1135012667535654964) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1062940778773078054) (lf 1925283) (lf 1925283)) (node (lf 16980599029) (lf 9002902897670079692812) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 7969822193439333613606) (lf 4630585349)) (node (lf 1466531) (lf 7896125277042280857616) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 123159932829786) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 1099000917779185732) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 7453367412465659838520) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 119852807651368) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 891817738707189768) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679219) (lf 8559919828922833928200) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 3457393) (lf 9003074085033454960744) (lf 12013756563)) (node (lf 1515577) (lf 918834384642424876) (lf 1515577) (lf 1515577)) (node (lf 14698520733) (lf 801722101760671764) (lf 14698520733) (lf 14698520733)) (node (lf 136905775554793) (lf 6789068428839538032652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698373275) (lf 138546787147828) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 1117005965339246644) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1044940128319766570) (lf 16443580645) (lf 16443580645)) (node (lf 1056863) (lf 7748380189865518874644) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 9002956955159259398182) (lf 1543577607)) (node (lf 100617059360903) (lf 837755296490618908) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 1080976068271833164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127590605) (lf 1098987168514957382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5301739535) (lf 3408207) (lf 9002956965054864048184) (lf 5301739535)) (node (lf 1466419) (lf 13690830888) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1062972116733624328) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 6789149491433807593480) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 16643981356) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 945860935041040404) (lf 778319) (lf 778319)) (node (lf 9445854497302812360920) (lf 8560036924712169029644) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88521223348365) (lf 1008919577168183374) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 131953610063926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 1004421476105519154) (lf 16040911047) (lf 16040911047)) (node (lf 2023663) (lf 8560090972305744085012) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1122313) (lf 3359023) (lf 8560262121186212380714) (lf 1122313)) (node (lf 57728185999369) (lf 131951865233436) (lf 57728185999369) (lf 57728185999369)) (node (lf 16175079629) (lf 1117010363385823316) (lf 16175079629) (lf 16175079629)) (node (lf 16040943823) (lf 1004421478253002834) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 3211609) (lf 8707809066472044118084) (lf 10035172900632860393480)) (node (lf 3825639475) (lf 1008919572671741992) (lf 3825639475) (lf 3825639475)) (node (lf 66526426882133) (lf 860288693293219852) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982863588) (lf 7305739390291907379208) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416376969) (lf 89619861700624) (lf 12416376969) (lf 12416376969)) (node (lf 12953542813) (lf 95663149187118) (lf 12953542813) (lf 12953542813)) (node (lf 876645) (lf 860285396503117862) (lf 876645) (lf 876645)) (node (lf 16846315739) (lf 7453313345080875483148) (lf 16846315739) (lf 16846315739))) (node (node (lf 778255) (lf 79170474672144) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 136352327729216) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 1004413779926663224) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17249050865) (lf 9002893894868871446548) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 6789167522324991524902) (lf 1138823)) (node (lf 6509830161) (lf 864770298930003984) (lf 6509830161) (lf 6509830161)) (node (lf 8634058123378647646346) (lf 138552290541646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960235) (lf 1004418178778546244) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3522875) (lf 9002902918560800620594) (lf 13624270987)) (node (lf 7315234829) (lf 123151745122344) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222141603906) (lf 860278797419986952) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974511) (lf 1099008064269221996) (lf 1974511) (lf 1974511))) (node (node (lf 3422724115) (lf 3211625) (lf 8707836091368343273546) (lf 3422724115)) (node (lf 135802102669491) (lf 102258474123308) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846119123) (lf 1044957718492545036) (lf 16846119123) (lf 16846119123)) (node (lf 9150697582724241866934) (lf 9002920909869565952008) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 1335340) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320504) (lf 14362001460) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1876069) (lf 1099000915765919782) (lf 1876069) (lf 1876069)) (node (lf 2072827) (lf 7969939272735994298380) (lf 2072827) (lf 2072827)))) (node (node (node (lf 172037) (lf 3178773) (lf 7305793449980110340134) (lf 172037)) (node (lf 1315106070263595048) (lf 1008885487811330064) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 1679557) (lf 136354475212896) (lf 1679557) (lf 1679557)) (node (lf 68727060930637) (lf 945864779774967878) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720907) (lf 3211591) (lf 8707746009480191049784) (lf 86321394720907)) (node (lf 131403384938639) (lf 12214255656) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 909801897895477256) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332403) (lf 6272559592575707807752) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 3178869) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 12885426220) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980385949) (lf 828743701672427540) (lf 16980385949) (lf 16980385949)) (node (lf 136905775456441) (lf 7748299120674179547148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888187405) (lf 864793393975787578) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728707) (lf 131948912214068) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1062972119015325738) (lf 16443547845) (lf 16443547845)) (node (lf 974959) (lf 9002758786880050085908) (lf 974959) (lf 974959)))) (node (node (node (lf 4764917767) (lf 3227941) (lf 9003056034351061729318) (lf 4764917767)) (node (lf 1035923583015338118) (lf 981870486713958428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893197967) (lf 9298122895628379537484) (lf 13893197967) (lf 13893197967)) (node (lf 1135039063399416012) (lf 972888576562495562) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9731956871) (lf 3162451) (lf 8707908139066776682552) (lf 9731956871)) (node (lf 32439284424723) (lf 14630469672) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441649815) (lf 1099000913752653832) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867093) (lf 8560036922513145774088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237139) (lf 3441021) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957843482) (lf 1117004865827602476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 1004421474092253204) (lf 1827023) (lf 1827023)) (node (lf 9445854497302006923448) (lf 7231889365801174908940) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319069) (lf 702640709391581200) (lf 1319069) (lf 1319069)) (node (lf 12027664488512300269574) (lf 105565599039546) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 1062947375842844722) (lf 15503777959) (lf 15503777959)) (node (lf 9445859000902036996286) (lf 7305739396888977145876) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1188972292462395396) (lf 3162419) (lf 9003074050948594499626) (lf 1188972292462395396)) (node (lf 58827831894059) (lf 7896125283639350624284) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429406412) (lf 1135030259721961556) (lf 131956429406412) (lf 131956429406412)) (node (lf 16040714415) (lf 1062964973599031378) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971768328) (lf 3391835) (lf 9002983993249698086980) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 136347495596072) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054346977364) (lf 882782499154460684) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 138555110105316) (lf 8560117987306438590472) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12416458901) (lf 85766403620892) (lf 12416458901) (lf 12416458901)) (node (lf 12886425756) (lf 7896125293534955274286) (lf 12886425756) (lf 12886425756)) (node (lf 942187) (lf 882796792805621798) (lf 942187) (lf 942187)) (node (lf 16846119099) (lf 8707691942095406694412) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 79170474704912) (lf 1319055) (lf 1319055)) (node (lf 50032947060747) (lf 9150503900445091135552) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803301) (lf 1004421476508172344) (lf 136905372803301) (lf 136905372803301)) (node (lf 17249018081) (lf 8707754996888236507156) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 90117) (lf 9482761497348356702400) (lf 9002920916466635718676) (lf 90117)) (node (lf 1564827) (lf 864770297587728400) (lf 1564827) (lf 1564827)) (node (lf 99739700883462732043010058) (lf 119860458373196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880550) (lf 1098983324787834936) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1138699) (lf 3359031) (lf 8707691962986127622194) (lf 1138699)) (node (lf 129205167055019) (lf 95660598984744) (lf 129205167055019) (lf 129205167055019)) (node (lf 131956429389968) (lf 9298276037806919712880) (lf 131956429389968) (lf 131956429389968)) (node (lf 13577380161132323242088) (lf 1044953867785855064) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 88520417976457) (lf 3440993) (lf 8707773038774536716358) (lf 88520417976457)) (node (lf 11363716797751741530132) (lf 1117015860944044072) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272279) (lf 909832137485139980) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 7969876220142187741192) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 1597480) (lf 12416458889) (lf 12416458889)) (node (lf 16913006748) (lf 102260219002932) (lf 16913006748) (lf 16913006748)) (node (lf 1990885) (lf 1004418176765280294) (lf 1990885) (lf 1990885)) (node (lf 14020102025499227619436) (lf 8560172032700990390284) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1597579) (lf 3326217) (lf 7748434242956652068902) (lf 1597579)) (node (lf 1319057) (lf 117657408552976) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 16643981396) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 1044942872669577284) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3473729) (lf 7969939293626715226162) (lf 1155085)) (node (lf 11142328850567594852390) (lf 100059182432296) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 860285394489851912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974509) (lf 6272523563778688778248) (lf 1974509) (lf 1974509))) (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 8707836095766389784658) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 5637570604) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 1098955282677751820) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528306077785) (lf 9002983960264349253640) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 123156241842220) (lf 10537361547) (lf 10537361547)) (node (lf 1581217) (lf 16912449588) (lf 1581217) (lf 1581217)) (node (lf 7852630117) (lf 882798991828877354) (lf 7852630117) (lf 7852630117)) (node (lf 2105597) (lf 9002983962463372509196) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 9002893904764476096550) (lf 13221568645)) (node (lf 30239724216359) (lf 85765396955164) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480269) (lf 927853679062138956) (lf 15906480269) (lf 15906480269)) (node (lf 110016824881924623630630956) (lf 1044943972181205062) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7526974222789667537028) (lf 3162443) (lf 8707755016679445807160) (lf 7526974222789667537028)) (node (lf 16174817425) (lf 12482723880) (lf 16174817425) (lf 16174817425)) (node (lf 12544308436063486509076) (lf 972852292678778888) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443662515) (lf 7453151213295266594824) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156114) (lf 3277175) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 66524279119913) (lf 13690830892) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266031079580) (lf 891794094777950228) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 136905641238745) (lf 6272640659568023879692) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1279039888305586188) (lf 12886237248) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11953940565910645915652) (lf 1080987063388209204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 882803388063408178) (lf 7047274567) (lf 7047274567)) (node (lf 2105583) (lf 9002776801278559600660) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 7969822195638356869162) (lf 13355786375)) (node (lf 7046766631) (lf 8265006121918684200988) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 1008919572671791182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 1062960575552520266) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3391829) (lf 8707755023276515573828) (lf 11745222791)) (node (lf 102816619585683) (lf 112155823800360) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 747674510333100044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434676557187077582389300) (lf 9002776794681489833992) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 16845856939) (lf 138546787287084) (lf 16845856939) (lf 16845856939)) (node (lf 1585337444088922144) (lf 1062930883168165908) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8389615675) (lf 6789203536828359393292) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 8264843985735028801552) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 112163071557696) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500754985) (lf 1099000916571226162) (lf 66527500754985) (lf 66527500754985)) (node (lf 8658034801) (lf 8707691946493453205524) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 9002956945263654748180) (lf 155659)) (node (lf 1826967) (lf 79170474770448) (lf 1826967) (lf 1826967)) (node (lf 120410416455883) (lf 138552156323916) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255283307) (lf 891820484734795844) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885902347) (lf 3522871) (lf 7748515314347014651954) (lf 2885902347)) (node (lf 1053944579064422562) (lf 105557411594280) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834460741651) (lf 122608834625599) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200723048) (lf 1099000919121363032) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10805715085) (lf 3539297) (lf 8707836089169320017990) (lf 10805715085)) (node (lf 65424633258007) (lf 1135043453861691432) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 1004418175020449804) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 7453376393276635529224) (lf 16712130775) (lf 16712130775))) (node (node (lf 828750302433935496) (lf 95662008287276) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516143) (lf 918839882200645684) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1044926379995160614) (lf 1990887) (lf 1990887)) (node (lf 1711436586065756268) (lf 7748524300655548481548) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 872488965) (lf 3326221) (lf 7231952430489609371686) (lf 872488965)) (node (lf 15101075617) (lf 136349106503696) (lf 15101075617) (lf 15101075617)) (node (lf 15906480331) (lf 131955757547606) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 1062972120760156228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143965709) (lf 3178821) (lf 9003056040948131495986) (lf 42333143965709)) (node (lf 11745452175) (lf 112155286732840) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 882810539452432392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105585) (lf 7453115184498247565320) (lf 2105585) (lf 2105585))) (node (node (lf 14161191059) (lf 3375473) (lf 8707908156658962727000) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 837769590141796396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386011) (lf 1004393986301149204) (lf 16980386011) (lf 16980386011)) (node (lf 113643749955258445950943288) (lf 6124985642184786214924) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111123) (lf 1597492) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 113255335444532) (lf 565315) (lf 565315)) (node (lf 958565) (lf 945860936517435434) (lf 958565) (lf 958565)) (node (lf 2072813) (lf 6567788569145960087572) (lf 2072813) (lf 2072813)))) (node (node (node (lf 882786900221427845) (lf 3408159) (lf 7748542329347709157414) (lf 882786900221427845)) (node (lf 10847144912193109426215) (lf 1008892084880736284) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15906480269) (lf 963882476215369804) (lf 15906480269) (lf 15906480269)) (node (lf 110016824881924623227781164) (lf 1062972120894373958) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 918820095555379332) (lf 3293515) (lf 8707773031077955321912) (lf 918820095555379332)) (node (lf 131954281660560) (lf 105558753935400) (lf 131954281660560) (lf 131954281660560)) (node (lf 47834326425623) (lf 1044957718224109576) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 8707529810309797806088) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 3506553) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 14630469676) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 909832138022010900) (lf 794719) (lf 794719)) (node (lf 141303956185273) (lf 7305658327697637818380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361549) (lf 1335380) (lf 10537361549) (lf 10537361549)) (node (lf 112163408068740) (lf 105565330604086) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577798375) (lf 891817741525762098) (lf 16577798375) (lf 16577798375)) (node (lf 2056431) (lf 7453286327881157722132) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 7748515309948968140842) (lf 13355901063)) (node (lf 3825541129) (lf 117658213859356) (lf 3825541129) (lf 3825541129)) (node (lf 16175079631) (lf 981902372551442516) (lf 16175079631) (lf 16175079631)) (node (lf 16175194343) (lf 1098989367538212938) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3424599) (lf 9002920942854914785348) (lf 1187857)) (node (lf 1089971177395601554) (lf 1117004865827602472) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 1004396184787566604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 7748434226463977652232) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659209) (lf 3506559) (lf 10134659209) (lf 10134659209)) (node (lf 138001260109979) (lf 1117012562409111596) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843361) (lf 1098983322371915796) (lf 1843361) (lf 1843361)) (node (lf 16980599019) (lf 9002812825677532119052) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 819734300642836496) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 119859653066816) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044900) (lf 1004410481391730744) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8657969217) (lf 7969876226739257507860) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 8707908119275567382548) (lf 1138821)) (node (lf 4362346525) (lf 1134986279256490000) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 123159127523406) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266891) (lf 1004413780731969604) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476770955) (lf 3391803) (lf 9002893911361545863218) (lf 11476770955)) (node (lf 3020251149) (lf 5637505064) (lf 3020251149) (lf 3020251149)) (node (lf 50033618214931) (lf 860268901815189512) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194349) (lf 1099005865245966440) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 3309923) (lf 9003074066341757288518) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 11677319212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696389844703002650) (lf 1044912086343737356) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577781975) (lf 7969903241739952013320) (lf 16577781975) (lf 16577781975))) (node (node (lf 972878685320429704) (lf 102265520603180) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1564847) (lf 13690830900) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1062972118746890278) (lf 1990851) (lf 1990851)) (node (lf 16980599029) (lf 7969903243938975268876) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1409392645) (lf 3490065) (lf 8560118003799113007142) (lf 1409392645)) (node (lf 3557138473) (lf 8265060158517142978576) (lf 3557138473) (lf 3557138473)) (node (lf 15906480331) (lf 131956025983066) (lf 15906480331) (lf 15906480331)) (node (lf 62129722712109) (lf 909835989198389318) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 81000833945388945089052676) (lf 3293509) (lf 7748515317645549535288) (lf 81000833945388945089052676)) (node (lf 16040452239) (lf 123151745187880) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158341) (lf 891787499385962504) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896979) (lf 8707493781512778776584) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 963870381587218476) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980336797) (lf 860285395295158292) (lf 16980336797) (lf 16980336797)) (node (lf 136905775554777) (lf 7231790286609372577804) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043618171440365453450) (lf 837769597188259894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 1135020364117164084) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1044957720505810986) (lf 15638241477) (lf 15638241477)) (node (lf 1007735) (lf 7969741118750436147220) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 8560262118987189125158) (lf 2617319431)) (node (lf 127005875364007) (lf 10469408796) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 1135019264605585484) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167116) (lf 1099000917913403462) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301723143) (lf 3457359) (lf 8560262128882793775160) (lf 5301723143)) (node (lf 32439284441139) (lf 13825065000) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415315) (lf 1098953083654234120) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306159701) (lf 7231871349203642138632) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691175955) (lf 3375485) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 16912449580) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 945837291984273428) (lf 1843423) (lf 1843423)) (node (lf 9445854497302812360888) (lf 8707610877302113878028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805813397) (lf 1117005968225271886) (lf 10805813397) (lf 10805813397)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1044940128856637490) (lf 16040911015) (lf 16040911015)) (node (lf 2023647) (lf 8707664924895688933396) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9740061023700435124228) (lf 3408175) (lf 8707836073776157229098) (lf 9740061023700435124228)) (node (lf 1400875) (lf 136349911810076) (lf 1400875) (lf 1400875)) (node (lf 15101173905) (lf 1008926169741606996) (lf 15101173905) (lf 15101173905)) (node (lf 16040943791) (lf 1044950575089516626) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224988445433233416) (lf 3277145) (lf 9002956971651933814852) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 1117005965339246632) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 828739303625916428) (lf 66526963769431) (lf 66526963769431)) (node (lf 138555110105330) (lf 7453313342881852227592) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14563860617) (lf 10939924496) (lf 14563860617) (lf 14563860617)) (node (lf 16980123835) (lf 11677630510) (lf 16980123835) (lf 16980123835)) (node (lf 942181) (lf 1004400584578973734) (lf 942181) (lf 942181)) (node (lf 16846315707) (lf 7748461250260765179916) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572614215221262) (lf 1116971880478474256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 138551351017536) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044840) (lf 1004418177973239864) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 17249050849) (lf 7453376399873705295892) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 7453250308979743342630) (lf 1204359)) (node (lf 6510092321) (lf 8265006115321614434320) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 14362001492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 972885284470063172) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3350935) (lf 7748542335944778924082) (lf 11476885643)) (node (lf 1351139264859291660) (lf 131948911886376) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 102157552558725185994768402) (lf 747672311309844488) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177961) (lf 1099008059235991647) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570207763) (lf 3260777) (lf 9002983996548232970314) (lf 5570207763)) (node (lf 101717107859607) (lf 105557411659820) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569883) (lf 1062954524816015372) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 8560235080896750436360) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 1597484) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 14630469684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 860285396771553322) (lf 7315726437) (lf 7315726437)) (node (lf 17249050869) (lf 8560235083095773691916) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 7453367402570055188518) (lf 4630683653)) (node (lf 1315106069726691332) (lf 1134986279256752144) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 15906480325) (lf 138553498501216) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 1004418178912763974) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093899) (lf 3227975) (lf 9002893914660080746552) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 918834384642424872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1004413776705437704) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718199347) (lf 6567707497755597504520) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801122323) (lf 3277173) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524816023607) (lf 918839882200645676) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980222109) (lf 1004403881905946644) (lf 16980222109) (lf 16980222109)) (node (lf 136905775325369) (lf 7969660049559096819724) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10477894764999764770828) (lf 927843788759089210) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613893) (lf 138546787287092) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 1098983323848310826) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 909407) (lf 6567806583544469602324) (lf 909407) (lf 909407)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 9003074048749571244070) (lf 4765048839)) (node (lf 1035927981061849222) (lf 1080949679992504348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 8265123241897275113548) (lf 16040714439) (lf 16040714439)) (node (lf 1135037413930598604) (lf 1004421477716131914) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745239183) (lf 3195219) (lf 9003056044246666379320) (lf 11745239183)) (node (lf 63225878470707) (lf 15033172008) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 860268902083624972) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867061) (lf 8707610875103090622472) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 12550824107) (lf 1135019264605519916) (lf 12550824107) (lf 12550824107)) (node (lf 1843297) (lf 1044916484390248468) (lf 1843297) (lf 1843297)) (node (lf 9445854496202495295672) (lf 7305676342096147333132) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537312397) (lf 702640710196887568) (lf 10537312397) (lf 10537312397)) (node (lf 12027736546106338197510) (lf 12482936890) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 1062972119552196658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067577) (lf 7453313349478921994260) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1188972292932182022) (lf 3277107) (lf 7231952437086679138354) (lf 1188972292932182022)) (node (lf 10994736874783114616842) (lf 8043708243428550230044) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 123159128408208) (lf 9298167937122211463254) (lf 123159128408208) (lf 123159128408208)) (node (lf 8855513644349823500462) (lf 1062964968028889170) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79724190736521) (lf 3539291) (lf 8707908145663846449220) (lf 79724190736521)) (node (lf 3825639445) (lf 138546787287080) (lf 3825639445) (lf 3825639445)) (node (lf 1549304248486510676) (lf 1004410478438940684) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2023543) (lf 8707691939896383438856) (lf 2023543) (lf 2023543))) (node (node (lf 14563942549) (lf 10940022812) (lf 14563942549) (lf 14563942549)) (node (lf 16913006778) (lf 837769590141796404) (lf 16913006778) (lf 16913006778)) (node (lf 942147) (lf 1004410480183771174) (lf 942147) (lf 942147)) (node (lf 9298289549712696230074) (lf 9002839847275296391180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564833) (lf 963849490866208784) (lf 1564833) (lf 1564833)) (node (lf 58829979639883) (lf 963875879145603136) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465828) (lf 1044940129259290680) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 17249018049) (lf 9002902902068126203924) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 7969939277134040809492) (lf 155653)) (node (lf 1826971) (lf 9664102416) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 123158993305676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880548) (lf 1098979471933562936) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1812045835) (lf 3424567) (lf 9002839868166017318962) (lf 1812045835)) (node (lf 129204361715851) (lf 3490021416) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 122605479125012) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 1044957723592818776) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940489) (lf 3473761) (lf 9002920943954426413126) (lf 9731940489)) (node (lf 1499191) (lf 1135030259721961512) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 909804096918732812) (lf 16711885015) (lf 16711885015)) (node (lf 113038991888536552793096246) (lf 8560172030501967134728) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14563942537) (lf 119857706909736) (lf 14563942537) (lf 14563942537)) (node (lf 532543) (lf 1080966172666970164) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 972868785353195558) (lf 1876163) (lf 1876163)) (node (lf 14020102025499227619436) (lf 8707745985290935238668) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1335443) (lf 3178765) (lf 8560090982201348735014) (lf 1335443)) (node (lf 1581217) (lf 119856431841296) (lf 1581217) (lf 1581217)) (node (lf 59928551661581) (lf 16912449620) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 1044957722250641476) (lf 16846250187) (lf 16846250187))) (node (node (lf 42332338626571) (lf 3506497) (lf 8560235103986494619698) (lf 42332338626571)) (node (lf 11142328850567594852366) (lf 102258474123304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 1004400582565707784) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17248952553) (lf 6789032397843495747592) (lf 17248952553) (lf 17248952553))) (node (node (lf 10134659219) (lf 3309933) (lf 9002984000946279481426) (lf 10134659219)) (node (lf 135801968418967) (lf 119852807651372) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407790235) (lf 1099000914021089292) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077753) (lf 8707908112678497615880) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 136350381572140) (lf 12550643867) (lf 12550643867)) (node (lf 2105537) (lf 112155823800372) (lf 2105537) (lf 2105537)) (node (lf 7315693637) (lf 1004410480452206634) (lf 7315693637) (lf 7315693637)) (node (lf 16980549869) (lf 8707908114877520871436) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 7748524314949199642662) (lf 10000375941)) (node (lf 56628540153895) (lf 10469310492) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906480325) (lf 7896134317226884448332) (lf 15906480325) (lf 15906480325)) (node (lf 110016382146554406048989228) (lf 1044957722384859206) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918813498284261508) (lf 3195211) (lf 9002902921859335503928) (lf 918813498284261508)) (node (lf 12886327440) (lf 1008908577555300392) (lf 12886327440) (lf 12886327440)) (node (lf 1761367) (lf 1004421473286946824) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 7748299118475156291592) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645083369476) (lf 3375481) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 13825065004) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553096503452) (lf 891817739512496148) (lf 138553096503452) (lf 138553096503452)) (node (lf 136905641238713) (lf 6567788564747913576460) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86322065875085) (lf 927847087293972544) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943859833552900) (lf 1135030259721961524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 882810542271004722) (lf 7047274535) (lf 7047274535)) (node (lf 2105567) (lf 6789203541226405904404) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 8560118005998136262698) (lf 11208351879)) (node (lf 31338833174537) (lf 112160655638556) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101190349) (lf 8043744299713359953998) (lf 15101190349) (lf 15101190349)) (node (lf 7449960495) (lf 1062960569982378058) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892706439) (lf 3490133) (lf 7748542345840383574084) (lf 13892706439)) (node (lf 133603213631667) (lf 963882476215304232) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 1004393985764278284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434528969722038816768052) (lf 6789203534629336137736) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 3408255) (lf 12282159239) (lf 12282159239)) (node (lf 16845856923) (lf 1008923970718318636) (lf 16845856923) (lf 16845856923)) (node (lf 12987084341976450662432) (lf 1062954525352886292) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8255332443) (lf 7231925394598193938444) (lf 8255332443) (lf 8255332443))) (node (node (lf 270351) (lf 9150287701274697891856) (lf 270351) (lf 270351)) (node (lf 127008023044231) (lf 113262583201856) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642341) (lf 882806686598291512) (lf 66528037642341) (lf 66528037642341)) (node (lf 8658034785) (lf 9002839851673342902292) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 8560262109091584475156) (lf 548883)) (node (lf 1826959) (lf 981863889644191760) (lf 1826959) (lf 1826959)) (node (lf 120410282221707) (lf 13825114190) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 1004411581708681284) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3211577) (lf 7969876243231931924530) (lf 5033517067)) (node (lf 1053937981793255562) (lf 360488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026200147) (lf 860264503768612872) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657395039200706664) (lf 1062977068226936936) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187981) (lf 3162467) (lf 9002983994349209714758) (lf 1187981)) (node (lf 93696104730989123407855654) (lf 95661001654316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626072694859) (lf 972882532268441612) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130743) (lf 8707754990291166740488) (lf 16712130743) (lf 16712130743))) (node (node (lf 972865490509791368) (lf 10939170860) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581247) (lf 1008911876090232884) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1044957720237375526) (lf 1892515) (lf 1892515)) (node (lf 1711438235534524524) (lf 8560181039900245147660) (lf 1711438235534524524) (lf 1711438235534524524)))) (node (node (node (lf 1409359877) (lf 3375377) (lf 7305739406784581795878) (lf 1409359877)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 13758980237) (lf 136353804124246) (lf 13758980237) (lf 13758980237)) (node (lf 1941613) (lf 1098986074036666436) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 3195205) (lf 9003074055346641010738) (lf 42334217707533)) (node (lf 16040452267) (lf 5637570600) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369477) (lf 882780300131205128) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990771) (lf 7748263089678137262088) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 3408241) (lf 9003056061838852423768) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 864791188308672556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101288605) (lf 860280997248581652) (lf 15101288605) (lf 15101288605)) (node (lf 113643749955258445950812216) (lf 6272559594774731063308) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627467) (lf 113260637044788) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 981897974504865844) (lf 581699) (lf 581699)) (node (lf 827461) (lf 972870984376451114) (lf 827461) (lf 827461)) (node (lf 1056891) (lf 6789149498030877360148) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3440927) (lf 8707773021182350671910) (lf 1105927)) (node (lf 10847144907794660253702) (lf 1116978477548240924) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1695823) (lf 981896874993287244) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 1098987168514752575) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 3342667) (lf 7969939296925250109496) (lf 1171471)) (node (lf 131954281660560) (lf 1008911876090232872) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151126) (lf 1062954524547579912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 9002677715489687502856) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 3539321) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 15033172012) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 909808494965243924) (lf 778331) (lf 778331)) (node (lf 141303956054201) (lf 7453232280287582666764) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537361549) (lf 16107462768) (lf 10537361549) (lf 10537361549)) (node (lf 1026932878448541828) (lf 112162400469046) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257863) (lf 1004411580500721714) (lf 15638257863) (lf 15638257863)) (node (lf 2056415) (lf 7748434233061047418900) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 8707746001783609655338) (lf 13356032135)) (node (lf 7046897705) (lf 119857237147676) (lf 7046897705) (lf 7046897705)) (node (lf 15101190289) (lf 1008923970718318676) (lf 15101190289) (lf 15101190289)) (node (lf 16175194319) (lf 1099000918181838922) (lf 16175194319) (lf 16175194319))) (node (node (lf 9346855575561) (lf 3539287) (lf 7969939303522319876164) (lf 9346855575561)) (node (lf 1089973376418857106) (lf 1135019264605519912) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777753) (lf 860285394758287372) (lf 1777753) (lf 1777753)) (node (lf 139104933028069) (lf 9002812823478508863496) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416376981) (lf 3539327) (lf 12416376981) (lf 12416376981)) (node (lf 138001260044443) (lf 819750793317351470) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821409) (lf 1099000914557960212) (lf 17248821409) (lf 17248821409)) (node (lf 16980599003) (lf 7231952416195958210572) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 9664004112) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 123158187999296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 891813887665029176) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 8657838145) (lf 8560172037099036901396) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 9003056024455457079316) (lf 1204357)) (node (lf 6509830173) (lf 105562780467216) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 131955220676686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255266859) (lf 945863686705791044) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624254603) (lf 3440955) (lf 7453376416366379712562) (lf 13624254603)) (node (lf 7315234859) (lf 117653515894824) (lf 7315234859) (lf 7315234859)) (node (lf 63227757748243) (lf 666607518017028104) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194345) (lf 1099005860212703327) (lf 16175194345) (lf 16175194345))) (node (node (lf 1543675923) (lf 3342691) (lf 8560235117180634153034) (lf 1543675923)) (node (lf 101717107957927) (lf 963865983540641836) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696389844702937114) (lf 1044940126306500620) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577781943) (lf 8560199052099731406856) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878685320413320) (lf 105564055535660) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581121) (lf 13825065012) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1098983323579875366) (lf 1990819) (lf 1990819)) (node (lf 16980599021) (lf 8560199054298754662412) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 106501) (lf 3522833) (lf 8707691956389057855526) (lf 106501)) (node (lf 6778429485) (lf 9150503874056812068880) (lf 6778429485) (lf 6778429485)) (node (lf 13758980237) (lf 136354072559706) (lf 13758980237) (lf 13758980237)) (node (lf 68726792478765) (lf 909835982755938374) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 7969876246530466807864) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 131948911951912) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 1004411577682149384) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 9002641686692668473352) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161436819) (lf 3506545) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 1116992771199516716) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980385997) (lf 801722103908155412) (lf 16980385997) (lf 16980385997)) (node (lf 136905775554745) (lf 7305577262904345001996) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 927841589735833654) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 117653516222516) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1062954526829281322) (lf 16443613413) (lf 16443613413)) (node (lf 1007727) (lf 8560036929110215540756) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 9002983976757023670310) (lf 4764803079)) (node (lf 819750800901554310) (lf 927827290380206108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 8043744298613848326220) (lf 13893198023) (lf 13893198023)) (node (lf 1135039063399416036) (lf 945866978798223434) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301985295) (lf 3490127) (lf 8707836081472738623544) (lf 5301985295)) (node (lf 63225610018867) (lf 688168) (lf 63225610018867) (lf 63225610018867)) (node (lf 119311441748119) (lf 1098983321566609416) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306159669) (lf 7748380183268449107976) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5838659603) (lf 3391869) (lf 5838659603) (lf 5838659603)) (node (lf 32439015923739) (lf 112155823800364) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 1004418175557320724) (lf 1827035) (lf 1827035)) (node (lf 9445854497302812229816) (lf 9002758782482003574796) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805813389) (lf 1135020366734786638) (lf 10805813389) (lf 10805813389)) (node (lf 56630687948871) (lf 138550679928886) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 1044957721042681906) (lf 16577781959) (lf 16577781959)) (node (lf 2023615) (lf 9002812830075578630164) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1188959098322862084) (lf 3457327) (lf 8707908131370195288106) (lf 1188959098322862084)) (node (lf 32438747504683) (lf 138548935098396) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174915729) (lf 1117012562409111636) (lf 16174915729) (lf 16174915729)) (node (lf 16040911055) (lf 1044950569250971730) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784716) (lf 3293529) (lf 8560262135479863541828) (lf 1224996691971784716)) (node (lf 3557187605) (lf 123151745450024) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769429) (lf 1004403881369075724) (lf 66526963769429) (lf 66526963769429)) (node (lf 136355885498596) (lf 7748461248061741924360) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14564139159) (lf 927831143100301328) (lf 14564139159) (lf 14564139159)) (node (lf 16980074653) (lf 117659421818926) (lf 16980074653) (lf 16980074653)) (node (lf 876647) (lf 860288695038050342) (lf 876647) (lf 876647)) (node (lf 16846250203) (lf 7969822179145682452492) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 79168327221264) (lf 1319067) (lf 1319067)) (node (lf 58829174317131) (lf 918839882737614912) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860028456) (lf 972882535221231672) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 17249050817) (lf 7969885233938512265236) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 8707628905994274553894) (lf 1335431)) (node (lf 1319069) (lf 112159850332176) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 14630469716) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 972885278027612228) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3375425) (lf 7969903264829696196658) (lf 13624369291)) (node (lf 1433647) (lf 136347495268392) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 1004393985495842824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177961) (lf 1099008066416705644) (lf 16175177961) (lf 16175177961))) (node (node (lf 5570224147) (lf 3309929) (lf 8707908148962381332554) (lf 5570224147)) (node (lf 135802102669479) (lf 426028) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846119115) (lf 1062926485121916940) (lf 16846119115) (lf 16846119115)) (node (lf 66528440295513) (lf 9002956938666584981512) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959644179) (lf 113260637044780) (lf 3959644179) (lf 3959644179)) (node (lf 1441222253865320480) (lf 15033172020) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852597349) (lf 1004400584847409194) (lf 7852597349) (lf 7852597349)) (node (lf 17249050869) (lf 9002956940865608237068) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 565253) (lf 3293461) (lf 7748515307749944885286) (lf 565253)) (node (lf 1315106070263562244) (lf 8043744265628499492880) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 13758931085) (lf 136355548954736) (lf 13758931085) (lf 13758931085)) (node (lf 62129722466349) (lf 972886377539240006) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321394720901) (lf 3260743) (lf 7748524324844804292664) (lf 86321394720901)) (node (lf 12953444497) (lf 100061195714600) (lf 12953444497) (lf 12953444497)) (node (lf 64327403610133) (lf 945860934235734024) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 6789068426640514777096) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 3309941) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 105558753935404) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553499271372) (lf 882810540257738772) (lf 138553499271372) (lf 138553499271372)) (node (lf 141303956283625) (lf 8559955859918876213260) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1279039888305635348) (lf 963872585778118714) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11953940565911115702338) (lf 1008926169741606964) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892455) (lf 1099000916034355242) (lf 1892455) (lf 1892455)) (node (lf 115457138689183988937637950) (lf 6789167512429386874900) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 7231925411090868355114) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 1134992876326256668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165199) (lf 9150593979034708475980) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399366860) (lf 1044946177043005514) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13892722831) (lf 3227987) (lf 9003074058645175894072) (lf 13892722831)) (node (lf 11289668611578937106450) (lf 16107044904) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 118211661586583) (lf 666609717040283660) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305913909) (lf 9002758780282980319240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1499287) (lf 3506557) (lf 1499287) (lf 1499287)) (node (lf 12550824091) (lf 963883575726948396) (lf 12550824091) (lf 12550824091)) (node (lf 1585337444088922200) (lf 1044940126843371540) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 2056315) (lf 7969759128750899150860) (lf 2056315) (lf 2056315))) (node (node (lf 10537312397) (lf 7084252365015470014480) (lf 10537312397) (lf 10537312397)) (node (lf 12027736550504384708614) (lf 123157785346106) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1098976173398417458) (lf 1908841) (lf 1908841)) (node (lf 8658067569) (lf 7748461254658811691028) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1188972292932182020) (lf 3309875) (lf 7453313365971596410930) (lf 1188972292932182020)) (node (lf 10994736881380184383498) (lf 963856087936303132) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 131955221430416) (lf 8855446081551400173658) (lf 131955221430416) (lf 131955221430416)) (node (lf 1974385) (lf 1062972121699680338) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 3318163) (lf 9003056050843736145988) (lf 9731956877)) (node (lf 7852204085) (lf 1008923970718318632) (lf 7852204085) (lf 7852204085)) (node (lf 1549304248956297302) (lf 891817738975625228) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8121147507) (lf 9002839845076273135624) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416360585) (lf 10939105320) (lf 12416360585) (lf 12416360585)) (node (lf 138551351525532) (lf 12214255668) (lf 138551351525532) (lf 138551351525532)) (node (lf 13060808272824844976194) (lf 1004411579695415334) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2072701) (lf 7305793435686459179020) (lf 2072701) (lf 2072701))) (node (node (lf 1826977) (lf 1116971880478507024) (lf 1826977) (lf 1826977)) (node (lf 50033081278475) (lf 113263388508236) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621465828) (lf 1044957721445335096) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 17248952545) (lf 7969903248337021779988) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 8560235087493820203028) (lf 90119)) (node (lf 1237135) (lf 918813493921480720) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 131955086458956) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 1099000916973879352) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3473719) (lf 7305793456577180106802) (lf 2885787659)) (node (lf 129205167022219) (lf 100059182366760) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618231379) (lf 122606687084582) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657386792662171752) (lf 1062968266563772504) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731940489) (lf 3490145) (lf 9002956972751445442630) (lf 9731940489)) (node (lf 31339772796967) (lf 1117024657037197352) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950553) (lf 945860934504169484) (lf 16711950553) (lf 16711950553)) (node (lf 16712130803) (lf 8707745983091911983112) (lf 16712130803) (lf 16712130803))) (node (node (lf 14564139169) (lf 123156241842216) (lf 14564139169) (lf 14564139169)) (node (lf 516155) (lf 1135009369000722484) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 1004421475300212774) (lf 1876131) (lf 1876131)) (node (lf 1711438235534573684) (lf 9002893890470824935436) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 8707664934791293583398) (lf 7158066364012550996100)) (node (lf 1843361) (lf 123154966773776) (lf 1843361) (lf 1843361)) (node (lf 13758980293) (lf 119861129461846) (lf 13758980293) (lf 13758980293)) (node (lf 16846250155) (lf 1062957277017636932) (lf 16846250155) (lf 16846250155))) (node (node (lf 42332338626565) (lf 3522881) (lf 9002956961756329164850) (lf 42332338626565)) (node (lf 11142328850567594819598) (lf 105557411659816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 860288693024784392) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952553) (lf 7231754255613330292744) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403094675) (lf 3342701) (lf 9003056058540317540434) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 123151745187884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 860278798225293332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528305946681) (lf 9003056017858387312648) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 11678277678) (lf 14698127515) (lf 14698127515)) (node (lf 12953526433) (lf 1008918473160097844) (lf 12953526433) (lf 12953526433)) (node (lf 893029) (lf 891817740988891178) (lf 893029) (lf 893029)) (node (lf 16980549869) (lf 9003056020057410568204) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 7969885243834116915238) (lf 13221601413)) (node (lf 30239724199943) (lf 918820090991149084) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758931085) (lf 8043708269816829296716) (lf 13758931085) (lf 13758931085)) (node (lf 110016824881924623630434348) (lf 1062958376529264710) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 918820095555379338) (lf 3244363) (lf 7969903268128231079992) (lf 918820095555379338)) (node (lf 16107700398) (lf 12885426216) (lf 16107700398) (lf 16107700398)) (node (lf 48934106587207) (lf 1044940126038065160) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880243) (lf 7969660047360073564168) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371454885892) (lf 3424633) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511308769138242388008) (lf 688172) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 138553499156636) (lf 891794096455729172) (lf 138553499156636) (lf 138553499156636)) (node (lf 136905641107641) (lf 6789149493632830849036) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361557) (lf 1008911880586788928) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311429) (lf 1135039055815114804) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 882803389875388466) (lf 6912794663) (lf 6912794663)) (node (lf 2105535) (lf 7231925398996240449556) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 8707691958588081111082) (lf 13355835527)) (node (lf 57728185999399) (lf 113260167282716) (lf 57728185999399) (lf 57728185999399)) (node (lf 16174932173) (lf 8265123242996786741326) (lf 16174932173) (lf 16174932173)) (node (lf 7449731119) (lf 1062972121162809418) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3359063) (lf 7969903274725300846660) (lf 13892968591)) (node (lf 837769598262853778) (lf 1008918473160097832) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571222) (lf 860280996711710732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434676543674628493180980) (lf 7231925392399170682888) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 3441023) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 1080981565829988396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843417) (lf 1062930883168428052) (lf 1843417) (lf 1843417)) (node (lf 8255135803) (lf 8560090967907697573900) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 79167790317584) (lf 778273) (lf 778273)) (node (lf 1035945575865442498) (lf 12885590080) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500738601) (lf 882810542673657912) (lf 66527500738601) (lf 66527500738601)) (node (lf 8658034753) (lf 7453367392674450538516) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260675) (lf 8707836061681529323540) (lf 9518817189505810874372)) (node (lf 8191210140627507527822) (lf 1008885487811067920) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 117661569302606) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 909834889686761540) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3277113) (lf 8560172053591711318066) (lf 9597722763)) (node (lf 1053944578863022218) (lf 112155286667304) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033483997203) (lf 630578720997998600) (lf 50033483997203) (lf 50033483997203)) (node (lf 132507192107241) (lf 1062977062656868447) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187977) (lf 3195235) (lf 8707908146763358076998) (lf 1187977)) (node (lf 93696104730989123407855638) (lf 819750793317302316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 972854491702034444) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880279) (lf 9002902895471056437256) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878685320429716) (lf 4496719916) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1564859) (lf 1080969471201902644) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1062954526560845862) (lf 1990891) (lf 1990891)) (node (lf 139105067245805) (lf 8707754992490189996044) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 73733) (lf 3408145) (lf 7453313359374526644262) (lf 73733)) (node (lf 1400995) (lf 918813494458548240) (lf 1400995) (lf 1400995)) (node (lf 13758980293) (lf 138552827412566) (lf 13758980293) (lf 13758980293)) (node (lf 68727060930667) (lf 1098986069003329604) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42334217805837) (lf 3227973) (lf 7305793459875714990136) (lf 42334217805837)) (node (lf 11745419407) (lf 117653515960360) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610195) (lf 1004410478170505224) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679251) (lf 7969624018563054534664) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 3441009) (lf 9003074076237361938520) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 12214255660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980336845) (lf 1004396185324437524) (lf 16980336845) (lf 16980336845)) (node (lf 113643749955258445145505848) (lf 6567707499954620760076) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111115) (lf 123156241842228) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 1080977167783411764) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1004421475568648234) (lf 15906709733) (lf 15906709733)) (node (lf 1056879) (lf 7231871355800711905300) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1006706695) (lf 3473695) (lf 8560235097389424853030) (lf 1006706695)) (node (lf 10847144912192706764806) (lf 10469343260) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 43435743043599) (lf 1008918473160163404) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091597) (lf 1098987173548294214) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154255887) (lf 3359055) (lf 8560235107285029503032) (lf 3154255887)) (node (lf 16107700368) (lf 1080969471201902632) (lf 16107700368) (lf 16107700368)) (node (lf 103367511432038939215052822) (lf 1062924286098661384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 6272640657369000624136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771907383428) (lf 3187075) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 16107044908) (lf 16711688377) (lf 16711688377)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 136904835801273) (lf 7969741114352389636108) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1286299) (lf 981897979403911246) (lf 1286299) (lf 1286299)) (node (lf 125357547602052) (lf 12214501430) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 1004418177570586674) (lf 15638257831) (lf 15638257831)) (node (lf 2056383) (lf 7969795161945964691476) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7305658333200028598407) (lf 3522861) (lf 8707755008982864412714) (lf 7305658333200028598407)) (node (lf 7046766601) (lf 123155772080156) (lf 7046766601) (lf 7046766601)) (node (lf 16174932113) (lf 1080981565829988436) (lf 16174932113) (lf 16174932113)) (node (lf 16175194287) (lf 972892974609006674) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143082815497) (lf 3178841) (lf 8560235113882099269700) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 113255335444520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348821) (lf 1004400582834143244) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982863588) (lf 7231952413996934955016) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14563860629) (lf 89619861667856) (lf 14563860629) (lf 14563860629)) (node (lf 9224227823600260169882) (lf 11677368366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 860280998456541222) (lf 843877) (lf 843877)) (node (lf 16980598971) (lf 7305739392490930634764) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 918813493921382416) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 131954281152576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 1004411580903374904) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17249050873) (lf 8707745989688981749780) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 9003074038853966594068) (lf 1335429)) (node (lf 4362346513) (lf 7527136352371890192400) (lf 4362346513) (lf 4362346513)) (node (lf 8634004080183119200394) (lf 136353267253326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 945863680263340100) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3506491) (lf 7748524321546269409330) (lf 11476787339)) (node (lf 59926403964941) (lf 119852807585832) (lf 59926403964941) (lf 59926403964941)) (node (lf 63228026183699) (lf 1004384089891045384) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194345) (lf 1099005867393450088) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812111379) (lf 3178857) (lf 8560262138778398425162) (lf 1812111379)) (node (lf 101717107957911) (lf 100059182432300) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569931) (lf 1044912086343999500) (lf 14698569931) (lf 14698569931)) (node (lf 16577650871) (lf 8707773004689676255240) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 105557613084716) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669792) (lf 688180) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8929278100447367282850) (lf 1098969576328912934) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16980599021) (lf 9002920912068589207564) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630618117) (lf 3391763) (lf 9002839861568947552294) (lf 4630618117)) (node (lf 1315079681447624708) (lf 8043708236831480463376) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 130305886871693) (lf 131956428636256) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662957) (lf 1004413780866187334) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 81000834017453136196747268) (lf 3162439) (lf 8560172056890246201400) (lf 81000834017453136196747268)) (node (lf 131403384971407) (lf 138546787024936) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 909832137216704520) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332435) (lf 6124985639985762959368) (lf 8255332435) (lf 8255332435))) (node (node (lf 7748434236364146507923) (lf 3539313) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 12482723884) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101173917) (lf 1004400583371014164) (lf 15101173917) (lf 15101173917)) (node (lf 136905775456473) (lf 7453151215494289850380) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944730714125) (lf 1008906383028650038) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 119852807913524) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1062942977796333610) (lf 15906676933) (lf 15906676933)) (node (lf 1007711) (lf 8707610881700160389140) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 8707908129171172032550) (lf 4764852231)) (node (lf 1035927981531652258) (lf 85767544537116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714443) (lf 8265105227498765598796) (lf 16040714443) (lf 16040714443)) (node (lf 1080994218402152652) (lf 1004418179181199434) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956875) (lf 3539279) (lf 9002983986652628320312) (lf 9731956875)) (node (lf 63225878454323) (lf 14362001448) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804250415303) (lf 1098953083654496264) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329415221) (lf 7969741112153366380552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838921751) (lf 3416479) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 963882476215304236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827031) (lf 972858889748545556) (lf 1827031) (lf 1827031)) (node (lf 9187586568371679461560) (lf 6789167508031340363788) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805813389) (lf 117653516222531) (lf 10805813389) (lf 10805813389)) (node (lf 12027736550504854511682) (lf 9298167919530025418806) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 1062954527366152242) (lf 16577781927) (lf 16577781927)) (node (lf 1958079) (lf 7231952420594004721684) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9740061023700435124228) (lf 3506479) (lf 9003056036550084984874) (lf 9740061023700435124228)) (node (lf 32438747488267) (lf 918820091528314908) (lf 32438747488267) (lf 32438747488267)) (node (lf 16175079569) (lf 1080987063388209236) (lf 16175079569) (lf 16175079569)) (node (lf 16040911023) (lf 1044957723190165586) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784712) (lf 3359067) (lf 8707836088069808390212) (lf 1224996691971784712)) (node (lf 7852171315) (lf 131948912214056) (lf 7852171315) (lf 7852171315)) (node (lf 12691900407449987498068) (lf 882810539720867852) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 138554908754148) (lf 7969822176946659196936) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10805747849) (lf 89620667007004) (lf 10805747849) (lf 10805747849)) (node (lf 16980123805) (lf 138550143057966) (lf 16980123805) (lf 16980123805)) (node (lf 942183) (lf 1004403883113906214) (lf 942183) (lf 942183)) (node (lf 16846250171) (lf 8560117989505461846028) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 9664036880) (lf 1319063) (lf 1319063)) (node (lf 58829979623499) (lf 7896125303430559924288) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803303) (lf 972878680957845560) (lf 136905372803303) (lf 136905372803303)) (node (lf 17249018097) (lf 8560181044298291658772) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204363) (lf 3260681) (lf 6789203551122010554406) (lf 1204363)) (node (lf 10805813393) (lf 113259361976336) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710789) (lf 15033172052) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 1004421477313478724) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3408193) (lf 8560199075189475590194) (lf 13624500363)) (node (lf 25841409253391) (lf 138546786959400) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 860280996443275272) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 5460866824533992112136) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570256915) (lf 3342697) (lf 9003056054142271029322) (lf 5570256915)) (node (lf 135802102669463) (lf 112155286732844) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698504347) (lf 1062972117002059788) (lf 14698504347) (lf 14698504347)) (node (lf 66528440295481) (lf 8560262102494514708488) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107389979) (lf 10939433004) (lf 6107389979) (lf 6107389979)) (node (lf 1581241) (lf 16107044916) (lf 1581241) (lf 1581241)) (node (lf 7047258181) (lf 1004403883382341674) (lf 7047258181) (lf 7047258181)) (node (lf 17249050861) (lf 8560262104693537964044) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 7969876236634862157862) (lf 9463472261)) (node (lf 1315106070263595012) (lf 8265123208911926280208) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1941709) (lf 138554572243056) (lf 1941709) (lf 1941709)) (node (lf 68726792233005) (lf 1004421477447696454) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479126669) (lf 3293511) (lf 7969885253729721565240) (lf 112710479126669)) (node (lf 16174817455) (lf 1008906378532012072) (lf 16174817455) (lf 16174817455)) (node (lf 64327135043605) (lf 945830694914506760) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 7231790284410349322248) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836931262867980292) (lf 3342709) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 963875879145439276) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159933714588) (lf 882786897200971796) (lf 123159933714588) (lf 123159933714588)) (node (lf 141303956283609) (lf 8707529812508821061644) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1279039888305635340) (lf 1008908582051905594) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11953868503918561476612) (lf 1080983764853276724) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449944167) (lf 860288695843356722) (lf 7449944167) (lf 7449944167)) (node (lf 2105595) (lf 8560054943508725055508) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 9002812842170206535722) (lf 10134560903)) (node (lf 3825541159) (lf 8264961085922410414108) (lf 3825541159) (lf 3825541159)) (node (lf 16040714383) (lf 963883575726997582) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 1044946171204460618) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3277139) (lf 7453376426261984362564) (lf 11745222795)) (node (lf 11289920813158069854226) (lf 16643981352) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804116164759) (lf 1004384090159480844) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 6789167505832317108232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1761431) (lf 3539325) (lf 1761431) (lf 1761431)) (node (lf 16845856947) (lf 981897974504865836) (lf 16845856947) (lf 16845856947)) (node (lf 1585320401457315872) (lf 1044916484390510612) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 8389615731) (lf 8560054939110678544396) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286293) (lf 85771570872336) (lf 1286293) (lf 1286293)) (node (lf 98531217821735768159698950) (lf 131953878499386) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 1098983324385181746) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658067553) (lf 7969822183543728963604) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9731907719) (lf 3326259) (lf 7969822200036403380274) (lf 9731907719)) (node (lf 10994736881380318601226) (lf 8043744272225569259548) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1080987069697327248) (lf 9150593986731289870426) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 62129856946281) (lf 1098993770618060882) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956873) (lf 3375457) (lf 9003074065242245660740) (lf 9731956873)) (node (lf 64325255864341) (lf 1117010363385823272) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248956297300) (lf 891789698409218060) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 8121147479) (lf 7453367386077380771848) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563844233) (lf 105564055535656) (lf 14563844233) (lf 14563844233)) (node (lf 138551351525532) (lf 100061195714612) (lf 138551351525532) (lf 138551351525532)) (node (lf 1892581) (lf 909818390569893926) (lf 1892581) (lf 1892581)) (node (lf 68727732084845) (lf 7748515293456293724172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269911) (lf 783705503489703952) (lf 1269911) (lf 1269911)) (node (lf 58829174300683) (lf 13690896460) (lf 58829174300683) (lf 58829174300683)) (node (lf 131957033582820) (lf 1062972119954849848) (lf 131957033582820) (lf 131957033582820)) (node (lf 17248952513) (lf 8560199058696801173524) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p41390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9628cdc3af0c1a15f2408c6af0d62433409a907e87970b8c86b91c92336204485a843905c6435c8e4919b0b0a204485a8043079547ae2c38581052a47aa8f8c035053208fa8f3c4390a89476e3068644a337161c2c2830105ee3f7c83f80410252009a408c811083a0b8c86b85850b02476c42a880711b2479c01f80411eea3f7c21084bf218e466c20c51e7a3b6217440a88b3007a0eac8e482e321ae16642c38585004e479c7ef84bf0785479e42e881511660eac17190d70b3204ac86684b30785476e408841d007a47242cc823d047e46c483182931eea20ee01f91e6902300f41d591c905c6435c2cc8811007e01047ba8fdf06024554459881510ba467c11e82932362418a408c03d23920b8c86b85990b0e161401391f1116222cc4088815107621748ed9063236208f418091f2a3b700f48fa81131bea37e41498f7523b604147ef80c1060212fc0da8146a3eb08fc8cf91f385ee3f7c094907ea3e30eac8aa83c51fbe12cc09590cca3df183c14b8644a3db08740c751eb851e418a8edc10303b6461c07d80c0a393472401a91db1ee947a62db803d2169475e06081c503a2083a8e4d1c923ad47062cc83c11156201c486857d0d62470483f51e7820e03128f2c3c10c92478e45791e19282248a8efc29d01d6477633e82c8a3b7017c02e80111bea37e48ed410383aa040c06051db820a03040ea81cb041d475e030903100be017400d82e321ae16642c385831bea37e4131823d06020bdc7ef907f05da0d740bb820ea3ab0b8c86b85990b0e16042db90d504c608ec11e829523970bdc8ea9062a393006c0268063217e472c85a85b721aa2154403890d10c2018481885c3075a0b8c86b85990b0e160c131824f060a4724831860f0afa1ac48e9c2eb20fd472e42e88151166215440388b70b860eb417190d70b3216142c183dd0786131425984a7219947262c0858700c642fc2e18061206221544038861009a098c126829d05190b8e2da90d523a647248e985b9216a00f42da90d50b32161c2bf8df51bf2475c11f823b04c609bc8188ef700c246c412d825920c60abc8e58fdf05ea41fc19082e30c1e0eac2cc85870b06005401f82ed1eea0d4c212808704fa0f048dad1b510cd0b8e2c38585004e0b8c0c791d9843a08941bc51cb8b0e161402091caa3af474c2dc90b5007a16d486a85990b0e16142c08299052a3dd4831828d051e0aa41ad903120fe098c11e82f51fbe01140ed80c1228a088c0828192a3ab0a3c1ad907ea363161c2bf82632361474e2dc90b5007a0eac2da90d50b3247441e085b521aa46b404180190b7242d401e85990b0e15fc45588b3100e2054433885d0476098c818825905520a748b79062a3a3107c21290c7012a3dd28e4c85d102a22cc42a8807116e16e485a803d075616c486985990b0a16048e48fdf0782107420f8425218e3dd40ee80450186041c77b91cf882e47362268455217e170c02a83daa397009c0bb9186a393217440a88b30b7242d401e83ab0b324724863841f078147262dc90b50b0a16048e591c9085210628e5c5b9216a00f41d585990785472625a91c78a2e43328e2c2990c5a00d486b85990b0e160c1d583bb084a16ec8e391c5233e08fc83f8fdf02520bb41a9835b20c6021c307827d10ce201c4558921078a1b7c32451c7884a0eac2cc85850b06215442e8807102a230c45983c522aa12cc7ef90cd025612a42858517218e02243068406a38b16642d890d705320bdc11f51c38e2e05a419551c18b0e160c8dfc35b05d946f60878080a37743348dcc517095146de46191b5929e22aa8d9c429168546c681882a904b146be85f845507d546b614a829920c6024c7ba40238046004c21c83caa35700640098080a35300dc14991a78b5a08ea8d2c3ab22aa3f7c6fa8df9078200dc0188f751dee023c8d1c17702d6083a8aac5a9007612fc1e245938b26160c8aa51a1896e046c0a3519f8b560c0411f519d8e2e05a42734849842a07cc2b0884912c623fa8cdc50b0a2e43341d886af0236127a8ccc147232f216c8cac9291075464e398873d0fb1464604980c0a31f1cdc3a487d8a31b0edc8c6464b8b9e0c6c034825a8c8f192c2b88646a31b18a404f8416a317024c8c4c2a90519461e0938125041d461643c894f127145e68bc8860a2e70ecc8b951838ab219e42315141846245028c0c865117f23f445f517f8f7a1a2c4b08963125545f64a788c287a30ecc1e8517b900e22da8bcc94f122d455e1d99156a2ef253c4335175803e053a8b9c43b0b6e0f428b8c3b3079545be307827aa2db057c10748df9022237a8b5c5c307b545a64058918a2cf17c42bb86e0a2cb1a6c2ff487b902221ea45cc80b1171458e463894111b9458621e83caa2bf19248aec8c3129e2482431c95110c5456e2d99159876645528abc5b907a1455621e83cca2a71aa42ff51518252053a465c815119521a6431895110d1453e1d983cea29b253c430514b8b8a17c28a4c0f91063241432ec9331061196632e85810cb1451e0b28161004d45160ad8159004d450e036825a873b0e141ce46f982520baa379c6f90b061bca8a0c1290d860baa89fc21d02ba064a89ec1a3034e1062865d13d21961094858513d8846108485c513b8f8e1f1489cc06500d2083a89bc045029d44d60178039006a3a7a899c21b0735) (q (ReplayFast.packedGroup 6 0x12aa187c389061d47ee2c288aca2670e1489951f580620f0212cc22d00da0ac412c51f3862a450a8f5c095082947a60d381a30829479e44e887192c621c28efc54b0ac606ec8eac9011083255c42051d3844a1da60af819283df1c040f740cb8ed61da42cb40c7818e004c06551d1845a09628e7c095082d450e1169142a397189420b841300421dc42cb51c983d603d258ac9fb057a2c528e3c095083147163f787d90ed218942cb51c18a96086c899856323772294483c909120d07be1c482430cc60a9c0f78310a35f01148c38026a35b057411283490325466e3b3819f06ad45861c78777218f19a43ec50bf8aaa0e3c3bc87d8879b01241e649238d9a04d417549198d7a165c38486f4918715f48f9864890c3168411e481b8b8e016c1ee481584c208ec405c077100f215c2c2c95110350b8e08380808047166401190d30b6642d401e880b05c6201c11f42e38046434c2d790d50b6216cc85a880b05c647147ba85870b0a16046fa8df9052a46b485f91eb20c640c4146836104c20aac77b803f02064514107480b8046434c2d990b50b5e435442e88151166202c01190d310ba205445985b3216a0eac01e85990781202e20f90c723a2202a408c1070185202e01190d30b6642d41d5803d0b6246bc86b48078046434c2d990b50b6216bc86a91c51eea435c18082f71fbe41fc2bdc129079701140ed814e85c7008c86985b3216a00f42d890d70b5e43542cc85870b0208ec11e8295235a472a011c5990b0e160c17190d707963bdc017857b218e0ebc1378023206217140298811216a47344038861049e0c14405823d06020bdc7ef86f920fd202e42b880b103624648dd48118b6e435440885b721aa0f2c77b80232062014c2e2826f005e161c2c08295235a418c8ea828d10aa0a7445bc80710c20932408c3cb1dee008c81880530b8a09bc171802f0af6431c86b85990b0e160c11d8855100e2184486824f23360c14358881123a5203602a807880470f2c77b826f005e166445b85b721aa42fc11d8859101a248c4138855100e230c2bd90c70c1a0ebc2c2802320c602348e0877d22c23dd42118407016e142c0da91e6a2c3011c8b051c18c1a192420e84231eea46fe08680472391462608680c4804722dc2c385810552008c14650bf8b0e160414a91ad2312418a45bc3cb1dee09bc01782e321ae17742cc85870b0642d42dd90bf116e08f418082f71fbe41fc09482ed05d60d6c0b4906323523dd402281db0326089411183830ca2032a45bd0bf07963bdc85a82e3005e15ec86383af21ae166442e881511660f041e1841d084212fc25988b71eea3f7c866804503ba13740c98223019542fe2c2857f238246fc45bc3cb1dee42d4137802f0af6431c1d782e321ae166485f85c300aa473440388b701d601dc40d88211016205442b88ad123a471a8e6c8551156245c8e3c23d07861b742f848b787963bdc85f80550bba0b8c2dd802f0af6431c1d788b722d61134351847ca3830f2c77b90b50bba0b8c2dd826f005e15ec86383af21ae166420e865123820f0485f88ad1166170c4058815123221742f8823d0db61b7461251c18b0a15fc8dfc06d07d946ee2e2826900a6093403b91df0bdd46c614e80eb05911d6e3b787d88eaf1d6c3e087568af715ec2c2858123620eac1d690b5217e109c22a8416a36315ec1e58ef705c6435c2cc85850b0246c485a85b721aa09bc2138417237e3dd402391bb047a0c0406481db1fbd46fe1378299047646ee42a8807116e47328dcd1e110b146c617190d70af60f2c77b91af1156201c45b83bb0bba16142c091cf086616ea8d7c5990b0a16041e083c3083a12cc8e384188af70f2c77b82e321ae166400f80951eea00ac2bd90b5075646bc8dd83c2a35f0f2c77b80951eea00ac04f906305261664459881510ba219e137823a8af70f2c77b80951eea00ac04f90630526007c00c82e321ae16642c2857f0b6e4354137860f04762154403890d0af643341d886af0afa170c8d7457b8b0a160c8dc43cb879615ec01190b48af70b8c86b91bf0d5e43341e5801f0b0a160c43390c7012a46ec28b8f75095600dc26282e321ae1abc86685170af615dc2cc85850b0210a4209844d08aa42fc1e183d7234b45ec45548678796004c4338f75234a10748f451a587960b8c86b91bf0d5e43342bd85790106007c2cc85850b06469445588071186101c28584a890cf0b8c86b91bf0d6241fc2bd85790aee0f2c041801f0b32161c2c184212362469486a88ab100e219c8e09063052e09f41a982eca38300dc8e051bfa37e47d48fd90d4a37716142c184b3237547ee20e86a323f31eac32c51e9820a47260f080caa37f47d486a85b7216a0eac1e58083003e006417190d70b3216142bf8df9234a22ac40388c3121a46c47ba80950126431c83186170afa101c20285c50a16113481885c3217e0fbc2c385850b0615fc12d84a9233946c62cc82e321ae0f2c2db90b5234a22cc40a885d23d2007c00c85870b0647e486391c920c646c411e82f7237e41fa8e4c8b3102a2174455880710ce16dc85a80830032161c2bf91a90526185c131827b239240c28fccdf51bf2027c04e809920c60a4c8cf91a31fbd46961d583c1006e3dd404891a4a3ef16142bf83eaa3eb18b41e582e30bba008c2dd51f39242253c48651c9853a) (ReplayFast.packedGroup 6 0xe6a1ccc38507310e5e1c2839687830eac1e043bd87560ef21e2c3ab078912761d8849c87b30eb41ec43db875a0f6a1efc3ad07bd12661d8849889430ec4250449b8762126a28ac54d0a2911462a88450906f22a441b48a79152229a44cc8a91131222e454888a90df22a44374835915220d20f9c90903e5235648488e4908b2424422489b92122352419c9091065003e44d800e90bf226c42f482b913620aa411c89b104521fe44d887e902723f440948f591fa23d2414c8fd105124c6499893091a724cc4694875926621d2440c949110123ae4a488ea8247255c091492992ae255247cc95711f1238e4ab88e29127255c449490f92c6243a47bc96311ed239e4b188e6919f258c467489192c62242441c96311051c164948704927724a449d48f3925223ca447c929111d231e4a088c6904f250441348f192a223c2446c9511119214e4a78852900b253c40248d9929e23623dec9690f79250e4b687bc922b25943de491392d61ef2488c9670f79243e4b087bc8e0b250c382457d922215f2486c90f0af9214e486857c90a324542be484f922615f20f9c85103e5213642781f2906f214c0f94817909a07ca091c8370245003e40b800e9027204c007480f901e003a404c809001d2016402800e86af0e1c1ab4359870e0d62289c54d0a2513362a784cc899f153c26744538aa2114a201c3af0805101e1d7840688030ebc200449f8762127a2aec54b0ab9157e2a5855e8ac308bc94f43cf843615821d9c3b3079d49861169260a477155c91d5265877249928f9c5d923e54ae610c9210a56f1fb489952358c2e48d28f4c3b723d147ae1db91eaa3fb1b348fe51c7876e471a8aac3ab22a947c62d391f0a56b018c8fb519b870e466a8e7c3b7239d206e1d6881a8b27011c2c943cd87660f328acc04722b14ace024917085770e4c15d44638ab2118a144c22f05110a36117828c851708bc14543c987660f2220dc3b7083510561db841488270edc20946f984621be2194c39106510cb61c8832c865f0e4419744a38772128a1b7c38f06dd096e116825a84af08b412b425d845a0972147c22f051d0b9e11882e685d708c417544ab877212aa252c3b909490956116825487db0ed41f644eb8aae13aa274c55709d1139e2ab84e6864f0e44193432b87220caa177c23105dd0ba611882e885db08c41764291845e0a421f7c3b507dd0fae1da83ea87cf0ed41f343e9876a0fa220bc3b7082d10661db841889530ee425444e38aae138a272c55709c9149e2aa8526a27b0edc89e50ed876a43b2958c34d1fd5497e1dc925ea49308bc924519d8aae4672491c2311245470e1c891c2a2b7011c8ad464b845a192a957c04922ad4ab62d886f084b3176412c484b909607ca955cfb31f72415425d9042a553071c10752a780760f0a952d22107854a8e2c586f0910b252444252a18dca24f61e188b3127949ce08c92749f633ec4939529f8556025c146529d907a24f294dc5d70b9e1d4a15cc7d90572083a876c06d0bb20fba81fc0e301be009a1e1c3ab07853fae1c8870d02ba0caa2b0c54b0fda15827f4cfeb095e12f425c8fe89fd740fc25b84b31fd540fe80284bf21d9129e1dc84a69f674a6c81f84bf1f654a6e25e84b91f5d3ec694d8fb1097e40f294dc4b709663eba94cc4bf096e43ba94bc5af0c014a563f284f525024a4e10a890b037a211e4548846a523086c937528f833e1d9c2438512a51b088c0c541bb815247240dd45658a96159257ec4f509e22bf21e7c043079d4a2e2ab85530a114a262e78600a50f19ac3348596a50b0e440ae8326a507240c4a3c949128d4a062a582150ac149fe2e785fca4fb0aa4145527b85621a5c1635279883e10947cb50f39fe243e425890f2a4ef3e747a084b11f4549d61d5803b028a48841e144a78d9a129a939cfb920a212d482152719ada3a0425a8e30894f04d4253526f8a961fb42b091bb073914460cd84870a2149b60229190a4d707d40ff818aa4d3183c043857d04f62454436c89b10d9499e0fe820b0315499609584a8a4c74974930c06104b5497e2aa8557094549762eb85d30fb1496e10e818a96d72da42438b6aa4b30ee409584a6a18f1fc486352578772129a92ac5c300aa17c4929c07924a32474410c8fd1041493e1118192a49b0ed42e683eaa49708b42e78256a49318a404f828ea48f167c2f852458cee19cc2cb44fb898e13ea1dfc3ab077d490e043827ca483287453280a9168548c614b9230a47f167c1e1523d8f921efc3ac523b82be139a91cc037246548de0fa81ff031948d6046827ca46716941e25231884a169430783ab010e00dc13e91b5078922ce47e88b2a45f07d40ff8192a45b046c01c8301096e467c915d197028920f647e883ca4531a9c34b87d8a44f08c40ad812d04b6162c17552258b6a1e9c37852238f521bca910c8b5107f226c41f521f8b12162c3bd521d8b02160c3bd51438bb2450a90dc13d037948662d785cf0195485e4aa895712594856331863b0d11484e3f0839aa423152c3f48562a41f169c307808723e209ec906d17710a9482e06587ef0fb148261da85590aae0fba903c7390e961f62902c4bd0289480e15d809901ce105a900c08d04f5461635884bd02321b9c8c282e090f3253c43c51ff84d6098481541958b56169c87f4191832207dc0ca51fd826a))) (q (ReplayFast.packedGroup 6 0x4fe69fc8350a81b13b40c6540b8b720ecaa04c6b10dc936266c48393071a501e08782c4a7ef1e9c1bd4d89871a0e4c64c93f71b12501635482c6a80716cc9fdc43907994fde017838d27f61c6c9fb83930b4209bc430885d10ae20848b4807d0bea4d5e0759356a80316cc1d953ff8d520b329fec6c124c94fee9fb8391071a2e841a88d7506760cf455353f98f8e1f543a981810ea14fde9fa8d7127ee0e3c1c8838d17b22b0c1998d7506a24fe40be82f51a4d4fd61c7839127e94fe664c8d9584de0bdc6c487451b294fde1c7839105a635c49fac2e927261b0c69383011b294fce1c8839327e3018412a53ef82ae1c0c1698333061e2544441889ca61b085c98653ed807a0ef49f5d31f04754d0e3659342a7d3159c23d53e7815608440df53e58c3e194a9f1c0d526894f860af818ca7bf07ac07b53dd8ec21f7c10a926326654f6e03c880704794f66029803100f247ec1df538d8fbe4e329ebc7f90ea94b8e971839aa7ab06649e9c76306ad4f463f693cca79f08649ac53cd843215929e5c70302ae0c429e4c88511294f1e2218658922b224c48a53c58b5a0f0a9e1c6610d1146be049822f235d4f063da8682a77f4efc86c872722614efe391872921b94b262f492c8a77b18ec3c653bb82d213aa9dcc76125f14ede37f872ca76b04cc097820ea23344647d0842121ed4ece2318478a7630e3c0d2820ea70f055c9c352e1843609d43b3819f25c20d649d7c893113d4dd69ba83c0a75b187c14642a5a3ce0a929d5c21b25c14ea64488358a74f1b0c37a53518336486a302c90f26a1180e301857f0c0947261088833108a47229d2c0d104224e8e9998831906203d2426c84d01e94e8601f80c0a73f16d4378539d80a6093a9cdc627051d4e6610a93328f131d843c45381a70206f29cbc3270e220bb29cac2d323354e4e09482e6a72305a4274538f82be13a29c6c56524c7498c3c3538b861e222e4458942a5f31f7c97c53898d8648929c3c703061d235e41b88d6a70b4b0c07b52bd81ee4af40de5383908e06fa9c0c845112d4dfe449887292db18ec4b6537d808a0302465c8cb080d4dee05a9379905622d29bbc7b50f114dd62f89373a2d222b29b8c04722e54dbe0209219004d4db69318564a6d7010c8b853698baa0fb29b3c841037d4d960ae818ea6c716042c786f4a6c316c437a533790624cda9afc8f9120148560909214a6bb0e740df935b908a22929acc0d101e94d5e33e82cca6ab4c7c1e1480f90f6203a0d0c1a10346009a9a9c6c124b1213632e884c91a323e4468535192561a229a7c5b90de94d364158926a6571f84995534b919e11429a4c70f0fb14d1e1f993458cce11429a1c6c70fb14d0633382a4a67f17c499ed16910ad4cee89e84629197232c4275339900a215411f5337819e03d299ac7d105754cce3ef8562a663187c145532f8b72453a8b6c55722d94cb6494889ea657085c056930ca65305340a58026a64f09d41ac53259136244a991c5030ed14b4e9698688a64307ac986531f90be22d298ec8310ac94c6e438882ca633081c0c553178ece0fcc28a5315a28e0cb241ac83501e94c4e3bc8526a59f085405492b9259e24140f5865d01e94c460ae832aa61f0114061530d873a4b8c07a530ba5aa1a22423c84712bd4c260cf876706b13d767ae829920e54c1e0df92bd01e94c160fc820703194c0e0ae832ca603173c97fc06123a14bf64228888a5f71f7c31f92f9a4fa158a97bc1e306b14bd62e791d0a5e716dc1e452f1a5c60e72977c7e107394bb695e80f0a5d717641f652e58ec2145296fc5a7053247c48dc8648a59f085496f496d8fba4b9495c468d8ec625b43318275125621c444892cf05491a1e34687af0d0d4ba610992e6a5cb2404482892912624b92973c7eb07394b963c487b50d114b8e41988a4a473086c91c52e18fda0e7296fd2b923aa06fa91cc7ed24714b760ae8350a5b724c434552d9833206fa96bc1bf23aa158a96ac8a7126d4b4e9628564a5a305cc10752cf83d60d62966d21901014b2e0cd8761090e144a964c6610d154b1e2b192c5920e24d2961c8cf10594b0633382a6a57f173c93052bd8cba210a95dc8df11614a7e90b8788a51f23ac266527f840e064a93ec78924c724a4480523fa57220c407b5239873a2294919c9070ac5489e4368850a293086405691490ac5486602e805f041d4856409884e90df21bc4af52138b5e17f28e4d1c9037d483e8a492b8a40b07cc489520381ea1a2441ac835126d48062d492a0a3eb16bc93f51e581a203da8efc1350d9a0bb28ebc0110036053a8e6c5a9239947161db91c485730e4c15c41bb842206ea8e5c04523ad21262a58848a3830eac8f251678b3a459a8cfc22d24c5462e10a91dea2d70edc90141ef867a07ba40ac02f102943ce7f490f28a23153428850c7805a48124b6c7dd242925ae1c291c092d315349474967884a48e24b2c031247d258e3b590c692c308b493e495782ba489a4aac22d243125461c29212929f0eac91949498532483a4a0c3ab23e924ce30b920092130eb48b548fd8072467a081c03f020523961db91ca915300fc171438b845e462a152c38b054910261d784088ac7152c2b143d7875a0f5a1eec3ad07b90c461c48310854f0e2c1534405875e1012189c38906250c361c4830c85470e2c151439b870a) (q (ReplayFast.packedGroup 6 0x1b0492b5475a95a08f21facb6d28ea0fd2a63c1db019153163a185faa987046c1c78391286a0bbc3618e7ea983021c0448da1293a383aa5fc2fd047952f601883c323f601daa54c271006236d28dad1b50781527e2c4865aa8f70e3c1c8839328df0a2ca37828887eb51ec1fa94678b4216b471043f5a8f62db4a3383f4a8e30e4c1c682c4a8cf0e4c1c693f98d460b1a9fbc5890ca54f6e2da86ef0b1e194a9abc67d0bdd47360da85469cf3145c2514e47897e49ca719c03d1cf208f2701c725174136fe01c826b27b5366e2c786f09963021ca3c4bc99962366c17a82f1196e35ac5e48e029b3752e465b8dde9a674fcc6514cb7871e0e349fb4cb1a9721b4417b830105fa36fc6998bc987220e349fc43f597920fd4a5c8cb1196e0bdc6e94cb7a97251dc1c8839305ee366a658c2f71b890fd6a3b8393071a0fd47048e210b864fcc655805504de00bc11e885d10ae20849ab46d3a67a17b21facbc928ee473435894bd07ea391c369826f28ce5254719885d083e22cc4a046d3a8ee391ca548cb1196e183ca4e8da687eb52f436983f5296539e642b91691ae10fd601e85c30d620eac02a826f293e528c8bd885307860f041ed84b3089a0fd473c8e630a2e51c2369d4bd0d620e3c1c883930da609bc12a825727e632c400c85890c1e0a4464f54bd9d1a4fcc663942b1a2a10948f8931f128147368e694b91ba54736a5c94ba9a5b4d5411e46d3807a170c1d5823d239a217442b88b322d20f0c1e08d710bde1b4c318885297930e3c1c88393179234b4a5d94bd00360bbc2c58256a97b0e441c98254a97751dc1c883931b8a366e6e58dd704aa52ec2c4803d071e0e4c00c80610522328c6cd826f292e0a5411d54bb87220e4c12b54b9871e0e441c982e905ce162c00d825c9d270e3c1c88e2d284a3712696c38f07223a4ca128dd297930e3c1c883931a5a388474683ab27e6331ca158d15084a250445588b510be47c45e4825504ae00642c485bd0522214c3078db0a96f021c05a54b18ace120a696cd2d296252d69f98caaa96352c4a59d3f3199952c6a548cb7293a52c430794a6a96352a465b8cb10d7652c265bd3f3196d52c61c8839304aa095c9f980190b1232f4a57c517083132c6a5483ab2962243445c947707220e4c12a825727e6013400c8589196232dc20b844d121152a601e83ab29620fc420f860d295252bc5e494ab109d52c6a3b8391072616f42e1825d00c232c2a54c7cf071e1f5c1c8839329521624315825d00320a22a57c41f007a08fca56c85d295722cc1e04bc9871e0e4416b82d5179152a61c78393052a0a2ca53d3f3193d34b61379477071e0e346968e091c8e00f4a338e33083e0f0445a885f10c208ec17a82991a8a509c67e5467807a51dc1c9838d293a369c14a823b10ba215c41088b322d225042128cfd294e19f4a3354a787220e4c2f785bd04ba013403c54a59b6a0f02a4bc031294134b602a802f1a5a389ca4b838f071a218411d82f51a7a0de414c81db19ed34b6a518d2d1281528e01785c300aa0e4c1c688b5115a208c9abd16900ee4d5c2f7549b92ca36d645a882300f134b6017838f071a526c6da84252942218411d82f5052a34b4a138ce6a9430154a4b4db5805e01546da94971acb0e3c1c6886123520bd468d94271ac9527e0178055103201e2a4dd49b293a398c21094191a3552761c783930c52027c148549b884a107ca4d8093013e340aa4dc38f07260a22a4cc23b292f21744108078a8f72db41c8839328f615fc12b5495805e0bdc4305493a67a17baa48c60f10a5523ea3a8b6ca91b00441e8548b8c2e1012a44c80510aa08f2a43c589082d51eea3d8b6ca887167417c9442a90b237c45e54838b424cfc4305481900e08eaa3fc59d0e464952a0bc11905ea505aa3ec44d01d619f423e54438d62510aa3dc39107260f440088254a8f3204c42e547787220e4c2ec806d04b951d61c88393249551ce01c82fb282d51c61c8839308261054a37c589003209728e3c61d238d51b62db843b079951ae00c80c2a8d30e4c1c686a328cf043416554658b62454aa2dc03d0b5a516aa31c6a908f151862d983cca8bf022442e8829016d517622a918ca8b74d5411f54598b860f5aa2bc517238d515603183eca8a7023430b8406a8a316e4a1d544f811202daa26c69d0cb1512e023844722e151261d685c310a5511e3d4837ea88b159c2a354438e4612f43725441884a0f02a1fc5b922b150f642d893b0dc550ee21c83c8a87316c43a186ef0b161802a1bc5b3079150d61c78391286704d436682eea86316cca17c04307a150b60838441018550661c78393283150ae1c9838d021a0b12a14c38f07264cc2a08c6b10232504419e929d828a4a74372542783b60de2a12c6c305d1508e9a680b6a843021c05b541f904e2162a0ec7a70de5506e36087a50ded50660498288a82f05148cb8860a82b19149fac5750bd936562db84450791363e2e1805507b9362601c8d75828a465c11e4d718b86491a6b7c441018d326635d812109392db664c8d7127ea2db2693c23f19c31b9449d885a993336241c8838d16da0bd41788d271aea0d440be8c991b2a2ae25b6c391072636245b6838f16f62c5c13a8d6f05160a2430f80931b1e0a646705413871e0e3432480b70efa06d41be541185be21f4a07c83d0289) (ReplayFast.packedGroup 6 0x51c1fa820903f600f42d6942b19da336c17a811905ba339c1248cf1060e097c11e8855229a21e416f85770d5a1aec1278d07009a016c67e818f071e0e4c26883ed24ae162400f82908493092425d84bf1a1a340c6904249828e33b416e8ce702320bd42d6803d07560fd41c7839107262dfc5c18b7105b6090c11e885510be092216ec11905ea0b741fa838f07220e4c5bf8b8328ae2dc216ec11905ea16b401e84b5097612fc6838d0d1a421b0416e8cf11a071d1c91142dd87ea0c1c12f823d10aa453443c917d05be0b742bc85770496093c13b804d00b633f426883e90946113428585170812340aa3bc21326b951c608680c6a8d3084c3f5935ca6b706fc9ad8950a8af09dca2b4b2384ea2c8aa2bc5ad007a0eac1218247291150960909424a86b0784a2354258d76127aa0dc7a5282716d437b5215883e1834324424987ea0e3c1c98249048e2144402860701060a428e3c74706a146e62da941a9d1b1d1c379494d914e253273fc43528ad21fe170887f10a139063f3872d129a229c1cd4e0f8fce0e6a588cb1104862a226ebc7a906f5372e22a80950a2e10526ddc5811b3536ae0f08cbc9aa306d48d0414785a2051c2d685ab1d25051e0a394709a67183c3224d1b80320312666c58b0b06180265ec015003e030a64fc3c523c61912646c3c3257612720a3cb6d028e043466d414787ea051c12f80eb1aa200f4a1a82fb047a217441e88211a66323464f8ccd096a041465e4ccd999a0fd401e825f05f635d2666c1132985327ea1a84bf020a32f408d8144991b0fd401e825f05f608f442e883d286a32320a3cd51007a2db40a39435193e04346838cdb199a346c6904ccd860236ec11e4c9f87ea098464f8cdb020a324a64fc03d286a327c68a8d07199a346c69083011b7623f268dc38f07225092666c38f07220e4c1c682c70d3a346c14a8ce70512007c1734c9f87ea09846668301193d33360828391071a329c66a8cc70e8a0d4264fc3f504c200f4a1a8c9f047e04146dd8cbc993f50641fa826107260e3408282c7198e327c34e8295199935465b6943505a20fd467b8e151a7a00e465194711b5636ec11e82611aa136ee25b811b245536ae1688e929aa304146554d3380a601ca651c3011d252f261c9838d0d3a0b2a5b6c38f07224e4a0a3c38f07224e4c5e49435071e0e440a38d5119b62db425994251ad52db601e83ab07ea098c5b68c9300a6526a5b6c03d07ea171413183c3115a45a45b685ee828f2f2401e83f504c6328c430885d1166051c25f83c2828f00f41fa826310c2217441e9435028e3236683811b096a05120a3c03d07ea098c430885d116620f46469419075650d41c783911b5636ec08d84b50d86051c1e2896505de06d420e8c9f002a007c4084c8d807a0fd41318861286a0e3c1c88c8d284a39fa646c85d116620f41fa85c5071e0e4408d84b5028e0f140da841d191a0bbc00a801f021a030a646c6ad0d863232651cbc9007a0fd42e28263286a0e3c1c8839306020b9c1748113003e1ab42c786c3052234846dd8e7f096a323411d829528d23a62646c3ab10aa217446c88531166127c3078617078a142c74c8e69083a471a5e4c2d1071e0e445e493931d260c0469e4bc9a86a38541d88cf707ea171413182d1071e0e441c982e727260ba47498113003e34f4356858f007212dc14888611b42215446c8853093e183c30b850b1c4e383c21b91c696db19f41c9838d020a0b2a224d4691c4d0fd65b694b917923a3464684490b420fd45b68ced088652ea5e4ce8d1a6600bc6518c8d089216845b69477179239046e58dd71b8a525c739c29904752f267468d33005e328c22485a1291e2db4a3b8bc91ce62182746c43907e9328e646844916da09bc9f994b9194534ce5b68c8d1a663906a5c8b6c9ba746e43224c8d96da32341c88393299936c603b92510bdd35968bd83da991b2db46e98c8d1aca36c45b6947b0526529a6b2cdd3191a2db4a3d8da7089216846b28e409b4f33dc1498da0991b323422485a116da51dc6d3826f047639ce42e8821116639044068e089b4f374c64684490b420fd420e8b6d071e0e441c98e731b4e095412b93f31b6200642c48cab05220f0464f88b5115e183c043882b23c2504a739cc8d089216841fa841d10ba22cc1e094b516d9374e22083f49b4f11242d0948f16da08fc5e494b29acb22d442f8b6d28f6323422485a1291e51dc13794a310c2369c5e482951ac932365b693f3005e00d401e83f5195610f46464db1a7e63232224cb6d27e6523c1fa8dd30892110c7464449a91e2db422482951b611126a478cc71ba611247398e211c8222bc8f0949d07ea10741c9838d0c8a19f41634e739ba610f41fa4449a91e0fd4a3385a708923a326e9d48f1ba63a3490a948f1a2a39cca478b6d052636c6a3d8db0a42b523c1fa843b28cd39cea478dd31d1a331c0178b6d1ce62f2411f4e73a91e0fd442e88b31c8210ec7104e41805e0fd420e83c09ba7523c68a8cc7005e0fd420e85a729a239740448dd310ba22cc21c83c11c41374ea47949d0532169c5b694771c82015401783ad04120e443ea8393047647c41358257297237ec2c585bd1ba60bd46ae818109d2496473986bb2429534621483f4a93b183c3068db1293a3972a67c5c30bdd533612b857f04aa532e008914ea993)))) (q (q (ReplayFast.packedGroup 6 0x8ec42a917b089a483428588d9095e1abc1d8850d100a128426283ed1fea09bc14c823b10ae45a442c91e110ba20842b385090e3601cc07580a5090619f4a0a450d84de0a6411d885522f61134906855510ae45a442c91e110ba20842578121023a047c22a8fc90a3e147422c845700e63fd42b38d431a8a351c07580ed01de120c0f9867d0d561f6437d83250a8e1df432185750c12182c2f6872112250c9610e820f064a0baa247d017200218d420b8855089a45ec90684551ff10a461d880890bbe405c357863510aa21e424786171f82341c7e982f702420b84402835300a60a441548fb6891f18d442d893b10aa45f443c84af201e1abc6b38d6301120ec442985c10b7e170c2e28ff907d61134204850b091e143440280510ace14f43be888b19e23f4a445c2f705be1b8c392872111160c4231ac26f1aa252547e945df88461834044826f053208ec42a885d10b245f441491e1107202d41fcd47d0c89087e2c185810b3215fc79f8f4104de12bc9ce8f3b10aa216c42c893b23c2087ca508f34843f45349dd83eb07da131426c821f08aa3cda10fc44d11b245f435783b10c1a214c10f850b0812002c250421f99be11742b3853d0a7e1df4321867d0bbe120c371821f05ee4ec41768f2e86ab00a400a801307f20d546868634a77709bc14a8f2d051a0a741548f2b0b8a014c126539d84de160c2cc949504763cbc14a8d071e5948ae2b38cf09aa308ec1498fc11a0f0d6c1764cf18a7a14fc1ba82ec995722e41ed48398112183468346358b0616042cc83b11d963b3474f82990d5e0fdc8f8885510ba216c8bb88d9105224ec373877d0c6a3aeca12850b0832151476181b50112108c05b463585da0d4c1ad915f1d710fde2c1859905ee0bf475d8ebd05d60bb418a835306b63adc75c85c50c1e489c8af43558b0216642bf8029002600441aa8d0d0d5e046c1d8830107ee3acc31a849d093e131428583ed08323aa475585c30c1a15f449d919519e118d618088e111be236442f893910c223f437386e50bc618d42be43f7860232ac41c83010d5e046c1d8849d093e131428583ed08323c3478b85c3098e3c845ff83f70afa159c8ca8d510a7d20e618086af023647c442a885d10b6236441e893b093e4684373850b107148362e1805507b5471e08d940ea2bf183c14b9242a21f0c5412d48498b8a4e721aac5830b3200a400a88491d6a09bc1aa94171ed53b8e2e185f086ab046c13794731ef60d547d44e098222083a1aac26f05d60bb4182831506b63d547b085c500a60a541278355047521264248d0d1e5121260148015002634344244cfd85320bd4776910f05da3b741a9835b04c633f4771484999a6046c2c185810b322ffc2118f190832105c591850b089a3c3c2e18e09098a132c2638f230ace307c284871b109250947768cdb05f60bac1a68efca21f0bec17583151df921262e188e111b620fc45c9169028224242f581b700ae1a044244e0987ae3486a42849a9a1b09bc56a4d0788461012673c31505d5331e31c8c2087f3160c2cc857f0052005400883b119ce046c1fc91311f4e3c9c14c8d07196300a400a82f505f6331c85590db062a0bb482c835b04c2014c83b8cb10475341e08d802919b533c68d086e7107306d43be854487f316042bf8029002600441fc8f251f4a0c0441c8cab91c220fc42f91a111fa02bc5ff48398d5e046c01480130022127424f84c50a160fb420c910f223a0154044883887f31abc08d85810b3215fc6558eb1060233c441c8d07093e142c20c8f9507f22ffa683c30111c2236442f893911fa1b9c31f8bfe99e3046c02a8f8d07da1314678849c90730c0408d83b1100a20e40a24cf191c220fc0a24ce7a02640547648f3d0d5e33b48f8885b12761b94673871b098a0fb47fb84c7201a159c2844ce799e2339c60d4ced85320bdc17e8ced1fa23f84176831506a60d6c7da8fbf04c233f6307823b241a490a678c6af23e2215442d88d912761264373850b0efa159c29e4ce78d5e12148ce8ced23e2215446c849d0242339a676c2f719cf0bac7e84cdba45647c2663c2f505d642aa655c29924592f260af84e4970712c4257901496e31c5c9dd4b238b0215fc22a83eb0032105a4cbc03d047d262e044860d0846457c2024979806a00bc753486387ea0e441c6826304c20d440be8745198d09e613c823c86ab218c42b42db871e0e340ef944684931b04122c51724c902fe0a3838f071a09246e28cf71a7a00e417a811905b6386c122827705ba38b41aa8855047a169ca338e270e861e9c34e8bc906fe02fc9ed435587ea0e4c1c6914d10f20b7c2bb86ad0d76093c70a804d00a6016c6558e09007e041426882cb24ae0fa4233801f01890b762d586b1047a0b7c13cc87910a909de1fa825f04c2379c0c48caa848b386c67b81471b8a0fd41c8838d060e379c13b8245238e38b2122d4191b421ac40f085ab07ea0e3c1c9838d06fe1eac71382950c1e23f44c5885510a609145414277828e37141fa83071bce33dca0c8da102320bd401c838f071a090c12382dd1c5a16ac358823d10aa21640f0887923c20dfc170877d0f560d5413b827504f2389c402864312f251a44cb42dd87220e348e342db99ee051c6e28d3d05ea0e4c16d8b71283236841c78b2317050b6e69e838f071a12f4a1a8e2c8493) (q (ReplayFast.packedGroup 6 0x4d726a8c56f0785352e3068c9f8b4a327a6a2c06d25d533f6941872c99e31fdc3ac475b8fe21d6a676c59f08f6120420e867d077a33569b985ee99a7167c658c72904ce17c2649d3b524ad2e0e02d824c94bf173c8874665849a093c33287012715242e14c88fc91db0a4c770488b85ee0c0475d488986b6492241bc4390f0302141e4477f893a00241ee4643a90a126231ac39f06f518c630f86568bbf215411d450d8b16096a265c61d082d0f1e37086390bd50a4614682798b124742052c629083102160238043009200a400a8013002216642c085830b7216dc1e385b306aa021425884b70236029410f8f2919ae3ad46698f2319fa0a648f8885510ba21648bd917d107a20a48f082790af215dc35984890d6e159c1928f19082e11542268f0f07be016402b813f036a06e40db854703e61df41484279a3e2215c8b4885923c22174414883d10aa23648be829919aa336408d8567064a3c6420c84170a3a115422b850b1e1e12842e184c50a121c6c09f81b50a8e1fbc3ec873b1dfa09b42f8421f8022004c00a8029010a12dc052821f04f23ea21fcc2a923a10fde241877d0cfa190a13cc485096e49dc2cc826f0b0209e411d885522f6217441086351f2215fc1f5917d0b060fdc2bc848d0d763dac226858116463e5c204808d1ec20a3c1b483670a4e2a5a1fbc26f04f208ec42a917b10ba208431a8f9107da131446c811b0942142c1fb922b1ed50fde08d82f511b221e48bb83b105c20b7c1a98305051e3d8430788530b8617147c88f5507da0974262829d094224cc28584191f2d09e608d82951ec20a3c1a9835b04f23daa189c56708f1087e0088013002a00a404284b7014a16042cc857f04de087c1899121082e11341fb823b10aa45ec906845522250fde08d802900260a4c83c828f06a60d6c85682798d760bd413c82e08627046c25b802900260ec40448313052641e4147828d06a60d6c15490ad20b61aec17a8053101e0b82189c089096e12c4897826f023600a400883b10476215442e885722fa2014410916900aa444c1f583ed09ae11340448e991d3a09bc03e80eb0ace116c241867d0d5617bc3ec85750812142c3cc853c843f004400980150052021425884b7014a09bc2cc857f053208ec42e8821043e20341378029053208ec42c91e110ba20a442a917d00220c947368e69223644141f583ed08ba136418981cf11150c4e0088312864b1834211883907f20472189ce6d1cd2446c882856707d60fb422d853f0a8e135c3d1876d0fb1087e13780290b320a6411d885923c221744148821107a215446c917b023612dc25885830b0200540098419082e1554226920d043e03ac5918457221a393c2b3851d090619f435587d9062604fc0da80ab0a8e1df4323431385ea0bec84c90c506320baa10fc5810026105c20c811b096e12c4014821f027e01cc0da81b9036e014c028804f07ea155428585991646115c728910d1c9a20dc0f985670a3a23b42a3877d0f461f6437d84cf094215e435b82918c861a0433f8912843f04f46a540a58236160c2c085990afe0ec48988fa71e4e0a6465880a4823b022421180b4814b004408e91f110aa23648a6811b0052004c1d880a520b2014c4028087011241dc88f84190a16047c14e824d0aee171c2509111098a0fb208fc0130519029600880a4823b098482c80a5a3a20a74154894920ed02162c185810b3215fc10f8b83202640547648f3d201a33b414c91f110aa217442c917d104220a48f082911ffe106420b851f0a3a142c04282611f6a474414e82a912923efa042c44d1e7a40348be82911ffe23648bd86af1abe356c6ae8d610b0616641d88b2308b2115c1fb8ff70cfa015403980ed01de1aac3ec86fb010a047440284a1014a132c323864503e61e043bf86091225047637d900d0ace3cf46af8d5b1aba3584090811d09163f440f9883707be222448585750b8e157c3228fb506260c94055832314bd02161d8811f010a20121fbc56709062c8c0758ff700aa01ca148c089084620e42ef80b4843f15fc1d8821f1d963b3474f82990d5e12bc1fb8ec723e2215442e885910ae45f441491e122d2324c148867d0ace11e422688390c623b0a148c5810b320a442118ec30832105c28f850c9927098c75b91d1053a0aa44a48eb88c6345ec2cc867d1646159c2418ec101d6170c4298631016a001c1ed450d992e324c2cc8b2308b23b042e185ed0e4a3af4247c18702ea083a148c6470c8a1b649fa421f8b0616042cc857f043e0a44247850d200609bc14c84170476113442a917b241a11547fd450d8b0616042cc857f04de0a6411d885510ba216442b8821105247848b4850d095e3ff446c917b0d5e159c31a8ff307d60fb422d845d098a136426b8cf11a8a14fc0da8d4b8162001c03b4d458a16128400480729a8714f40d385469a1b14f42a381a70a4d33c62578ffd0ace352c6a780eb090619f435587d919e2190c2ba85ee99e3352c6a7877d0a7a151c290888b83b2083a31ac055241a01dc2efc44d01d64fa2286c26f053208ec42b916910b624ec42e882910aa23648bd84af0d5e106420b850b0aaa1134906850d000e002402984a107ea13141f68ff50a3a115c2b385090e36177c2a381b5016203ac241867d0be9177e38d877d0fde1b8c3ec82fd0e763f62286c26f0532) (ReplayFast.packedGroup 6 0x341a245c063241107be0f78e250aa615545fa854109162da40ef8d608917154c2aa8bf50a8206d40f78e2516ce110468c80371b663984245841f0aae253c45a883f03be358495b81411cee044c2524bf583de38945b384411a3200dc6d98e610916169420f860d0efa1ea474b8bf5129e22bc8f082990c912fd625f84b3222235825b3c5550aa614fc29e848b03de38946d98e61083e077c1bb8d6116d2313c91c8bf483df36cc730848b03de154c2aa8e911cee2d9c24384471a32108c21c853d0a7e313c0ef83771c8a2fd42769290888f154c2aa844703c214fa5b3ce911cee2d9c74b848b0c5a1f143e98ffd096e12bc6b093bb1d093ff62aa84391ffa3132722ce911cee07bc10581fd1d0a06342638dfd1c893a462ab8555094a497c00a8583229d2d9e5b385b91d223a141d98ec1282b499c9fac74725153b062dc93fa9d2316e40f7820b03fa13b42638e451bfa4fec0c64dfd8aae15647264dd58afe527a245c48b1a323a445d8c44b1c9d122e748848b0f4a154c2aa8493887e14f2245cdb31cc2022474887c50fa63a5c6ea8f3b1cee122ca368e250966124c01b85a918ea0bf44558dfd03023a143a88bb089273cec73b946d1c4a12cc6d98e610b5600d42498c7588420f12249c5ab1e7639dc35785530aaa22c449d8ec10dcd122e79d8e7703de1f143e9848b092631d49ddc18119971d4c9454c758aa6155463987c50fa63a143a884f318e92ec62ac855703de131c72290ed1b1a23643578db31cc20ebc24f8805009a014c9048ccb0b7a05f44298dfd07f61c9c17e8bb09bab3a5c9dd8d610066375473b93f5232a22c48aa8e25281f111472753f582364fd401985530aaa05040da87ab0a8137569fa85570aaa0ee48fe84a51baa005408982f922e605147129195116245529fac5570aaa12fc25b8e251cee45cc00a84a4a77736cc730841d08424bcc712539d873e0e0a9c5c58b05d54d761e2931f132d4d062ab85550ab21054209801f0b1e12aa6d9c5570aaa36cc73b85592682106c00f84a4a68336cc73b858f24bd36ce2aa85591b66346493bc42d23d536ce93b8d611d323a449758db3052e183c1d885530aaa077c9a0877d0f523a5c2d1853f083a10bc3248e25124a12cc4598966a683154c2aa8540a64310744eb52eb8aaa156496dc09f0c52106a962c12925731b0c1765277a4ee3a4474cc42b1d3149de93b92b71c4a4436213910ca56f00cc08d83b1096a2fdc4b35277836a48ae2a98555085214fa910c77d0a8144ce00c80c09d831df476051119e7639da7fec5530aaa14fc7488ffd1c4a4434730842303c23462886c5550ab210542099105802616041e84ffd9ffa107c730507786b60dea637c5570aaa3b8262fc35b06f1315e13093d898971b0c37b43fd81aa4d020f7c1ef087238941fe8b691ac23cec73b84b31d2e2fee2a9855503be24de3d4854083df0ff40f789371c4a315c2aa855313af077c29f43fd83de0ff47128439126f4dac959926687fb0ff473084290aae3ff462543fd8aaa155c635855318da156462f89d707e60ff46258bfb18de198421f84411d2234644b38037116a20ac49b87e901663fe610a892b0ac52fee33e85570ab2317c2aa8c6b07e6312c21f84411d22346401b8b3f8532352a0f7c5530aae07bc21c8e25167e0e7c5fd923918d92cfe59f8c5796d2358259fc1811e762cfc7424c45a95624925fbd22102812de627c8b5791e222b20f7c1ef1ff241dc19886a30aae1564622855318ae3a4408682c305822d5c68c8bf716f20a5c3f69133054b035433382a4a0ef41dc73086a31d22108c0868d18a0ef15542ac8413082a3ff42c0801307a238927fec5550ab247ac74c8d19084a3a427fcc5590aa611ea59fc4ad1ced07be0f78b3e96d312fc25a8e9716cf3cbc73b4b658336462a59fc5530ab211e2599c7eb0cc2085c58acff3073524de3f492b912574b1434541ef8662154c2ab85591ff22d9c5b28b5d0fd21984345892f126a24ac49b8885120e21c445392b7167e0d241a78a9516662da40f792b916293fe621f8e91053234647fbc10d1feb0e7c1674ff3a5b6228a7cbc0eb09013d563b089511d774cb43c34e9fa90201f26b1c5570ab234642cf8e9f1a223d547cb8fb71ac61ca467a803d078622d4411817d19223aec7dfc8b5104620326b1ce9f1a223d547db8f971a32167c6b14fb7895a3cec6854f979f2e34626b1cd63123a22cc01e83c29f2f09b467a826f02fa32427aace9f1a2234643e287d319be3d5469287511f231c8c1808ba09eab337c68c8e9f1a2212ec3e287d31f221d6401d859f078622d441f8f550f4e0e7c1c181b502813e4666f803b0b3e344425d83c3116a20fc66f8f55028a489436182f519dd3a7e74f8d189eab155c2aa8113023604646858cef0d9a12aa79dc5570aaa3c3a79ac4b31a153cbe360925e9e1f04ac2524ee1877247f274fce9f04da33d4137818919213b2e3d58ec183be150274fce9f007a167c1e088b5115a217c8b48d630e363b0466f941d1a4a3b0e180823c9d8300f42cf83c1116a208c7604eb99d723402760c5570ab205fc648880d1d7701e468080531d7343b46724e9f883a393a74cc5550ab239a630e84129c9f154c2aa87ab0a79393603183e89ac7167c2ab85591ae23404876914b19c935763ef878c9ab702ac10887dd2642))) (q (ReplayFast.packedGroup 6 0x43c214847a80af0ec430785a10476215442b917722f6214c8b4827b0d6e1acc2f7867f0d021ef443a88d3054e4f8c02b83da89230ec43078087006a16842ab85490aaa1564131823b10aa215c8bb885322d209ec35b86b30bde0a7c15086810f7a234c9a28b5f09222d7236bc05310290f361819215016607bc1db85570aaa47f49a08d37083a0f342138d40879b511c01a85a107560f0430788ab116a45dc429885f22be0b5c8f84303a42a183c05992eb18e236e401a81ef0b42154c2aa855906064d0420a8413003216242c092090ebe2204739886704da098c36b83cd16d6191433e847f078203ac45a882b296d220630785530ab2217442c882923c252dc95b86448ebf10941e680350b423834a128e19075a1d7c42a8e7310ce09b45b5475f8c1e45dc429915f0d761abc1a98dc9258a38c236bc087124245dc13d829d23a232740be8d768607107490a80b325d631c46dc803503de16841819421105620a445a885d1ce6219c13683c1084e2daa181c0b318e2485420e860f25d636e401a81ef0b42154c2ac8427124e1914324867d060621744148f97296d0c0e30780350b4239cc8f8886704da17845b583ab078222ac8bb885322be1d7c16b86d703320d5c18188811129249e01a85a1124a249c459885f1ce6219c13683c116d5485605992eb1a5e077c9154e618cfa12026dcc299052636e2638ce9901652cfe0da853e878b0f149bc80b68bbf3984456448d84224af2059d4570166485459f85df091a108c3068089075e00d40f7859b1e763384739826d04c631c4a475435a2fa20e2638c1ef0f8a155c3e9855902fe1d440be8e07286a37e46f98d77095e43b463884c71bdd523e433859b1e76154c2ab85550ab2330466c8c9d0d5e43b465a81df0b8615043be88c2a8af2fec0594ce18aa6155442e88591052523a5b5ccaf02fa37aa246c0350bbe2fec0f78f3b0aa615540ef8b6b1976219c42e88b328ae12325b5cf3b1cae07bc2cd817d1cda1abc0f787c50aae1f4c2aa8df10ea609b439282fd04762dac670548fa3c202dc3249221836a4882a46c1b50a8152262e2805304d20932733c43926d5177e01a947d19a207bc2ef88b510be219e2d088668bbf51f46688e6703de09bc2d085df28d202241d785a1100a08ec089885d1052522402486fd1c5552262a98559029e06d405880b701d6107423d54818b4208eaa3ec04128da006ca39c1df029d51b602091bca8d3155c2ac805500a6519e72590ed1b252cfe90a80b305323cec01a85530aaa077c5fd94571cfa3a7435781ef1c5616841498db9167e12cc458893b1d3a519c1cf939d06f21df41ad86e705ee376aa33cdff03de1f143e98e9d0ea61c94992c2fd174148560598ecb8aa615547654b698c3e0a3a59fc1ef167e1bf472b84b31cd92cfe2a9855918ea0f14246841d0ecb043c23d46fd88420f02246ce571c2632ec73683b1096625921e7c21b0fda034e1cd91bb079d02ce6a780d3091a350401b81ef0b3e10841e086fd087e35a4044860d115e478445a88230aa6155405981b50a821df490a8641015219f43b2810f192e232e02a8074816710fc6b48d41006e07bc2cf83c1115e47844569169116a20aca2385530aae02cc07587650cfa17ac320871b0efa14246ac87230de635b23b2c5530ab2120237ec48d1a8200dc0f7859f08420f0445791e1116a20ac04485530aaa156429f853d1c9e06d43be8d690166183495b8640891b10e424684231c9e35a2332c5530aaa184e3d4853c891b154c2ac847908f630141618153a4722f8a069cd4f03de35240a980d31a8212346b485b7088a155c2ac948d07d112362ac855721da34ac6fe8c9700a609a40158b691aaa02241d794470b36183424688551ce51236402849710a5034e6a78153075e07bca23859f006e10841e088b3092635a4306884f0d5a497c6aa848d01a5124e2a985550f56124a069cd4f02a607bca238421006e167c1e288b3075e213c3b29447084200dc2cf83c511660ebc42788ab22fa02242028b3f0ab2155c6a490ed1a56511c64285490cfe1a0413188ad22d222ac8a685f10dfa244c44d845301a6035412641539a92232c6a081ef02a637f464b4153884200dc2cf85590aae35248768d2b01120ebca238c850a9209a40299325078235b445588ad1e5e45348be880522d23554127840702a604842f885ef2952184c3f18664919702241d781ef288e154c2aa8b690872355429e8e4f0f5235a46b6859b0c1a108c35788caa8af10e429f53258b3a014c134802b01120f0445588ad229a45f48b4824f049a101c20185f10bde1c0406a86630c261c849928452a88f155c2ac85c50b8634ac8768d48a86b50d439287231bf150d674587291c0d235e46b84508eff15e42ba877ea63b034410c931d01ed50962ab85590b8a170c6bd90ed1c1938fe2ab85591b0e43b471f541d84de2032a0ac5570ab236648768e52a777043c24052b781d619f423f52778f4e1952888c55718353ff68be88ab07813a5e01b80b7105622d41e04e918c3e1952742c5b90766505273bc5a1006a08fa730d1690bd5391609482ec9c4b1a8c32a49978b5a265a6d9d42126f2253a6b0c5550ab249da68cc5530aaa1ea421c853c9a0f016c2e383da97eb043423d4b698aae1554252925f0036162c904481791d6205a5b3c6c30252) (q (ReplayFast.packedGroup 6 0x178ca0a87531c05178e3e287d3199616e43ac93a68af30c342678c871ad209b42d08c6f1c760ec424585dd007a08f442e88b30bc6321402b84b50af2259c71b8e991c95178e01e85a10aa615641e0841d020e11ea2dfc03f012620422bcc4b518e90c362458d7d00c2082c3e982d1061a0cac12d430d891635f493092ff061a168417a829d1afa01841548da90af222a4642457980720a4c043823f10aa45dc43c827b0af216fa186c5dd02fa092a027c5dd0b7a17142e1804f1bde122c186824b1916133c2f1817d1ad1322e2de85c50b86013c6f7848b061a321c90a8d68990f122c9bc430d8b8a170c0278def061a16f46be881785ea0bec26793451ad1013e2e285c3009e133c18685dd05ea0bdc1258bfb2829178e178830c809f013c2768071041607f42f181390319178e2ee85c50b8636e2027c5c30b8a177471f8f9728ae170c2e2804f0bc65052267c5570ab248aa027c5c30b8a38fc7cb8181288e322ca128031190e17042b785770a923cbc71d84b502360f0c45588b511b220fc411849d093e05040cd826f00fa01e41088051009e205c2674f978b861714186820b0aae1f4c2ac85dd1ad23e5ca0a920f04960bc490a90ed065a49ce8a08d72a41f01c49074c8b861a170c2e285bd1d72322c6b482fb242b0c342e185c50bba015c1258c8505e215ec6e64f9785fa0c32645c5dd28ae16f475c830d0b8617142f194150e8e16e437a86c312230bd46e645e386020c362e185c50bba3e5c90a8e3f031237bca2b85c30b8a0c34a0a85bd1d7235f47cb856f0aee155c2aa802d0e42215442e8879107a16fc4888e3b0bc61292488c11b096e0512390c26f04790c362e1830d284a04e42e292151d0a38fa186c5c30b8a519c18684bf096a4d04a0a430da8ce170c2e2856f0aae156418690ed24e635cc6378e3b023649d2186d467007615bc7cb85c30b8a0c34a0a83c3115621e42bb85bd1afa16fc9398dcd0d860bac2f1c01b04b516fe18283151b9a046416f430da8ce00ec2e185c51f2e17042df856f0aee16f495083c30e42178c45a8823061a35f49048dfd009a01e46f7430d80760f0c458893b0dce0cc464385570a9215648768c8b122222149398dcd061a0c545514c8b8aaa1d845584c878aae156464590ed190d519e2e185c5242a38fc7cb85dd28af060412553799afa4d16030910ea6833cbc71d52b7887a4aba921c039028948565cb85c30b8a490ca0a8f2f242a38ec2569424a487170c2e285dd095e12f49218e3aa42b170c2e285dd1e5e38ec2588057287e32127cbc5c30b8a17747cb8e3f242a015c64292b71c764d0425684af284a50fca0a53418b8a170c6b485dd04da3e5c71f87290fa61f143ac8af8a57b077429f52b78bba4854921cf3b049548ae6e690ed1ae5485610581fd1f2e465609c818e9f2f46549078f969c77155c2ac8d8321da38ea7cbc5c50b863e5c2ee8db8a41f04e493351959f2e31bc2e18dfd1c7605fca23920f0072046c2b785dd028a46544588ccb07865092665c7c50fa6502c665520f8b86171425a84b7284a502ca0a4f979f2e082c3e9832b0b8617142de92671bfa49846be4f9784161f4c19585c50b8635a42b785bd04da05fc6f7802f047a21744108eb91afa01e4026825a9d73155c2ac83e69bdf155c2ac8cb521da32726dcc24b0252015c1e58c849ad3155c2ac8def21da35da6b1cf3b1b0534be02281db232132162ab85591d7131c68a6881897eb098c1378c9c97631a8c1644b5f81260a3248acf3b030237cc178857b1b9d213e10587d3228205f4196449190462302202c24b00ae10145d88cfb09224aba202c0571762358a1e6cd6319f5092e02b8cdf04962ec46b4424b80ae337c48a8405049635b45af81ef288e16841d7884f11660f346a0803d083e0f021e6c057088e337a125c40503de1684a23805719be0f342bf85810b7235041d5803d16ca353c20f83c1115622d48bb914d10a6217c5fa8d2f071634ac131823d01260a3c146829d06b634dc16a824a97eb168414a89330476219c14e8263192e4bfc6954b658aaa156404a841a880b18343078d4f25d634ba1e6c3cd00ae337c0f7840522b23502218c5550ab210c48f54405880a24566b08d4e880b00f41d885a1288e32142a4841f078222ac45a88af22ee45f4429885f23c21ab435b86b30d7634dc5b2844116d634bc0468295246a24cc20284070c8a067c1ab86670d0224525b5c09323112d9600a803f05da325c433829506b634ba5afc5570aaa1abc3588b5d9aaa3b8469b4927888214fa469c5530ab211045fa489580ae154c2ab8555185a29ac6138c290fca2d92440c6390dc1205609494728f7b0864907462f8b365242248cd63087633ea1e6cf2f1aa90c0e31785ea81674dcc1e04057816607bc638921500ae35a41e683031e7639f21e6c5570ab217142e19466860712449758db9006a16842aa85590606181c209841d079a3344433885d116625043de43cd8aaa15642d092eb1b72124418186070826107401a83cd0476217445983c10f7b109c71543cd84da0f32248d2eb1b7200d42d088550476219c1368cd1079b05f46ff4303876245dc42992430d761abc1a98ddb258a3a7202bd21501664bac6388db903de0c0c1e685590aae0fc464294471aaa124469590ed1a92021c01a85530a92015c1378c970ebf) (ReplayFast.packedGroup 6 0x4ec1e188af23c222d442f882b115645dc43e811b1912245418683ad009e15241378ca900c232146ff91f1084a0a6417a8dc1190e367c317860f010e48c4a5b94210d661adc322827b100a06640dc86810cfe033c02c9204990f0aa41ad92ff0b120a2a642c5b50f4e38942c4861d0c3e47446f88d9f053a0a4c49949158862167c02785dd007a245467a805702760f0c45a88ad10be45a473991a90bde37fc6cf867d124f16d430f9276922b00f4218859f061a17743a38181049604ec1e188b510be08f417a8915124e39cc0c48ca527123342493c48919dd245601e859f05ba17740c0824b11ab04ec7df83c290fb10c42cf8f2f061a17746858057006604ec1e188b510be21f46f9874711aa177402b8033124e08f246acf2f04de235243ec5dd00ae00cc2cf813b078622d442f826d0066252a218c2dd0b3e10c443e813b00760f0c45a885f122a09b44a5c2fb0479245616e843110fa00ec2cf813b078622d442f830d1e5e37cc3a389150e42249e17a84891b9d24566f988d58312330243ec59f0bba092c79d81811be600f448a826d047a525c0bf8cc090f716d491287a70b1e1952218c5dd08620604125803b0b3e04ec1e188b5107e0c3443d82dd0076167c09d83c3116a208ca0e487b83120604125811b0e8e490c17a8489194910c6218826d109f0c341378ca905c700fc03082e28863013c2a985590862043467644318bba04ec5fd824a87730f0420e92bc861b0b741d6804f04161f4c2ee83b91b0e10c402b824b19ca3cec2d08d83109e21f446a81811aee0cb413691411ae61aec43d8d7b007a101411e8d9310aa0c3442948d59b3212cc2238d7a90fb0ee46c385dd0862092c42785a1030235dc136887b1af600f4696487b8bba10c402b844719c9213e4278d9905fa06046bb484f84161f4c0c08d77065a0bc49394665836a24da218c13b086235ec01e859f0786199445a883f0aa615540a081b50a82213c3d48d98909f04ec2188d7b0b3e1994180927489f70d6c1c0443182720ee46c38e851b3216741dc8d8705ba1f142a985570fa617742238ce50a1200cc38d8753031232745fa925487730b7410581fd0bba13b41dc8d7b086204e427d818c8863155c2aa855900ae092c6728f3b0862360c6c084c7181e309c1f9843d18010ee616e804f0bba167c01e83b90496358c1d684c7095a0f0c455917b11b21dfc1ee885300aa1abc35d8c9d1b32213c6b943b9807a167c16e855702760f0c458893b0772360c408c4c718350ee62ab8555077119962ab8555023604646c18ee11ae517b600083c287730ee48fe8f2f1ae6510c6cc44fb808604ec27687c50fa617749978751184636643918d8689130c541ff427f8f8a1f4c2ee830105f60bd413f8d991c0e378c18a81890ea20ffe1cf835084ff0bec13f940b031237aa13fc2f505f604ec16e85550ab20ffca058d7b1bd637240308315221e31bc36182eb05d209542c48e19003e0d4c1ad829d08363694709808d0c2e0e7c13f835110d61c6c47a84fa87ff502c70f413b85ba04ec1ff8f2f09120bec3328e191bd617b425881891c3d199679784bb096a39c46818df28bdb00e42d08caf04de495438d922289130ffc01c85a102760b7424486650bda32ba332cf2f0072168425a8cc10bdb09bca50872089130ffc79785a105ba154c2ab8489097612d473881891be609b4719871b0a1112261ff8f2f0072168409d8e190962387c0c48deb04da08f4244871b2515122642b91690b42013c2a985590bda19f49dd43ff8072168409d82dd075a013c2ab85550ab212246bd8e31060212dc70c83b923fa129492f8dc90226007c00d858b0d5a163c20d8e1307fe32bc930830523a20b7c43d857d0552185c6d244898072168409d813905ba0eb402785570aaa156425f92711b320ee48fe84a524be378c089801f0036162c356858f05ea106c736848905be0c1412d43ff8b420eb402a872110aa45ec402885307fe4832244c87d10f622cc2be83c10c1a10747278e9c82770b74244858324be111c733813a898310e48b8448987660b742ab855522b204ec2528015229d04ee09c813b198212dc2588cd91d0a331209dc139226a44341dd8055075a013c2d0826f101a495440c88230b0a1c6c8bd891f10ae48341ee85ef0e4213c437f87e306020bec09d872d100a252c46a84c10912214c1ff92231cd9111645f885c861b181c3068b651b010b7616e85dd0496015c64285530aaa077449342dd861a37bc017826f0b42155c2ac8c8705ba38ec25b84b5282a11148768d7b0b72164ea6583e8888b3834332943f221a10742228c851c6e392c14c8e730112183467042dd9022155c2aa83b923fa3cbc252925f099e505400a801b0b160bdc16e84bf24120c147068d7d0b2609748b98c85053a0aa472589491b51321e408830d1bde00bc13785a1190e35d2408c11b0232204471d86cd099d321e6438e3f06020beca0a93f51ad1321e1868139102f07f4105940c861b043c6fe8d7d00c20c342c585890aa6155c2aa85590bba120423d867d083a1a8c0408e4b00260054014803f0082010c20d84ab190a092c7068e371c760a6425a8d4a9023155c2aa8113023612ac71d45e383b64df22bcc2ff1c050c3618684cf091635f42ee8579102e36e22bcc30d099e321c6b4848b0f8a1f4c2ee85791c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x7040f181c2a88700e411d5425860212fc44a541d80020f02a0bc06904b550461a78602a68f02449a3540d8c7618f460553f583620dba9f9c06d23a14ef68fd807ca64701a499153bb8dda0e0a9d3c63b0c7a2bb28fec05323f945e62e2948922f217ba9c8c1b1034e0e029c4c06b09b20fb29bcc35d05d94d763a385baa26700448995277a4ee2cd41998b40a6ab1bcc2dd5347839603029a2c41f128121a68f1894e849b21a4126534190ca22fc40d53238636096a98bc8a1110a4f2a977c503271d4af645592a7a2f60f72950c361051d49de19b8341165949ce1b98a9ea4d30784063522b8e4a44ba90ac5670901483e00f80c0a3fb00c48fe520980c64932902c429164547f603b91fb128147ae94185648d0724c434151cf916635da8e0c093018931c687f912108423ea2584c03100a65224638807695d32a6c574863f161146a622b91cea33f018c1f54cd599aa0f028ccc019051946162cf937499b700d466d4c939e5e324a8b7c2ff282145ae14b92689f7f16948e046fd806e1bf27dbc03728813e5e01c94169b7f0bec6df4f358fba4ef2739d3f3233d396e17c91849c9f0e4c8b54e3f897235c2645c131191522562d688948e4316843904e37820a4e82719c0351ce5252e01c894a98eb00dc63a4e258b3e4a9a3adc38f0eb5334e2e28cd29c0703549a34dfb833e4c5a6dcc5ad1b7135d614b8d7490cf00bc433484984d221224bcc03d12f137be10992ee9b1b089c99149678756259a4b2c3ab12c90c361868d8c9b7300f41e04da9846208bc6c0c37b070606941b74d778b3e25026bac08722dd35ce25d83c29ae316a41e14d69a30e053a6b1c717272135862d887432511352e2e485cb0fb10fe62e783f8861f1c04187410b8882007c00a810b03ae030a696c06b07d1347e310841a99db17441f547d78fae1f442ab816709d233ae033820e99c3338417b82f51ff533867e483012131332e66590ab06023f42665c2f705ea405264cc3f504c6097c6fd4c8da4ba44e412d4c8b840a080c644d34305d90ed62ac80dd041d032e11683b50bb2032a13fc4f304fd321e338859692d71fb44b54c858c761f74344445381a219842294b658852245604e851f0831225601e935c8d67024c14746658fde1d42218c4b1097a12ec3328e30880b08540df43b99e6a33ea13fc7e5276d04ee35882de80b3346402c82dd075a013c2aa85590bba09fc2cf813b00ae092c2028f3b0d660ee46888e891ce2374401e86bb0862214c45583c1083a107c8f58e5a8863181c3068b651cb50ee635985dd0276092c79d805704fe167c16e83b919de342c7db86bb0242131c01e8c8c87731acc2ee813b04963cec02c827f0bba015c12582dd086205f42ee824b0b3e00f41dc88ab116a22b446c882322d2245444a941d198232945b3c4c71931225638d824b09e2077444a43b98aa615541dc49158b3e013c2f5867d0f9b154c2ac810d09011dfe3e682051a5e0dba359c5dd0276092c02c8057061a450418a84318fa617743e287590862234c688443188621ca44698cf48863154c2ab8c2d187213bc611413b8d6604ec13f859f00b210c443e8dd088630c34218806104fe04ec02c82dd0b3e00ec1e188ad22d222ac8bb85550ab231bc3618e71023649d417d8df909120c54887871b04aa0bac17485891ae20a7400f835b083608cc6d789331cb51ace186843100c209fc09d805905ba167c01d83c3115e47844569169116223cc45a883f115623648bd81390da2013c105855303fa1564087848108f633b4040818f0cfa1a8c20e80150bd61acc38d8489122a49d417a81411b9e376c263849b0efe08cc27c93dd0c91245608d81191b9d21f608c82f524e91ade1a4818e8d67155c2aa86c1095510c609c805903fa082c0c6427f80b2082c0fe84310272063413f86659e5e386213fc4310276016470f82dd0aae131c13f8bb48863016470f82dd0bba092c79d8e19098e168470f82dd0aa6155c2188caf04de00bc6148c1b09ea4952218ce1f0f8a155c3e985dd02fa1d646f5872904da2bfa02cc5dd00b219943598e2b080a199402c86b31c5616d42d08f2f1c3210c409d811b0f4e1adc43e82fb05ea37ac6e4874711ab1b0c378487d8072466411e46b78aa61554a4646b380b219942d08f2f1c3210c418682dd075a013c359813b023600e435b823b10aa21f46d2891519f63584709808d11a9245602c8665009e0b741d6830d08621684359813b10fa369401c8f2f1c321adc11d88550236021c46ac80500aa32bc13f8d7490fb00e47978e190d6e08ec42a92eb1c26183442986ad0d7637241ad82e9062a37ac427c2fb15091ade08d8299052a33ec6d2809305520e2c144860706a60d6c6e486bb05ea21fa359c5dd00ae092c67d817f195e00bc08694a110ce0a546978da48ccb19942dc85dd27f6092a332c1391d0910c602c826d086204e4742826d1bd609bc0c48cae8863177402b824b0302213c67a405980b210c42ee86b311aa1adc48a887d0b3e04ec01d8664922b05fc12548d585ba167c2ee803111aa015c12584051a3e525c11e823b05e20a546778b6719d5235601882dd0b3e235235bc59f0bba324402b8033129604ec9aa46b384da0162332c11b078622d441f81410aa6155433240599a0601622a4c6bb0c5d01662ee843119ea015c01982dd0b3e) (q (ReplayFast.packedGroup 6 0x18c0404789842202a43c455b58c4a104aad9c61b0ca9226e44d8876854b0a949d5405980b207ba985c7eb26160e620a4c5ad096a046c6c44143829200140a155b1a8220b3aad7c5cd0bfd56a62d785890c36481c2fe5479a8f208da7fcc7e91ff1531608d8119211517262e494c4aac7115c8c6545b897e516a6b9c02d1ae51bf62cf86fc9f6f16947db4e3f806238fa390c02f0e4138ce2d38e32a91f1c5ca4753f38bb24fca8d4c6212351235e2a888d6985b56a4ab18c3909de30b25e9c6790cda0b1a19ed59d17a60cf41a28bcaaacf434c131903097a72f4c19c8bf099db116c676468f8d1e559aad6c26d04be414aad5c263206d558ead484f52ac556a660f8c2309e6306a7acc299052a3d62ad3c621082541d683a8fa4ab4b018c67655a38b9219eaad0d0f31fd212ec256900aa8eb16dc1d9512780c255da7d0c5ad007a51d249ed127096a4052374d0fd04c6410a21bc5a9007612fc49e86e88193025421b80c89ebb3d747d0559fab2a4b9a963c5d304ad489e30b922712651a263f492c70d1156765638adf06762ae2acdcb4d24722ce2accc4f52521565e7d99054ab2b41cc7515593967225ac5a65591958e25ac56d558f8b4201544054f259d62099c7504edbab1e3c941338edaab1f09c41329056ab1b5634135825f1db5563677d82612069419e7bc829320cd41ce14c9072aaab3c7c1318ed69d470a64751507384c255527d0d07305263e82973d2e720ae098479252e784de098c76d431186224b9a96ac21b042a2982188d2d50621522e046948aab1712f475f558984c23d42ac3c26b04c240daac2cea104c63ac2ac1d145251956067eb8fe509663f72abfc345067a2cb293ac11b096a49d2abec997263f4c7c6dc557b89664802ab9c02f00ea201c11f4ed9a06655cc136825f1db155ceab98ef8a06709ac1378261206555e62d085a70b5a43eaabbc5d323a155d62e982b123a155ce1318ed0aae31714ab7c26329052c261348b08aadb55b425f84b521a155b685d84b721653c0681a829520313b167808ebf1d8a12cc7664f019e0212fc25a8f1c9e033c2425b8f00aaa70984aa9556b8d621b9aab4c6af0dcd559e2e495658b5e17faab1c4f11851558677b82612061557e284815f09d555761a28be2aab72b7c57ecafd15a9556656383cf15b5555e56f8ad509ea2b6a751c2951d45555614a8f42a0eb0a4c83a48ed91da3acaaa9c05310153d7614a8f5c901700bc405823caaa345140c9554f895a12e478e53bd928200c49de554daa9643dc87f84af21e1552eaa584ad097244a2aa5d12f0966448aaa4c03b097e4802a97c6cd2a5d551e14a8edea5d30a548304405842a10127f9c7eb1fe64ba2aa2c18b0322057c284554385324362aa0d3b50949507e2d6941e86231fac34442a3862221d415152d38fd24b4a9c1c29327054bbe3e892eeaa7f16d446a51eb8dbe4e3213fc7e509e647ac13f553d83fe081c0509144aa77188422b841283d30c3c0f48356a5af086496b55398db213d49c6511b9f46108c88d52d781564b5a443d1df16e1093e02d824e90eb21d44435537807e030a4a8c6db0fb6085c1a08951276f25349db55358a06063aa99c6190ca554c64948782aa5f04d4254552daa1e13aaa4ec05b29394bbe22d92eea8d70044a35440583321012a95d0d91eee109485b55298fd60e6aa93c4211fdd549636182eaaa470bdc7e955218ba20f9aa8dc57f2a35411e2e29046aa3f1f9c3f58c3caa3b2fa45f884f117cd546e2c0867aaa33188420b55178122023c10755158022004c07455138022053aa88c13106ba0b9aa87c06707d55436311828caa170b4c9c355098136083a3ebc7d10a064bbc2e887d6a51f149c4818485251d541e17e912e99fb13d467e55058c460a2a4ccc99b1332165a701ce0311362292a55c5c90bfd1f5ea5587d6aa070d041e755018b16163c33d521b8332486aa7fc22d04620ca2a7ec62316bd254e4a98786a7034f540cc9380a9f7186432b4c878cea321a396c7db0db21cb2804d009095a3fbaa7cc1b106fd53de977919f1b1953d686a90b5084a3dd2a79c333079d53c60ae834d249d144e3b3819f0a2553be36086f48faf467c1f383eb27c2006c3eb94ed8392053aa75c7df0ab933f63f286dd19f953a636e86db15f51016202855ea97313a4a5c84e2a9cf025c14654e5a4ae149a6fdcc41184a1b745d148d19bf6234470148478f0e211c0de54e38dbe2e82a70c6db0db22ab2a65c6db299533f667e855ca9bf159c3a854dd86b60a2aa6dc7e50ac953660558a4ea9af007c00d80e8a6db05a41974d5da6da3572a6ac15709994a4e9498562a9a721040e054d186961d4a202d1d50809533602a8d8f092201daa65c7850f661cb2a61c37305d94d069a08b82a9771f7c2b254b982c612a2a5ac0af25b152ce2c28808a95700441f552d9842a4b62a53c7e90ac93a7e0178e9ea947432c7bc8f6d083e3dc2a4fcf251e2a108c758549d8b8e0f7aa4dc41f129d525e0d881a9095146a621691a8a92b00bc43380551015524648b914d1705523e0b4832ca8cf00f411e48b7916e2152a0fc03d283d2e0e2e38b82a8af44747d2842121f54de60989378a88f4ed4254541fa7d636e29c1c035296e507c11d535d8e9e4d723c4c19b27061e22445c74f0c05078e4458ecd05ea3bb20e1c13d0383) (ReplayFast.packedGroup 6 0x3baaa56d4ad298242ac957908ea98316c42d99092a95b3f442d88fd4a92b1c34ae95479842e02a4add4887910e470aa23c5810b1e1bdaa19c26f292950a621c92b2a84f044c2545385a95a47c29a4c55726914aa69a182eea53b160c32951998d5e046c94e50cd855e4742836d187029e05bc954427986ba0bba0f2c0412c0903e61548279071503ce07981e501f1238e0fd82090319130e2b284c311c624027c2c0d1270a114a28ac56326be14527acc57f0b161bda749c25704aa16248cc4e2d887e194a713c6a30cb1388607395e3288d386e14480972a11385698d80f69bcf0d2c6e2c70d0eb124ae3f4892b2ba1369e28c84a29b4355b4ac04d3d9f4a1c947d44cf78fa2449c1964cb78b22161c32d4ca38f9213aa5bdd5ed21260bd47f84b2b8b5a168485b4b118b4a167c2d49130961f12b425c8f9c950742d486684b51fbd263e2c485810bf5112611795c485b3358c9f9948e84ef1c3419542478e1a4c0a11bcf5920da0a4c7c2414787222c4411b8277298200d416c8d3d048e37147498301028e2c5a123c3f507220bd42248247162d0b6613b8035298208dc58883f5071e0e449c98dc50892091c58b82f705e238b46f38863150d091e16c82d30486091c4c7947888930e441c98b0d05a62c3a13bc38f071a33dca1380be846f32dc67b94191b420a54224414787220e3ca198e150236051c1fa8393071a08dc13b8263058e386c710869d0962336c713423787220e3ca198e1507620fd40a380352982046c1c9823710aa20141238a8296232c4405f8cb71a7a0e3c58c82f519452c4659583f5071e0e4c588838f071a32dca138cf696570e3c1c88b2b196e051c05f8b7b1b8932de05182991b4e50a47134b7b87220e3c595838d16f60de417b81db1c5a33dc65b82991c4d59ae2d38dd31c65448e2e285eea1e301046b481c923454026804900f21ee12d48915009a01212ec25890f0991705741c88c8aacd305741c8871719171f64197836b1915599e3078648accb025441d534da69a5082b31c087100906be2ab8559035d4dee9bd8940acc3131c6c7565f821e0b22b2ec6a90901596e04981db021a4df2b2cc5af0d3a19526aec7df1ab94cf608d849f896e1abc24f495392a63f542598fcc92a712fc25a90a68ae30afc23e424d810e254c2b8856f049a09ea4a9c23b110621542ba917704f522de2d0826f10ce4cf47714883916e08ea0f4c33705a61d8c3ed86db12a6220c44881e8acaf4fcc07395eaacab08549c653c1a7821e1247cc70b09c523a647c88e8aca71aa43ac4677872619dc3ec41af8b9a0f9a0d5c1af0355586e01f961aaca3026420b564f82be593610e818ca65b1e1c9968e0e94f316d4329495f8a9e119453c439d92be229c1ce564b9cf612d471456498b9a51524a6c94d0e55591e2dc83c8ac8b464c3004cc7984a331c5ff56439d0612f46af41ab8356009ab20d641097212bc28b8e16ac83387425985171cdd58fe33694aaac7b0804293531383624c4a3b8c7710eea165aa42d48507b1587e2d4961eac77172c3878596ac730aa49f940038aa215340015637998612f464a5635806e3ff4b0546938d261f62b19c5510a9a023430b8408ac63162432b562f8fee58b63858750ac57010cadb56298a9a152c2988537186152fe13694beac4f24cc14e82c8ac4b262c36f91f0819301140645623ac460f0a201c3010e41000e45d917b118e22ac20180030781588e5ab84f6ac1715442a6960aac3f12ccb0f5621a5760f0ab0fc3c3257658762a6854f0d5e1262b0dc095004d58662a6854f09661abc4a792bb0931585e20e83c8ac2b153c2a584b109f2581c46c88eeac2723cc45e56118aa215343068400a8b315442a79458ac1f23cc27c560d84da252ab05c0890805582695d96078a9a153c08d849aac0b04ac013419d80aa0f62064c1db0191022e8bb808b04fa067440256038a3612a4252870f271d01fe03f924eac03183420355ff805601daafdc8552bf557f6460917b10be57ee48b88670c7a533aa54c053295157e63308ff8abef1c6c36c86f3225957d6282807c9137035444d55f387221c343ec40a5813e0292af5c06d2bd557c62fc85f70b2d57be00b8021018944e689c825cabdb0c0417b8fc6a9b302b4a6c55eb8bb20faaaf4c71309d14e6e1b1939aabcf2a7c54e86db150957969a182e89bf737eca718b970db6308a693c5ab1a4d538e36c94e2abc71b2436287d8abc31c3c3ec86c909d5577e2e7825aabbb1afc35e87d8abb71d1491155d98b6650ea9dbc2170fce4edc1cd41bf842202a40df52c18ede0dba931c7df0dbe1d8c931855c9bf303549604df59bf237d4107489f9082227c1cb40d38fd6086c06955d78e121c1c2cb52e3842e4b8aaeac15d044e1c34958834d031e4b149eb55d3869a4c0a971d2e301ed57463f493ccab9f104423155cd8e1608ac1a7815f271e3634ae5c18f008256daae4c6eb0cc901f638584e880f701f4000807a9b6710946d9552187ce5484ae3c5d50fb153a6a748ba115f21b7c58555c5845a0aeaae1c017003a0202ae0d24905754cd699a832ea7c7085c1ce489b8cce4f8c44d82a6ab7f4b8c07a52f182ba062a8cbc039047a04fe8cb813e81e3085c97880f09b3716d46cd8654ab7b1b04251493d927a43f2addd2f101f14c2e330930aab7315fc2c48654ab6f))) (q (ReplayFast.packedGroup 6 0xf6c2c4925d16ca105c2b486ab089a116424180eb0222043c107913b1dce01549068495118221ac41183b72bfe0954138831b20f50f6e03a8085084a108c844808b210e170c1d682410b36051c6e483db10d645dc42a84951dce018497f810f053a0abc154808120ba010471991f122d609b45bd86ad20f61ea40c19261256205743788581093f2d941074495917e170c1d6859b084a02142119089083a00ac02a920d1b1e113444d918d082a417428b808722d6422c24a881287b709042118425010a42241db92ff1dce03bc1ed82a120b90f6e042842508464224045908700ea4834460885f052e219a077c423084a0214844841d089a226c8c680ee876f0214212829d055203be6ba905c80eb109404284232112107484780ef1f8e01d481085cf0d5217fc2c094c1053223f442a917711b20edc20c94af0a16531424f908a876f108c21280852112006404f91d120ba087e14e8d7482ab189428e841881171154af54075810a10942119089083a01d422c83b7020211f203ac085084a03bc7e3908f0846422420e8155210e171c02d8075089a115c045905d0c52027c05294af0a161474a62908b0d52087c2418567211a131c2588d2107bd087e8458fc7298a051c6e4810f1dce180c8c79193211a43cc10f42a1813e18a4146408b884a021484786a9083a109404280ef1f8e00cc0aa908700ea1134043842321120a8414b808a8543016c2e383ad19562022045c457298a145ca628113028e372404584830ad20a7eaf184a88163583c45e408b889a016c2e3803301d611b459f80b11aca209203ac085084a0554843805b0b8e0eb40778fc70066370c2119089083a463482e8297010e183c1db847d01d6043c7738075103220748bb917b011620144138d7507b60454058829f054206e446b43b7810a1094354908e82ab0214212908f028e37242119089083a1154926801900d6105428f820f0ad62202077c425010a423c2119089083a03bc810864302aa2c8c1db908708aa493400c84149647026422c8414876f021421286430846422420e902102aa0edc04e8b65082a16242c0846b0bfd0ede21280850ad6051c6e48567211a108c8448569083a0554a9d83b71646422a0b3c2611c65055604284250ace42342b58569028e372421190890a2e147428f852d2116055422a84591a4d055621280851b92051c845908d02ce421c02d84c71a62081c27281551dce00ac40d8a6b118202ac41180749a6342348458dc9028e059c693d0871647131c10781471b92468c0b68ee720f600ac132881b0c97124440641679a965484926950f02ce083a321c085084a40840a38dc90846422420e93210a16145c28e908b0c9612748c990930d5e463c84684af28c6113422a90870b8e016c263864307bd220620e94628c971a5422b8478878f162c2c185fa876f578c12240ef884a021484781471b92108c844841d045a173c077908b0a2e0914a9d85832bc61b1435285690bf6471429e40ef8846109404290891b92051c84783c7076e192c077484b8a3a56d2371c51f039214fa325c085084a108c8448dc9028e0f1c77385cf093a454c38d8425010a051c6e48423211210743168599298217e4257908d0ace4d743a48737062641ec22b826b05fa1f64719851d10b614f449d877d0dc512763548602876f1094042908f0b9e08b409c842321120edc0a38dc9083a1ab435794ad2126165c31086252c8903be24285cf22a602142128ee70056530407782990d52180c445871b20f60bf469343c78b9e0f1c24e858116c91276030804125fe020406d91a2878f05f495f8feb0c01055620e810f0d5211f2077c425010a422c35785a3211a108c844841d0b02481484384c700aa3f241e3893904c209ac810907b0c961aa4272860318561c6c4404085883a4acc20e808501de50dc7e840ef88461074774859b083a108c042849d16460554077829904de3f34a1995fd01d659849068fcf089a4fa20aac41d2565048e14c88b681df2c8c02a802b0b36021469a8d31075a10742428517014a3eec14c826f010e183ca1995fb2bfa201407780ed0116363c0aa812310953f268bd88d907b21264226850b08250f1e01a94a11c650c0e26385c3075a1c8c25786af078e00241ee88bd22f622e449d8917121a0c0c3704b23810a108c20e849d07a24acc7e4449da5663f2a1e8cb2308aa0f440088013290e0faa1e3c6af0b86168c2638723093a236c46c916912720f1a84ac45507d5336e3548482843f015426394850935021620e8085002a45c20a0c30119b50216042821f02810d562dc86f682835604038841d027218b405194370792591c8b883550282429210fc0852b76560420e84231dd650dc0a0909e810b56ecac08423214e4254ac0841d0272108c31680a3286e087c1e48581083a2c8c8b88013010a105c852844d212d087e038909b0792591c10f9170a12b107492b909d09a242547759437213d4276775909ca12b495c2628eeb0b364252853d5bb083a108c25e84b1214e3bacb2390a0a12b425413795fd1b1d429e20e9647214d56ee20e85830791425e2cd909704de57f49064e9fa2f648320a0c59b00660a64433826f10ba3a7c41e8821015601e40048140ab0310742118ee8aadb10749b555098d823bae28b84a89dd30f249b591710b023ba40098085295e) (q (ReplayFast.packedGroup 6 0x33daadac5c50b42098c2f852938fa21f0c3a850f38e12176a5fbc03b02362fdc1e14303983a2f6c60d8303179d3fa67f490f3249a4a4aad2cb8917d22f2c5f5830317b156865ce896b1711562602180809d771f8475d8398ab031fb4971557581864c3c01f93e0aa8f09a47d8553193061dcc3bb95f0aa1f1de41be40dd81ce0d3c06e82c49437085410982111435536e118822f0ef20dbaa62c5270eda151aa60c983040e0384072819303ca063a58ac7eb1629194e2d78652a95b043c1674f3985323ce2a52c34f059d528632e88a3072d5216aa38efaa8cf1c0ca335477815a03d2751c6a91db123b675188ec911b223442b42cb8ff61fdc16553b78e1a0cb2996c6dd06824eda93cc031294943ae38083370e5931c6638927921d6108c7c349698fb64cb24a9c953212523a6a3388e912d14cde10c86f1015a4cdaa33c48729a950b61038462a2771f7c89d5427848237e29f6d531120134d669a84b9095a43425abc1ff031d0efe27f8b57077d4fae21090e2a7d3066c84353d58e1a1d529e8c7610fc21e1a63ac5ad18e94e061089380a75f4ebc9ea53c9815251da9c3c2c101014db610287d8a6cb349c7c0535f85323dd29aec6a3059d4d5e2d6946686531c341945345a2d65742976c1e1285912862a7854d094144660e0821125d9439e2d693ec935744644d590e708463e029a0d07f05ee435a4d5c41f1355093601a824c9f2700bc2d38dd3047526ae2128f92933746d46ba49839356260c119899aa6431ea437b531b8b4a4d12969c2f724014b468d283c2a597169414b864523c62502952c7c90f7e1d52127c5c7049d4a4e80884b52249493627695a0a487086407a4831843220c42b1522b842a1f7c27792cb26be15928e3c31d04b547161379588a377198496951838432157c8b5c9050cba4f3a8a9c13d0dbe211a89dd3d123764f8a853d31b07f942960739182a13b0d2c386839106560ca410581652aea1f6284dc34d26c9425e10e93b08f3f005400981cf03651e563cf87950fb1423e7f090b7096a433a265c455099542369c88365243d422e235919ea113175438b9454a10f08549494e63884a1084731505d842a4be2807c5d50e1651521e8c42707a13fae33695a49f97186430d87d89bcf16b46f34fc9a0220bdc7e74d5d8db235727ddc7ef0eb13e663f786f69dd71b042544ee9812e02643154ee78fa21f0c3ac4e098dd61bb42cb4de7807a4fac1e14dc3a45644aa6b2c7fb1bcd2bfe27a84ef15fd34d685984af217534c6698900f0972405a698c4bb097e44ba693cb0f1f3212cc7d14d218e16139a658cfed097a43f2655c08901692cfe01d83c0921b167c2e28cd491af045492148bf8962471a3c0c78122e1226e0af870b0a0a139a440c2150ac5209e2e78642903b18f43444809a34a36e23c1c61f0d651bc610c94da8c971e0c90b86848c870574a0b44d5a54a050a24fc71726d9125e28b952e892b0894978430385a64e549e4938681df17146584085a76a145caa08eeb09aa163c24f407585520a82007c425010a108c844841d00ea003c04f905d052e03bc2b58303210e044423d844d092a3b9c90688c110be219a24ac0ef022246ac00743b7a9b227da181c56b08aa044423d40ef810a10942119089001e026404e8019028e372420e820f01de421c22a8ced07b60fac2708589082614743ec85690d5611e2077c085084a03bc81084951dce108c844800f076e423400f807507a6125c39190932a12422c2638302892f09a4015859b24a903be042842500ea125477384232112090404590870b3609bcafe95fb241a45dc0774495810a10942119089001e02740a38dc90026043c96643db88aa34b21dbc425010a108c844807507b6003c04c809d028e37241db86431dcd0f6e2e285c32042022c84343b7805610940428567084642240078099013a006403a859b028e37241db85090e36123c83d827124aa421c22a83e8876f109404280750b36108c844800f013e4174307802b0ace007c00c841d098a125c84383ad1b1e0f6c46088b904d221b448690210d5a0edc7758494892f10940428567084642240078099013a051c6e4841d08aa1364704847a87b7363ca66917b01d6245c9ab8482801f0214212800f1dce01d41ed902104d2108c84486f120ba0a5c5464303884a0214134802b210e029e3258d8e801f01d4042842507b640842e2859b0846422420e810f001e105420b847d08f64fa428b85890b02163c33e852b211a422c8cf908700b6131c18183dd212645ec37789170e3617aa007c425010a043c211908900ea0f6c81086f120ba021c2e2841d089a1154843805b001e2074053890887ef1ccc28440a78846109404290890a3e07fc84583db2042421c02d83ad00ea1bc482e860f010e0a5c2e2859b083a22ec45c91e1121a0fdc84684e5098e309c5118497014e20221fbc56707ee350a007c3ad0a2e52bc2c792651f8e00cc41388c1284e003a413c3df098a128a40ec085084a0f6c810842321121154843805b08b2113403a86f120ba021c1d681471b92468c7e38033298a202445c89088de310740a38dc90c524634a2e8b65295e113422c90870542422c14e86f11dce190c84684c704c64d02378d20d23025222321c18525a112565b8825487b7021421284232112022c8438241083a055403a81471b92) (ReplayFast.packedGroup 6 0xc0417a8de285bb014c02a82dca47f004468d521b8d5e1ac470c8c6f1b91482e27a9280a3ef45c41e4801123ed388633c8559072638828f3c26d04d6527a350c70329a91a4e3508692a3bb0c04a9151af9f520a4c83c41d5a7e6358a0b1c1d5232105160a2816309c9469e2d8874511a9459e45888ad127645a48b3516592464c4a8aec0a92745451e7bd82f71ec53f161808fc4a28b1c2c3aa498181aa2602742c0cf1d094276b33915d28a506fe42081bea123165c0c6503f8b621bda81dcb99173a13bc5cb4ceb80d633aa80ec0ab23913d96054930c8f5f03d43d7934b10593d4e235846d059d0c46330863d06213d0e22191c081cb03940134f01843254e2767c19b042a1452742c219247d39a62d886c10e8a1bd20a2c4e31ac61c3c1754001800200240a24e0983f201743b44da7840a59a265bc36506f9324e44395eb291d207610a881c990f1f443e18752976313bc94845f58b9e17fa053c031014d17ce2fa856f0be52c5601680788ba31744ae34983930638220f2c98303c927564c1961a8ee3260c3b849d3930658ea0d5c983035506864c181a093a3260caeb49cf93064c524e6c9832aa127264c195829343260ca9e499f9306321a4cac9832651264e4c191ae9323260c922498d93064dba4bbc983250d25564c189549233260c90546c993062462300c983228d165e4c19144804f260c01345959306165a2c3c4331cd112ae364851909550b4e2118425207503564c8801700420a744c6833505a60b1c162899501aa0de44bb94db042626841cb860111490b4e4c88017131a0cd44cf85950462161c116839f203e0b4c17b8993206e271e1b986f6938b098c7f049c18d5226962c389c6933f00841218991802e08c41168991250a005c4c68021053a0cc41cf834d058e0b144ca89a501aa1f9c1bc89770732536c45289a10c03211410d899e803b0a5414c8f42802f272430089c1003a005c04089c4938318044e4810f138918061178231073e008414e82c5058e03541bc8383258208143b7838f0b0e16344e08697240e18024e0c39f00420a74162810d13812726010829d13920e7c9fc49c980420a745d8810f0b0e08b42c691651db1271e2c685fe90ff0464358887e938b08b4117958d052a2714130826b1e012716116822f1dbe097c76749c3a03a0a4c7a949c180420a741cf82c7045a08bc4e095950d464b9a4e0c021053a0e7ca0349bf9e8e098c7bb49bd84064db24ddc217073526e610a921a936f00fc97649b58ff642724d9c4212c6926be2d094be8b9316c42e447d7844e1f5a4d6c03d234d26a63648da684f304c413c4495869212524d3c5a12c1901fe0ad807e9347112c934499d8a0e57524c3c7072b9125f67608e849127260c14e8021207d1f6e3ed94ca8faf4bbc3eb465f8d82324a13ac26f2b1d086e1099350804b165401292571fd2272a06ac10d04360354116822f08ea32dc354810f2b3d086e10d82c32472265210dc47713450356010865f01aa09d44ba40d5912611bc23b823106ea0ddc010822d137226fc4dd821b0cce03544c382431366127c4de926f09e652544e0489386ee25f2439c5a50c81197e1bb8021053a0b141bb837508ee11bc4ce89a7004226fc4e389d1067e0ff443988711126227432f83970f5a4bda4d3c3772472270a4cec021135e26a415289ac92fb25f40104999a122003c7b24989815a18f49014987a756479c1534985842a48424bec29d0589197e118822d07324eac198865f130d0ca6194841692df00dca104591853a4772010c5910042268c4c38233135d197e19c9285136d16462ca85870b2216344cc896f134e0af44e189a712de086c4c080db0892043408782c10cbe08b41179595062227324b9d5ad2acd25c60af95f492df25bc4e189a7057e25c24b7c96f130925c6afe8021090125be9d588a51066086c4d3822d045e19bc35186a9057603344b9896f01ee26244c0496f803a005c4b78971131202044be4973845a08bc4d3866f057603343f680a3261a25ca4c4c0712c89261601089a72bfa12024bfd2c106f125ee06892e2861340d413190d880430c2423983090a6e0c24ae184710b0e16342ff8017004203042ca85870b2216344b9897b13022664054958492fb08bc47649758b2a161c2c8858d1331233e06895ca9147085ca944451868a17a458a43298a52106a184c9a72bfa08b411789c92cc2581415f866f057603341008973061257bc00e8017065226544bf80ad0d520204ac24329842e0ca44be80ad265603d44c4882d0cba14ac46788a3130a0fcc9f187af08a10ca6af7801d002e02042ca85870b2208b42c6822f0d461aa4b074309846208b41178975133a271410b80ad28ee0e14995882d0cba275444888a30a564b044e789bb0a9a067c3b393e3109a0d5c3f383970612274c19883291369561611691c5a38a5612b36cf4704c23a92b02d6052cc30b0408685910b0e195c2c6810f0bfe2604b22c5950b0e1644116858d045e583e97395951331581623e95fd81ce19e422448e98e0623a23c6c5050f19536e0d894daabf7161c2ca86f68ce719cc15d55cb8fce4b8a3c6c70b271e057c11282c3069e572c8e9478b8f1a1eb43c555f189a235125afc62716bd57b615482c6aba71ccc39f87d8ab8b077404a930eab771a4434f95dca11342249814cf78cde)))) (q (q (ReplayFast.packedGroup 6 0xee62aa8553041607f4244818d03be14fc2458c4b08720f3453e820b03fa06340ef81390772124253ec7c50aa6155c3e98751185912461e985550aa615043be83cd0efe155c6f18dcf194a37249a5925f095e16ac71f8c6b18da29f4458819b1276421c3f286e0877315542a9820b03fa06340ef853f083a15043be8ecb079a230c09483cb029e004452f849115fa0a646928c910772339462b8cfa95fb3344715954b18ae364a248c3cd0efe12449f18cd11c562fdc6c9449192f22bf42488c911a1633ec5fbc2611b792bf66cc8c9d1b0635ec02a8e3f098e3efc4558575254d124657e8caf1c3233d424894ca95fb36e457f88ab04c245eca6a448b8912230c3bf85530aaa37442458d5903be04a4765853f0796053c744841d1a220044024829900ae297ca5f4587805e34049e24489918612242c3891182fa35622c3c58709120f344618559122249bca3b8d6d049612bc9048d9f1a9234ac02d85c715fa350401e92bd27892bf6a00824a922305f44614587918605f42448d59079a1564a3b824b098e48246a4448998960f342ac9287091612249048587098e205e1808e528b0f0f34625928709624442244c48b079a1f143e9875109122be2245c3cd06023a2a244c7c5079a1f4c3a892451186122c244830c8917098c0f743cd879a122c3d48bfb1186340c3bf85b90dee1b0c40b8dd0879b122c6ff805903de370469b803917f6230c6818f2f0efe15542ac89110b0e0f3457e8caf1c32384c16e83b102360224a598cf495fb34dc4618d031e5e2fdc25d8afc97ef37fc6e0877f1e5e230c6818bfb1a6e07bc02c848b1222098c2d0804f00721ea41e188ad22d256d42f7871b0cfa366a488c2630b4224445fb8c911a2235cc680d1fb19e92fde13185a115fe4f8c668900928d252f45fb80ab27b12bfe14c8425283d24466578cfb1c5638cc46ac80719e9122e6ff805903de098c6e088c31a063cbc46a891119f6386470f8aff0afe16d42458e2b1c1a38cc22294ca95ff23543bf891115fe3722488c8c31a0637fc0f7805904c6168402787a917f63cbc3bf92230b7237f438d86f70be21b0c48b8dcf1ba224448bd94ca91ab37fc02c81ef04c6370469b87a91186340c797877f11aa37447388d11096a379c149839f20ee36ba46ac3bb1bfe01640f782630b42013c6e08d3700721ea479784310786379c45588b5115a45ec42f91692b6a17bc38d867d1b3a54fc46a857f0916392c14c8d0b299634026cecdff00b207bc1318dc10efe33bc71982931bb6249c6ce4dffabb6230a6e0c5550f52154c0f085409a6f1ea45fd88c30efe092c8d38d369b7b12b46f34d9f80c2297a67ac02f00a6098403c4c4b890a3cbc79d947692c301240a748c39186312c70383011a761f4c3bf8dc1041633d41968961272533d646192f71896381c1808d3b0efe3704990896186a6230c4b08d9f0efe37046258e07060234ec09492f70aaa155c7708df328063b2c1e58deb1bfe36f467a53218252077c2e793211c8a0de42c182bf0bfd4c86a8991d092c3230c6258e07060234ec3bf8dc104161f4c1ad93931c8a0cb42c78960a5ef230c6258e070efe37041808d3b00ae04a41e58cf49be3007c1474c4b91861dfc6e0820b0fa615542ac86c325ee07bc02c8241065a0ba4175801f0f520d6c1318d9f189616042dc85b5083637ac6ff8df1083e0a54a0f52f791861dfc6e085b115ff1b0c990477f85ea1dfa57ec4b51ce11dfe16888c30efe34ec12595db24dd1dfe57e82f717f6077c4618e0703023a2c1688f3b25ee05f4652877f1a4a4e745fd87ab1d3a4ca4a308e31084a2bfa994c41d15fe10e47184aff895a259c62b88ab2a72505257ecbfb11862bf417b8e0695fb015c5fd82d126521dfe0ef839f06f204343bf4af98aa6155c57c8afd15fe2c0a6dec4b32461230eac18dbd118607bc1338058918736f4aa893512a5213b4461555197f636f66de956f02525544a39c04128e55546ac182fd04d63362461c8c32aa236f2ac1c8c31b7a55bc09482fd03be154c2aa8ecb079614fc0a78e9d1a4a10740248299283e38c2ab7c2f105fa378a461c8c300b24d44198820b03fa2fec0c748c3918636f43d482fb05e2092c69b85b1189536ce14b8db29b7b0bec17e8d6c91870cc43e9820b04820cb43e285530aaa3cec5fd82f12ade1d4c0d7940305fa3a046f18e531c620ec409493930b8e16b40ef8ecb05d60d6c2a0853f1d3a1ab46de877d083a183c14a88c2aadf4a2c5fd955185e25542ab5c041029d5546198820b03fa0bf46f1812903be053c02081929c8f0be4723553d852a599a1f7c5570ab20fbaa9cc8d916cd0fbe2e683eeaa530bec6ac552386ee0b3a652ccd905ee3292a6dc58925fd24464888d489cfb00ec26a4e4b9cfa532c72554d5998a327466094cb898e206aa5fce1f1b0e3314130941ea8ef15542ab926f1dc24a1c6aa54078b560bdcab553f99c264bac6d253e38aae15546ed8ee11cf94eae08682c8a74719f41cf94ac95f3154c2ab8afd15f14dfe1208bf4a6df0344330863b24054db601c956ea4bf1ab435786b124be373a9a8c74325154d2e6e784c71b994ca669282f719dd37e68cd937f1bf14c56482865d24854bde74082f71b9d4bbe69d824b0e9e3562976c1051a3700fc68d8080a50f0c04740526fa48a35b417b8d36a48b) (q (ReplayFast.packedGroup 6 0xcc67545d180661742349c0330d25244601995ba91ab00ccae948d380665792461c0331f950a7e019829e913f00cc84b479580661e5241fc03320d9205e019918e891f00cc247480f8066386a402c0332551021601980848cef00cc33b47d98066322a3e9c03321e11f3601995408f8b00ccaf0477f806632223b2c0332a2d1d7e01995e28eb700ccaee46e180665482309c0332271164e01992cc8b0f00ccad44559806657ca2abc0331ad1155601991a28aa700cc64645018066352a26ac0332451124e019875a892300cc9a1448b80664ec221bc033132510c601993b487e700cc4c643ef8066486215cc03305710f5601991ca877300cc4b1430d8066497216fc0331ce5092e0199206843700cc48c420f8066464a105c03322c10816019918683fb00cc3ec41ef8066083a0d7c213113e086a09dc7ab0771044e4e8875480af00cc67583ea809f1fe4280962c8067164c02780330aa6155c28481fd041646544698d11093a015a019c593040a044c0198910822706241024033806600ec2c98205031204ec0f78e8b097e35c445a88b1107e24ec0d781131ce106be01984bf007606bc2a9855523424884ab441ef827600cc0d78f2f24ea39c209dc5ad0065044e0198f2f18de3a2c2488dd0809f164c0d78553009e0cc41a78059973a0f3c5c4404f8e3600cc10281af0f8a1f4c027875502fe016408992750b4a16a42498e9c822700cc0d78d6d09661abc46983d480b308143e987c5009e1d540bf87530e3615642ab8e4d0b2600cc1d581af0416155402c8c6f094a128c1958113003e1ab42c792bf0836092c6b692ef1a921dfc6958d4f11a60c1c02d8cdf027600dc0f7424b8ab2155c1028e4d00660eac0d7803b2a92394c7038de31b3239b4469830700b6349416f81ef8112203a02cc033035e154c2aa8e811aaa16a421b803b097e1df4a4684d4809f1c6c2c98033040a06bc3e287d31e5e0fbc0f7875900b2013c2cf817f049600ec93a88d3061a37cc6858e5704ce10849ba43ef9e5e06bc2ab85550e8639c45cc8b9b090e2e5a1eaccdf006e48021dcc43f0cb100ce01982050aa6156421c8764806708142a9855900661d7c709403391a633ec0198e31040a16ac0d78559172a37f4706855717320f542aa8b9b0772486c1f983fb1726214c21f885523e238aa186c2050aa615643af420d8b16160c2ff40339a3200cc4698cfa806734640198bfb1a8100ce0d78d190066387c21885571e5e38642ac8205041a482470684c71769083668c8e1f03de0164106826315f108360f7804f00b206bc38d936c80673464186935100ae00cc106430d8112021c9fc420d9e5e346470c811b040a37f4706935100b2016c0c48deb03de0ec44028855134d0816106928b0e360c34102833124ce3cec66085870e86500c66c8caf09161abc1f745878e360c341028331035e1f143e981ef0ea61f34027897d290600f4657430d840a0cc42a98555061a14fc0ef9266861b081413581af083a3e84186802f0aa6155421c8e310b5608f442e8829088210fc2148cfb1c56384c14c88170112488405b430d9a32081413581af0aa615541868fa1083a184a186c30d1c3e4d44370430d89da0832102c20d040a0c34945802f035e1c6c3a78586902f06bc8f8885923c2169ca9e92df1b4a18349758e12899f2c6c1e78b26861b234c1068205035e324401a84cf195e0c340f7910d0b4232eca078cd123e20a6442a885d10b245f441491e1101710e419244cf902e234c6488205035e133c40588b510be47c49ab899719a20a4c650861f073e1eacb2c81ef17ea1a8caf64817841a08140c08c96901731d44b38cbb1d323342267c4bf096a33647978cc0841b164c10642dd90ae45a4a67420d998a00bc0d785530ab20b740f7820d1c3e16b440580eb2aa6361c2e786a9099e17fc23c8d110b5e10749c28e8890170b740f785530ab2597216ec1af0aa6156402782dd04de1c842d0880b10ae03ac8b48e610bdd0fbe01e83ee8f9b07bc9bf805885c31aec170477f8aae15545ae4593835e154c2ab903a899f1aa43e6420d8aa6156421c9462840b07f410582050272062a102cca9041a082c2a9855703fa08142678df50b261422370c1af03de016446a87208b2734ec79d8df3005e06bc38d85930e86500c7038deb0d5e55ea2c9c02f035e161e0f7804f04de520a267c20b03fa13b40c944918b52391a245ccd9198212cc65744898d5e18ba223c58b0de90fbe0d78caf240233621dcc3ab075a38320d7c8c3077206040d743cd88721e020d7c1af11860ee4180830d049506be0d783d30772312c1e688c30aa61f4c6b68039061a07bc2d0955f0e360624223826f24a90c362a985570e9e14220d7cc4b079a155c2ac848921da06bc6fe830d0496111c180848b07de49c42c3448b8aae156475c857f0b2512261e688171a91111e1e68cd90602325a1f7c3cd1c620c046a043b9841607f4244818d03be04e42458c4b079a230c2a985550a8214fc3be841d0772111c24881290796053c00886e107de12e426743ef9ca60fbc69244cf899e1abc6608c571c751b8667d8e0d07df0fbc02b44cf8b5636e4458893b0dc21c8c0f783ef14be32d462b8d7c8923122c2448c4b079a1dfc6f18dcf194a372426784af18ad111e0ef81390efe0124223814f025233bc6e681af00ad) (ReplayFast.packedGroup 6 0xa1e00b831f0fee0b0434c8f5b0ab1005e086801680df36841b34017863e1fdc23b847500de0b0408786a905861a6408888ed050e419c00b84ed0e76148cacf824104aa0fd45fb81fd0f32350a00bc8ed050e419c15187352b22005cacf824104aa0fd4008801917ee07f484881c90f22151a151c7510e12095cacf9590850f09ac121caa9158e0ccc55c406f863e1fdc23b847508de09cc08786a905820404161869902220a941b68f5b066201bc27681810e9a461c1c7947b220a4b9c0a38425017d01be3fb8273054a0db47ad806f1bc6218c471406f8fee09cc152836d06621d44b1786fb0faa1c1c38483e704ae0a1c037818d02a208cc5b78b7d172a090c33382a2850f1f5411785bb0b2a1f641b0828703de165c0b6804a8fb30dec1bc853304662e6a152cac715b62b4c1528aa080df08bc0b68205009207bc037809b004d1b8656b8ad509de2b6a275c0331a9207ba1b3cbe72522307a18fc1110d561a64080846f23260e44646831f2bd6369c1b387d8863f043c086846f08ee0b0408086a90d321aac0889193063e323437084eb0a111f165c59291174d13ae0ae83910e2e2dc43e281fd026613aa370cf5d0dc257ac7e4cd6318591b86acf8da72ab50d9e3e486e0863f0d9c18f83911eb60d847e4510b893e57ac6b1431f87220a2c4078627063d0d9e1c88c8d02ba48bc407850907220d9a13acf21225609d4885436782d20d9c8e151938586464c1a891a6a39713b4291cac725222b6a275c1ff09d6148c25451c795ce4a4456451a7821a468619e9067a0ce0a6414a8f56a327044435582c30d52043c160810d08ee11d4237835106da464cace91a12ab614248d1d35f21a94686087815f25664a328c9c36d231a464a1b6ced91932463ca37836d1d85441614591050511054e0a98c04a32b057c38c518f9db232648c75193867a528c568518f861a095a128c251004d461e5f183cf1809381e703832aa2df381c98840e383f2081c0718193031e0104040516781364a828b0c35b05d2163c3594613a4d64bc4309514ba492149a89cc4db03f944463158594a21b07ec104818aa1ef14042ff50f18f32151a876c5af20dd195e2d786569c9701140c8472f8fc61cba3b9c36f0ee6392a309c5cf0c2542a631d93b88f871f443e187549cdb0e3c0fe820b1cd9274e31589d2a12f1dcc1b7506d8f9241b26e8cdd1101d420e4e88750a0ff0d94290879ea0ef1e9c2da906f9186195212ed29b0ea61c3412e4f5b8c4e3d6a836c62b1c0d40b60968cdea0031de49fa4ff38b8a170c8164fcb9d3a15627e4c1ef063f0c7c0fe4fa3a38635127adc36305153cee3af92569e6f3e7c3928fa294bf1fec52f4f2f80660fb2765c01f01d11bd63ad86f50afe1c62761cbf704a93ae618686129c3f1e6470f4e9d8f920d7c1954e9980ca096a745c03f0b253a2614e8021039602f42704df59bea3f8a740c7ef0ab139ce186825a9ce30c740fe414592460512736c7730b29395e9a487130b29196e2c1865a9ca7260c6434e4b8eee1652723c2250aad38ee1478deb8b1237aa6e1d3bf1b8538c63af8e2b8862495a70fc7a303f9386e7ba87231eed3866a9390009c273ccc79f841f1e6d38362e883ea9c0f1c5438885949bff0a74010839305020d842cb81ee85df163c17746778fde0a7401087350cee260a6fec62503f937d617a90829be734c487b4deb8b1e1c626f1c7350e8207f26edc36106f137461b081ee8e9b1cec3a681fc89c30e4c2cb8c8a80d701ac2704dcf812e03a26e6c9d10ea5372605780ad13bd37060548a609b6305bc0bd81ee9b5f02440604da58bae471a6cecd590ca9366ea62853e9b33208c03d4d938f921efc3a941d783ae07340f74d87892642fc29e4d838cfa533a6bec047087a47026bdc21d22d935b60948cde9ad3170c66a4d5993a2086a6aac5b70876195a6a7c7230972459c71f4d4b8eb616526a4c4d907d133562cf8cd49a83060c0b887649a77060c0b881ee9a6f014c2e28db09a5705cc0c281ee9a4b33c43ab85b513a104260d081ee81fb042407e81ee9a33080410381369a2319847f94d0b8b2e47b2680d277162e2c6c19d8ba08d9f1b3c4c84cfb8b5600e47614cab806a32aa677d61309ed33ae3ea87c70ea9339604e80990aa9337e24882ea99b3149420d4cd199a23e3c149906e99a30a5414c8f5a998b1a5ca55441b8c4a106a660c523137932ee1b6828e996b1db40d94caf871e54c40fe440d835610340504ca9869e1fec3aa4ca59f920c0417a90a899430de42498382993b0bd417d907e992f2d445a484f316992e6e58e8b8917362dbc5c092e117391386270936898eb01140b581770eca31d406181c507dd32460fc9318991b0e440ae81ee9917088c06d81ee8eeb103c3ba963d08c532261ad91de98eb26043b28045132a030a636c4db0a32146c6364c6fa6d64acc0c64c6d83fa00cc6764c578db21e2a625c22702be54d21dec5ad07792fee44982ba97ef01a403281ee97eb01541388b14976b16748a54b5d8d52043cad8436786ce07ba43ec5ad10f92bf60e281ee95f31c2c282875494fb026c0f74a5f8e1a53424c9c7632ca926364b18b4f168618e45a9497d8602516a4b1d40d180e18fc61f493f8b560bd401c940922de24fc42f894a92ab16bc4aa95b2923316d4a0994470d7a1afc34986548067))) (q (ReplayFast.packedGroup 6 0x3af2acac4b909763f92ac7c10d1add17f62d885fcab0b419476f82692031560e7bb8ea504d23d1aabfc44328e155ee14c966caadf0b3c1628101057555560869268a6ef505c2744843821a0b3a342d0d904de3bea0e0c7dd0c7602bc0e08843108a24c44ae93770d091e2631d87dd0f11530e09494c2aaa70afc9f94e1b9c363dea78fc26b1e3d4d0686b934106020dcc9c98fdeaaa348f477387590ab21c244e89417050619caaa5c28305895436156950caa93198c7fc5541ab0e3bf210dc73d0e62086aa9ac6bf0f2240fa9d3c70b19e1086e10d875b207d0e4e1c68393058943be086846e994f329c2d8873d0e6252ac2ff81fd0b9e1e3cac646558ff643822e5d0f50b5e19542ff85cb0f2943863fb82cea1474444176506b8d520b3a574d3a715d140f63548756858f54d460f411b8232046c85142c5858a005c163424d897612c48708f7f207a43bc835805b04c60932a9fcf9f053244aa9d8c58f276154f65f885e917dd545ea8b83ecaa73307c4b58be6aa6b0f3c5f355318fbe4c72a94c26320b5549e2c492610ce554862578f7eaa2f487c2e8551383b2073c0f741ab8356149a836c7d120d9444609691108f8f1f543e387589b8b1fe46e24f998afe162c7cc54eb974252fc55695f7156d537e17d8e129fcf2a345a885e9169d38667f082f52101384e7098e19084610947f3478f8b6a230c3c78654a67f168499f823aa9ab188420954d18b1e104aa63caa7079e2aca97bd2f716e1330666092cca9831fbc2805091aa4a1b0c098c131025a424417454bf97422aa42f48b9ea8ef51dc37b54b38c421062a46c7ef0ea5521e4c185409bfb54043ad46218c4237f2a41c6210c4a1d32a3dc51709491f6e4a389290fb551de3c893e2a8df15647395469894a3fa2a31c6270c46378a9fbc57f27ed3cce01e8f32a04f3d140079026a8c3189c65d545b8fde373232bd0f50cad505622a9487233d503e3fc94dea81b495c7f454098b0e195a9fcc51b09511c5638a92fea7eb470c24b8b70a1eb16242c085fea01b43d480684bf22593cce01a80391e654fb601a8882a7c71f243df8750a7bb469468353d99bd607f29e2cacb079e2bd29dac43f28894ec62c18654a70b2b4460485e9180d4dfe2bf9630a53b163c94e45df8b3e177a9bdd09f05ea3ffa2efc5df078532be3fb8caea65b13c4996537583f25302965c42525950936149824ca05b08248164e8981723a22950c5a72a7936ce01b8db2865318a419447758d964a82338c6710ee9322e1c98c8aa4171f94905536d807a4f129b4c4352b8910be28b842f0b02106400f858309514d7e4c08594861b090418653578bae07f2325c7dd0c954d46018937aa597183c9655199896e46629a5c10f05854b263f192c8a6870a64b355227875e489a994c1332c05186628295cc8b0f18642c3517984d245e2703ce071fae12c485953219f66410a4bbc98112ed381e25684bb1fb90ca604f832897f3381c116832695d74c845fc834108ee2baa5fccac906862fe2990caab08ee2e2a98cc01923a14bde366949723bd446e88d912e939f53fc4e74d598a2e3b82675cd59130633aa888c13103dd3c5e81d833f066a2f2a582c7f70ea52b1677784251df52afe55f8b0515662c0c0f48ac49d672fc427a8be692ef25dc8884eab9e2e3aac20f8eb29e2f10942108f16a5df15fc9914025abf60092975d3dd17d54b861818b96a59b10c414f527d8fbe49f4a7552bd8fbe4fb42b152a996722d441a08b1c9caf395c0fe52a78c86088c5fb8c8b23a14a8e02294c6a5430d7c174528d813a105292ecbf723a1463e1af877e9683146429e49d3968e2d3427a8b5088ef0cfc1a28ba085875554137826120a50b063e489d2802f005c54686a90d56044434c8101021e11dc92e82c30582005c8c7928b168205749788c8d249e071c1c1837924ce124a5a0cb4124354a2e2768769192d463e8c7850524dd463e678923d0e1a463a943cc8d26f24a124bfc97f0705329e1fa825f194d2d06abf8b4106722cd2653c3f504c2329a8ffd1ff1ddd49de869826f1ded3b5e135825f1dad49c659c9291169949be59c8b4d16922ec45a352678e2e142292fc24104ae0c361fa830ca4bb11dc00b82c3248b0cc4ac952298b12163c38c820aa437486c5a6521d8ba23cba90dc3cf167148663fb86970e7232ba904c51d0a7907560ea849e8ef740ac1348eee814307fc05086008d271a4c28e877a8167167c05985eaa40f1b4c430520186ca0dfc0d3921c8ccb1d4c0c48664a3fb13b43b4955a8ddf1d6c377465b8b1e196a00bc6a3002d461e600918718111c4e01e8cd48bb71c4c2ed51fba056098c85b51ed84be41628d3c66f224d464e1b78380a30f13cc602510593a232ba848c38f03dd3d7e02285569c97556c7ae4d49807a17146a44da7852a0a647af4d4984c6335269bc2691a6d2e6e2bf92a296df392c4e648e38b5a09848fe48638b2e009c102818e8fb311d456846678c4e0a2a23acbe3067252545e6446fa0ce09ac476436d974e0f3c5c5431f8546563413082991e8d0a8e75282991df50a1e14c90b8802f043414386a9063e005c23b810f02020b0c34c811105450a965ce929117110a8e3fb855911da0e4415184ed0a46567c1359067063607bc1b281cf06f10a8e38687590ea20cc43c9959106f60e0cacf831b0915) (q (ReplayFast.packedGroup 6 0x2c0467887091e5e118c04f881e96032b9421b81fb245e35ec89f85cb01aa556c5808f5d15322a745438a8515261c0419b8cfc95cb172c10480d515ca3d3c678870b103d3d3e57280d5151a172c06a95571eb92b964b0898104123d3c1628ae50eae33c4384837907060a0c4c14f4f8cda07ec21b8225057e329c0c982a119d701ac23149618b96082406a896119e21c2c40f819103be25841048cf10e123b9c3ab89811e9e0b149dd8cea9e9f1d5c0fd843703220afc7238013051a0a241b9944692c3172c00b81fb086e03549178961227e35ecaad8b011eba2a6454e89e715262a1c54a8a8504320cdc36e827e9603035421b81fb245e35ecaad913f0b9608247498af1058a0cf414e91a31dee434c81890d50b3600bc2e2805311052bc615f87ff06e23d6c145950527b125864b082c50cde10dc57282bb0b960354af58a8d1eba419caad8d6306792b964b082c50552172c06a8c5f250a2a34aab8acf867a468a4b0c22501aa0afc8fe91ad151a07ec9178ec3032210dc10285cb041225847a745cb8322172c0ed801708ce031a2e5c191086e005c1ea820903f6172c0ed87f7247a3b9c0228017226651bc15d8e470589172e0c881db032210dc00b83d50146035489986990b960b1415d95eb111e2b26aad8522911f057c6b195e904b5172e11291fd15b62b7c4f68ad322d61bc2104c20903f6172a413c437059e0b2411286790326209c15d420984120354564924f02be2b3c40fca8d0dc23d7211acf5d20ce23b411b807b103e223c1a382352a9a0a64587423591da334411b8055046a52f2571c7a90a8d2b3e0868ac984121aa424e8437059e0b2411291ad0326056caef8fc90575292e5738ae509de2b8a104c19103be4d7487782090d520834927815901aa2bc42d885b3149611a492b8ac924722a645808ae71a222bd2564ca8b159e2b245658d118c7a5532578d35d245e07ec877822304124a2c354849d1f9243d421b822f13a2292c2348463014a492485f87ef0705292e06a85dd0d524d7493f8b0114962b346888af0a4ff1aa42ee80d524fd4d7687786a921ea06449278159057a0a2c1468371254f004c0a7527f95a62b74afc8a44a1df082435481fb086e035491782cf05920894156928b1f332a34240846324920dccae242098d52057c8e9924f059d07ee0fd820903253c5e3e4870712ed3b5e307934287ab08bc02280932832165c1ea4ea1953a2a1c19b8a84994f0e947ad81fc95772b7c55c8337155110de0fc927e88170354aad40db866e2aea06ac0d50726036c3ab923d1db2102c917913f043a064c2a98f99282d102e20582c501b6064406a87571db20aa491e8ee7072648bc21b82cf29e201fc8a0946f06de1fbc1bf443788160b1406d819101aa1d5c76c82a9247a3b9c91787f70ab245041b7837881b703541c980db0c5a16bc34e8ca721ea17fc95294c12cb1036e2058393245e3a840c881df01b5038e07180171f9255ba06dc0db01aa102c21b924f02be525476b8b39169a3c5c4b540e3858a0b3c07190ee81b70e4c0c880d50816036c21b924f02be5634a4a8ed71e2e55ea21bc40b20d5036e1628045254e005c03f822301b63f2421b52a7858a0b3c071919121df1a5c15d440b81aa0e4c9178225235a1fec205923d0aa63b62205c19103be0e4c2e585dd21de102c00b82bd16262d3c527954916994a2e2e68f2e88170e4c06a85cb21de06448d682250326056caef82070ff6474c09c922f0d520b247e482bb1c8e004c9cd921d09061204852840b169e293c5a68b4b0fd24fa22e5c69d0d1e172a877d28b002e0af487790f5044a064c0c8820707260a340098e46a51708940c9819102b24a2c89b846ea51708940c98191040e03543fd91d3072648bc35482c91c8e004c9cd921d24ef1204852842909053f263e185b129550356917839301aa0b14af08fc9056249dc00b92a70bae578a93bc0d526ba3f2624e8f1f13a60354945815d249e0b3c16295e104a644fc24e8f1f055211bc93b8fc8abcb11dc5f8834317114a2e24e8f1f13a648bc1c9849d01aa0b14af082af1e3e579415490ef251557966bd8c2ca517035416295e10552127423791431e3e44cc12d85d7271e30b206ac0d5093a0e4c9178225235a064c0ad95d52bc23a4c8a18ec3282e0af415885d72516578e3ca95b8a5173c7c945846f16de02548528480abc3127476c55dd8972308aaebd5d71d493a862e792a720d533ae1bc8383050633aa169c25f04d60b4c7504437886e55ba142c2850575575e1378f76966b0d0c19a8b34abab0afc12a8ed8ab8319e485280e72b81574e7f390d28ef754ac792877b158a10941349034aac356547eb84bd2175473e28085949daf3b5cab04b0983c2563a1f3d48f07ce34b42ea832c93b302bc05689d890cb52245848865015a473aae6c2cf278e0ddcabf54a9a9522502ae4c2bb0cf21202ae3c2991e6d571656e89ed15b625b457055c38cf256ea93bc0172266031c7c0c46707d53c7e93b826d1e3d3d3e00b867d15be2a844f68adb148a4cdc0548f9f1e9e35247c055bb81ce0aea9d2ca4513da2b6c57093a515a556d62e29492ab07289c0548a6e9e4b560c792827104ca3d42ad9c2bb058956c63bd90b6818b10b40624e9385523a4aad6c25f04d60a6475055a9821a35f2acfc59f0b4a4362acec0310076) (ReplayFast.packedGroup 6 0x38c378cb351639179e0718d352ba513ce23980d28453034c03f87fd01c60e4c9178437044e32341148329a47a154c169ced9151908a606980e300fe089c21b922f191a064c0ad8229067a034c071807f0322089c21b922f191a064c0ad8d8d08e2070411482c5053a005c33e87c7151a2d444fb8b3916862cbc5a487e7042e54ac1cd85e722f24c5a114d5d5151901fe03f9437087201fe069849d01c613cc37886a921ea0b3c7e4822908da04040868329104e48bc646807f2bbe0b4a413d4a316850ca63fc83930652105c209956f00321474a3746f1923213ce069849d0ff20e4c07183a30d523f2437888771b1a48bc0c9928b12c2056c952946f09e611b4413846324920dcc44644f3893a034c3fc86a91f920e4c4b092a50746064c0ad946f0de213cc87a8b0901c62784295841305a72a341698b4293c3127406986f10d52038c1c98fc912c21fe495283a30326056ca37888d951a2634ac6484395362a7c31c8a8e89e7034c24e86a90de221dc10690f50746038c4ba8393103e4f5c38589d11c5613ca40fc6a90f52207a279c4f3168d1f1e7528ac516851bc606986a901c6177429a84650a52207c9eb86fb0e1a2d4c5a58b4f168a2cbc1c4c54d0ec21f74330838922fd13ce69a8022863f1c9c99242d385a6563211ac7a50cb107ee351884281c7133407184f30eae06440fd81df125107ee06984f30ff2064407187570f8e089c6e2922f247a154c76c9141086e1b440ef87a9148a511c723838115c2004c1b7828d0de20af456e89ed1e6a02a48e4895c838304340ee8d6e81c7576421b922f01a6089c646819302b6577c0fd8d8d032213cc3548fc9041a496458489610382038c1678f5308e6463411a8ad115aa344456e4235ab1a0c7c1698474838313cc0c881fb01a61aa47e4896103be2c246c6820d24b243d421b922f044e32340c9815b2bbe4a2c38d8395111a07041b98e4700260a3c15d846f059203ac11a41c18322034c0ef86a9086e48bc1138c8d0326056caef81390bba258cac68ad115ba29140e08ae0911b13cc0c881fb01a61aa47e48961161236341069259086e48bc1138c8d0326056caef8535111a2784ad6958c911b468c69a831f15a90d1e1a3888d0479278656a83e72a992586a9a820e92531ea41c1491981a61aa423982ce90ef040416480e70ae1207e106903e8e031c0405780ad13c11c0653b80a9145d172e00b926889e713340698b091b1a172c7ae846f09e51bd66ff837a8b97034c21b849d245e089c6468e931db22aec2e546f18322034c0ef8273002e11ac23882bf148a27b45698ad1154240742f2c87707f9172e24e80d3086e48bc1138c8d1d262c248d18ed91b1a13ce56f8ad709e22b5226fc9ed01522912266c6a302750f9e56e863b15c10f56186925c8677550c7bb420989be38aa06ad5eb07cd034e10480d307aa035491e87570f4e36a43ab9413288e34949d840d58676493c06a815f2ab60f54291433b87aa0cec16743d581a608240fd80d503220f5454c84cd0c5a04e454e8a9309e6077c52044f3a4164a54480819912522a2462b927287ab034c10481fb07aa0ddc27989190ead13ce19d819107aa0ddc37980d523a6556c0a682250326056c8d680d3041256e432c825b083a45cca7594e9225a3c8c87c90d720aa2b7c56e85e529510f568d680d30412064491783d5002e13cc3ab923d0f4e4504493919289e7474c8d680d301aa13cc3d3955b15be2ae45548337268113ce11280d30c5a03548fe8adf15b629145708ad5042a3572266c7570f4e24621eac2250326056c8d680d303f610dc0c8833b07aa1fd43cb83731ce60b242ab801316d25722224c0490aad0f5619d80d52b890cee35180d381a609d60ef8190823f2af456583331559034e10480d31dce1d5c21b8275249e047c162844906f20e0c3f786ed2aa1047e0c8820901a61d5c927815929e2450491e922f057a047c1b787a90701047e08f8373254e0a2208fd447023e053a13ac5cb059e0b2410480d31dce10dc0fd922f235a48f43fd82250aa60aec8e985cb01aa089490e8f9881a7172c06a8275059e493c0ae815f07aa2a6454e8a9b15162a1c54a833b09e6034a1eac2750b960b3c927815f01aa0f540868e4a87ab09d4162829d0042172c167924f02be057406a83d52ab62b3a205cdff06f109d606a8a8d04ea474c06a8e4b032207ec11284371ebd09d6112819302a2474c8d680d5032204e4917827515322a745208a87152a1f9410a870109e6102c15e82a11eb64fa42b2928f152d102e27987010fca290409c89e70de24fa44818a9711d6251c266848508160dcc3b6914a88172a7c54990eb150909d611783d523a646b42e5820903f6035437a82bd04ea0dcca82828b1bd6329a13ac19101aa07ec10485cb235a474c112822f07aa1bd415e8f5b054203ac1d2922f081611a48fe921d15d2468c89582752a0e4e1495789aa881708bc1ea80d503f608242e591ad23a61bd415e896108162c0c5268b0715e62c2c10a86610d1318ec344440b845e0f54104840b103d25861d28dbb1bfa2e6c33d8719194d1bd61d282c9055a1bd45818a4d160e4b3c4f946f5aab6207c37987930dea07f240fd1a32b8e370a1eac43703220f54049822316dd172e10481fb086e03540c8922f1302172c4b0866d15ca08746bd814d139a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234a578c43f09052b968c0824e945f18745b247d58f921f443ea8e56826304c417549f3ab86450c85249e18ba21652322c421084a4472320cc450c890fd612b830d0ede0fd2219c57f0b12162c722916e87eb09041fa825704aa3b0c1868019003632d2132c4330d5201fc283850513c219043fb8265002e0b141c989f30ea61c241bc81cf03be087429d8f2f192211ec51790a493e710cc35486410cd20e4c6d4807e93c310cc3208265002e0ddc03f84ed0a0e3a8c5618adb148a137c20241c7838e49aa320c6a9086601fc28384ed04ca3b643204919950a2a2454f8a9924c62a4a320cac315b62b5457092631551099635180170d5210cc132807f16d20dcc1ba85070c82525412189191e4909964f086a908661fdc03f85070a0a0e3c3209495002e27cc10e8371034a11ec33682c52b76039c1b1848b225a23540ac8f3b04861f649378edb04ca18fc61249f393c210cc03f85070a8d24f649e9299200e12cc7f649e18d5210cc4f983710c8252544f049f3886601fc283913a8c9f026c65d43698c4e0da46f888048c831a8c3548ed9086601fc28384ed2ab210cc03f8225057e0e3435486411db21a64327837113e605bc4078ae48c9f1aa476c86a90c82005c33e84df0c9d27ce03f8505044a0e340c5815913e6329c572d067151927ce383873313e519060f084330d5201fc28383931db22b9482a864095cb472c03f4641802e3a8421986a900fe141476c87f7044a0afc32087530e0e27ce6e08ad48c833244219807f0a0a0e4c32f86410cd236a2320c0171d4210cca4a952500fe141c1c08f4f0a8110ce320843315ca05340a5837713e52b962198641043a06449358c91221a45b429c8508945f492487749f3838e44b43bdc89305891c460a583ca88671a8c21946939eb627ca219c69300fe10cc320821d058a0e4c38892f106791c460a5814d0392224c6d846938d2601fc27684330d521c442b38a2f0ef65562517ced915a11c46320821d08e2077caa2469383c21902219c641043a26041c6837103be07840e78c9124b612548b68af10e22012c4d084330c3a196c6ea87190d251c4632081df092a1aa43888ed915751c461c68641043a077c64881cf22da125457881e100fe488c15f86a90cfa3b64572864f0ace419457995e68c831c44114864093e70a2c15082890b1e007ca724919a27e566a388c64113e61aa476c8abb250a4c0c38894c30929193e7bb8f6d1d4a3d1c2cf803100a6171451746418c822c0c03f84ed0ace148a320c6a91b5e27cc58186411e4a005c1db46419e4a56c401b877d0cfa107432789192b3e0b141e0829d08ce22ac457917723c235d432095850c1a2c1c5804b039b5e1aa415f807f1db22c0c69e856720cb01fc2768017151a2b7c4f68aa1266e2b6a69ec0170cfa4192581ced9160527ce3518d3c93d727cc4f5833713d134f63548ed9151a1aa46d791331db2005c8ae83b715be2b84568863f244634f28b5c7270e523e9a8aec47122773a8c23380172275452e10c915ca27f357491c9582a277137c9d2513380fe51143548ed91b5e2c0e00b867d083a2c0c26fc4df1519419654789d9160536be00b9065008a4df46d7808f225b01fc87cc3931b6141960c884ed20ca005c06384711d46148a877c2c50d320aea875cac715c22b6c89d89eca0cb005c063822508e2551282ac045002e36bc9be807f011e36c281ac4290a8d40be3ef90868dcf18fc3734057806607bc02b80e1004d40665f18bff143a3024600932d172521a615f833c8c8f21a43234a7d812e29f2750c015241d1bc63788ea09f9305bc7ccc76526f93d4e094877e9e9f40041509312876f0edc9204f2387da3cbc00c81b2876f37241db4f1798122ff44678be29d8f3b1c561426584ca3682763cab915ae394e4748ad884cb3b141328fb09c972a1c5448a93152e23a454a4e478cd2124a6e9c45903dd370692b8da09b531e4c46a4669930219a43358e529adf544c2a34d5d9b82285269aced90a45291e3848f1693b3276452380a913dd34963fb8981195e1dfa688c219297533f6307888c993f110c0634c579d8e12fc791487390e6253a5b7c41f1de52da62209268958b2b147524b0396063dda59ac60f193d2c1e29792da8143081c0504b039d4a3db40188f470b8a3ddc66a8f6c9603432481782691de52bce580829720ca418457990189603436485c903515e756744864ae5a1ba41a485d8efd25963dea439d1e310e52b3e31f876324f92b2e97490b8953713b403f4a7780320552526d0b704de3bba517d2530bdd278676c824292333bec81a826921b122362d38dd3047d21de5d084f1155d209e77e83011d791a163af84a28bcf1d6c95644f385fa0bc477643299ac64dda114d5e5158e2aa41a08ade80ff133403f40e3a8a21d5a03fc07f0872034e959819080ff01fc07180d3072648bc21b8227191a08a43fc83288453179c21b922f01a6089c64680e31a0208a42f382cf09e601fc071810d1fce54ac5a145e7872601fc34285e68f8f0af476182d28d0b034c4008437245e089c64680e30651179e114807f01c6179c3428a8d01a6089c21b922f191a1f1a342c0e3151a034c4008437245e089c6468393045201fc76c86850aa61e644c645e78322034c1138437072608149178c8d1b1a038c2948b47094a488c2f38a8d0f8f) (q (ReplayFast.packedGroup 6 0x1e5c3ca82b10cf5254e2378bc28197005c06583930202099c6d88197027206a44e0846f16a62d345a78a4f0fba421a065c643072604041338db103522dcc23492b3045a032c3f78d9312a5032e23492b30b7613b42848b2d238639c411693f3011609642ec80cb057a18ac2ca82e506f12dce6d88223002e11e4af58449045a13b42dd8b730a1239c45964b738fde321c6c98dcd085218aa596d1d704aa0af48d082292435190e1338393020206a432b86431b624e442a049c195c22b6c8178a44927b3b648e54657a91e5254284464384ce0e4c11181010aae01240098db1040a06a400b8643057a0dcc0d9876d0a5e11e44e086030cae205c22b90e9127a2d0c58e8b2f066a528a552cbff168e18f461049c19db243a24a9cc870b761b8c3158dcc8c8706a427680172ade190c2828c870d1e148c937893dab1a41cc476468d867e0cd459646438c0634d203dca9d00f510ae5a38b7317b630843468c2484cf06a4111818b002e099c32190f51382195c6aa842b1915190e11195450316005c643893d0ff61fbcab795b90c8524f611195451b26321c0c5815b25e20e4c080801728de40b415d8ed921d203ac20e843b154a2aa2133c2232a8a005c080826707260af43fd818b127a2704aec804b139226842148479082214fa49ec22325e2062c9358ec32a8a1c6c0af80eb1b26487411cced904722a32133c2c5053a008413383830b1e160c106945a888f15fc22348499b4e23b492a8cd090334bc4935909112fd149e3bc852684cf4bc4935813112fd01ee7d88da11d8a24f403d88191046453448f884904ce0c1c4a94a2f887e28bc9d94e71a5ee470a11ccda711da33442d082391dc53406680921a9787369c4768cd11786363a293d0350a4d322e02589a08353159c1cf81a88d9f0ac473841a982ea0b14645837903620d741b2829d0042088c31181010726060400b8d03027614fc21c804b0b7606a41a885050e761d343e686cea1fb2cdc5a38b2f169223a45a54aa5954a44ea87dc017058a4294189436da9460db21edc15b07b60fb42c689a096230d2494293030d8e4a1a403cb11100e43f42d190fa900f166c2ce90fe8473494403d41e983d22a12039c239100e01ca89dcb7b277a078a874c64515a13c1e7838ada863f26aca51831f18e1207612f90408c8b2a845228add15b6207454642518a3e4a320d6c645084643a20d4c37906c206a40d6835d04a24cd2753c20106f20e0c1b0835d1c3e0c7499a478f8f921efc3c74bf9a50a536c5fc4d99a14a0294ae142ef86b60bbca6e440b858a102c4bf48cb873e0b122c2d13503c6332c67088cb28fe53342c284c710ae3a9a5e1cd9911812e3e5c7896b178541d62d985f5282252acab74f9d8496180a7b0cf07079e54f2783cc390bd230da77fc96b17e516de2db86309b4f369c83a481d8cc62072753d1291c663e72465c1e3119633826f5c15d03190c4610983108347068c89e8deb2965337e591928d22d92ace34c8b0c954f2a9c91c8ab2964b0a547b042f985f2266258ccf071dfe108c75341459ac605122aec0ad0ab904de4c08027026e0302586d13b19bd23465908b1f161a2c944688b1893c314f46a18d0d09a25392461c8c313c12a76762954712792a2665294c683d32a2454f8a8703d22a7293ec6a31fe9320636e8c80a4e7217ca40518f9f3e09bc7574dcf84ae4b1c90f9356856b0ad46e74d19857634645fd51059042002403c4a79a7b629e439f8733118504de0d081368bf317e48824613a602184a5dac7dd26dd099e1338bb4900751ac40146758f7e463a2edc6750bb5188e354888a850b037c14244cb8856132a15bc623056d336604e8cd8a4c7084498342c18fa20b02882c7f72209184e886861290ff0be443f518f8f96463a332c7ef0cc9370e1988dc2a4bb034442652538e1e4992927cec504e224f2920d50d03f9483e050832a93f302ac4fc51fd8cf2027cadd4a8f81562a3a1b4c36903f9474e58d896b164d127ea9784a30952127c1578430a0ab19e40739054856f0adca734bb58e4a2ed28c9d41f21751f563e087d4a30336849e24aa39dfa3bbc2598ef490ef21dc551517f9342064a8b9d11105cd3b5602188371e36098c76a4daf808620dc6d7516580c25622825d143214a412a887cce70b16443a578c56715e109fe10c827e826704cc013515d86320d7c0fe513b871e0b9a899c06319d941be1be838f20dd44b661085e91845447635882f7287a08e24eac015008251a2401c981197a27521d0c3a1100501ce0178072a0df07bc65b81fc85d34594174455da62a1572765c4a31fd1053e8eb85571d96053a6eac75f1ba941962b4906ea0b306c42a04317862e0c6482ac36b137a07ba793cf2704c24162825d3f304aa4b1c032846287c30f846b1467b8cf607f2072c0e101c9401e88888049e4b26840c645db87c2176a6e9c9151ba53c460e9818c9db7553c25684b904c24142751d0a108423daa0e9c1d31be307240f748499d8a24f44248fb08cf70c3433d4dd5a4ca146489c8c449b5f3c44130904a9a7b1c8cab84aaf8b8a220a1b5c1ef06d6428a552c5ad0b56168487e4aa395462a9455788e9156132d6ae182cc988b1d7c92c4b65913646741a84b038f822c0a583cf0904c2410a581c7c90fa2395a580c6f905d605640c643e387c61202579c2e92a02) (ReplayFast.packedGroup 6 0xddc29e869304464bc476180170276062c276871b07b644d4abc8ed91092246203dc01701d601ec21542858dae088c0c592f10e2a141c2768285287615fca0b8d34850b005c1898bd30e2a141c14287a911aa14f43bc837a850b088c38a85050dae32440c5801706262f4c3d982c50276141c6c995fd0446062c0ad926b009616ec27082850fde14f42088d0c850b364ca3782851b991ece0428e2b08c6162c9c4471584461c540c68191073e4b7208dd0050236465a38ac2230dae159caa246d782ea026c08095128d1f3a244654511869e1c6c2888aa685f331c470984bf05f119ce3d9872a88e7381c541440b864e1c54988409b8726043c04d416f9a4e548204dc16f013601fa188d03f0f22083a0b7c01702de0c442d9914f2956180c009824b273641d2188c10f02de10e41cf816f2896102c23683c90446026c637857f264605742c192f32566591c00b8b0108e60c448e2829925cd11ce54682ef1639102e0b7944b0446026c63783c90b0615fc991815d25e64accb2383310136088c5809591238a4b9c177829923a50da62dc874128c6352a177c1e304de332a0b7c10f0136005c0b78603044608343a2836502da04047af855703de004c00b94110136180c3a294f10446083458091d72bbe0b1419880eb1bb60de4ab795c30362525c3478d1f05de19cc239836908161b5c58e4673aa72564c205cf5d1db608da1b2d3e1260a38ac7f48b97168e08cc56a416f873e040404d8223002e19cc205816d03de0d940b7493d8ff2096c6d28e730afe162ca3b940e8cef4ca45e4416f82da088c0f782c506a2376c0b7440b8202043404d8223031a48dc025815d0816026c11192dd031919ce080810d0136088c00b898702da07bc49e8365a9e2475c1b245d18ba20fb21b2c2c506f20e0c6ed83650fde39cc339956f0cee4a4a49ec101044604344c3816d03de026c49e83511ac6475c6768ea7058924f61989591127a30b41198058930f0cc404d822327c2063491b804b02ba264c205c3830816261c58049939592005c6168d0126963d848c795ed052641c24bacfe906d1254e7f49538927b274c90d487782da322a36bcb43032a21bc63886d705ee409a437ceab16310e863d183a08e5f4a0c397481984da09ac782452588ae027604e852513791f1e5e7833917cd1486290853e8f170224b00467b9b42197e12f8fb08ca33ed482784b5208119368968ad48c8b419c1368da68137043c04d431195a22b1c5228ad306222b721b4caa517ce0da4610409b821a026a14dc78b10de0a6a261c1b124910fee3cd879113790bbe1778aa886d34c2c60642ef958e291456a81af15b105be1c183790fe60d940b741a9a3ba42b417a9016832b16b40ca416f86ba1b3c99a40cb90ee2ab204dc01705de026c283860281370bbc0658101002e06a40b783690e6e1d2404d838d0985026e1c982c521ea36c4156809b197607f21b4c0170c0506a617780cb045e04040d48223002e062c935910d2a8a057c94587370e920da4a1b84790096272404f8463214a54141fd864386e6151a1fdcbd308c50da600b910d08d20da415e8ca72a3652aa1b4c223221a49ac97881012bb2012c16282ad06d2102a177c56707f60e4c065810105de190c6d8809b2a1a518446a464387260fec282810104460bbc32f80cb045e06a4978818b24d6190c23496470096272404f8d9a8c87032c749873f0e6614141c980171a5a190c15e8dfd194e5414a8d89c68c870e4c11782c5055a2354879862713060e0a177c39301960404177816f1b62376c261c223057a3742177c3fb0352364c64385050726032c08084ed0446005c978926b05de11e426182bd0ff60a8490e846289873a4c49e42ef84464bc47498ed90316056489a871b08d234b426182bd05de2aa4288cccb03c633842d092548987088c9788e931a690fee1c980cb020206a411195451b620fec15e8dda87f70e4c1fd440d97de4a4461b43fb82de3742065c5670195065e645818a8197005c065819704cf1d0c30141978196005c0cb887b07261cfc3999076832f032c1c981010352099c6d8819708d22b8a0cbc4ed1d8210340cb81390da2005c23c83fb169a293c5a9899320b22cda1fdc4ed081a107400b877d168e2d345a78a4f168a57e410a87e9130a3f9c8dd84c3231623fc282852f006e3efc47b8b4916960fec288440daaf2005c075846f11da08dc29193bd057a1912133c0cb0352088c0c5954509da04041c9945107b61c6c89a9579009619344ba89c91342099c20884690a7d099ea28804b1392088caa2871b226a55e4326818b02be056c93592f1002e11e420682670c851936237884887b7057c02583da8c87190c76c8ec3057a49ba321ca9f15262a645208a9524562a5a133c2230316057c696926b25e203ac84892c104ce1f1c40c426788de254c55c8ac31ca62b52065c3930202099c6d880170c86032c30185f50c9a1942292c525083119461c98651057a475c97a4651a4f6480440b464d802e180c2e78393020236c411182050cf649ec40b876d0ede06cc00985568197032c9da82670196190c1c981011b6206a400b864d0a0a321c6a28a2e8c9b099c0658643072604046d880170c9a11a49bf86510cf62f4c517467b857a475c8e846518a12096426b87948c9b1424116839308f2194432687d50f42))) (q (ReplayFast.packedGroup 6 0x9ec003842a89970254265471f826e3bb413785a106c60aa482f82b1053a377c553829309c2215442e885722ee22cc8b489a304f642b42ba85ef0cfa2ab45b9909922860c743ca413786c60aa482f82af053a377c030871f153a04cc7b58d75001e21ac8de88b3008636e4849413380c208b401f810502fa05c40c18d41026e04cc0f74a9d8e3e01841b182a920be0a745da471f80c20d8c154905f215a2a74842826d178646f2302c7e30e3e18125e1d085007e01047b58fd50526213a5dad085165b46f401f80411ed63f5417d894885bb168413782dd10cd2c662d082dd28852ab62d0882584de01542154363845a0b141b18eed25fe4fc42bf8589069245ba1b1c82521564fcc84c836310ce50cc42b80eb16310d8e1628aad1ed6377c1498b2d20be0d841b183a3074a0f5258cd16916312dce32c841d1aee10ec8494b2d85320a4c856933120bd2c6641290ab04de16849f990991b060b22587c70d29192c0601c85a104de1c848cb8ae9a20a2172564c02102963a82556c8cb210a20948558aad1dda16846ef93f3058a01fc84c83a300aa36fc7ea81db157300847e44aada5fe4fc4465857f02ba2fe24e0c04503b6219c42a917722fa0084060926d018e025482f841d2142514ca4589331bf248d2412c8251ed61aa49d54825a5ea01a49808eed0b9e095c6ef80b5083a003c856869d252e502413b40b58b9e209412b92f5016a01a413b849c904b2a9485689a310d622cc3548db91382424a05ac0b5073e4ffa05acaa5215a00bc0758299154e02d441291771196268e14e82a913452a9e0448087214201d482f4aa58b9e1a74ab249a39aea417a225c9a308961eac54fc0170cb12a76087927c952f00fc9a391ab0206164a54ac03f268e178c04785549527395c2e84a8397ee577a3c8c5b10e861e449564a4b807600dc7a04a4183fa23549b186c8945f523c9f9888693f3043c24147c79fb60bd483e411f8f8e047a3c8c79b0f221d6c8e749c9a9723b2a4e3c05304c210aa4e0c5b30be926f62a7854d18a926ee01f81070b2526962d790f69343029423292da824b049407e40d581aa2dc24c9c03528be138215bd39b056e07f24c3c20719d504c61a48225026125d64fc8b5482df05bc9b249538082063a104c20903dd24f61cf807e862f0c5c09844898762122248cc0210a0e120a43bd0a305da007c1b344798a324b321edc3db08f1212601082ce9087141c3d9c7a90ead1c5670189ba8b0f161c6ce4287850e3db2388d39b248109f6307827c8bcf083c2f346f59e5a0a5479f46d7a75e37ba352d0e721691a4e00f93ac8d1f109420f8f888bb708649c645858b9a4252288c74b0d4a180a275c4312a1104be92b9259025e063a270c035047510ae0179498882328ac0548a728627159c18983db802e11ea163c2c7153a43aa040c015003602021b3c05d01d101ae035904722110d968528463040207e41038ca31d710af61088bb4850b176c3b84223863a095a0b7cb0f02de3e1a0e5cae91085071e137886e832f236424d411ba0da0cba080cf7d21be108c87140fb8ace3fa2035c5c30b8e414a010c393013601ac38880fb0202026c03580b9017a008400b89a51a1503ee035809b0396046c07d8d2a8237026c0358101004202e405e8017134a2722080c09b0d1e01aa06bc995031d01ae087810100fe026c00b8021134a040406b8603041a088c3a2806b2bb20d9206ccbb9177618e45d240d78136035c06c899526090406010809b002e180c3a781c70446269408081ef02b63234aef8505251636c4aec873721ea012c2cb811b085214ec4d0818b06e20af4a828ca683171bd4162411b8a0e026c11180170626046c1bb8371057a14f41458411032d046e16291fd21f501ee91c8b8a80df292c8e3402586ee0b12010c10f021a0094010810100fe026c111806b82da37c2012c09b004205341118101107d008604d82230e2a00840c893e1031a4c141a7806b0a7610e42148025009601ec43b406b844600840c6815b0e2a026c98293e1032253c403585390a5a11b449e87cd1a5a01bc6ca943b28a21e042cc85831602046c00b80eb131a062c9738aa884732e8c5cf86391725062e17785848237026c0da934b194a046a037c22300424f84035846d260a026c29687cd0e2a1fe429c8191069e0094037873529aa012c792807b8dea232a037c191069e0cc400b897480d7088c010818d0e2a064491b93e129e201bca1d9451226a15fc2c18f2f282e2c04035851080df005c23c8223004206340ac9237260a4f8403794c90f5257ec7ac853d00963cbc2cb84112b9e1f2c686406f802e11e41118021031a026c0ad871503220d3c1989237260a4f849f19293119601bc03d84551e5e34342c58e2a80f714f4852851712a501be3f78533243a51bc6cc406b85860bbc81d40218e2a141c28284ed0e36026c11180170dae324493592f1027601ac23485310a7610e421484eb00de1cfc89a957900420dc415e8dcf288e3b6414588491c950086648804b04460b1414e80210dea065a037c22319221f3404d92f100de0dc415e87fb22e6373c03d406f80de148c927836680d7005c04d86d724d604ec11192f103161c5428385050e3603ac142837706e20af43fd853d1d861a4c1ed9451047201ac3a943db8e2a141404d828506e21b5c15e926b0a0e) (q (ReplayFast.packedGroup 6 0x56c982834f043a426c0d2804b2a4a0a041b787cb1eb2096cad942818096054c10e81df213659340ad834f071e3d6412d82c5055a0a049cd8de280970d3c01082cf02a64a4c9f185f703be59340ac964f260a0d3c10e909b034a0e3c3fb8b0d0ea2154c1b782ef0e0e062c3a784710a5a26842e586a31c56012c8e292e71b5e108c5c9474fa0760b0a349ca39247228622fbc15303be4c141a7821d071e008434992930bee438418b45f782a61a4c9f181df043a426c0d2836f1d2617da349c15303be087484d964d02b254941ba85f71eb24c8a2fbc47b0fee0d3c0a981df2c9a593c982838f13020b1433782bb05020a0c2cb80290d2611ac6968aa90bee260438d90830b32078c665925519c11a4e19886930dc22a22349c7f7071e17de39a871088f70d3c42442e9a3b60224a1142c793020fcc4e64153858e141c010898102a6052c0d2838f1b620534072847a82a70b1c28381a5071e0f6c0a980dd091d054e10e838f034a141416385070042120c1ed874f0fee0dc4336871b0bee34ac07380e108b2361c38487070e6e1c341c783751b0e1f246868f3b094e0fdc0d2898105d21dcc349815285d316042c1828d06ea14f417490008bef08741c781a50a0a0b1c283802109060f6c3a787f706e219b438d92f11922118c2fb82652c8e50dc97983c90b02160c1ba82c502a6393a2fbd25b02b6141c163802109060874978825b0fee17dc384929b1c8e3d623a7cd451e5e11742bf8d2b091e0f24132471fa1220dba2aec7490e6e43b2163c2c708ce148e0108371059d0b1e0d2838f06e20b1c0a5814d0ef636c2163c507004212043fb81a5071e0874298843f0872110429d82c7091634ac646848f02b6099412d836d9eb24a6a163c507004212043fb83710a0a13b41c7836d19220cc4681874f119619bc34282af058d0db6283802109020dc41b691ab06cd0db64c0866f06da1cdc657436d8312141428384ed0556148c322926e85f309b48fd415386b6077c0f081a5043a19f41c784ed004214f41ed87831e9e0a8479d8e2b002a03348b8836d19c2332c5bd85c302a63ccc17c85de86db0db438f855d163648e4593471f8e3e2e422aec79514062e345c587df0ab91e569488a0f26562e9a3c1c4ed01ce0aa46958d348e3f4a445eb8333178909761a78021292a4ac424a80610c260974361863181020bb230ac1ff04063742308cefd05ee3b9218bc491062d181601a8293296d17be17b8d3c8bc71ea4a4645b79fd2308a2c3c0210952128c932808127c1088e3e487c1061a088a18cc7c106322c321a5c7fb06964f5207cd23d1dce51ba034c2a901f20b140328069074637422c2d1f110ba20a442a917d006a1834044840725be02dc285922087170aa41c58e9316be53f4a238e8126c5138e15d8bfb03f2081c4a9443b9606138a196c1f9040e063a140c01f00260a045fd40a1814241b4196436380c208f602191bc826f09ac17d8148819316ac01782fd04d608f2041c10f2b6d003e0419029001e097c1308263210a3bb45ae90aa801f0d8c42e88b30876424c007841d1b71003e21d9093099a42b42d3836310ba20a4410858501d6043c0868eed1ed604dc14c800f213203249c1945d20bd161621d9093099a42b49348aff1ed510ee21d944b1ed5132e21e936a887710e421d936b1dd910ee2c2836310aa45f401a885d105221648f084cd215a169c19290a107a24264556943721550d8e01084cb21560d8c7b58e33215a16bc35480830b0e26b4849843b08fa18c4ae182c88b0f132c85583631ed638cc85685af0d52377c149905f1d221e843cb89a486c7132c85586a9010604348ad90930b5a26b41b190ad052a417c04985e31faa252c7fa908486c7043435484432afe51341b1853906ee32d423f44cb89962c247b544cb89960a6426690ac8b0b16147b582930532417c856843b0d4616da2c2c10d1afa417c14a93712159132e2d08ddf135a219c270944321263bb47b58fd5020e10f463a43638f06327c1ba93c6845b00fc7a141fb80da161209bc0552bfd03267b590a11d4632aa05ad2b10c05020e06490ab010602d45ae8eec816b0d8c6ef822d0562032485585cf010604dc85680b51ed63fdc06486a9215504de34e85af0b0e4a5a041c0c92156173c1b182a920be0ac414e8ddf026e3dac0fd8eed00fe020c856869d252e255440b4083a10a09ac01785a7052a183c11d885522ee24cc13d90a1010610b4951884f1fa907ee09b82e31ed504de84283630552417c14e81371dda01840fd8b2d215907ee06490ab257e043c2e7869d252e0b3c4aa89b4826f032485583630562377c038807f093a205c05a90ad0d3a255205ac0c92156003c05a40c983f6421409b8eed0b420d8c154905f053a090406482950c1e219c42a9177134609ec7b58007138236fc7ea40c986c60aa482f81371dda07ec03f9085215a03241498f6b09963f5417d8b01036a55fa265cddf0857076c0bd8ab8819304dc776826f150a04dc77683630552417c14e886710aa45dc49990a110ae45a485681fb210a09bc2d08de11bba0bec7ea80c91ed62a9c13d85750c2a18442f886050bdd07ee1b182a920be1c7c7b5842b052a42b41cf81fa885704dc776842b155a4262215c1371dda09bc1b182a920be0a74433885522ee24cc850871f1ed6168426590ad0c1e) (ReplayFast.packedGroup 6 0xdbc80b81d7083a1094aaa8f4088371154189405380a61694134927883af075c2fc841b1d9a19441668ff106de2bfc80b41d788363b34328836f202e0b347f8861f03ad1946099826b04de3f9444590148c3f04cc2efc4412961148e28596008837148c7a08107007e0dbc80b82cd1fe206248de95b700c23fec20d8fb88a47148c1e2901504da06247f2452386de405c14c82cd283e3fc2225c455233d10f632c84830a720eda1b7c13302750b3621c9437059a512c7a042cd859a3b341b79003084e4daa1b7c2cd1d9a51d480b836f1c6621648f0885d105221548be8299006a40542d0880a86df0b34766810f059a3b3480a826322ca3ee2166c2cd1b2a405a166d015059a3d042cd802b02660a64433885510ba21648be882923c20dbc7fd88b70e363f9a1a4c59b0bbd0b3680a8047026604340628d7d26e2400c7e19017052a219c42a91772c4d075e57f8f4082671a8c80b843d1f86183c1668ff10b4a0d240998ecd0cfa0a547c989ad083a109442b86a91e8245a480a94cf03ae0c9a21ec2cd1fe20d24351901702663b3433e86a9202a0c9c57f96391e823fec03482dc859b187c3519017087a3d041668fc3053204cc766867d064e0b74b1c8ffa887b005c1668d7d1f850b36351901702663b3433e86a9202a0b347a0843d064e0a5416e81d79ff6075c9f942cd8d46405c35490150c1e0d2414b86a3202e04cc766867d1f260b7421182cd1ff50d2630f813304de3b32099c13300c63fec1a494750ca20f1480a813300c23ee413180631ff6170c02685a10cfa405c2918f41006a4d0c14c88830c1e183414e844a8a4704cc0318ffb0692005c21e923e826704cc7fd823d0691112e7e182a1200504ce00b8651026656247f84133802e1c7c099867d078a405457f8d49202e148c7dc4133878a40542d080170cfa35ac13682632c563f947dc8ff123e61764b1c90cd0a463f0c09986510896405a328d56d1fe2005c1dd83491ff6018c7f586510e3f3d04364c03f2b6d19464c08425202e1a7c36443499fe200f41e290150b42005c33e85c30692533c66a891f10be520420e89ed1a3602b47a043498cfa0f1480a8ff10b860f4c2d0826d04c63f947dc80611b4a19446dc88ad22d217ac38d8189069205c42749011002e30b423890188ca30f1480a82631f7201847f891bd007e3d0421286508d9310746b584212006481430e845510962a4a166c3d12005075e30f8017018e346c1578d6b03ae3b3416680690ca10b36137867d05ba3fec8a182cd1509194635190168c3f1aa480a45fb8d5217da2fcc10d1e8117de0108ff48bbf0c9c41282991e8201a66b5829500d23f0a2aec0612379148e291901500da176497f9455237a0aa412d803f1f863d0414986a3021e3f9c16785051ac9148e6b583c50d3a25548fa8259102e092c03f4349857e0d249f8444b8c1e3d0452582970c81106e7f2803d0b5a0f04455914d04be507c7d0824f15fe0a5417883051e823f0c8b0800e878b0f14a008ff0878b1aa4087841b078a0b2220dc6a90c06083408780812022106c3548603021e403c65482ce88370eec7fd897124ae402c9268810878b1aa4301810f123214142839649090210a4852438f85520a746ba8fc286df0f444059002864f3ee419385a1138d0c9e7dc832706de3d0414c8293202e3f0c351861f1aaa3fc443291b111c50dbe1938fb906de112c80b436f821a00bc1348053052a3f0c6be8ff11b6a35da193cfb9064e0dbc5848f4086df168401780ad1a6d0c9e33e863d0276405a166c31b06423f94165c2f1001d0a161428e568437109ca1b40c5812a03120b2c165064d069601082cc831743bc1674153806e0f12074c5af2b7215742fd40df8a1654ba03dc145094d017e03d8ba680970874010838f034a054c0ef804b00be063444f818f07de0d3c39c8849130232bc336866f235603a202fc04b02a6077c4c0805f032248640ef815300be11ec0c8405f82a6012c0ef820700be087484d81a5004205c495f92a50f86037c1b782bb059640b206fc15300be05c41b887c3009600844c082cf2a9617e202fc04b03be08740a98745031e064484d82070b6206941c78021130242441ba94471eb21bdc3b9821b041a46ac337828c8097054c10e81df21360e3c38d804b031e06447738757247a081c02f80df0a460dc43fb8cf106ea0d6c3ad8709031600a412d821d031e0d540ac815f1302506ca2394c90d92106c2398023168e2e5c5f38c2515aa37d44b5863f077e47ea20dc11f04860ade12f826d0ca1062e10e81df02a6012c0c7909b0eae48f410380df06ea0dc40c5428185f60bc47e384ad1f99037e0d2871e8097054c0d2804b02e2227c14080df27c60dbc126c2ab1195037e140821d02a6077c84d804b02e2227c1ba81a5071e0fbc39a87410bee0adc1b7909708f619f41aa87cb0eba0e3c39a8741056e40043688171069e0cc438d941b0dee3d6412d80dd256a232c03e829d01be56f420d8d1900521dec23885df0e9e384c4d5824d16c63aec59e45df9eba334411b8da70b86177c804824d095a3ce23bdd5931eba1b84119903a856f025c15b474f96b63aec59d45f78096008410e81a5071e3a2a140c153069e2604140858f0b061b0c84185538fee2122140c04b0042054c10e81df21360204175404b86ea054c0ef964d02b2)))) (q (q (ReplayFast.packedGroup 6 0x154c361937904161cfc3098225191a0abc12e8e9d07a9097611292b11c8a0972309cdd70e860d34386802100960e0c72382ce84170d34386820b1f7635943ca420b87264ac42a986c326f200844c0873d0416089430991ad025246ac1f9420b8aa6375c38685530e7a52542e792b10d8600844c085b10b2a082c1674553869a1c343cb87491952154c3aa4797869a2c3c52f87958706012c1bd4749a92a0574958834d0e1a00843a4879702521e843ca82b105911e861c98fcb1ea51e5e3a494950c2649ec1c992b10e1a15641af8e1f06f5184ea4a85cf02ba4ac41a682250c261d3c158836b0ab10b96958834d0e1a1fe4283899d0eaa3714172903e8f2b0e4c34b8d248f0b168455746a588e61a923bdc2110426008450b470188e62ffa084c393043a0422366d36b26a91a4e1ed812708c519ce021808287fb0e4c01081850b250f7625c84bb00d10c3e25f8ec885ab169420f91b51265055e13185c700b600f42d283ab1b7235248c2941f1f4222ac319829522f64534429890907ba2e0c12783fd066e0b540ab8875061d199e45589668cc701c403f461fa86a21522fdd53b08ae14ac1ed44d9a9221dea254c2b125e90fee01083b687ef0e4c1548f5b058a0e8c1d2861507a90e3601082c881db03b43c241478e0225d452740eb860203aa05fc6a315e101be2b3964708360c4c22d845d09520fdc2848d4507f61d0c3a3891904ca51540bf8d2b0b161f3c03787a500a22782037c147071a326405f8e6300dd12a6189845d08b6106c2b384d109b2135c1fd8d9b2a261f3c3d48d0c87f70fec6a1442f937e4984aeb43b58a021d621b4c9c51f590c6e28b80a4854f17a4570422f93523fa20dcc0212b6e4ca42c941b78852043c8d59414835b0c6c7614143aa0a187a0a0cc850c761f7494f4131873e4362096c2a1101e199ca82867503f9045e00b82e72a222bcc09683b4822b198c15340ed8f5a19ca039c4410ace0784571406ba46236cc9c094b680a3006c00a91bc8057021c2d283ab0c1e06e40db802b1f7e19044a093510fba22ac07691771aea198c345893503e604540289662801b10bca1d400b8b4e238446c885f127201cc11f40018c5a107400683af0c1a107c21183491f06000431f8da728523cf49b58eb11a2a169c0058f7705f609ac55b87a30f0245c41e48f9b002600542c192570e22134c03f400b845e34540058fa722ae1ea491180131eb254341b4400ba8523cf468a83010f0245c41e48ba31f36004c00a85810b061e8c6449257051e0a343888f6706a60aa426d84d310fe396c0354001801a107c21183491f06169c306800128523cf2000c41d02623e7c00094511f4d00066898d17060223f425e85fb10aa21747cd917d107a23d446b936b1d62431c000800b022e04647b384a72a5e1314285840909f255cc10c925c826350ec9b5945122e21e04189857f0b063ac47d38011002a3e6c226925711fa131426888551f1a42948bd805507be171c8e88f50824b077409283ca81d700e467d8ae91b1101ce31f9568801b00348648b091f2a18b40d68e5d083a169c14c81412566159ca1d936b1ffe0c4c8b887810b063c548f382fb002a445425492570a321344269910100aa01cc07584830cda04c20a0c41d01a74dac069400d96123e5431681ad083a4dac5848f950c5a06b4a14802116123e5431681ad1cba10740068567287645c43c083130906160c00a91150cda495c25484d30a3204c635581fc801b2c247ca862d035a3c547ff82990b4e00ac0108e5d222e4c1491b9451223e12f447e8301245a050442e911500160034004883d0f2a050c25386cd015645b4098856b0d251e567ff909f26f6046499c46e78dce008465e8eeb2992146404d81f90ad6120c1ed866d2272118a04dc15f0eca026a373c5690f36151a093c69909050496093812519791abe18085a30d5e12dc99e88e111b2217c49c86e711f917ee42e8039060222fa101c2030bf51e0e5b68d6c8c2b080430a442ba85610aa3bdc59f299d19de1128b1089cf140c33b436b8f9e0daa16dc2db09cd1dcea158c748c33008430c43198fa20c6220dc429083508b6083822c8e9f019486646758fa2261a15ac0650569127e3e786748183011406081d128562bf21c8c391093d1c7ea7f920e8ca310a46e946418b4a190230fc38d194d17ee0fa8cc08137026caba45f98b5644721b5c6cb06d51636a158f988867163421944e792c2488a218cae51a0d0faea0f8f6c878b1d844b4413382662c721c7c9d9149e2a3c4f3436f80e2064a166c4e709ca17541f541d783ae1f943f38bec83af30e43f68bf0826728140548a52821739fc28b858f164612a4085843080d30dbc80b82cd1fe201a47a08aff026640541e285f91d9904ce1b79017059a3fc40348f4115fe04cc13682631fca3ee40eb8327873e06920ebc2cd1fe217ec1b790170b4a01a47a08425078222ac8bb838e80d3075c1b79017059a3fc40998327078a3b342fc8349283e01a403f8fb91fea03ac4714349883a5552193d015021a0c9c20e9268864f075c80883271fca1ca413682cd1fe217ec1b79017230a507c2e280691f710c9e09983271d9a04147fa432783ae40441b79017059a3fc41378327069201a47fd8dbd283e402c20e841f1b96400a2fdc2cd007a3fc22fcc26b0bf63f920ebc2cd1fe2) (q (ReplayFast.packedGroup 6 0x227c1b894ad02e226043fe8b2311960934354869906a20abc3668a4b0235072629c85371c4d053601f81cd0b25042602b821d0212081c02e818f029a46f2084c05702b622a41408537004211f4351805702b6042410e818f16060a040ae852d0f9a072429b80212356105416182e506e20cf4a51870085cb0b0c01080572356056c35186a90ffa042410e818f02ba2c0c29681c90a7214dc1e282e505be487c93043c59c761c42172c021043a056c084818f03fe164c172922313a90b0e02b8021043a056c084818f23561a8c35486990ffa2c0c140815d0a5a1f340e485390a6e012c07c89b506f615c414482c303a60b9656a8aa70c8a2d52161c8d10c8a2aa2140c21d00ae056c084818f02ba2c0c29b802108d60a04009852d0a7215a4167837113220b2485284191342549a140c15b237a015a0e9c47305020bc464e8fce82b72604008801902b6074c6854109930205340b5810881af08744c0820700ba038406b41c980ae14dc9b5414b93021174031810880af14b402b814b009614e40e4839506f5052e17282c303920e5429685390a6e087401089811bf60f140ae82292c9a2a24243814b029a224c07284f10fce2dd46078a23184e1c5460043c5872a37ec19e848709e230bc5118c27042e0f12243cc351456310410b87e11ea90b960e4852d0a72309460d8c1d0ec20b946128395045237ec75d42e58392008451082170a72309402582e517b62f3c9f78b968587087429684870a7214dc0ef81912c9a0cc40ae851300964b8476385b71fd20f24a1b92ef058516de3a28f5926460b0a289c1df043a14b424381c90a7214dc0108dfb0de644943c08fe90b6e309460d8a2112a22e5a0e4c52d0a72072428981df0322593cb26833102ba2f9c5f48bf317d62f2ca3388e90e06239c5ec894500961cb45f841c98392144e1cf8274890f3c3c98287cc80af087402b8512839314b40e4848702be13a45e492532c9d121e24383310a5a14e4a8e804b05ca56920e4c52d0a7208740e4951d0ff2012c4c8806302b6019c54441c9890e2d9429680570fae00840408569053d015e0af8981043a5934544814b029a072403380e500ae0b342c592648a27057c27284e90e1e161a243c52d0a722c0ca8e804b05ca2f9c5f48beb17962f64243851311f622649ca8b88954f2a9c17c4b038a5a260410e815f0ed2312c0a5814d0fa6382407282cd24ca162c38794f68d7f1cc481f85b10e7a1afcb1f81fc92a7057c10e810912a61da2273c15f044e115422c84e703dd2c062da8e2c95fb07f43b6891e95e7213c43f4af18f2607f2574c2990de92b96572806905ea003a572c2f71f890d5e0cc8356957328145ca8b8916662e7a40eca7d273502fe40e810f017d26fe55689be85f30be48fd481d883a062455c8ae526d60be617c881c95cb2ae420e818926d647ea55cc189154e041420e8d1a955f097c1369056955b097c1368f50954f2a9c1848425137d2a9e12f826d1ea2109482b43939e56098c79e409b8726026a0dcc39303711b9e1c986e6953b0e4c6a04125872604920d6c39303590ed61c983b4825b0e4c096410b8726042a54bc3931a75045e1c98116850b0e4c14242c787260b1a074c39301d12a561c98ce495270e4c54a42098726082253ec39314f929061c98a4088f30e4c23c49bb872626ea3c8c3930f2110ee1c9843a81f30e4c07c4a8f87262a5a43bc39310ed2a0e1c98a828bcf0e4c2f3471187261c422e8c3930ba10c5e1c9831689d70e4c275436587260d92224c39308912a261c98f1086230e4c18846cf87261b3a53cc39322e5297e1c98cde94970e4c8ae48c38726230a0d1c393034528e61c98f9c94330e4c53c4a1787264152507c3931b9d280e1c98c44939b0e4c83249c5872637524e0c3931add074e1c981d2829f0e4c0a749b58726401a328c3930ca126961c98f5293470e4c6d4468587261a124cec3931e45015e1c9805687ab0e4c1ea49918726545a4c3c3931e7525d61c990a292d30e4c9454961872652ca4aac393222124e61c9951292670e4ca41478f87261e3a498c3931c5518861c98620923f0e4ca6a4911872651ba471c3932599235e1c98e5691ab0e4c6e846ef87261bba431c39310c5234e1c98e1e917f0e4c79748b7872634aa445c3931c1921fe1c98e728e9b0e4c3a6487587263b0a432c3931af5215e1c98c6c909f0e4c5fb40fd872603f2019c393006520fe1c98910907b0e4c46a48258726234a14fc393053d205e1c9883e90230e4c40b448f8726123a407c393101d20161c9880490170e4c9a44085872602123e9c3930fa51f361c987cc8eff0e4c3bf476587261d923afc3930ebd1d6e1c9875a8b270e4c2c945578726155a3e8c39322d915561c985548a030e4c28044d587261352248c39309210fce1c983f287df0e4c1f743b987260ee2125c3930495083e1c9820e840b0e4c10241fd872607f20f7c39303dd1f3e15595148f5b0ac489347a3872638c23d0ca21168e02a4534479780c622a23a4cccd25590f9e7838ae115ba2b7c01089ed043248444828a8d12620f9c64287b529c24af239fc2f105f63f42376c2fd00d1184e3098b4e8dd7081ca964613815229c212ec02104ba5294a46425d8042529412e4553802645d212ec3931f7636a44c086ed0dd626441c6420b87260574a4a92b1069a) (ReplayFast.packedGroup 6 0x587435788db001634fc47882f705fa371c6f481290302127c18c8e1d09ee1c6c3918e230a22180c34a81fc89ef153c2a584f6895f0a6401a85a3095e385cb0e88e111ba21b4415885f23c210a448591f11a7e0bdc17e8dc71bd2077c1cf8be318be368cb33915f0dae508230fcc891b8d12be2a684290a2e300a1e6c1230aea108c2a6854b079a1c3c6268c4f0a5a11b40a343cd824615d42a8854d079a14a422fc46518c10f362a8854d0a96318c63984670a5e31dc63c863b16c1048e091857502ce0f3422f84af285204ac30f8e11048a1dc4a3d86c5271d187e2a884b79072233442f85a305325892257c45f08d212f42a88d3f08725764006936b2c86353414c96370c3e219a234c5511c3a10e4959800d1aae396430f890a88bf168c25c845f085226cc72c445f897212fc6ab812b0532109401b83bb0b46154422f856908d2262c72c85172a760a7a234c5510efa1b7c0ef85452c8247c430f8e5888bf168c2a8854d0a96316cb208e5910722334415898b289e1df48e643cd879a117c01b84b91cde1094b0c43cd88724acc3c083cd097a39ba22fce1d095e385a091c1670aea168c2a881231012159c44f845f0e2a385c25b8d3f08d2159c44f842908b21b8c87c47158ace1c5420e85a90a2e116429f81d901091c562a8871508d3384414c898a88bf20240b385750b4600dc2129619097e11a438a845f13663532234c4250ace227c44c88c50a7611a2462c54b180911a62a8854d0a9610a4234852f1caa28fc54080a9131522662b388988e0315442a7949c88bf20242b3889f02ce2344380845f1189234601085670a9e152c355848311a214143f78c7a91a3152c468852f19022f12468c54d0a962ef436e8c7e918b15342a590f90a3630c244fc5510a9a152c1ed8c690a5e319a44cc54b187520260b385670dbe152c5ce45f58a9e152c61445a98846109470841238aea059c2d4877d0db21b7c21c943b0ace57648b8936b0f02160c00a81230bea21548f845f5a6d615442a7917b22fa20e465c8e551cbe363c5a089e10f99048e2ba83d1001a38e473a81230be916a60b385751012168ca148551087250ecaec800d22e24dac2c1801524ae134414c85a90b46154414c890b1316215472f8e351d3e32e2404c57502ce168ca1485510a9e0f3425b84392bb20a64485917126d639d44c588550bea39548bd83d10be3363c71c43cd879a354a2d4c98b1a9915d626685a91c5215d474384cd02ce154421c943b256657648b8936b0f02160c6b38e8f002a333c73d92570806134442a8e9f1c9115d626685a91c52059c40485751c922264667889f1d1e16cc2f8489f8a9e152c3918cef28b1226626685a91c5220242ba8e49016315442a7854b00aa02c41ec4809899a059c25e94291acd15d626685a91c520f4473285750ce6333a2f8c4cd0b520ecc7144575899a16a47148089099a059c2a8854d0a9e152c40485990b663a3c391826f09ee23bc479917d123610242ba85f09013153c2a584f911de45f4b0b960a8b53133401b85a91d0e059c25c854f0a962de46b845a9899a00dc0b385a91366587c7328e7b0a9a152c2b3851718611f360068e348ee31154b208245085253423a2c29910cd1cb62e381fa8e2b15342a585170ace10a462d470f8aa2310a381cda32c663842380c75f14064994269851903f91b4e2b38c1e8d9b17b41ec46938d2253ea31ac72309ed17d641b8cbe86cb477c6e3428591ae0a1428e87710a3217641b245c7a34a51622dbc6ad048915c608686a3014618b4abf93c70a271eec2a681e703e21ec42a585390a6631f49018a3e82cf059c2668e9a888b10b4a0a440187b201348de41fb8b4a51020b3c40102ce38bc5848d23084a07ec7288809033907ee5848d2302ce38bc20085a715fe26cc130826f1cd6365c0fd8e94833b15442a7819c8437107cb08416782ce512c6914167888a3a542d98167043639aa0b3c4010aa220e446686a90bea217c0b38d96888b0a64200855110ce21548bd917d241a20e472883d11cd5100666b810f19ae111420084391c5d10062008d230b4e10a44d98e6a888b335c2008d23088a38bc21285131d2a1aa424e848308fa1fe402b82270ae244cc22e9649201e057c30c88d320dd15c624e854f12e23002289ccd70802348c2228e2f084a0a640f887b10a9e4c7c719899704c609b46cb8e0502fa06241cf806917c60bd4971800f146247cc0a244458802348c01a82990b4e50c474a85131cd60f44728844522ca365a222c5c30aa2153c131805b047611141ef4513a8623a542008d230aa220e4466885f22ca38cc1318d96880310042658e2e880310047358487807e041c0624401807e041c2a8854d0a9e183420f8401118a22e4adb88a91ca2013403083df0b8e365a1b2cb7106c911d66d580c70a5a0a7a161c50324764e3c11387f910ad0a061ad9284848f091c010805719b5091e1408331048e0784553424786620b0c1b882e510760a243228b1f066a0d0c598824716b10b9601091aa82870a2c0a1880f0b12163c0ae9194858711d45754281804258aca179589043a015c2c0805d07de44f4349424da83e3bba0e4c7250da626ba02bc56700ad04fe4d58c710846109425790e4823700e409f823e8213085cadf405780ae042429c863480af072402b810902e214b429c85370096))) (q (ReplayFast.packedGroup 6 0xf6a2fdc4290be30944425856b0ad2171e019888a8b6f014c18c80371cf637647438e8f094212b495d84688b5315442a78c0e8a3f002c8a0800b049210a42a8854f0a3e303c189919c8a3f002c124854d0a9e152c22c845516e2309c614851f0b4715ac6464311885240fc9b085fb062114ce39e903f2a6a14044c1452d80a60c6401b872c89bb1e9441e939e887b15342a78a7f137a02ac51e431980a615442a6854f0a960c646138c29181e11942368c01144602ac2968a6a8633137421e81231a7e014c2a8854d0a66159c2b585691c3a00842d183190b5211942948c108b5334fc532813d1725168e2a8854d130216a40558a6714da168c53445a9930215442a68a251442287c2d1c4b10b46215c70b453389ba152c091843d1a7e29bc60f813d1739137621e81231a7e002c2a6854b09ba015c618853312e21bca2d1c00b09da12c470b86c10a2e16a471485b5244a267ca16807c89bb58a400585510a9a01bc70e84dd0ad615a42968c11183a116c22e84b111c6385a26ec5510a9a152c6188c13034e1174432443b887623e46dd443f8aa2152c533846514dd10f6029800b1d8215442a6854b087a38a414c8b4b169a2d14294852b08d6263221ec00b1d8215442a5843f169a2d14236846508d610f221fc00b0526368c3518926880315442a7819d07b232b4026946c816351640ce8cc880a7002c0588cdd00a63b0467c42458932126c2b980050785014e2008cff1302014c2a6854f0b46345c2cf84dd11de23cc8be88d91162091468484ad0786001424d42458162337400593530d824ff426d82450a32341410d96331a3a33a42da843f0f4a230c34f93e489bb168c68b840119fe002c0588cdd00a615442a7854b09f213f4256871b0e52342467993530d824ff426e8179048a489428d86f31a0a34740f7852b0a5e107c22e8c488b47100467f85758b9a51940054401816233742a8854f0aea323c02085a311de45ec20045a3816233742ba8c8f02fa33cc0bb804100a60f4c005898109da153c2a584f909fa12b438d87291a12345c9a986c102564ca42d8938f0fa2091491282c7012e0b022bac0530016153c2a58031033a230445e882311e6203427c84ad1a1209ac1378cf31cd2345a029c0b119ba002c6878053083a01bc67f8575191e00c40ce88c110460604406826b19e5128635d8121094115d62db8d0e80a7343c02985b7191d014e687800b0b4650e468b85751a3a35dc02988ab19c645ec8be819d043633fc0458d048b6f02c40bf8cdc8b471ea4005457580161e9c21f800b0d462862234c59f0785106e2cf96212c0d02c600580b128a233e2058c0b1001612d401d84bb1a12343c20d8d1708971ea4a1c441b8b3e106c20e843f085234746828ffd0435106e2b3800b0d8201bc67f94591176231c0b38d1d04363414a8485171cf2007c29e84d30f3625820b3c5670d821e9450c922516821a4441e40b18016048c67c803b0162323c225841b19fe11a468e87a502ce144468b41678b6a1a6ca9981668a23171c7124469889615442a6854b181a307460f846b0a56331a225c43f085234740648d04883733e489985510a96106c68e80c91a0a112c22a85d518c6212c2b481fc8837002c3d28e2682cf1a6c3a486530c36083a058c12319f200ec2a7854b016233fc0b38d0f080713e447988b126d9059e005841b00de341421f80c91a3902c62a580b10da6343a091d451001715442a681670246002c2ba851119ba10e4aec936b1a2e323c201885510ba45ec46c88f5241a33fc8b883c9002215fc1f6933d1a12134468784bd08d1144600584390a2115d6a25800a8187030c0b681790ec91446959800a89ef02540498702896704349b4400b80160784ac7800a895f32546b38d4d033a107c001449f8aa2153c2a584f911de23cc8bd88b10d990f460858e5880170f4409184cd02ce347467c800b19ba00ec25f80c91a0a127c18d8ce9052a25f224fc12302ce33e466e803b2c3e3422064c21b236e526a005c123099a34740058d09093e343c2b384af1a0a086c466885f019112be28b89d6893f048c0b3854f0a9612e424f8c8f16f238fa24fc12302ce12e40058d09099a34742d1817d19e61c9c17e849f115622c48be893b04361b942db8d04893f059c25c936c801700f409184cd1a3a059c25996192c3a002c46f82fd116233cc0c08d0f1c7e05f464744698a9e152c31a43d1824613340b3841d088210a468e8cf91a0a086c466917d10be22ac8aa8cdd077a048c0b384b91a1e03260918167030233cc0bf80c9191d0f36082880286cb10a45ff42f78a9a300a091c12305ee15d421283198aa2152c5ff8c1f08ca303217bc2f708720c6417b83cd024615d40b385510a9e152c959800d1a9a50dc1e4936b22e2242c72f85831972005442a885d24ae45ec47a920d0f9a134431a846886330bdc1e681230aea059c18c8e552c3a238442f84392566242c6a6431985ee048c2ba8167084e0f4418c854f286e4dac3c08e750be232fa18cc8c1117a217c46f961d12164acc6a942f7879a3844091857502ce12bc18c8e170a2e0bdca978dc685ef059c2ba8123079a384425783191c2e107418d8da3093e21548bb915f06a60bdc42d893b0a2e501c31c85510a9a152c5de8bad08d62efa17bc2f706c9127e8f882f7092e371a18cc0350a9a) (q (ReplayFast.packedGroup 6 0x14c6d582c11cca58cc6db91c1008a359c2d68d72858354240054285805e0024142402f82460024029802f0582385c00196651ca90b0600586c1005e043c4c0862d0b6203241e98053024a32f440185bf24ae0b049c74125821e002c0928081299104960298125011e024443241259076014a051c05302163532017c62d0bba03240048053014600bc20f85a507b206748bd88ab07ae39bc6b981251aa50f5e00483d707b3014c65f810b19710f5e0ce917b1156032418c8d7307a30324029800b021612bc0ee86e686330f44029402f801616c406481230a9e152c70e8cad033a22f4479802f09fa1c6c944402f8246014c65686a9021a26040918d79033a230442f800b0012385c36085b100a6120c23e899f0b4e00bc4b187f308e900be01782610475028e02980a30f7615440f381f10f62152c6028bfd08d611b46038a1d106a1a2a001c5510a9e169420f821b000645f41ec88ab28390a16029810d014639ec221957f0d46144c32c4249883e086c8db8db8848b014c20e8443085a38a4b088e10816310b4085400980a60a1400480b101923872004c0b100a6002c00484b1048a092425092b70af6371a004c54f0a96002446d88f109f10a16a1f800a8493236c45c80b100a6002c95b8400801315442a6854f09361264004857707be22f4479854f0a9613e2122c053001608d6a1f8d3e816315442a6854f016212b411a849b0932001421d42358aa2153c46d88df117222c41eb83d90ade17b2058c053016212d406481ed8382355a064c05300e6002a058c0c9115645ec46c819d0e02581c05840c98a9a153c0648244837b15cc1e140c991b622e40ce8701019202c60de94590e02002c05881ed1ac205fc69441ed82fe357a058c701033a326c0588d610015032646d88b90e0206740058511037a03246648d611935032601d851111b622e4380805301920b8c6c540c98e02014c17181ed1b2203244a78d7f083a59920f6c00b0e86014c34d929708861e9c9fb41bd80a6330c1718d8480a7014c18c81bd03da159c20d8285046a09246ab84b52c0e144446d88df1d0622e4458870112ce36145528e86849308d420d828500a60c6401b85510a9a153c25682490936126421dc0090ae64b441ec42498632106c1428235095a014c01b85510a9e236c46f88b9116235441eb423588360a14005823503da15ac2108567037a0c646a98e6f097614441248e74883708d40f6856b085215a422a82511096171a142c00b046a07b42b584210ace06f40298319006e351c71e82851c7212ec20d8e42884310a428b8b2309d50a1618c81bd1a8e12ec00582498b62153460e81ed0ace08d4005854f0a56145c4e5843b183508d60f681bd0632014c2b382350492355c72c84212c16232446f82851cde0b6e25a9606850b014c18c84212c1645f445581ed0ace14a429585690a320b6c74186a905090b6e0f68567037a355c18c859f167d0a1602983190842582c8be88ab006e002c2d885e72a6607ec743424983da08d429585290ad2159c0de831900a6002c12484212c1645f445586fd05b612ec25682851aa616c435485190bce54cc26e42db80a60c6421081ed006e002c36887bb0f6e15440648c4318a6192c2358c50849307b411a852b0a52159c18c80530aa2092416d8e65084a310c2358cc685b707b42b382490aa230340f682350a5614a42358658846b07b42b3831900a6002c2a8854d0a9e08d416d843d0842109473285b50f4a31ac63085a927b61c2c4e6443d85b6153462642db83da15442a6845e846b07b42b380530632153411a82db049210846014249837a0c641248d4c85b707b42a8854d08ca14dc53d423583da002c2a8854d036a1ea42a28465182107b616d843d046a10fc2a58c1f087a14bc3db81ed03ce1ec42a58c3b22a62e7226ec1bd0632014c6a68d670b4a26ca21ec23515c6002a11ad62904690a160de83191abe12ec74142358016147c3d2853d0016147c2da843d0bea08d434f883f0cda1a742d48981050a186c26e45a98f4a16d400b869f0cda1a74377927d274d147e2a582db0a3e3012296c6ab03f9147e0de83190776014c2a58421084a39946b385172c96307a21ec54d0a96154463382c38a620f6a124c4bb1cb106f618c80530016092416181bd083a10842128e650f4a077c2a341bd8586231421e8531087e10f429782c30272002c36887b703da079c3d8854b037a21144ae8787187510f616182da85ef458c25042c380a6002c2a8854d0a9e008402b82f705864ff46328a3714f6226c0558c470a6a1bca161c00b05ee14ac16185a885ef0bdc232843d00ae002c295851f05871bcc38582c28a3f04e400586d10f6e07b40f387b10a9e257c4238c58887b0bdc232846b04920c64029800b08421094732852b253a506a17bc46508d6015c01082490632014c00593fd087a226c43d82f708421094732431180ae475a16dc54d0a9630c2124c00b049217ec22b84550c6a11ac18882db0f4a18745804311801615a43ad85670a3e38f429683111d05147e0298319084a15a4214800b17fe12b417b8e390a3a14ac29685e71ce90b6e00585fb08ae18d42b382490a3e0b6c2db46358a9e152c61486390bf6115400582490c6918e621486e30bf6116487c45fb88520f6c00582490bf616a42b3863591f2488a2fdc5fb0852) (ReplayFast.packedGroup 6 0x1cc43108004817b079c41340b9839a02f405c860101f9102615f82a0880717140e440ed8fba100c4a380ed0e56256c3dc868288071f7449789592781100664292171e690f8e055810887bf07d45ab43d9ab56436a1ebd01f04c642021eac4a7291e248a1e9ca43150a27a455a8ab70f122ac2197c4a51dc21a1400d81612aee0cba1e8c06128d90f2e112815d0d6d03ae2ce826f01d50d661869322866723fc48288910cba4f7c1ac431996162b0419b8ab685ef00844c0815f0ed248ec0c780632356079216dc9311fd10b065558a850c7a2ad215ccb1d174618ec5cf40c9914e0322142c4410b9509261ed8245a356015ca9b42358ea6364c386925e845b1a640fe421b8f921c2c2e8420fa8161d5a0f9c43907b507c602e84628187011406141ed88b20d9a0f3c2fb0dd9074621290e6837b0f6c338853e80571d0c2e4898f078e1e4200fc02b0efe007c0918954833b024c9d04197ab820b220b3d1e32541052e19182b8826f16c428085fe824b0c348e8412385560a22015c2ad2a09000e001802a821b000c4264107800607ca064c0031285029e00189128147000c48740918f3a2bc2047cb230109014e954805304161a345458333150d01e615c83d480df213c12d4053950a2c6c954833904162c5a019cd93122100b63df87f11b01009e50d913f24722fcc50a9399229624040f59366801730ec5138a6f17da2d343f08f6503d64f22003c2cd07d100162d8875b0b29000e0018575000d000e0018053001600140398e3c800f000c029800b000e00b40018007000a38f401980270302351a013c003000e390c013808f1c72001400180071c7a002c36080330e8e014c2209225021639241248e348067000c0038e43000a38f40138053001637b421584411a8e023c4d38e3910aa059c085917d0145001e0198027000a014c003807900de37dc737813703d901e60058027000e0014029807908820c6406491b91d0d01e6002802700e200cc048854f00f1024678f95f11db101e62688ad6806700cc003c06f000d00ce013800500a601bc74180331cde023c0f64033800a014c00584410632032474387a5153e49f2013c0050006009c03c8033000a000c0c48e3c804f001400180271bee01bc6f64027800a000c0138079998601bc6594027804e02442cf800500a6029c083826d00f2233442f894b1526355a03cc00500a6000c71e80791cb258cc10d820e814f000c01980a702fe351a053c0910006009c01980530016269c42a917d11b20b6c71c84870882059c051ce3504363922048c00300a6390c3cb8cc8804f000c00580070122502c705802702fe06244668d3f1bd2217c4d38e228123014c005943f1959001e002800b1c3a16e4003406f80a6002c220806e811f12d4b048964800f001402991591c39001600280070976028a03cc095088900ce3cb8052800f000c029800b000e00b6a1f8e0a804f014c0838981007e13dc12285972a6e015c0a583da800f048c02980070f2e32b2003c123000e15d47114009844a4f82003c123000a585470b805304de001c00485711c51001e0058123000a585470b86c1005a15442a6854f0a96215442e917d104223d467a807909fa35e4003871b0116384491284090c1a38a2004c0090e42368c17a861e80130a54433400580a6002c0028235000a014c01981d10012007c89b80528013014c0e88045001600840bb822702f226049878009004e04ac76080908013002c760800900da002c04882650d820f8c92c4033800a00240298981011e029c0e280331329029e00280211302014c022808f0b2e1632048c053008a385c12288c911be12848a88dc6811f014c005808f012232343e8914126a650fc27b8e1705ee371a004c00300a6002c95b8e0a800b00141168053021a00240018d47000a13b4029800b0aa2152c053812518261154b2784410dcd04960048c95014e000c6a380050aa215340928c110ad615a442b41258006351c029845508d63534ae68d6701934c6c8db821a814f1eec2a881e703e21ec42a7854b1852303c511846b08ca30ac6008989169100be27681908013000c6a386c900a500162a6854f0a9600246a984ad005e13e4002819711dd028e2a7854b080500be2a7854b095a13e42a6854f11de23cc46c88b1037a1262004c1c100a5000e2a78009005e04940518003197e39d413780a68007002c36080c9024a0a14a0d82c1033a0c640018e86858308b400586c1283600bc0518285024a357c2cf83d0845b04ac1e58052814700bc02980a3045a041c6af82850ee5028e116800900a6041c14280a30ee6354a051c0a3050b110402940a380161b040298107024a51648bd89170b860a1411683d305822a740be80a32836000c02992a31acd0f4e394826d248d0b0611680530ee634e2142c22d00a6049401780c91d06355c083945922f622ac6dc841d0ee508b6092802f01920024029819d1cde3a0ca2c88bb118e110418c80032c66083e743822d1b59067609284bb0b5a127a092c02f0246014c71194591176231c27b8125136e32b2092c12300a600bc71194591176231c12284f7254634fc460882300aa09bc58a402f80a61104005802f0d3a16c4349937f0f1e083c909402f850a00bc02982c1033a031c0928cce85830434029419d824638a40ce917b115622ec46380c91d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x342c10e81c515920b1a077c59f01dd04be3e48e9d134a0caa049c12f012504deab08022825f043c3fd906a822737cc6988fef097a43fa049c6a9021e529408789810d52083487a81370a66089c0b091ab0102044c95287c30eaa45142d785590df6403c049820107e60cb2049c10f01021aa410682eb044e04bc4c090f50a66156ca0085dd0e361f4c16d8497012611f420e85350a520efc5d58bb916fe2edc1c48bba877f329406cc3bf16f5024e08782270fa6020410682eb257e260487a85330f86015c8d594010bba119423184190a56036457281a90126072a06cc0d914162ee452b8ba50d0e407449a41378d52043c24084a1026e1e4c35f44a18d52043ca52947d0d52043c240848302c20cb43e18755201e10a4231449f810251ca0b0c10f0a0a592435490f502c2597a24dc0e5092e50a44bc449982da05e40f740e580a2260424b802901ca53b42aa4497a26a399c799447580720012236c66f0cd619b498c951888bf27bc57385db15d9040e337866d29ad006600c8011020604149a383ee88b71334833439d8fc20e749e84427884e0f6a227c6a3154d07c603181f0888b057c17b84e88887095c15f835083a30a640e843b396ce4aec9b640ef81de4dcc23442cf844a0f2c196909084ff4b5450d8a6281831fd41b9812c8047198c77b802300c208f43318ef70046018445484cd0cc63bdc011810f01820b241549063053a435485a85ad007a3dd421a899a81831a8c00b90b50cc63bdc01180610d521aac07c80c1008200fc00291a3086a50945a1847108ce57ac4478b4d16a227dc13f8b488183008c331855d1ded008e3318ef7004640c408784cd21aa169c22190d32ace0b3c1d990b5018226b433e95b48767008c33183b31ded0b3e2668b09234503063318ef7021e0b2414e90310046110c86985c52ace133486a85a7010246ac167804102d646f4449804d01823dd48d193ec859f198c77b810f059e089401184432ace434c2668e67065a0f7c4dd87d1234610d47f386a51dce19543d1444393021aa424e8cc521ea02048d582c90caa274438884e2886b198c77b8023083a50bca7a442da3ae51b21fcc21701a21ebc986436991ca4a3420a95a71dd207ba165c7e70fc2320a14acae90dea0a4c7e0402b8602079c015400788ba001a133c1fd06be1dfa118d1f7079215fc8b8801107da135c9c4845d08b607ee2b388d31381075614a8cfc82c70bf416541539d4246445fd413b80d20f7443e410b90ea069c50740e99ac6467442b952f03aa388488540b98a0a495a049c65f04be127438d809320423ebc49f90428127127438d81e7007a16b4049800f1f56466481140938b5a079c049806924ea4142049c49d0e3610b200ec01d138501ce9a68d328063169c14c8992805f54941eb402b887200ac9b58efc8057365486e95d921b610e401590d7289645c4a1d8f7b0f0200542c1874521a2495c42a84c509a245ec6c790c4805701c40174005800a3f5c0158d951fc500ae01580051fae10e401895551e6100c67f0859b000a3f5c21c936b006a0a6475e886710aa217442c917d105247841928fdb001a1e047ee402b800a57647eb4005800a3f8c09d80050d463f8a002c093000a3f84212802b1aee22d442f8744805702e4212802b23663f6a015cebd021e0014212860d00563f640188839089a57ac7268369189639849a14031806e45f445581fa8057022421280370b4a07ec74b88ab116a45f44159601107204740cd844f0919001635480051d7a0eec0184005800a180c21283bb2c9256bc28285b11fbe0a64aca80e8800b180c4b8802b000a3f7a015c20d021e02044c083bb021600ac8be8dc10ccd001614c860312e23f640878081084a0eec7db957d115645ec16787fb02a6001409b8fad095601ca0b0d21502e6061432890a48217159c90a8483089a10a441c8fda81d3054c44a40b985320582035d1ef0b2235d2002d57d007a26041dd80610f5a173c98083f9053a3ef416a806b1fb617f439e800480e7532c7ee403181723ef40858fd7006203a47f18073052a22d442f899702a6024a074c6a900e201fc3d580e881730fdc7d68261017205862668fe2822f0d6c57240b981723f5a085c6a900e2037e133807e81732bfc049cb091e61023614e838c80e716941e083c3011a107403480931fae109420f8f311fb6042c0398472812701a420e9646811b1074368808d0f023f740068fdb0846512c798408d883a3f5c6d08425083e3cc40858fda80d70a5403485ab15ca01ac6d080df092e3f6a035cfd7052a00f457282d1077a22d4457882b23c24a840358f31012602347ed4093886a2d52046c0691fae024c7de860f052a00f42d58ae50462023406f8b35077a19f445588af22ee478413e827b25420d4c14e877d058a0b241c08221074a02e408b40df8dbe368406f909c8127024c57241539fae01a42d58ae5053210940b08fbd06b632249248da11fb6259c044860d115e054c8f081b50c921df427d41619fae109414c80690b562b94307808702c21924490892522ee22cc13e896706a6477c6d041618efa1b7c6d99231036a03f61a9838081270d6c359809322c2163c09182ed26f225d400a816101fa058a21fc091173510f623385468877196c9cf442d8d6200f4969441b8eea544457941cd84ae21d4846925e800b) (q (ReplayFast.packedGroup 6 0x116443141978102164c8d581b2832b0cf41a8813682932dec1ee8ca481bf576c35480de819714d493388d28137089c281809a803305245a3801906ee30840658afb15ea25b44f840cb84662e5a00cc019149e29241198a5680330b2400c814908022d8c51d8c21259e31e200cc149036a0d3c11287fb06e600642828919090219e44d1852f01960974384927707da006c4ce40cb8cf2141410581a910220654065926b2b86475c94d825a832b25a45418196803305241a7807f0032024c3d48194880305242008c1e88af1e8c0d34401984210645a343fd83be496a1e9ca4b0f050f0e2e291848767018c2e8438faa460e3c34c870911a50e3e29c853b07b61a6446987ef06ea1f24386870b004a073c0ec8af3117e570218dc39f0599025e113850327c1009e04b809f08c5002e0059593004e25ac530406f855e3234037430784024cea160d455245e22fa149c22522fd09163fd838e847b20f491142398906049c29641cb8a3213520cec1050339054e4fc810f048a1492081c103104905262838b690189051e27a8c2482070b9c0818a788197189c32740c5869e01fc40084e9041648f416f88431dce00840a48081059a186402b8b0d019614a4a2886d100fe0204a6480c52ad6074c23982b707a5032e1a782cd071a01fc112802101760b0423e40c588ca2d1c0628aef15ee100457d40c58f4226fa05dc2cd100208940c7819100420f2c05d847d0cea031205dc2cd071a064411283df07de08f40db84cd1002015c19683cb004213a423e91ab08ae055457982bb2b820d6c18d8373028e402418480bb0195051e11c81cb03a6051c4df40c5871a46ac38889f2817700844c683b71ed23e5c79f401983520d3c16487fb130200fc00c9347018a020c1fe90a501f23b9c23f80bb02a506a627c8092832b0d3c10582c90ff61d5c6c9875305be403c24095c101ce570c1b088b68293024c28387568277023c034411388164fc2047c299164901a609d823d0226065487f81a902fe06240c2806921ba079c149894b0292217489488b321fe00f40ca83c1083a31c428b808e8527044c0c490dd035209b42749130835322a409dc13b00c2416c03191130226062473390dd03ce097c034819521fe252c0a48855225245341278305060e248c007413b82fe044e0d48113008246f4030905b04be05f486e4113852643fc0ca912f00d200e408983b300c60184889905b078604ec455800f22f6206ca6584c5094e44a21d9c3b3226222a427443b3852643fc0d4912f04c609b482d90dd00c246f400a813b221e003a149c1a9008650048de913100c254a20d4c2931f5200844f681a915a202b454641a9887206a2149c4cb035313e427485451f5243fc01e91310352043c0db91130b860a4c1d98757145602b499f429393da05f405681131bcd06a687f85451f52507c7d0829320f20a8431492490556459c1ad8555035115167d490ff032a44bc8908c7109d244c437e941f115a0a4c8b4907907ee416c669912327464372274c6a90a49136e1d9875715bd0f96136826b1d610bf63eb89c485e72b9417e82f2871f27443ac42cd8d52152c2a2807104560afc00b856708e211ac2668b0926d6015c1c782cd09d22a844f68ad3148a09cc8e485e4859b39348cf83e5088a057c26d82cc89d355e400b867d151a2a844f68a4508b633446d380cf0b8613a488c454b8d52151415f80171002020434c854b0a9b4fc4191840a8a97005c2388b0900ae0edc4df45458ace24f2228c3450bd211441cd87b9129910de91784370b4514f62338a908a6f01840c545339e8a098c7b344018cc21002293c6a3148d122e2458a788a4b024c301451fa72e4c0a1d9d3bf1b86008a0ffc66f17f500c6211803083db12b41d940ff81fe07b206bc0d7086d06b60ff81ac876b1c241da44798f7e11e204ec6210139080e100820285971fac1654123812e048a289c5b929dd07d60fa86148207005c0814511884616120d3c1b10a4d068e0d381a286132abc18444798f9611e2280c2630f0913ee31085248817057420542098d8a082227cc105151d13de1ec84eb097e0be2191cb0d0646099a1ecc3d904da47b2275c00504da097c7da42f380d2003c1798ae489d309b4a4989a689c751546a2826488770e7c8334337873e058c8a3431987ea0732160c0e70fa5036ea6c89fd015e2792065c39f28e20084400839501961c6c28387571dce210c3ad8355071e3ddc7c185ad007a0d1c17d82f11e7a1be47b340cb873e51c40108adf071e3ddc06d9471073e008418c838f1eee0dcc11583370f5614ac7d282c1019600042358a5e866f2b7c19b8abd0dba488c7d3431980420e3c56f839f28e23ddc18c80db81b62aaa18cd471073e3ddc18c8adf0de218fc7d2843b29c23e9a160c2c123f23e920dfd14b273207ac0df890089bb4b0c9e744afa96a47544c244ab84324bea250c2ad051e1dac0fe4419842a18ec34487b520b90f26568936b25e650dc76c91710792512c008857f23a20aa42378b42877f50dc9b583bf2c8e10648df92b3092e08c41e491710b3200546c98c8709da1c6c6028b93017a12842ac8bcd161a2b946658ce1066a4952250c7fb25222f8a20cc567077f50dc1c4d6470ead0cae1a882271bd5086e10d8750858f11542f883da838b008c25d800482c3041406340bb8176) (ReplayFast.packedGroup 6 0x1a8c1ed840904d6077c54680ef08b506a6078801707b606a40bf81730a0a06140b08459010b22dc1ed845908aa021432881bd071e350a0b0c2850e361a8c33e816f29460394a6f826d02c216f42e285c309c6429497f81f3209210947a541a981e2005c09383db130233c480781a9004e0ad48528463051a035c9ba81bc856b4924025826a835348f43fb83b50eae4e9c0788017024e0f6c35181a919e2403c07880170fee049c1ed832d08c609ac0ad80f9031509ae29f8517035748f43fb83b50eae260429f8671130610f20d4c98103be01049a981a903e218ac0d59486835306a422c853684931a8c33e8237121a0072078c56708e24dac13586a9002e11ac15a82f700ae089c34c80f104020f7c15d8041029d03c6166847104d61aa400b846b0492015c11482b505ee089c04091ab0d322604351807107e60cb415d88430fb22a9c5708aa113da291456387e1019e02ac07842f7859a1ff403080f904510ad600b822708d60bdc03082b5055246f412a8c8d00820f7a17bc01708d611c412486a904d60b341148dc50fb21a8c553824281df08dc6d38f5d003a0a5425d80ee853f2b7c5698ac7119e27b2135c2f7002e015c238936b08d6092416687fd0cfa01c4135829f0d5237143ac923d0e120fec16f82c51eda3ddc7b7842f1e8e0a7426c429f859a1a8c14f841329450a7e00b8f17143909ae14f826a85ef089c235908b1c9a175417b429f8a0e40f2135c2cd08e24dac351846b002e12742dd826b058a015c8d5829f059310542958382853f163c2c486a306f21ddc141897684d711c400b91ab082e1a6435182cd08e24dac2dd80172356015c9d0898106f20e0c24985670faa0c7c80c420f841e098691c8c36841f547c0108a2901564c340688c1515ba0084514951f187a084c1a28e0f114a211413081eb041d098601093e7145108be0559358841f11941f18c06841b015c1c1420395b62e741198b4c83f7084410b8a6083e7170c2e2903883c714742a141cb815a460a0cac1fd09ae0eca0bad40d17fd05862d09206826f3ddc6b48f6e805700ac002409182c2024400a84c081231fdc04880b5069a2aca048c0b5026e10e4048850702ea1cec0fd80dd07b5024609b95d9016a2604048816108721fdc0e592b30329072e8b88011043506564c080b5026e02440b095d9050a125c9f1962f2876166473387f708721c6c8b88781002200544888987032a2aa476a826f04c2413a0cacccb19c2078c177925481231cd43a085b901221d6ca238f590b29058623d80b4826f576401094512526141c21c8126821f1834174888d07260bd429940e39e9a4134039901a817308744328968816b02e407180b90b664fec05a40b9abb23654283944b00421c6c087849b1cce130421c94512876004400a83bf0906049c11887810b32160c05c867d0fee00cc76c813702c227b4164904f015a271a0b0c161217a441c201904482c349542e18ef503923c7209bcf9b1f164954756410f8a0e07ca05ac1912802083a03dc41d02c101b66168509004500b614c8510801300b409b92ab00f609bc0e5806d1fd2043c05a8009063a358c10682b109520cbc28d884f074e5012004c10f016a3fa492595df0562006c10689870e7200240ca410f8b9e1a9c34b820d063a1ce4221406d80f609bc0e586a90bb24c8c8a193f300f609bc0e58fe90e9e01b43a583c7074215b40f7851b072102d61d4884880db17643a7825900da36947f481fd08f20e9c424407b853e3c2475f84bd1e0500b609b8189016a072c955807b23e6450c0a4834d174217a45cf85d90e9e47ccb1c80611b4a1eb47f49553152e00b4101407b826e062495580611b4a02d43d6807b021e1aac106cfe90ebe07f428c89c8821f062408781cba01a0f74658410f80c236940c48fe90f5a043c9f89261055e162c4e4851b152d01ee7f4807b0291043e0c4834d1ac62e8411785e903fa15a41d48b8e816b02d41ee810f2b2e4afc0e5820c821f1aa42c840b5821e3fa499092bf069a02d4b2b8081199a4fe454b40b5a64202d40e5c0610b9e369495f9301065208bc35386ce816b072c05a8fb2841b0d3430141cba08602d695f8d9f016904de1208261061e04dc0e5826b09ee1ba43548591021e3fa40408603041a25c492b44f7848209840e5826b04c613dc5ae8fec89ef12f45ae900c84d73c0cac58b068397098c13081890c463c1209bc30f0482368409b84f704d615bc8ff86970d4e02040e5430f84c60984120855107ba15cc8068189061e3c9a2b9c6230d520a7c29285718882054a14fc3dd18ad072e4c3829f09a6072a2a8c26b09ee19ec24e8265002e1fdc0408af90d2e261a135c4f70cf615c42a8826b0ae6161412f8ed3097e3ada2b9c20d021e02042b992570e164e3c2c8c7970a491616135857584be3b722a8c4f70cf615c41068005026e15bc2a88573810202e22b8c60309ed15be002810f0aa347fc25f95408a9f0cc44b5454b9f6e250475245458e4a2b7a296cdc50e1a207c9eb44d5903e1d62209d3630de614ac20941c7838e05be0009456827f05bc09f954c8997553414c816e894f116c170c3612491048609082e088ff041469744018bae1d3a1f6c04910290446088856b09050f9617d82f11fa50b268df949f001a1e0478d425d87ca575a0d4c177008205f40bf8981152a))) (q (ReplayFast.packedGroup 6 0xfbc6468953008630b437085310fee1aa4025875701f23bacabc82f908e60c0c73e40139686002e354808500be119c050803b09f2004c00586a3002e369c05980c905f61a6406b8173030a2074072883d057e024401340d7807613e435486a3010a02cc00580c905f6017c05c897101e240eca9f40b38d5200ec27c86a31b4e021402f8467002e077c020816b02ee03bc0728283057e0de2042c6a30d5213e401d800b002602140bf80c905f602cc14c8309155102ce5568aa8810b0284354803b002e02048d584f913021a8c05982bf044a369c0fa83f3065a0212059c229001500ee0788013021e035c00b91ab0076038400580a10165035e00b80812356077c02081772b6e164c0fa836103660afcae080d681670cb41ef833d010b1ffc15f822502860a343e892288077038c27c86a3010a04ec35184f902fe045c0428237052a002c07082ff0e4a1a8c00980e3022e1aa4403867d007612fc08f9155116224ec37285770165047e05f8ade810b045c0bf818501c2038c27c86a900161a8c00b811f116e164c15581230f9e0a841ad846705e602145c9411f81c2002c0fa82bf01420cf208bc18501c2002c00b8043021e02842c9886903e9043e35480e101c613e400586a30c8a151409d40e19cce0382077ca7d01ca15846ff828e81c3038c354875702fe03bc27c86a90d46125c07040ef81c61aa43ab817f030a05cc582870700be119c105800b002e039415588b704f20bcc1368aa881cb29f41b388d481c713e407780e3092e502c07282730142038c354805f08ce002c136801701e2002c0388ad304862b6c4f680d1057e086407b90a71541039627c86a90d46038632280e081c7005c8d580a100160cf415f822501c6050c14683731b75038e050800b09f21aa435186451575038627c80130d52017c20e80e081af0dfc29783da81933cf414c901281431a8c354801326061f04942908902ba4edc18284f9001603c400b89810cfa03246d38645003a3344127914d122e10c4a678229089a1664abc82bf0cee109ca8a80a081930d6c8ec801f86b6007a013caa90aa2047a009c0611152005c8b280610d521a8c33e80130e36017c05c841d004e369c11b8cd10b8646f401480b2804f005c03082a923560a42009c0170d321aac040854d00160afc114400b89f2116c351800b1cce0a1a005c0d70d521a8c19d83f71fe6004c20e867d0e2626fc00580370e3602ca005c013002e46ac23386ab00160afc112814306ce07d414687d1191a48a2005c01723564e6ca8686ab03fa1bec04083f70026009c16282ab00161df406483610a5e06ca064c01308ce1a8c354841d004e03c400b867d00e222dc2aa8e6708ea0a1c0eb829f038a26fc1848d5d10e60e141cc860b0c120322005c02701e2005c00540d781ca004a05cd00f08ce33c42828e4c8027030400981850046043c009818502ee07e407883db0cda11340608027002e118c733845b093a00141db8f6f1eda3ddc03a803b038a11a49ee8f468027004c07883db0cda009c35180b902e6035c07390670246190c16240d788c607bc22d84c3014902e605c80f101821a8c01183df065a1f4408b8c8d1cce116caad8e930d522a9a05cc0c10171004e0608013017305fc0718022802703c41ed80270d4602e4009906708ba4e6c06b815f0fa2063c46a916706c2135c15f812787720dfa06bc0630d56174205cc0172b6d009e06b936b01ae009c351906707ee03c41ed80c1043a049c009939b08ba04b408b88b70fa202e4553955b086904b633681df07be1aac0ca41278d46419c06b802700c6030407883db043a26040d093870542528c22e8117916e1f448c3802281af116c06b821d01e215848b388b70fa20fbc0118c2d00960a2c1478013270d035e22d821d002e16042c784670d52073c29d8593043a03c400b87cf116e1f440118c2d0dee1d5a013c21d03be03c41ed80c101ae008c0b9845b1cce19b401380f10d46049c07384590512528c1b883750f8a1bcc08b412783de129c23140d783be13b406b83df024d043e27680e3065a0f7c078810f024f2194616410f8d46005c83383f7211219cc7f5808101c6001427680e5076e3db40e2887d1ec60d6c355880481cb005c8d586a320ce4e6c23380630d56222a071c017008256dc0bb804102d613b40788c2d03721392070c6a30492369a060c6a900bd02160b78e130af231c202fd36b01e20f6c0ad8173030a038429f805f081e194202fc0f1002e1fdc093815b01c214fc2a3876d107a1a8c0fe8707032a0614282817f010a0f6c23190a5040216eca7294c5148e04d406082f300bd03860ad818501e21fdc1ed80170d460e3c0258d43116e116407380e10ea616ec0968a4681c303c43fb828507b6005c0ad838f1a86039445b80e701c211640bf804b010a2ffc28284ed024e1ccc41e87110eba26a436880f1002e020495c811308be1a8cabc81b50cfa19141238309211e043c13180e282b7021407887f7002e049c1ed8cf10eae1c348078161065a118c135804b02b6087492489b501f21084ae186a317fe11cc0e98247155105863ab93a703be4d4c0d540ef802e127a042c0f1002e049c1ed81a9044a1e340b0845901de05cc04240ef81e20f6c00b812703521e340b08455057e082c9f8828501ca03ba0b0c1f128da0582077c285089e) (q (ReplayFast.packedGroup 6 0x35605f8331041608a411286990ffe05740058193092a04bc93381fc819300844f68a4515b606fc54640bf80da02fc59c806d171208cc56340bf817e0e7c07040bf8416032401080bf073e089415f80d51699032605f802101920e7c11282bf149e035606a80d68193085405f8021073e089415f86a9019223fc48288710cba035406b8a8d13ee2c4c06780f701ea01c41fd8467168a509c76c40d7844a05741cf800b08b6163424a40d582ba0fdc140880e81930e7c15f80c9042a157a064c4ed00fe0b640058c96817f01b40108bed14c209fc05f865d120a03540eb80c881ab1c341a6810509da157a05fc02100da29845f68a15017e2f949e780a9167103267599280817f01b4530802117da28542338be30156490c0f5820b03ae4b5a036c0d700da0cc4010834d01c61ff406489df1456281410980e51442288c36e80be8193038c23584710ffa01b41a680d70662085c07280d50fce0322072c2270a0603a2071d2390405035e91c8057040501b6070839501ca1c6c11487e700da48e4010931101de0b4410b8e0f113a22440718a6f0212304c06880d68213085c3368467180a02ac08481eb26b630ec3f8849303fa2f743ae835681c711c423580f11b1a038a072d23901c90326a5080c881cb082c07241058fee594a072c15d01c901b691c80210e1a0574077806d01cb039461c40ef82ba289c072c22701e2159c0c9406d872a1c34114871701ca11ac03640e182ba0382072c3950e1a08a43f3871701c611c403640e381aa0f6a070c02507f903160628a2c81af3d945a640d5842e0e54114839b114a20cc238805701aa3034534822f17fd035610b839504520e6c45288330192005c10b83952032035c11780d5181d035e535932d14a503569968b94819329cc604822f182d031657080c5067e2e8a062c0c51816085c1cd88a5106603244b58c3a819311ac02b8c19045e29d2062cae108ce11c461d80c5019230bc5d88c24819325c4af5949517aa0ce44b540c5842e0e541148c410736229448380c508e230ec0a393cc818b031462083950452015c61d8147079d031610b8c0b072a08a41cd88a5203a29d205fc6ff09e2390205cc21903f6015c5f640b585d60bca050c0b9016a141c0508b090189028605a805714e200845148bef017e30fc6f788a5203a301c2328529014102fe5f780b50a5630cc02b8a7118422b745cf833f035d02d605f8c37004228a461080c901ae29c405a8c3f1a2224044208b9f0c26070a05acc3701ae29c405a80b9018e30ac0108a2901aa0dcc5ef820b0c262e7c5e892d925fa542a06bcc21017200841c78c3f00962f7c3b18a29043203248f58b9e81ab2e7c05c8add066a082c5e840c7844a141406340c9844a02e405a8c2109da13bc61580c78e16111205fc26117dd02e66108c3d017e2fbc05c9599186d02e65cf80b914e202fc5f7820f180e30f46108341035e14a461940bf987a02fc5cf834315b902fe05c8a71187a308405f8c3f018e30dc905890110820dcc5cf89b917bd031e05f8c3f017229c461e80b5184214d45a78c07173e02bc36e8021018e488c7bd40bf817229c461e80b518421df436c80211452184c5cf86f3027a3dec0e080048173308461e8057186e13d405c8c3f06ee103205ccc21187a015c61b84f5004228a478092910ec62fbc1b88bde816b0cc405a8c37073e25ac5f740b580ae29c41cf8bef066230845cf8383035e14ac61940b38042120a050cc3314e2066c60a8021145203443099262810b482441e4003810e10942d280031d2d02060828a9280c711045ff403b82ce253a013cadb24722b1a012c0f1004a009c00583712b25009e01d8377057e1ffc013841d03be03c400b800b010203041ed92ed0cda1dfc2058113163a07a4179881f1cce113a01dc03b01e2009c20e83db0cda030400b80812356077c73386ab0d521dfc94280631152113c554922305e5018e01281df1cce19b4013841d043a03c44c0801100c607c41f78d0b060e13ec0d184ed017e160431284d31482460201dc0f1004e10741ed801722ca009435182e3294611648d581550d560b7c0ae8938804b009c20e80c1004a002c0504025802e009401d811325fe162c318403b857e002c0294025810a009401d4085802e0afc042833c8077009c20e80f10d46005c0388247007602160ae80810a3d00ee56f8017157e27ac3f291490de1009e0058027007602143788053057e102a042c02700160214050c37100a5021600b80810016009c17382ed02ba33dc24887ff00a500ee00b80810fee1aa4025803b2572028201dc0c1002e119c0428aa9235602d41c7804b001600ec1b381df00961aa40e7803b116e044c4b982f909d612ec44a4085818214c400b80810d5202e44b884a50fee119c05a838f009646ac00581df01664ae40e7803b06ce22dc0e98b4680770afc1bd4027843a077c0da86a3002e19f4009800b0102009c0b9803b0a7614c40a68467010a1fdc354804b017202d421480b325723d6423a95791bea09dc3e382e91eda10bc09b40b381020bcc050cc870efd02160b98017010208740ef80f10de601b4179952f01aa0bac245858b0d8e1baa01dc07101e2002c01384ed002e27d459383cf16360ddc2338b292a622c82013c017010246ac0ef8005043a06d407889810d460f7c19680231a16) (ReplayFast.packedGroup 6 0x2c41dd8aa3019e018c2598b6e80e7035406f808d1de60eec3168ac501763bf425c80231d4a01cc25b8265089a091a06fc3bb0c5a035456280bb1d4a259c5ff88ab116a10a48be885f1de60224b00850b2a5e0a0c8f840d5816212cc779841f01763bf4215844103b6008a05dc3bb0da2018c03980ba819f3bd4256802307762a8c2b38ea5011a3bcc04483bb0c5a2b1405885a50a9622ac8be81df0a4624da046c3bb011a027c31484292ac652bc0aa8ef5154612b411e802281773a940718afe81630eec31680b1290a0fdc31680b1019e0a8a058c0050c5a3bbc0588ea5158a02ec03981d1284a038a058c0051dde02c44be8efc81633bbc031841f1de602c406a8ef480c7018c31680cf022a037a06ac34900c612d425680d4822b0e2ca4240df9dde037c0e08115000a107420f84b503723bcca848ef4822b3bbc0e080052afa04f40f08a4e81bf3bbc77e84bf09720356002842b0045033e13281fb00fd02ee09c8ea51dde00dc2d2862d158a12fc25a81c51dfa3bd436083c1115645ec8be80bb098a1344778881b00e63b4205dc4a31cf2142c3c58ef2811b023477e8edf1d4a0a5c06f862d158a01cc76c824c811b3a9476f8eef0c5a2b1403980cf04ca0232039c62d158a3a9405d8072819f35d44a4886b22ee22cc49083bd0dbe4a8205dc2411dde00dc2d283c1115622d48bb882b01760a646ba860512de033c08a82111c2901ce3168ac51d4a0a8c777807301770fdc76f4073806e169404391ef00e62cd40ea8921036a04f48bb80051aea09f48eb829d06a6035412a406780ce01b4059406780ae51c40338567017501e68e181690e2e01e41af86cb1926285c5174079a38605a438b81fd00f209641ae888680cf059438b81692386523c09481eb100208ac033807904fe0d7451741eb82ca05a438b8067047105960f582cd041605920f5c0c3016505962848225235a010417291bd035e15744e781650d8e4de20edc4b917fd07269f59102827f3c4c75784231e41030e14f816d044e015c06182d90a560b1c59185890b0212642ab81c90f3e11ac13c40c3853e015c09f80c30f324e7209fc39f244604163d4879481870a7c26692b301860ad42b4818128fa076c08280b90d321aa4b1781c7140604fc56a41db85b20c4414f81810efa4acc15a80c3099a31c42b489ab28fa015c23581db0cf20c9a0edc4cd12f221bc51c81fd03b605bc0e38da50e46353c4cc85f90bde07ac7a442d9853e015c9ce42c7922a1944160d65103dd01f63fc807d05fa348215ac29f00ae0aae532839f0ef62f8c19882a582860e5c45283fb23910a7e2b38293a8fa01fa148c2c10b9a17543ac428f87920992146c92b294e1ee4397424b89ba114a027c04f0fae092a099c4ed054a13b41b9822f170204cc529840517390a061408236851706a429a81048513087402b954483ef057428f412f84da04ba0edc3d31349019e3df8066800f081c00340c7869e031a04dc057013503fe21482c68187076c0614099813203fa0d6c1f7035901a60348f288127089c283909b069a10dc6e280930af64ac20e4c61d06d100ce3fb803280e70a5c039414b8642052a097c59d0391019e3e5812e800f019c003428389e61842140c295097e023a116c0b9073e0856025822f06f506fe355822c821306fc96a81090429099e1d2826684ff0e94158832284f30dcc42440ef81de3d5a09bce1b22d63cda06dc0db14ca2d6405481368193032457041f183e22d4213bc4a1051109ae3fd84d484c3141c2928190849f1a8c33e90b920c20be476b8f6c8247048c3224109842e0422124c2851fed02fe000912a8043008405f405f8042017a062c0210189091e0109214832f00840cb424593020912121c981052508e601082388033008400c422f80420e3a099c0210265036e01080da842b008413f406b804201aa109c02124ed030e01080c2841f008455c4203804219520fdc0210bbd062e010818a83eb008443b41f380420d9a0f8c0210821053e010814e83d700846e441e9804227620f2c02109bd075e4c08e6c838726046e641bf8042286a0dec98103c906e60108daa835f00842c941ab93020fca0d4c0210901068e0108a0a83430084500419b8042284a0c9c0211409061601089e682ef00844f4416b804227d20b3c02113fd05860108a2c82b700844f6414d804227da0a1c021143904ee0108a32826f008451a413580422822096c021142104ae0108a2a823f00844fd41178042281a087c02113b5042601089e2820b008423e410380422832077d48b1ee103a613790da81cb0c0485d40e39db2207cac385751df903861f28df481af30ec5f6839d186102fe1f48c4b090102be095947280bf036c4ec94d9015e0d144ee40178f521aa415f83730fe20e7c05f84ed002e19a46c9823501221e342ac826500be002c29790fc802f0e7c11282bf0d460dcc1428143002e10ec6d3864515be1c94047c08f235d005e05f839f06ee0c6c11282bf06e61fc400b8319145e142206ad1d70866474200bc7f1002e195c0818b1d05e605fc13280492566119c0a740bf873e0ddc03f842d073e0dcc03f82250fe20f2c08182f300162c7205cc3ff00db008403680bf08d611c418d8a1517c62f9418d80b900ae29840559359105e21045c481c317cd02fe05f820b01aa2a345a883431639)))) (q (q (ReplayFast.packedGroup 6 0x1c039868f1f1d001e0c4846b0306467c02e800680c7232c34c87fd073e009402682e500a201b4031907f05bd018e1008063057501ce14286a3020101ae01282aa80c70d841bf852b036501762c585190b0d016e1528a64809b013402d8017044a06bc9c8854280b7013402d80c1001608a4ac9405ba37a017454b839f00c2376c0c5404d81e2232c8de805d01e22a5c030805103fe089c18d804d0a5653e2026d1bd00ba37fc0cb4025845a0092023cbf318761fb4062403f8ace2b3201eceb5053201a201cd52b21b20f340004035806a116c01f8039099a3d5c7b88617007a3ddc2cf83bb07563de4a5182d507820fac320829d115609742f0867d034a45dc8be8853044a48d407786ad02260d4c22681f4807f00d422d89bf151900d601e8f770b3e13347bc83f7137e3d1c2e28035008e10a4a40803f2925011e2668f7924920a8414e8047083a18f4a2e84d91edd011e6a4867d0c7609e457040359eee3d1c2e289bf1ef200f42cf83bb0756528c7b883c107863e8401a8d490c1a22ac31d885315c21b543d48f7a807f00f4a2e918d1ede11340ab805b121218f493988c0807301d40458f6f1eee116c21480390cfa01b435582dd00520b940aa82de807302cc2ad80a1007a3ddc2cf808b1ede04442b38023007210847b98dbd098e12b42f496228073008c09b8f7b0eae577201ac9bf07d500c601484e900521aa42b840218052008427c84e88043011c014804d216200847b6803f099a42e40318b2b216e02040418005215e00e4171902b05f2016ca40850110b20a748f0838d0cfa009403d91da8043013401080470052133485c8063165600d4865803107ee41840358061071a0b1401286ab002e04941af8380806301340148047099a432c85c90b10c1a018c595902b05f21384018818526862154108867d229a45f41c68839053a2e0c7c2404d8042011c0148487009a41840398099010e0e3416286ab049e01849f8812506420e8c1b5408780e6121c7b68063083a021ca6c8185071a0b1417c80f10d56005c03081e30249021e012838c80e7133485c860f090e3db4043803500c62cac85b829d04f645dc43688551c660be4157806b036e42bc1d685c310a21ab40398a4f004a21241b8822112e901ce24381b71eda02ac0399379116d01ce8578023028a047c2638d59216501ae3078087053a09ec8bb892110d620a405b966723de06d43be867d10920e041d283a306be0d740a5841a809b2224010c0470052133485c907b00d6121c7b680210082001417a91f110aa4534026906100ea0a8481582f9053a2e0c07f90ae809b121c7b684cd217241ec0108041000a0bd48f8885d10aa45dc08c8035165642dc043860f1aea0a74026902b0b8a027c05d404d853a044a010c4871eda41ec26690b900c62cac85b807310aa21748bb808900420be403a9061043e044a010c0b1013e45348bb84871eda00d404680050232008483080870c1e35d414e80ba8043121c7b6803500ea0a84815829d11062e0c02690af08aa4e1c010409f90f20ec435d81210c5e0d4c9249060811b21e42438f6d011a0a741509061013e0ec42a4409f815e42ca046c0351292418403a9249013e40ac1a98883024201340de90b28113121c7b6807310aa42dc058907b099a42e459582f5000a02bc85983b10d76214c317860720c215848b3855480e7133485c80731c6501ae023907b0052018c59590b100d63db40449061011a033c01c80a2811b011c7b68855011a563a067c23f05ea028e0408004811b011c85b8029099a42e40318025169e19fc3408f6d007e02c430683af165637948bb8853246a1ae435a82d7014620b4079816a811341ec0318b2b08fe067400281b502320bd408d406b808e00a426690b9216218341d7907b00c62cac85b8de5006a432c044806b20c2033c42a885d10b245f441491e11072023405b811d23b619240688761042203dc340867f1f0a20b405185c30d6a214a067ce3307ee0be2035c04720f600a426690b900c62cac85b806b1c6647c417c82f5000a01040578113016242cc14e86bb244d01ae42a885922ee478403540bba16606dc28b90af075a170c409885300b61ac481590bb27e24fd4ade40b18b86020c85740738aba0be2031c4cd050e2b2c01f844116d5011e733802880770c04002403786122b7a014c0371dde00a46ca8efa805301cc05d8ea5006a18b405880290b4e00dc7778efd0076001405e88fd10aa217442c917d105247840678ef91db2018c76f8949053a4fcc21c8ef10b86122402340638c5a02c40148063019f00dcaec8eee807700dc77780491dfa02ec752862d016200a42d3940300763be476c8e7710aa20540318ee51dbe1ac43078949053a4fcca248ef0817700dca258eee816300dc77782a32b525212023c0b11de900a6014803709823bba014c5a7006e3bbc014804704763a9442a885d10b245f441491e1106e3bd421c80b1801a0c94779408d88461e2a039c03728a23bba031c3f71db100ee40a8282806f00dc2668efa806f02c43168063011a3bcc20f803703ba00f41de88ab22ee596c76f9485007648d43be80fc806f018c0468ef30c1a107c05880731d4a259c77a8089115645f4203850f107222d44158037027218b41518cab289e0344246408d877602c403184b30c5a2b141b2406380e6) (q (ReplayFast.packedGroup 6 0x13b402c81810eea0bba009c0090d521a643fb800700a20624a4a838302662c34009401d80121a6400387a90a8220f43d4950e80130024016807f0e6a1ea436886990fee0df485f801c80131aa43fb87510e0e009c3ab83312c5e003400395390662001c14286a3001249642659592805b009c00686a9000e24a43ab833102fa018a013c4390001007619880070212035c023896b25d62982009c7b30f5219940bf873305e50036013800788e200060038001073e04140184007800202e4006801d002602443548001073e0cc400382850d4600b2006c01d002600041cf800d09da1aa400382850d46030c04b822706560634a07809102b21c1c0b78c711c2621bca0680ea803b004c000839f001a13b4142801d0ab61ff415a82270d3244d4982832b01220c5c38d8b930292036200ec3db00020034116801d01220ffc8c3871721e206fa00ec0070d3200342768013006a4c1423186ab0d521a8c2dd80392c5e1d4410d8707003900e6000822d0d321aac1cf800d09da0ffc8c38b6507c21c5c3af935f03ae049a01ac0010d5600d405c86a30d5216ec000822d073e0034276800701ba1d4424c8ddb0a4d00d6000816d02f200342768c6e806302e4000400d800202e4000800d0e7600c41ed81bf045a0374290848e805b071cac8400d80020e7c01686a90d46001c05f800100260034137803106625642018c007005a0a143518507012226aa016c00106620e7c5f1802d00ae29943bd805a805b00041cf80388003001c0098001051e00fc01683da8003004c00382850d460004a518699006208c49598035062500c6009807e8003001c000801304ca01fc189802d80da412a000c02d000e50dc01e800104e200c4a2882850d46446c3ab8544800300f4a1b8013000e0a1435194510002479c26d403da56608c40098007062619b401acc9108c500b60098007050a1a8c33e886f286e527c8f385a1006a591c95980bd226a218442a885d10b245f441491e1005a04bc01e8eb500d20c9478c402d800e1a8c142801310de4accb2380bd046250dca4f85c31e163aa40168f0c806b001c3518013050a21bca1b91e7293e0034018c72907122b7a016c31308d600b2006c2850d4604fa003c6a90086004c54d804300260034132800700861ffc15f80670061001e01a846b000e49c201cc06b17c500360038a8d001a00d42358043002619b476c92b32c8e07640e7884f00665512006c043006a11ac009804d00723b6478f8231001a151c8b88b710fe21e64008887e809b010c069803508d602442844043873e001c01a846b248900d601a83db007f004c14f8567032100e60038a8c806b463401a88cb0cde393c15d81f9040e0f6c0618013031a24cc05c403588da00d43ff83a7057e088c0d68621013a0b0201ac25100720d44162918d007e1c246d28707006a006c673897e807f00e41a887f708da247c57e90bf06f500e6162918d063a0c541298035037e33644bf4035a3d20874037401d803605d2003c013007200d43518285058a0a743548da700861c6c003845b07e219f403f88ed08de13b42f98917123a45ec8a68821291200740458cd100aa48345fa8295256625e411b8d6900ee072c05683f9007d010e0038039006a0a14114845a800f001c01c806d008602441a8404380da00e41a880350d460a143548da700da00e4162829d0cfa23b4abc9179003a450c66885c3055e1aac34c871b0bd6245c8bd920d089a0f6c02b82270f2a0de418b8251258100e615f88cb002e00d414286a3059a004c03f846f09da2b840648ad115b62b3c1b88ac2806b0a8415f8039006a463423586a900ea010c11683fa8087004c76c9590807300d48c68013249202943bc81b108b2558c150833100fe0afc01c881100ea3b6402581e88073004c198807f21f20a240f4805f2aba036a01ac2a1057e463401a8013066201fc235807504ca0cc432b8091067900d601a8013050a1aa403a91c4806b0a8415f918d08d65642018d25f14ee0952009c2850d4619f403882e5004a01340208043000e002c009807300420014a518031282a055401c8035084a430c58c806d06121aac16f4073800e0304005807300ce1bc2039c007018208a2035d2911809004e003801280bb0714010400785ca009402680410086062400383db00ba01ac039839f17c62994198807112d601ea039c1830fee037454b941509f625c4383873505b62ffa035c00707b619b41cf8189004a0134008806b00e61fdc06e86a90436403c0fe8a970f5232da039c39f00ba0094532800700e201cc03dcbe318ba04ec3f39479168501ce1cf805d0a9e2f8a035c39f00ba2f8c00383db0cda0cc40388463019a03740359581028501ae62e95cb027501761428025009a010c351805d0d5205bc35580411c26001c1ed839f066256440368263209602e43368183073e0cc414286a301ba0c5cad082f5204d018e004953880bb001c1ed8459152e0e7c012804d00221aac17084fb1b4a062a003c39f004a0b9423582c903121aa40358699004a013402186a32af21ff42ad804100a20a1433e89ab1c2605bc00385c307f601742f5891d11ea13fc27e84b1097613144c38f7e80bb1c6c05c400780d611ac3fe8025009a010c00882850d46001c44580730d1e07247c74007804a01340318a9700d60a14351804307f6) (ReplayFast.packedGroup 6 0x207c952400d963a2e74006806b0832004c967819a8027006c009801700120dcc00981a100d600342578b9c8037006c0048373173a01ac3f4800d259e0e941d1839f0342040c0cc876711023b3c47f83f111224c9c984816704e64294ae189f300f2351200dc00900d600341cf8b9d0036198496781771ff217742f48ba102661eca00dd2cf0269005e297811680272e7400692cf00d500360048b9d0066006c013837706e2005c01287630956004c298800b0066006c5ce8009073e009c1bb801706e2009400e800d033e01742768d1111fe224447b93d326124b94168827307e2570c4f98fa3214901765ce80330012009c1bb8017001a006c1b880250ec61f7c02e801d073e01fc0ef8071033e002c2b1851506660fc41e5827313e500ce031800914a60ddc0194063973a25b402e8b9d0c760024087837103421d8c97c405d973a08640c9401d8012007400d8135021e19841bb8371033606843b18140803b2e7410c801d0586009c52a87e90cc203444c48a650a5e1a2452e401d973a0864004805d00c60ddc0368025003a003400b8763033e03443ef9333277223fc4188297275101b65ce806d12da2eca036c66100e624d40368c85178101ce5ce87e9043248ca036c0d10cc22e743f48219112e24d464293c30d1626c45c386370c660e1c0cf87672612466c05382970d6a1704039824b021a15f438e84c906161c12031cb9d0012086402e83a3073e0e040138a5514b229443f48661033e1d9c1c38a4300c624d4053868b25921bec2ee85e31741018e06880270fd208644838833020e15948f2815109da0dba02ec37106e6009c52c90a914b9013e386826b0695006600c80910a0e013c1cf822b10022c2424b852d099a1c6c1ca818f03220cb403683df02b201c43ac923d0eae55e4579820900ba1af415b834705d6074a027c507073e0a4a021c16308b5000600085350185000629a808100c6399c03d87a90f32159c295856b0fe600040218c4b009e026c273880b00fa2ffc2c380fa8087000429a808100c6399c03d88d30f52159c295856b0fe614e434280fb17fe010c0c787b302ba19d4816848705e62e8452b81a3015604da021c7a90102399c29587f300f61a1407d85350ace15ac043834f0085021e0b8824917fe00040318e6711a61ea403e86510b12163c38c83cb00110206295807b11a615ac2b3818d000219d44d087990fe60644982839f06b256ca03ec4cd1c2626ac6388f9102dd01ee0058679000101de83382fb052901ce00b819b178a4d145d94067809618ec03540558a0e057c03e8096809700cc025820d187500ce1cf8ba3099a2b840258c3b00ae29d40b080551816019ca3880ab17aa0cd40198f7880ab012c61d805714ea2e8c612813d02c208442328b53183202a406880f529a620ba025c04b14ea058403592cf16a5012e0b0821900d6015427694a7120622140398505185e012c5f0820b17462f54a85833515c10156039816100d6156c03b80711d0a2ddc03d805524722fca02ac21d018e1fec1a7829100a901ee0b0807700e201ac3de8a7501522d4a03bc07300ee0cc41a78efe80ef058410c806b2422241432e8901108209d40c88a75027206ec5a940739882051c0b0806b1882086403982a7051901ce6208ae106862e8a000c001051501b6000826080d7000405040698002091a00cc0010031018e000815280bf000456e405b80022d3a02cc00105950156000821280a7000415c404d8002083a023c00107cd010e00094ac807f0004ad1403d8002193201cc0011fcd00d600094be806700044c64031800217da016c0010351009e0008a5a804b00045c2401d80022eba00dc0010259005e0008bc6802700045d4400d80022efa005c00107190026000884880070a5c00140078166000600680130012001c00e80010ffe005c11282bf039a01e42844001858a1aac0058025003a004c33783f700260e0c1bc876f061a13b4004800700020a1435192230196142419e825b1016419c267801b23ae02d2012c00903be0a22005c6ab00260144013828506c60074012817f1e66002c8d380710646000420e86a30cfa293c02983830042001458e877d027a191c0704027a34e1ffc15f854c803b004c00e87ff002e089415f807f0aba073402083ca803b004c004800700fe00948d3800b07060de402987f10ede124c01182df0e2e325a009c00d0012001c35480130016007454689d312e500760038009001a1aa4009800b163a01c400084ed02fe007456f818515321f9498e853c803b13ac911830107b1004e354800d1db22aa4006826500fe0074000801303be05ec1f6804927f611242c082010ac225fc15f8467029d0076004800700024d3c99785130b161af4aaf80111f01004e0f3800d00560992006c0b9001300241cf8009057e1fdc0068013044a082c18c40138fee002415f800d002e0dc4110820b02150036000800d08720992006c009000e00041728025057e119c0f986990f1a089400b87f70702115c2a04009842a24a401386a9003a004c34c82a9001213b40068007050a1a8c019806108de49c2013c0090d321cec650401d8026002435486990fee007411a873b035a01b412a8065030e0fd4837401d802600243fb87a90e8e01b41b682568027002400686a90d32001c036801d00263b643a68ed90662))) (q (ReplayFast.packedGroup 6 0xc4000800b00090006018800f00fe000c3d48e8d00061b0c9bc86d1001e0004071800907460e9420d8321004900060008013000e507a009c0030896004c00a4005801e01fa001cb090062003c00680bd03ce13340028035060203947bd8e01000a2bfc137958707ee000c8344013801e005a008c73f1c31003e00a800f0011001e20e8567000d003e1cf8051001a08cc00785dd04c609b4a3e800506020bd40098011005e40da008c00d0466003c009805100224e2c9304013841600e2008c7ad002205cc006800f28fa08cc11282f302260abc01c820b03de1ea441e908d24c10046006800f04da098ca3e800505ea0c042ee8051044a0f7c0c783a500221eb42a6895700de004c1794011a06e0b3c1eb400f80a20b94006822509f2003c02081ab07a2020c10086772a2213a4008825f0035004609c80710042004484090c103da02bc867400f801a13e400e800506020bd400f9081103e003a00fc05109d2436ca9287a900590076028800d04be0bc417d81e7103e0e947da8fd10f5a09fc2a6401b85e2058c40f9024802b0004546401180460014005c1df23ae007c20e817f0302003400d8049004e00440158b47002a00cc141801d16a21b740b1800a8067007c006803316a20076958801d165d00ce0198b4d03be293c5a3800d00b61fa4276814d04221594480884113722cdc38d95030de60dcc59c4015804e00445a381df23ae00ac00d801502fe060401b800900764b141b986f2807700340088b510dba00ec1a180e9005100ee0088a8c806f082c28682ea805b082c379402babbe082c24e4027803600540ef801f02fe060400684ed00d600ac1ea8001149e05345a38211004e1414283820b16922d348a082eb27262cbc3f4856529e6163c2c186c712062ce447587fb28ce0d7413381c3169643e4159803f08c24c4a015c00103024a140bf8b2f004e00760ef8a4f029a08445a3806b09da14142838b49169a1fa42b28903120223ac42094670d4226e45a58485166e14bc0d3401b82f6077c2ab801d0a0e006c016401d803a05fc0c08027893a0004169401d82f6077c00e8556803f030c003401983ce00aa00bc8191499002e07491928003002c00c871b0012005c0338001003e00c4013401f8012005c033800115b6056c0358377259e291200bc009006e00ec00b839f001a13b4266807f044a13e41d28f7920ce079400f81df01c100ee00c871b0012127403584cd002217a45578130806f006438d8009093a01ac2668017006e17a40984037801201ac008815b006e0004016800715b6570cae8827311fe2244297837315b24c245614037802e003400c806b0fc61c6c02586db01da011c01b8ad3278624bc3ed892c806f056c00895c308ca09cc56880ad0535005e00c871b001212742668011155e2aec33b80e7005a000402b8016804f089424e84cd00221fd41b98ed928fa13e417280510c8a048c9cd81f7005a0ab41e287d12b8206541ef4019804e00c400480190002019c2668011093a00da013c027007a08bc03384cd001200341cf8371007601440ef820b05ce038201dc22f0012012c033806b0076056c4b68ada807b009c01e8009073e1ea41b9804d00fe00341d182030022082c02281c12726154c19b804303ca09dc39b8ed8808b01146488a78809b1ea4028947d04160b9c022403d801213340088067019200f4172834f1c6e13a4184403d8192019c004803b899a00441cf958c806b079c01d90dc804f009c61c8009093a0e7c095806b00220ddc0f88adf20661ef2013cc39025601ac4b6804a80231334008401783ca005a008c3f71612009c01e8035009e00440048019093a013201ec0350da20044584800907ee00641b1855d09d201046d382810079013e5848331099a002c1548026806b004458484cd07ee023c004800100321bca019c0010a0e1bca008c009073e003400883f7099a2c2403b4025803a07ba009c57f0b12173c2e985d7048a10fa008c009073e0044009804100fd004e008800907ee2c24012801324462c241fb84cd004e003440a816280270e941cf8013061a013c1cf92610485004600880250416412c034401180120e8c266800716120094008839f07ee10740298055008201240139223006612a4676803480ab205438f8401102d00460088065102d014e00483a300a63a6412d8011102d014e00483f7099a174c2238032809b11bc2a28da6808b0bcc0064035846e369c4768d77116a208c4bc833108de2034668402588520092019c1c1074a009c00680350252058a012c02524460024012881f040600cc1cf807f00c203e2019c009003200943d4800b05620212012c025001201d401984cd074a0e8c00582b1055e081401ac027001a0c8c0b1403380ea1334013808f052a0bfc006402788760022012c095037246248d48045049200241d2800d06460bca00ec2af0015006e073800a802f291402f8ad315c20af40ad400d972e003400b8b890032006ca718001099a1bcc24e803500a644c200dc00d0002012a00bcaa900d6005c006800100ae012c5c981931ab6294a00bc01708ee0ce4006809316f9005e00b801b003a01ac0c9800d0fd6228c4508b95110a25ec038826900aa024c5cc93cb16f90076232800c8037003423283950099005e006800100b22e840c9821700d637ec2284013a47a) (q (ReplayFast.packedGroup 1 0x1fc00a8003001a002c0004003801e09b4137802880030004179881f002100060018009001a0004007839f0032002c03f40038d8600043d483548003) (ReplayFast.packedGroup 0 0xf0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41390 : (runProg 6 (evenMask 217) (s41390,get4 s41390 0) p41390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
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
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h76 h84 h86 h88 h90 h94 h100 h104 h106 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s41390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3300 127),Z7150,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R Z4814 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1892,(R (R Z5755 u36 36) u100 100),Z1892,Z1892⟩,⟨(R (R Z2697 u84 84) u100 100),Z6489,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3566,Z7575,(R (R Z190 u84 84) u100 100)⟩,⟨Z1063,Z5183,Z1063,Z1063⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5871,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2870,Z6672,Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3759,Z7773,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u18 Z1308 18),(R Z5307 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2274,Z6068,Z2274,Z2274⟩,⟨(R u63 Z3025 63),Z6842,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2526 113),Z6264,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3188,Z6996,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7322,(R u65 Z29 65)⟩,⟨(R u79 Z787 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1931,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1931,Z1931⟩,⟨(R u113 Z2738 113),Z6558,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3616,Z7611,Z244⟩,⟨Z1142,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1142,Z1142⟩,⟨Z2109,Z5972,Z2109,Z2109⟩,⟨(R u88 Z2900 88),Z6715,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3810,Z7817,(R u1 Z426 1)⟩,⟨Z1381,(R (R Z5332 u86 86) u90 90),Z1381,Z1381⟩,⟨(R u110 Z2331 110),Z6098,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3082,Z6876,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z645 79),(R Z4294 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1645 94),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6310,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u94 Z3218 94),Z7029,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z7359,(R u65 Z63 65)⟩,⟨Z917,(R (R Z5057 u84 84) u86 86),Z917,Z917⟩,⟨(R u110 (R u104 Z1965 104) 110),(R (R Z5788 u36 36) u100 100),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨Z2774,Z6590,Z2774,Z2774⟩⟩,⟨⟨(R Z294 u86 86),Z3651,Z7657,(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),(R Z5246 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2157 u46 46),Z6008,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u113 Z2946 113),Z6739,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3854,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1407,(R Z5371 u86 86),Z1407,Z1407⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6132,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3110,Z6900,Z3110,Z3110⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4506,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R Z1735 u36 36),(R Z5580 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2596 49),Z6404,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3249 127),Z7080,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,Z7424,(R u65 Z117 65)⟩,⟨(R u18 Z973 18),(R (R Z5138 u36 36) u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2019,(R Z5818 u106 106),Z2019,Z2019⟩,⟨(R u63 Z2814 63),Z6620,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3706,Z7735,(R u79 Z341 79)⟩,⟨(R Z1260 u17 17),(R (R (R Z5276 u36 36) u84 84) u100 100),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨Z2986,Z6791,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),Z3880,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1481 94),(R (R Z5399 u86 86) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2477 u46 46),Z6160,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3127 63),Z6945,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R Z4761 u106 106),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z1808,(R (R Z5671 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2654,Z6447,Z2654,Z2654⟩,⟨(R u63 Z3268 63),Z7115,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z7161,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R Z4818 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,(R (R Z5759 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u49 Z2701 49),Z6534,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3578,Z7589,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R (R Z5196 u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2086,Z5906,Z2086,Z2086⟩,⟨(R (R Z2883 u24 24) u40 40),Z6684,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z393 88),Z3763,Z7788,(R u88 Z393 88)⟩,⟨Z1344,(R Z5311 u84 84),Z1344,Z1344⟩,⟨(R (R Z2289 u100 100) u106 106),Z6079,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3049 127),Z6847,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4250 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6282,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R Z3201 u30 30) u46 46),Z7001,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z7331,Z35⟩,⟨(R u79 Z793 79),(R (R Z4865 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R (R Z5775 u36 36) u100 100),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u113 Z2745 113),Z6563,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3620,Z7626,Z261⟩,⟨(R u88 Z1156 88),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),Z5984,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6722,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7842,(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5339 u86 86) u90 90),Z1389,Z1389⟩,⟨(R u110 Z2376 110),Z6107,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3091,Z6883,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),(R Z4378 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1650 88),(R Z5556 u90 90),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2549 49),Z6316,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u110 (R u94 Z3222 94) 110),Z7036,(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,Z7368,(R u65 Z70 65)⟩,⟨Z935,(R (R Z5066 u84 84) u106 106),Z935,Z935⟩,⟨Z1969,Z5792,Z1969,Z1969⟩,⟨Z2778,Z6595,Z2778,Z2778⟩⟩,⟨⟨(R Z298 u86 86),Z3666,Z7664,(R Z298 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5259 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2197,Z6019,Z2197,Z2197⟩,⟨(R u113 Z2955 113),Z6745,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3861,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1426 76),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,Z6136,Z2401,Z2401⟩,⟨Z3114,Z6922,Z3114,Z3114⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4554 u36 36) u100 100),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5589,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2621 113),Z6412,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3253 127),Z7098,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,Z7433,(R u65 Z128 65)⟩,⟨Z980,(R (R (R Z5150 u36 36) u100 100) u106 106),Z980,Z980⟩,⟨(R u104 Z2060 104),Z5834,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z2834 127),Z6626,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3718,Z7745,Z349⟩,⟨(R Z1283 u90 90),(R Z5282 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2240,Z6043,Z2240,Z2240⟩,⟨Z2991,Z6810,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z557 79),Z3884,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5406 u86 86),Z1491,Z1491⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6164,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u127 Z3151 127),Z6969,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4770 u84 84) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R (R Z5711 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6455,Z2665,Z2665⟩,⟨(R u63 Z3272 63),Z7131,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,Z7166,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4823 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R (R Z5763 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u49 Z2713 49),Z6539,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3589,Z7595,(R u65 Z225 65)⟩,⟨Z1075,(R (R Z5200 u84 84) u86 86),Z1075,Z1075⟩,⟨Z2095,Z5956,Z2095,Z2095⟩,⟨(R u104 Z2888 104),Z6704,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3771,Z7795,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1366,(R Z5315 u86 86),Z1366,Z1366⟩,⟨(R Z2317 u46 46),Z6084,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3057 127),Z6857,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4262 u86 86),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5541 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6287,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u110 Z3209 110),Z7008,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,Z7338,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4870,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,(R (R Z5779 u36 36) u100 100),Z1957,Z1957⟩,⟨Z2756,Z6568,Z2756,Z2756⟩⟩,⟨⟨Z268,Z3637,Z7644,Z268⟩,⟨(R u88 Z1162 88),(R (R Z5230 u84 84) u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2140,Z5994,Z2140,Z2140⟩,⟨(R u49 Z2921 49),Z6728,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3829,Z7852,(R u65 Z449 65)⟩,⟨Z1394,(R Z5343 u86 86),Z1394,Z1394⟩,⟨(R u110 Z2383 110),Z6117,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3099,Z6889,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z660 79),(R Z4419 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5564 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6338,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3235 63),Z7062,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,Z7387,(R u1 Z90 1)⟩,⟨Z960,(R Z5103 u90 90),Z960,Z960⟩,⟨(R Z2001 u40 40),(R Z5799 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2796,Z6599,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z309 15),Z3682,Z7677,(R u15 Z309 15)⟩,⟨Z1235,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1235,Z1235⟩,⟨Z2217,Z6024,Z2217,Z2217⟩,⟨Z2965,Z6767,Z2965,Z2965⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5380 u36 36) u86 86) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6146,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3118,Z6929,Z3118,Z3118⟩⟩,⟨⟨Z708,Z4634,Z708,Z708⟩,⟨(R Z1763 u106 106),(R (R Z5614 u36 36) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2632 113),Z6432,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3257 127),Z7104,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z7480,Z141⟩,⟨Z990,(R (R Z5154 u36 36) u100 100),Z990,Z990⟩,⟨(R u104 Z2070 104),(R Z5841 u106 106),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z2846 127),Z6656,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3726,Z7757,(R Z374 u24 24)⟩,⟨(R u18 Z1290 18),(R Z5288 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨(R Z3013 u90 90),Z6820,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z599 76),(R Z3986 u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u94 Z1529 94),(R (R Z5424 u90 90) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2510 49),Z6242,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3162 127),Z6974,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4777 u84 84) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,(R (R Z5715 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2671 u36 36),Z6464,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3292 127),Z7136,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z7295,(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4852 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1922,(R (R Z5767 u36 36) u100 100),Z1922,Z1922⟩,⟨(R u113 Z2727 113),Z6548,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3596,Z7604,(R u65 Z233 65)⟩,⟨(R u18 Z1095 18),(R (R Z5204 u84 84) u86 86),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2104,Z5966,Z2104,Z2104⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6710,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3794,Z7810,(R u1 Z414 1)⟩,⟨Z1371,(R (R Z5328 u86 86) u90 90),Z1371,Z1371⟩,⟨(R u110 Z2327 110),Z6092,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3068,Z6862,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z5545 u36 36) u90 90) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2541,Z6292,Z2541,Z2541⟩,⟨(R u110 (R u94 Z3213 94) 110),Z7022,(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3412,Z7353,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z4885 u106 106),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R (R Z5784 u36 36) u100 100),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨Z2767,Z6579,Z2767,Z2767⟩⟩,⟨⟨Z275,Z3644,Z7650,Z275⟩,⟨Z1174,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1174,Z1174⟩,⟨Z2150,Z5999,Z2150,Z2150⟩,⟨(R u49 Z2930 49),Z6733,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,Z3842,Z459,Z459⟩,⟨Z1399,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1399,Z1399⟩,⟨(R u110 Z2390 110),Z6123,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3106,Z6895,Z3106,Z3106⟩⟩,⟨⟨Z682,Z4470,Z682,Z682⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5569 u90 90) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6344,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3241 63),Z7067,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,Z7396,(R u1 Z103 1)⟩,⟨(R Z966 u84 84),(R Z5110 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2007 104),Z5806,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2803 u86 86),Z6611,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3697,Z7685,(R u79 Z331 79)⟩,⟨Z1247,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1247,Z1247⟩,⟨Z2224,Z6028,Z2224,Z2224⟩,⟨Z2977,Z6776,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3876,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1471 u30 30),(R Z5388 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6152,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3122,Z6936,Z3122,Z3122⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R Z4751 u84 84),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨(R Z1787 u36 36),(R (R Z5653 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),Z6443,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3263 127),Z7109,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3553,Z7488,(R (R Z165 u12 12) u36 36)⟩,⟨Z1038,Z5159,Z1038,Z1038⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5849 u106 106),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u127 Z2852 127),Z6666,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3735,Z7762,(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,(R (R Z5296 u84 84) u106 106),Z1298,Z1298⟩,⟨(R (R Z2264 u12 12) u36 36),Z6063,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6826,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4127 u86 86),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5475,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2518 49),Z6255,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3166 127),Z6980,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4792 u86 86) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1880,Z5723,Z1880,Z1880⟩,⟨Z2684,Z6476,Z2684,Z2684⟩,⟨(R u127 Z3296 127),Z7143,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3316,Z7151,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4815 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1893,(R (R Z5756 u36 36) u100 100),Z1893,Z1893⟩,⟨(R (R Z2698 u84 84) u100 100),Z6490,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z194,Z3572,Z7576,Z194⟩,⟨Z1064,(R (R Z5193 u84 84) u86 86),Z1064,Z1064⟩,⟨(R u104 (R Z2082 u100 100) 104),Z5872,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R Z2880 u40 40),Z6679,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z390,Z3760,Z7774,Z390⟩,⟨(R Z1311 u30 30),(R Z5308 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u76 Z2275 76),Z6070,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3037 63),Z6843,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z5525 u90 90) u106 106),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2527 113),Z6272,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3198 u46 46),Z6998,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z7326,(R u65 Z30 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z4862 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1934,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1934,Z1934⟩,⟨(R u113 Z2739 113),Z6559,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3617,Z7618,Z247⟩,⟨(R Z1151 u24 24),(R (R Z5222 u84 84) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),Z5978,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6716,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z429,Z3813,Z7835,Z429⟩,⟨Z1382,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1382,Z1382⟩,⟨Z2340,Z6099,Z2340,Z2340⟩,⟨Z3085,Z6877,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),(R Z4298 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2546 49),Z6311,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u110 (R u94 Z3219 94) 110),Z7030,(R u110 (R u94 Z3219 94) 110),(R u110 (R u94 Z3219 94) 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,Z7361,(R u65 Z65 65)⟩,⟨Z922,(R (R Z5059 u84 84) u90 90),Z922,Z922⟩,⟨(R u104 Z1966 104),(R Z5789 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2775,Z6591,Z2775,Z2775⟩⟩,⟨⟨Z295,Z3661,Z7658,Z295⟩,⟨(R u88 Z1228 88),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2162 u46 46),Z6011,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u113 Z2947 113),Z6740,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3855,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1409,(R (R (R Z5373 u36 36) u86 86) u100 100),Z1409,Z1409⟩,⟨(R u110 Z2398 110),Z6133,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3111,Z6917,Z3111,Z3111⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R (R Z4514 u36 36) u100 100),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R Z1736 u36 36),(R Z5581 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2597 49),Z6409,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3250 127),Z7081,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,Z7429,(R u65 Z118 65)⟩,⟨(R u18 Z974 18),Z5144,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2029,(R Z5819 u106 106),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6622,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3708,Z7739,(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5278 u84 84) u106 106),Z1273,Z1273⟩,⟨Z2236,Z6039,Z2236,Z2236⟩,⟨Z2987,Z6792,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z551 79),Z3881,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1482 94),(R (R Z5402 u86 86) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2478 u40 40) u46 46),Z6161,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3128 63),Z6959,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4764,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R (R Z5708 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2656,Z6448,Z2656,Z2656⟩,⟨(R u63 Z3269 63),Z7116,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z7162,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R (R Z4819 u90 90) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1899,(R (R Z5760 u36 36) u100 100),Z1899,Z1899⟩,⟨(R u49 Z2705 49),Z6535,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3579,Z7591,(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),(R (R Z5197 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2087,Z5918,Z2087,Z2087⟩,⟨(R (R Z2884 u24 24) u40 40),Z6688,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z394 104),Z3764,Z7789,(R u104 Z394 104)⟩,⟨Z1357,(R Z5312 u84 84),Z1357,Z1357⟩,⟨Z2295,Z6080,Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6848,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4255 u86 86),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5533 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6283,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R Z3202 u30 30) u46 46),Z7003,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,Z7333,(R u1 Z36 1)⟩,⟨(R u79 Z794 79),(R (R Z4866 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1953 104),(R (R Z5776 u36 36) u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2750,Z6564,Z2750,Z2750⟩⟩,⟨⟨Z262,Z3632,Z7631,Z262⟩,⟨(R u88 Z1158 88),(R (R Z5226 u84 84) u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,Z5990,Z2135,Z2135⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6723,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3826,Z7846,(R u65 Z441 65)⟩,⟨Z1390,(R Z5340 u86 86),Z1390,Z1390⟩,⟨(R u110 Z2377 110),Z6108,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3093,Z6885,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5559 u90 90) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6326,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u110 (R u94 Z3223 94) 110),Z7055,(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3462,Z7371,(R Z87 u82 82)⟩,⟨(R Z939 u17 17),(R Z5069 u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u110 Z1970 110),(R Z5796 u106 106),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2779,Z6596,Z2779,Z2779⟩⟩,⟨⟨(R Z299 u86 86),Z3668,Z7665,(R Z299 u86 86)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5261 u84 84) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2204,Z6020,Z2204,Z2204⟩,⟨(R u113 Z2956 113),Z6746,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3863,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1427,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6138,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3115,Z6923,Z3115,Z3115⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5598 u36 36) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2622 113),Z6414,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3254 127),Z7099,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,Z7447,(R u65 Z129 65)⟩,⟨(R u18 Z984 18),(R (R Z5151 u36 36) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u104 Z2064 104),(R Z5838 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2837 127),Z6627,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3719,Z7747,Z353⟩,⟨(R Z1285 u90 90),(R Z5283 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z6044,Z2241,Z2241⟩,⟨Z2992,Z6812,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z593 76),Z3885,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1492,(R Z5410 u86 86),Z1492,Z1492⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6166,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u127 Z3152 127),Z6970,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4771 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),(R (R Z5712 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2668 u36 36),Z6456,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u63 Z3273 63),Z7132,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z7170,(R u65 Z20 65)⟩,⟨(R u15 Z761 15),(R Z4825 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,(R (R Z5764 u36 36) u100 100),Z1918,Z1918⟩,⟨(R u49 Z2717 49),Z6540,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,Z7596,(R u65 Z226 65)⟩,⟨(R u18 Z1082 18),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2096,Z5958,Z2096,Z2096⟩,⟨(R u88 Z2889 88),Z6706,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z406,Z3773,Z7796,Z406⟩,⟨Z1367,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1367,Z1367⟩,⟨(R Z2318 u46 46),Z6089,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3061 127),Z6858,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4266 u86 86),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5542 u36 36) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6288,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u94 Z3210 94),Z7011,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3397,Z7340,(R u1 Z40 1)⟩,⟨(R u18 Z875 18),Z4872,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u110 Z1958 110),(R (R Z5780 u36 36) u100 100),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2757,Z6570,Z2757,Z2757⟩⟩,⟨⟨Z269,Z3639,Z7646,Z269⟩,⟨(R u88 Z1165 88),(R (R Z5231 u84 84) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2144,Z5995,Z2144,Z2144⟩,⟨(R u49 Z2926 49),Z6729,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,(R Z5346 u86 86),Z1395,Z1395⟩,⟨(R u110 Z2384 110),Z6118,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3100,Z6891,Z3100,Z3100⟩⟩,⟨⟨Z669,Z4422,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5565 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6340,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3237 63),Z7063,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,Z7389,(R u1 Z91 1)⟩,⟨Z961,(R (R (R Z5105 u36 36) u90 90) u100 100),Z961,Z961⟩,⟨(R Z2002 u40 40),(R Z5801 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2800,Z6600,Z2800,Z2800⟩⟩,⟨⟨(R u15 Z318 15),Z3684,Z7679,(R u15 Z318 15)⟩,⟨Z1236,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1236,Z1236⟩,⟨Z2218,Z6025,Z2218,Z2218⟩,⟨Z2968,Z6769,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z524 15),Z3873,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6147,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3119,Z6930,Z3119,Z3119⟩⟩,⟨⟨(R u110 Z710 110),Z4642,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1765,(R (R Z5615 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6438,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3258 127),Z7105,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3538,Z7481,(R Z162 u12 12)⟩,⟨Z1023,(R (R Z5155 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u104 Z2071 104),(R Z5843 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z2847 127),Z6662,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3729,Z7758,(R (R Z376 u24 24) u40 40)⟩,⟨Z1291,(R Z5290 u84 84),Z1291,Z1291⟩,⟨Z2248,Z6055,Z2248,Z2248⟩,⟨(R (R Z3014 u90 90) u106 106),Z6821,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4010 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u94 Z1530 94),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2511 49),Z6244,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3163 127),Z6976,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4782 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R (R Z5716 u36 36) u100 100),Z1873,Z1873⟩,⟨(R Z2672 u36 36),Z6472,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R u127 Z3293 127),Z7137,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z7299,(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z4855,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2731 113),Z6550,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,Z7606,(R u65 Z237 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5205 u84 84) u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2105,Z5967,Z2105,Z2105⟩,⟨(R u104 Z2897 104),Z6711,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3797,Z7811,(R u1 Z415 1)⟩,⟨Z1375,(R (R Z5329 u86 86) u90 90),Z1375,Z1375⟩,⟨(R u110 Z2328 110),Z6094,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3071,Z6871,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1629 u30 30),(R (R (R Z5546 u36 36) u90 90) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2542 49),Z6298,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u110 Z3215 110),Z7024,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,Z7354,(R u1 Z44 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4888 u106 106),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u104 Z1962 104),(R (R Z5785 u36 36) u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2768,Z6580,Z2768,Z2768⟩⟩,⟨⟨Z282,Z3645,Z7651,Z282⟩,⟨Z1181,(R Z5238 u84 84),Z1181,Z1181⟩,⟨Z2151,Z6000,Z2151,Z2151⟩,⟨(R u49 Z2932 49),Z6735,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z469,Z3847,Z469,Z469⟩,⟨Z1401,(R Z5364 u86 86),Z1401,Z1401⟩,⟨(R u110 Z2394 110),Z6124,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3107,Z6896,Z3107,Z3107⟩⟩,⟨⟨(R Z693 u46 46),Z4482,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1712,(R (R Z5571 u90 90) u106 106),Z1712,Z1712⟩,⟨(R Z2593 u82 82),Z6346,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3244 63),Z7069,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,Z7397,(R u1 Z104 1)⟩,⟨(R Z967 u84 84),(R Z5112 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2009 104),Z5807,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2804 u86 86),Z6612,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3699,Z7686,(R u79 Z334 79)⟩,⟨Z1248,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1248,Z1248⟩,⟨Z2229,Z6030,Z2229,Z2229⟩,⟨Z2978,Z6777,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3877,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1478 94),(R Z5389 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2454,Z6157,Z2454,Z2454⟩,⟨Z3123,Z6937,Z3123,Z3123⟩⟩,⟨⟨(R u94 Z714 94),(R Z4754 u90 90),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1788 u36 36),(R (R (R Z5665 u36 36) u100 100) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,Z6444,Z2645,Z2645⟩,⟨(R u63 Z3265 63),Z7110,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3559,Z7568,(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1046 u17 17),Z5167,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5859,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z2855,Z6667,Z2855,Z2855⟩⟩,⟨⟨Z380,Z3741,Z7766,Z380⟩,⟨(R u18 Z1302 18),(R (R Z5297 u84 84) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6064,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3018,Z6827,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4150 u36 36) u100 100),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5509 u90 90),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2521 49),Z6256,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3175,Z6981,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z745 79),(R Z4793 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1885,(R Z5732 u106 106),Z1885,Z1885⟩,⟨(R Z2694 u100 100),Z6482,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨(R u127 Z3297 127),Z7144,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7158,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,(R (R Z5757 u36 36) u100 100),Z1894,Z1894⟩,⟨(R (R Z2699 u84 84) u100 100),Z6491,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z199 1),Z3575,Z7577,(R u1 Z199 1)⟩,⟨Z1065,(R (R (R Z5194 u84 84) u86 86) u90 90),Z1065,Z1065⟩,⟨Z2083,Z5882,Z2083,Z2083⟩,⟨(R Z2881 u24 24),Z6680,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 Z391 88),Z3761,Z7775,(R u88 Z391 88)⟩,⟨Z1341,(R Z5309 u84 84),Z1341,Z1341⟩,⟨(R u76 Z2278 76),Z6071,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3042,Z6845,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z609 76),(R Z4234 u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6275,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3199 u30 30),Z6999,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z7329,(R u65 Z31 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z4863 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1943,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2743 113),Z6560,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z251,Z3618,Z7620,Z251⟩,⟨(R Z1153 u24 24),(R (R Z5223 u84 84) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z5980,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 Z2902 104),Z6719,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,Z7836,(R u65 Z434 65)⟩,⟨Z1383,(R (R Z5335 u86 86) u90 90),Z1383,Z1383⟩,⟨Z2341,Z6100,Z2341,Z2341⟩,⟨Z3086,Z6881,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),(R Z4306 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5552 u90 90) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2547 49),Z6312,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u110 Z3220 110),Z7034,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z7364,(R u65 Z66 65)⟩,⟨Z926,(R (R (R Z5063 u36 36) u84 84) u100 100),Z926,Z926⟩,⟨(R u110 Z1967 110),Z5790,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2776,Z6592,Z2776,Z2776⟩⟩,⟨⟨(R Z296 u86 86),Z3663,Z7659,(R Z296 u86 86)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5254 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2189,Z6012,Z2189,Z2189⟩,⟨(R u113 Z2952 113),Z6742,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3858,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1412,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1412,Z1412⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6134,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨Z3112,Z6919,Z3112,Z3112⟩⟩,⟨⟨Z702,Z4522,Z702,Z702⟩,⟨Z1737,(R Z5583 u90 90),Z1737,Z1737⟩,⟨(R u49 Z2598 49),Z6410,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3251 127),Z7095,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,Z7431,(R u65 Z126 65)⟩,⟨Z978,(R (R Z5148 u36 36) u100 100),Z978,Z978⟩,⟨(R u104 Z2058 104),Z5823,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z2821 63),Z6623,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3713,Z7742,(R u79 Z344 79)⟩,⟨Z1274,(R Z5279 u84 84),Z1274,Z1274⟩,⟨Z2237,Z6040,Z2237,Z2237⟩,⟨Z2989,Z6806,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),Z3882,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1483 94),(R Z5404 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2479 u40 40),Z6162,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3136 63),Z6961,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4766,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1811,(R (R Z5709 u36 36) u100 100),Z1811,Z1811⟩,⟨Z2658,Z6453,Z2658,Z2658⟩,⟨(R u63 Z3270 63),Z7117,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,Z7164,(R u1 Z16 1)⟩,⟨(R u79 Z755 79),(R Z4821 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1906,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1906,Z1906⟩,⟨(R u49 Z2706 49),Z6536,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3582,Z7592,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2089,Z5954,Z2089,Z2089⟩,⟨(R (R Z2885 u24 24) u40 40),Z6702,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3765,Z7790,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1363,(R (R Z5313 u86 86) u90 90),Z1363,Z1363⟩,⟨Z2312,Z6082,Z2312,Z2312⟩,⟨(R u127 Z3051 127),Z6854,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4258 u86 86) u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5538 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6284,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R (R Z3203 u30 30) u46 46),Z7006,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3392,Z7334,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4867 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1954 104),(R (R Z5777 u36 36) u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2753,Z6566,Z2753,Z2753⟩⟩,⟨⟨Z263,Z3633,Z7632,Z263⟩,⟨(R u88 Z1159 88),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2138,Z5991,Z2138,Z2138⟩,⟨Z2912,Z6725,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z3827,Z7847,(R u65 Z446 65)⟩,⟨Z1392,(R Z5341 u86 86),Z1392,Z1392⟩,⟨(R u110 Z2378 110),Z6110,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3094,Z6886,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z658 79),(R Z4390 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5561 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6331,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3232 63),Z7056,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z7375,Z88⟩,⟨(R Z940 u17 17),(R Z5071 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1977,(R Z5797 u106 106),Z1977,Z1977⟩,⟨Z2787,Z6597,Z2787,Z2787⟩⟩,⟨⟨Z300,Z3670,Z7673,Z300⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5264 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2212,Z6022,Z2212,Z2212⟩,⟨(R u113 Z2958 113),Z6747,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3864,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6139,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3116,Z6924,Z3116,Z3116⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4578 u36 36) u100 100),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1761 u100 100),(R (R Z5608 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2623 113),Z6416,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3255 127),Z7101,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z7451,(R u65 Z130 65)⟩,⟨(R u18 Z985 18),(R (R Z5152 u36 36) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u104 Z2065 104),(R Z5839 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2840 127),Z6628,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z354,Z3724,Z7754,Z354⟩,⟨(R Z1286 u90 90),(R Z5284 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨Z3002,Z6817,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z594 76),Z3886,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1493,(R Z5418 u90 90),Z1493,Z1493⟩,⟨(R u110 Z2496 110),Z6168,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨(R u127 Z3153 127),Z6972,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),(R (R Z5713 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,Z6459,Z2669,Z2669⟩,⟨(R u63 Z3274 63),Z7134,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z7171,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R (R Z4849 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,(R (R Z5765 u36 36) u100 100),Z1919,Z1919⟩,⟨(R u49 Z2718 49),Z6546,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3593,Z7597,(R u65 Z227 65)⟩,⟨(R u18 Z1083 18),(R (R Z5202 u84 84) u86 86),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2099,Z5959,Z2099,Z2099⟩,⟨(R u104 Z2891 104),Z6707,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3774,Z7805,(R u1 Z408 1)⟩,⟨Z1369,(R Z5321 u86 86),Z1369,Z1369⟩,⟨(R Z2319 u46 46),Z6090,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3062 127),Z6860,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4270 u86 86),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1606,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6290,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u110 Z3211 110),Z7013,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3399,Z7341,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z882 18),Z4874,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u110 Z1959 110),(R (R Z5781 u36 36) u100 100),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2762,Z6571,Z2762,Z2762⟩⟩,⟨⟨Z270,Z3641,Z7647,Z270⟩,⟨Z1167,(R (R Z5232 u84 84) u90 90),Z1167,Z1167⟩,⟨Z2145,Z5996,Z2145,Z2145⟩,⟨(R u49 Z2927 49),Z6730,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3831,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,(R Z5350 u86 86),Z1396,Z1396⟩,⟨(R u110 Z2388 110),Z6119,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3101,Z6892,Z3101,Z3101⟩⟩,⟨⟨Z671,Z4438,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5566 u90 90) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z6342,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3238 63),Z7065,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,Z7391,(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R Z5107 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2004 104),Z5802,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2801 u86 86),Z6607,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3686,Z7680,(R u15 Z320 15)⟩,⟨Z1239,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1239,Z1239⟩,⟨Z2219,Z6026,Z2219,Z2219⟩,⟨Z2969,Z6773,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z525 15),Z3874,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1464,(R (R Z5383 u86 86) u106 106),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6148,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3120,Z6931,Z3120,Z3120⟩⟩,⟨⟨(R u94 Z711 94),Z4646,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1782,(R (R Z5616 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2634 113),Z6440,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3259 127),Z7106,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3540,Z7486,(R (R Z163 u12 12) u36 36)⟩,⟨Z1025,(R (R Z5156 u36 36) u100 100),Z1025,Z1025⟩,⟨(R u104 Z2072 104),(R Z5845 u106 106),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z2849 127),Z6663,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3730,Z7760,(R (R Z377 u24 24) u40 40)⟩,⟨(R u18 Z1296 18),(R (R Z5294 u84 84) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2254,Z6056,Z2254,Z2254⟩,⟨(R (R Z3015 u90 90) u106 106),Z6823,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z601 76),Z4018,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u94 Z1536 94),(R (R Z5467 u36 36) u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2514 49),Z6246,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3164 127),Z6977,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4785 u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1874,(R Z5718 u106 106),Z1874,Z1874⟩,⟨(R Z2673 u36 36),Z6474,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨(R u127 Z3294 127),Z7140,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,Z7305,(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4859 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1924,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1924,Z1924⟩,⟨(R u113 Z2732 113),Z6551,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z7607,(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5206 u84 84) u86 86),Z1129,Z1129⟩,⟨Z2107,Z5968,Z2107,Z2107⟩,⟨(R u88 Z2898 88),Z6712,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z421 1),Z3799,Z7815,(R u1 Z421 1)⟩,⟨Z1376,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1376,Z1376⟩,⟨(R u110 Z2329 110),Z6095,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3079,Z6873,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z630 15),(R Z4282 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5547 u36 36) u90 90) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),Z6300,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u94 Z3216 94),Z7026,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3418,Z7356,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4889,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u104 Z1963 104),(R (R Z5786 u36 36) u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2769,Z6583,Z2769,Z2769⟩⟩,⟨⟨Z284,Z3647,Z7654,Z284⟩,⟨(R u88 Z1216 88),(R (R Z5240 u84 84) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2152,Z6006,Z2152,Z2152⟩,⟨(R u113 Z2940 113),Z6736,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z478,Z3848,Z478,Z478⟩,⟨Z1403,(R (R Z5366 u86 86) u106 106),Z1403,Z1403⟩,⟨(R u110 (R Z2395 u106 106) 110),Z6130,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨Z3108,Z6898,Z3108,Z3108⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4490,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R Z1733 u36 36),(R Z5577 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2594,Z6348,Z2594,Z2594⟩,⟨(R u63 Z3247 63),Z7070,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,Z7413,(R u65 Z115 65)⟩,⟨Z969,(R Z5114 u90 90),Z969,Z969⟩,⟨(R u104 Z2010 104),Z5812,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2805 u86 86),Z6618,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3701,Z7687,(R u79 Z335 79)⟩,⟨(R Z1256 u17 17),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2230,Z6031,Z2230,Z2230⟩,⟨Z2981,Z6778,Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3878,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1479 94),(R Z5391 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2475 u40 40) u46 46),Z6158,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨Z3124,Z6941,Z3124,Z3124⟩⟩,⟨⟨(R u110 Z715 110),Z4757,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1789 u36 36),(R (R Z5668 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,Z6445,Z2647,Z2647⟩,⟨(R u63 Z3266 63),Z7112,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3560,Z7570,(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1048 u17 17),(R Z5172 u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5863,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2859,Z6668,Z2859,Z2859⟩⟩,⟨⟨(R u88 Z382 88),Z3756,Z7767,(R u88 Z382 88)⟩,⟨(R u18 Z1303 18),(R Z5299 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6066,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3019 63),Z6828,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4190 u84 84) u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6260,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3177,Z6992,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z746 79),(R Z4797 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1886,(R (R Z5753 u36 36) u100 100),Z1886,Z1886⟩,⟨(R Z2695 u84 84),Z6484,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨(R u127 Z3298 127),Z7147,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z7160,(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R Z4817 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,(R (R Z5758 u36 36) u100 100),Z1896,Z1896⟩,⟨Z2700,Z6492,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3577,Z7588,(R u1 Z200 1)⟩,⟨Z1069,(R (R Z5195 u84 84) u86 86),Z1069,Z1069⟩,⟨Z2084,Z5890,Z2084,Z2084⟩,⟨(R (R Z2882 u24 24) u40 40),Z6683,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3762,Z7786,(R u104 Z392 104)⟩,⟨Z1343,(R Z5310 u84 84),Z1343,Z1343⟩,⟨(R u76 Z2287 76),Z6078,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3045 127),Z6846,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4238 u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5531 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6276,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R (R Z3200 u30 30) u46 46),Z7000,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z7330,(R u65 Z34 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4864 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z1951 104),(R (R Z5774 u36 36) u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2744 113),Z6562,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z260,Z3619,Z7622,Z260⟩,⟨(R Z1154 u24 24),(R (R Z5224 u84 84) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z5982,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2903 88),Z6721,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3817,Z7841,(R u65 Z437 65)⟩,⟨Z1388,(R (R Z5336 u86 86) u90 90),Z1388,Z1388⟩,⟨Z2347,Z6106,Z2347,Z2347⟩,⟨Z3087,Z6882,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4330 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1649 88),(R Z5555 u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6314,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u94 Z3221 94),Z7035,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z7365,(R u65 Z68 65)⟩,⟨Z934,(R Z5064 u84 84),Z934,Z934⟩,⟨(R u110 Z1968 110),Z5791,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2777,Z6594,Z2777,Z2777⟩⟩,⟨⟨(R Z297 u86 86),Z3665,Z7662,(R Z297 u86 86)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2191,Z6018,Z2191,Z2191⟩,⟨(R u113 Z2953 113),Z6743,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z484,Z3860,Z484,Z484⟩,⟨(R Z1420 u12 12),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u110 (R Z2400 u106 106) 110),Z6135,(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨Z3113,Z6920,Z3113,Z3113⟩⟩,⟨⟨(R u94 Z703 94),Z4538,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1757,(R Z5585 u90 90),Z1757,Z1757⟩,⟨(R u49 Z2610 49),Z6411,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3252 127),Z7097,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,Z7432,(R u65 Z127 65)⟩,⟨Z979,(R (R Z5149 u36 36) u100 100),Z979,Z979⟩,⟨(R u104 Z2059 104),Z5828,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z2826 63),Z6624,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3716,Z7743,(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R Z5281 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨Z2990,Z6808,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z556 79),Z3883,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5405 u86 86),Z1490,Z1490⟩,⟨(R u110 (R u104 Z2491 104) 110),Z6163,(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨(R u63 Z3140 63),Z6968,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4768 u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5710 u36 36) u100 100) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2662,Z6454,Z2662,Z2662⟩,⟨(R u63 Z3271 63),Z7129,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3323,Z7165,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z757 79),(R Z4822 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R (R Z5762 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2707 49),Z6538,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,Z7594,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R (R Z5199 u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2090,Z5955,Z2090,Z2090⟩,⟨Z2886,Z6703,Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3767,Z7794,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1364,(R Z5314 u86 86),Z1364,Z1364⟩,⟨Z2313,Z6083,Z2313,Z2313⟩,⟨(R u127 Z3056 127),Z6855,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4259 u86 86) u90 90),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6286,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3208,Z7007,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3393,Z7335,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4869 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 Z1955 110),(R (R Z5778 u36 36) u100 100),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2755,Z6567,Z2755,Z2755⟩⟩,⟨⟨Z267,Z3635,Z7643,Z267⟩,⟨(R u88 Z1161 88),(R (R Z5229 u84 84) u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2139,Z5992,Z2139,Z2139⟩,⟨(R u49 Z2920 49),Z6726,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3828,Z7848,(R u65 Z447 65)⟩,⟨Z1393,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1393,Z1393⟩,⟨(R u110 Z2382 110),Z6112,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3096,Z6888,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z659 79),(R Z4406 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5563 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),Z6332,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3234 63),Z7058,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3464,Z7385,(R u1 Z89 1)⟩,⟨(R Z941 u17 17),(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1990,(R Z5798 u106 106),Z1990,Z1990⟩,⟨Z2793,Z6598,Z2793,Z2793⟩⟩,⟨⟨(R u15 Z308 15),Z3680,Z7675,(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5265 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2214,Z6023,Z2214,Z2214⟩,⟨Z2961,Z6764,Z2961,Z2961⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3866,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1439 76),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3117,Z6927,Z3117,Z3117⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z4630,(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5610 u36 36) u100 100) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2624 113),Z6428,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3256 127),Z7102,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z139,Z3534,Z7459,Z139⟩,⟨(R u18 Z986 18),(R (R Z5153 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u104 Z2066 104),(R Z5840 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2841 127),Z6655,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z364,Z3725,Z7756,Z364⟩,⟨Z1287,(R (R Z5285 u84 84) u106 106),Z1287,Z1287⟩,⟨Z2243,Z6052,Z2243,Z2243⟩,⟨(R Z3012 u106 106),Z6819,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z595 76),(R Z3982 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1499,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6234,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3154 127),Z6973,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4775 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R (R Z5714 u36 36) u100 100),Z1817,Z1817⟩,⟨(R Z2670 u36 36),Z6460,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3291 127),Z7135,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z7172,(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4850,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1920,(R (R Z5766 u36 36) u100 100),Z1920,Z1920⟩,⟨(R u49 Z2719 49),Z6547,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,Z7599,(R u65 Z232 65)⟩,⟨Z1086,(R (R Z5203 u84 84) u86 86),Z1086,Z1086⟩,⟨Z2102,Z5960,Z2102,Z2102⟩,⟨(R u88 Z2892 88),Z6708,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3793,Z7809,(R u1 Z411 1)⟩,⟨Z1370,(R (R Z5327 u86 86) u90 90),Z1370,Z1370⟩,⟨(R u110 Z2326 110),Z6091,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3063 127),Z6861,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4271 u86 86),Z618,Z618⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2540 113),Z6291,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u94 Z3212 94),Z7015,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3403,Z7342,(R u1 Z42 1)⟩,⟨(R u18 (R Z885 u17 17) 18),Z4878,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1960,(R (R Z5783 u36 36) u100 100),Z1960,Z1960⟩,⟨Z2766,Z6572,Z2766,Z2766⟩⟩,⟨⟨Z272,Z3642,Z7649,Z272⟩,⟨Z1171,(R (R Z5234 u84 84) u90 90),Z1171,Z1171⟩,⟨Z2146,Z5998,Z2146,Z2146⟩,⟨(R u49 Z2929 49),Z6732,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z455,Z3832,Z455,Z455⟩,⟨Z1398,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1398,Z1398⟩,⟨(R u110 Z2389 110),Z6120,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3105,Z6893,Z3105,Z3105⟩⟩,⟨⟨Z676,Z4454,Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5567 u90 90) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6343,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3239 63),Z7066,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,Z7395,(R u1 Z101 1)⟩,⟨(R Z965 u84 84),(R (R Z5108 u90 90) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2006 104),Z5803,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2802 u86 86),Z6608,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3688,Z7681,(R u79 Z328 79)⟩,⟨Z1242,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1242,Z1242⟩,⟨Z2223,Z6027,Z2223,Z2223⟩,⟨Z2972,Z6774,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z531 15),Z3875,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1470 u30 30),(R Z5384 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6151,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3121,Z6934,Z3121,Z3121⟩⟩,⟨⟨(R u110 Z712 110),(R Z4651 u106 106),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1786 u36 36),Z5649,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),Z6442,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3261 127),Z7108,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3542,Z7487,(R Z164 u36 36)⟩,⟨Z1037,(R Z5158 u106 106),Z1037,Z1037⟩,⟨(R u104 Z2076 104),(R Z5847 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2850 127),Z6664,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3733,Z7761,(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1297 18),(R (R Z5295 u84 84) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2263 u36 36),Z6062,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6824,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4126 u86 86),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u94 Z1542 94),(R (R Z5472 u36 36) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2515 49),Z6248,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3165 127),Z6979,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1879,Z5719,Z1879,Z1879⟩,⟨Z2678,Z6475,Z2678,Z2678⟩,⟨(R u127 Z3295 127),Z7142,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3355,Z7320,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R (R Z4860 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1930,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2733 113),Z6552,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z7609,(R u65 Z239 65)⟩,⟨Z1141,(R (R Z5207 u84 84) u86 86),Z1141,Z1141⟩,⟨Z2108,Z5970,Z2108,Z2108⟩,⟨(R u104 Z2899 104),Z6713,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z424 1),Z3800,Z7816,(R u1 Z424 1)⟩,⟨Z1377,(R (R Z5331 u86 86) u90 90),Z1377,Z1377⟩,⟨(R u110 Z2330 110),Z6096,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3080,Z6875,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4286 u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2544 49),Z6304,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u110 Z3217 110),Z7028,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,Z7357,(R u65 Z62 65)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4894,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R (R Z5787 u36 36) u100 100),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨Z2773,Z6584,Z2773,Z2773⟩⟩,⟨⟨Z288,Z3649,Z7655,Z288⟩,⟨(R u88 Z1217 88),(R Z5243 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2156,Z6007,Z2156,Z2156⟩,⟨(R u113 Z2943 113),Z6738,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3849,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1405,(R Z5367 u86 86),Z1405,Z1405⟩,⟨(R u110 (R Z2396 u106 106) 110),Z6131,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3109,Z6899,Z3109,Z3109⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4498,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R Z1734 u36 36),(R Z5578 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2595 49),Z6402,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3248 127),Z7079,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,Z7422,(R u65 Z116 65)⟩,⟨(R u18 Z972 18),Z5123,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u104 Z2013 104),(R Z5817 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2806,Z6619,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3703,Z7733,(R u79 Z340 79)⟩,⟨(R Z1259 u17 17),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2231,Z6032,Z2231,Z2231⟩,⟨Z2984,Z6781,Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3879,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1480 94),(R Z5392 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2476 u40 40) u46 46),Z6159,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u63 Z3125 63),Z6943,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R (R Z4758 u36 36) u100 100),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z1791,(R (R Z5669 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2652,Z6446,Z2652,Z2652⟩,⟨(R u63 Z3267 63),Z7113,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3561,Z7573,(R u76 Z172 76)⟩,⟨(R Z1049 u17 17),Z5178,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u104 Z2080 104),Z5864,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2860,Z6670,Z2860,Z2860⟩⟩,⟨⟨(R u104 Z386 104),Z3758,Z7768,(R u104 Z386 104)⟩,⟨Z1304,(R Z5301 u84 84),Z1304,Z1304⟩,⟨(R (R Z2268 u12 12) u36 36),Z6067,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u63 Z3024 63),Z6840,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4210 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5514 u90 90) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2525 113),Z6263,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3182,Z6995,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z747 79),(R Z4799 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1887,(R (R (R Z5754 u36 36) u100 100) u106 106),Z1887,Z1887⟩,⟨(R (R Z2696 u84 84) u100 100),Z6488,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨(R u127 Z3299 127),Z7149,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41390 ok41390)
