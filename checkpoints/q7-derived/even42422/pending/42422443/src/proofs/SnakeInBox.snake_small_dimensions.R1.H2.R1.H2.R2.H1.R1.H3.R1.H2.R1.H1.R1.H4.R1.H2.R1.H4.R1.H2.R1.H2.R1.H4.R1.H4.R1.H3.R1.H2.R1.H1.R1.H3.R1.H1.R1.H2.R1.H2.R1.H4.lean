import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153060609204125884) (lf 891794097328144404) (lf 57349)) (node (lf 10551960966120767406094) (lf 6715389541134645952528) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1548349) (lf 1080958476085690412) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471708) (lf 1044946171204460618) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 79791760605869319544422404) (lf 3424537) (lf 7674755351953225105444) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 92363808899096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1477237857751474184) (lf 1135039055815114804) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 15638257863) (lf 738665108900970504) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892968591) (lf 3359055) (lf 945849387484594218) (lf 13892968591)) (node (lf 33538393350157) (lf 6420241642551826022428) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192777) (lf 1098953083654496264) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 6272559594774731063308) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159239) (lf 3416479) (lf 8117477222917199183932) (lf 12282159239)) (node (lf 3557187621) (lf 819747494782468136) (lf 3557187621) (lf 3557187621)) (node (lf 14430036119) (lf 90167202013220) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 9002920912068589207564) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 2023663) (lf 8560280123490093989908) (lf 1335443)) (node (lf 2214830097) (lf 837748699420852240) (lf 2214830097) (lf 2214830097)) (node (lf 103916399599773) (lf 9298276000423524368428) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101305041) (lf 1004423677276291154) (lf 15101305041) (lf 15101305041))) (node (node (lf 5033517067) (lf 3326245) (lf 1044925280752042020) (lf 5033517067)) (node (lf 2751766537) (lf 1080958476085461016) (lf 2751766537) (lf 2751766537)) (node (lf 7315529803) (lf 1008922871206674504) (lf 7315529803) (lf 7315529803)) (node (lf 108807751456828358694338600) (lf 7453250292487068925960) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 88520417976457) (lf 3424599) (lf 103361341259824) (lf 88520417976457)) (node (lf 103365704237220) (lf 1008892084880834588) (lf 103365704237220) (lf 103365704237220)) (node (lf 50033618231379) (lf 936825694683004940) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279994892218925104) (lf 7305649320498383061004) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6107389979) (lf 783720904101576748) (lf 8117477228414757322822) (lf 6107389979)) (node (lf 64324987297813) (lf 927833887450136616) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 891817740988891178) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440393833) (lf 6272631656766815633428) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074183301) (lf 17249050873) (lf 7674611236765148987428) (lf 11074183301)) (node (lf 417827) (lf 8265069165716397735952) (lf 417827) (lf 417827)) (node (lf 614467) (lf 8855446057362144362542) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1099005865245966440) (lf 1876131) (lf 1876131))) (node (node (lf 3020038157) (lf 3211569) (lf 8117504232420335550502) (lf 3020038157)) (node (lf 127554691563656) (lf 123151745187864) (lf 127554691563656) (lf 127554691563656)) (node (lf 100948774286038799349235726) (lf 8855419057754612645974) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 7453331357280361742344) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3514795) (lf 114356457701424) (lf 10403094675)) (node (lf 1071961176664227982) (lf 8043744272225569259548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970819895442) (lf 891794096455729172) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7718199347) (lf 7305676342096147333132) (lf 7718199347) (lf 7718199347))) (node (node (lf 51129237020685) (lf 138549404860488) (lf 8117504252211544850506) (lf 51129237020685)) (node (lf 8120623157) (lf 9298167911833444024360) (lf 8120623157) (lf 8120623157)) (node (lf 9224371956382669815962) (lf 12818677808) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 6567806583544469602324) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 3211529) (lf 7305712384087305895972) (lf 11208351879)) (node (lf 1026913085091496068) (lf 9298239956233342550032) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 136347495497780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908965) (lf 8559919828922833928200) (lf 1908965) (lf 1908965))) (node (node (lf 774704907479523460) (lf 3506497) (lf 8117369126630537445418) (lf 774704907479523460)) (node (lf 8633913990596238000266) (lf 1080980466318344216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465225) (lf 860280996443275272) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930605) (lf 7748569334452799012872) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83417800140907063963435012) (lf 3441009) (lf 9002902918560800620594) (lf 83417800140907063963435012)) (node (lf 7583703057) (lf 7600833269868454576168) (lf 7583703057) (lf 7583703057)) (node (lf 16443482325) (lf 860278799299035172) (lf 16443482325) (lf 16443482325)) (node (lf 112434676557187077582258228) (lf 9002812825677532119052) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 121506840682637) (lf 7822122127965194256400) (lf 9002956978249003581520) (lf 121506840682637)) (node (lf 33539064422427) (lf 954857684640104492) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389369885) (lf 909835982755938374) (lf 8389369885) (lf 8389369885)) (node (lf 68726792364093) (lf 7453286327881157722132) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 155655) (lf 1007727) (lf 8117477200926966628372) (lf 155655)) (node (lf 1564833) (lf 7822194185559232315408) (lf 1564833) (lf 1564833)) (node (lf 8389107771) (lf 8265069181109560524844) (lf 8389107771) (lf 8389107771)) (node (lf 778327) (lf 122609103372362) (lf 778327) (lf 778327))) (node (node (lf 92918464454789) (lf 3473693) (lf 909817291930681380) (lf 92918464454789)) (node (lf 2751782949) (lf 1116985074618007576) (lf 2751782949) (lf 2751782949)) (node (lf 7181393995) (lf 9150512902146787754038) (lf 7181393995) (lf 7181393995)) (node (lf 16577781959) (lf 7453223270889304653832) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175837705) (lf 3490127) (lf 1098971775352274986) (lf 26939175837705)) (node (lf 59927477723173) (lf 7822194192156302082076) (lf 59927477723173) (lf 59927477723173)) (node (lf 101553901350691461298454544) (lf 1004384090159480844) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8855513644349823500462) (lf 7305577262904345001996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13745439023113) (lf 3359103) (lf 8117504244514963456060) (lf 13745439023113)) (node (lf 29140480991253) (lf 954855485616848936) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101255893) (lf 105014500917286) (lf 15101255893) (lf 15101255893)) (node (lf 113038991888536552793096246) (lf 936825695555420172) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1409359877) (lf 9445859000902036996286) (lf 9003056024455457079316) (lf 1409359877)) (node (lf 270361) (lf 981863889644191760) (lf 270361) (lf 270361)) (node (lf 103916332482716) (lf 1080959575597154350) (lf 103916332482716) (lf 103916332482716)) (node (lf 15101206689) (lf 1098993770618060882) (lf 15101206689) (lf 15101206689))) (node (node (lf 13624254603) (lf 3309863) (lf 7453250308979743342630) (lf 13624254603)) (node (lf 7046832169) (lf 819750793317302296) (lf 7046832169) (lf 7046832169)) (node (lf 7315480589) (lf 1135026961187029064) (lf 7315480589) (lf 7315480589)) (node (lf 132506789404841) (lf 846751500763267080) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 720655664502898824) (lf 3391835) (lf 1044943972181000240) (lf 720655664502898824)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 1044940126306500620) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541480) (lf 8117306059743079727116) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14698127515) (lf 1008900885470511148) (lf 8117504250012521594950) (lf 14698127515)) (node (lf 7986405415) (lf 1134999473396187176) (lf 7986405415) (lf 7986405415)) (node (lf 104576584825608357357895706) (lf 1044940128319766570) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130805) (lf 7305649324896429572116) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1006706695) (lf 17249018081) (lf 9002776810074652622884) (lf 1006706695)) (node (lf 1466531) (lf 8855391997673941401616) (lf 1466531) (lf 1466531)) (node (lf 1736836) (lf 1080963973643681844) (lf 1736836) (lf 1736836)) (node (lf 1990891) (lf 134155384815724) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720907) (lf 3424567) (lf 945847188461338662) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 100060390408216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967755) (lf 8855446081551400173658) (lf 131405666967755) (lf 131405666967755)) (node (lf 7181262891) (lf 846751503984590856) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161207443) (lf 3260771) (lf 1098993765584617520) (lf 14161207443)) (node (lf 3288719401) (lf 8265123215508996046876) (lf 3288719401) (lf 3288719401)) (node (lf 51132995624981) (lf 936853735786283028) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 9002776796880513089548) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663781805736280084) (lf 774698303697911824) (lf 8560235117180634153034) (lf 85837127663781805736280084)) (node (lf 8120623145) (lf 783720896652492844) (lf 8120623145) (lf 8120623145)) (node (lf 68725987057755) (lf 891817741525762098) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 765693307761541140) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 8117369123332002562084) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 85765396856856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151111) (lf 1080980466318344244) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876133) (lf 6272559592575707807752) (lf 1876133) (lf 1876133))) (node (node (lf 3154255887) (lf 3211591) (lf 7453376411968333201450) (lf 3154255887)) (node (lf 33538393350187) (lf 1117015860944044056) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412361) (lf 891787499385962504) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630956) (lf 9002947931467330224136) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 83418980840616371656237060) (lf 3539313) (lf 9002920932959310135346) (lf 83418980840616371656237060)) (node (lf 63225878437907) (lf 8264916056523206393896) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443416725) (lf 891817740586237988) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028083) (lf 846753703007846412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121508719730837) (lf 6420223621556246741008) (lf 1044949470007853136) (lf 121508719730837)) (node (lf 103916399648939) (lf 1080958476085526572) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 1004423676470984774) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 801722104780570644) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1138821) (lf 2105591) (lf 7748569341049868779540) (lf 1138821)) (node (lf 1564827) (lf 8855211853688846254096) (lf 1564827) (lf 1564827)) (node (lf 8389107765) (lf 9150548925446248644652) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 945870277333106768) (lf 1827031) (lf 1827031))) (node (node (lf 92368171745412) (lf 3408159) (lf 8560226089090658467876) (lf 92368171745412)) (node (lf 26940786663433) (lf 819749693805658136) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416439435) (lf 1080966172667084858) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 738665112927502344) (lf 1908841) (lf 1908841))) (node (node (lf 82208726765350394861289480) (lf 3162451) (lf 1044932977064558640) (lf 82208726765350394861289480)) (node (lf 90673421238059478307651620) (lf 9297933718055750565916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 860280996711710732) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 8117234002149041668108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330320810210796666888) (lf 3473791) (lf 8117513251714218213436) (lf 10330320810210796666888)) (node (lf 4094074901) (lf 1080956277062271016) (lf 4094074901) (lf 4094074901)) (node (lf 136354475983060) (lf 945847187588923430) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130743) (lf 945832894810177548) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483200005) (lf 8658067553) (lf 7453232293481722200100) (lf 2483200005)) (node (lf 794657) (lf 1134986279256490000) (lf 794657) (lf 794657)) (node (lf 1135011022429847708) (lf 981880382318772270) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876647) (lf 1044957723861254236) (lf 876647) (lf 876647))) (node (node (lf 13624369291) (lf 3260715) (lf 1044926379994775590) (lf 13624369291)) (node (lf 128104447402149) (lf 1008901980485435416) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315628045) (lf 1135039055815114824) (lf 7315628045) (lf 7315628045)) (node (lf 136904835899561) (lf 990866690986606600) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 936836693155233928) (lf 3244381) (lf 945866977925742640) (lf 936836693155233928)) (node (lf 11142328842871013457934) (lf 927827290380369948) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 102158438020456222074355730) (lf 122604942622732) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663492304) (lf 7305658327697637818380) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 14698111115) (lf 136347495333923) (lf 8560235114981610897478) (lf 14698111115)) (node (lf 135801968320663) (lf 8265096200508301541416) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 105015306240048) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114409) (lf 8560027921910960783380) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 909817289648767012) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 8855401004873196158992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1080966172666970164) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3506491) (lf 1044926380263669798) (lf 95117487743109)) (node (lf 102815948431499) (lf 1135007169977434136) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 9298276037806919712880) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 8117459179931387346952) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 127550597431344) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 9150593952646429409308) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804051) (lf 1004423673115541524) (lf 14832804051) (lf 14832804051)) (node (lf 16309182643) (lf 936825693676109836) (lf 16309182643) (lf 16309182643))) (node (node (lf 86322065875085) (lf 79169669234704) (lf 990902975944425546) (lf 86322065875085)) (node (lf 991285) (lf 7895990184446622285868) (lf 991285) (lf 991285)) (node (lf 6241869853) (lf 1004423675128807474) (lf 6241869853) (lf 6241869853)) (node (lf 16846119099) (lf 909808493555744788) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 22541666164743) (lf 3457297) (lf 7453331372673524531236) (lf 22541666164743)) (node (lf 127005338443943) (lf 1008892084880637976) (lf 127005338443943) (lf 127005338443943)) (node (lf 126458200121478) (lf 1008926169741606964) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047274567) (lf 7305577260705321746440) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3375433) (lf 7748542331546732412970) (lf 9731956875)) (node (lf 24741897609229) (lf 6420223628153316507676) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412305) (lf 990896930509520904) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960527) (lf 9002956938666584981512) (lf 7449960527) (lf 7449960527))) (node (node (lf 116558702747794) (lf 3342709) (lf 8117513246216660074546) (lf 116558702747794)) (node (lf 133603213631667) (lf 783718697629237288) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443416725) (lf 936838888822538276) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028053) (lf 8560181039900245147660) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615939732) (lf 756683907067609104) (lf 990907373990936658) (lf 8117414157133615939732)) (node (lf 138001394393259) (lf 9150404810258172526636) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218709) (lf 108858899685446) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719037) (lf 7674692292762348781588) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204359) (lf 2056439) (lf 9002947938064399990804) (lf 1204359)) (node (lf 1826959) (lf 7600842263873569800208) (lf 1826959) (lf 1826959)) (node (lf 68723570810925) (lf 9150593961442522431532) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738600452128) (lf 114356457824336) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5033271307) (lf 3195173) (lf 945846088949710884) (lf 5033271307)) (node (lf 57727112241161) (lf 954857684640038936) (lf 57727112241161) (lf 57727112241161)) (node (lf 128656686538890) (lf 1008919572671742024) (lf 128656686538890) (lf 128656686538890)) (node (lf 62129453998121) (lf 8560036922513145774088) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82209907429036952849055752) (lf 3293523) (lf 909830483788398640) (lf 82209907429036952849055752)) (node (lf 95119232770189) (lf 9150368772665060474908) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 891817738975625228) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991999184976) (lf 6125057699778824273932) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 6107144219) (lf 100066497314840) (lf 9003002003250161090620) (lf 6107144219)) (node (lf 7852171285) (lf 8855256902879259574312) (lf 7852171285) (lf 7852171285)) (node (lf 16644833492) (lf 105014501408806) (lf 16644833492) (lf 16644833492)) (node (lf 16577781943) (lf 9003001976861882023948) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1122437) (lf 1056889) (lf 765702099828031524) (lf 1122437)) (node (lf 123156108116112) (lf 1008885487811231760) (lf 123156108116112) (lf 123156108116112)) (node (lf 1564847) (lf 8265105211006091182126) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1099000919389798492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1946263563) (lf 3359023) (lf 7748542329347709157414) (lf 1946263563)) (node (lf 127554691580068) (lf 100059182432280) (lf 127554691580068) (lf 127554691580068)) (node (lf 1495254456089575436) (lf 9150666037728258162766) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 1080992019110461608) (lf 7748434226463977652232) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5570207763) (lf 3408225) (lf 1098989367538040880) (lf 5570207763)) (node (lf 131403384971407) (lf 1080949679992668188) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410819158163) (lf 860280997248581652) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679251) (lf 747674511205515276) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944730714125) (lf 116553870278691) (lf 1044943972449714246) (lf 15944730714125)) (node (lf 1107989974220062870) (lf 8855419032465845207080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675210) (lf 120959097602096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 8117315071340380995604) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 9597689991) (lf 3326211) (lf 1044925280483147812) (lf 9597689991)) (node (lf 125905692598437) (lf 8855446040869469945872) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834057990151) (lf 116553870278708) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 7453115184498247565320) (lf 7852630117) (lf 7852630117))) (node (node (lf 702640716170477700) (lf 3375425) (lf 909820588183650346) (lf 702640716170477700)) (node (lf 129205167022219) (lf 131948912115736) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092566125297806) (lf 666607518017028104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501035) (lf 8117477194329896861704) (lf 8389501035) (lf 8389501035))) (node (node (lf 29139004497941) (lf 3260781) (lf 9002857882564526833714) (lf 29139004497941)) (node (lf 62125695672337) (lf 774711498374479912) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832804051) (lf 105013293449236) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867061) (lf 76973062094860) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 121508719730843) (lf 1080943082922508304) (lf 1098989367538319434) (lf 121508719730843)) (node (lf 991257) (lf 819749693805723692) (lf 991257) (lf 991257)) (node (lf 6510321693) (lf 1004423675799896124) (lf 6510321693) (lf 6510321693)) (node (lf 70926889558125) (lf 1044916484390125588) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 40134926016521) (lf 3195157) (lf 846766897147379748) (lf 40134926016521)) (node (lf 127005875364007) (lf 774711497837576216) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1080987063388209204) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 666607518889443336) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 3391821) (lf 9002920928561263624234) (lf 11745222795)) (node (lf 59926403964941) (lf 8043537106642709839900) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 1044909887320743944) (lf 5436416017) (lf 5436416017)) (node (lf 16175194343) (lf 1044909887589253128) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838659591) (lf 3187075) (lf 9003056040948131495986) (lf 5838659591)) (node (lf 1089971177395601554) (lf 7600842277067709333544) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248573974) (lf 1004423674189283364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1117027414004498644) (lf 7748542315054057996300) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 270363) (lf 9150341744470226436112) (lf 1044956067077619804) (lf 270363)) (node (lf 9224227824150620029098) (lf 9150422824656682041388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520916) (lf 1004417079669555274) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606975676) (lf 9002857866071852417044) (lf 1153060609606975676) (lf 1153060609606975676)))))) (node (node (node (node (node (lf 155653) (lf 1056891) (lf 9002902902068126203924) (lf 155653)) (node (lf 1319067) (lf 6862963493724590800912) (lf 1319067) (lf 1319067)) (node (lf 4094124085) (lf 1116987273641525292) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 1044957722653294666) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869320014209030) (lf 3375389) (lf 7748542328248197529636) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 981877083783626776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1135043453861691444) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 6567779555349635563528) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600842263877932630150) (lf 3408207) (lf 990885383758381098) (lf 7600842263877932630150)) (node (lf 59927477755949) (lf 774704901304713244) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750363153) (lf 1099000913752653832) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911055) (lf 666609713886167052) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642887) (lf 3441021) (lf 909830486070214716) (lf 14429642887)) (node (lf 3557187605) (lf 837761893560385576) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 1098983323445657636) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 7748569336651822268428) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 729663413244969092) (lf 2023615) (lf 990873289130475540) (lf 729663413244969092)) (node (lf 270365) (lf 79169669464080) (lf 270365) (lf 270365)) (node (lf 139100906021037) (lf 819750793317351470) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821469) (lf 1044950575089516626) (lf 17248821469) (lf 17248821469))) (node (node (lf 9597722763) (lf 3162407) (lf 9003056033251550101540) (lf 9597722763)) (node (lf 7046766629) (lf 1116987273641295896) (lf 7046766629) (lf 7046766629)) (node (lf 5436432397) (lf 1135023662652096584) (lf 5436432397) (lf 5436432397)) (node (lf 108807751488355205487591464) (lf 8117333079141820743688) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 114908697043081) (lf 3473751) (lf 1098981670956531760) (lf 114908697043081)) (node (lf 95119165653132) (lf 1080949679992504348) (lf 95119165653132) (lf 95119165653132)) (node (lf 63227757764691) (lf 945832893937762316) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507192074449) (lf 7453223273088327909388) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537361555) (lf 94568939323436) (lf 8560199086184591867974) (lf 10537361555)) (node (lf 1499191) (lf 1008898681950765096) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 909832139498405930) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926621122665) (lf 738671705970737172) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1220741) (lf 17249050865) (lf 8117333094534983532580) (lf 1220741)) (node (lf 1351843) (lf 8855364976076177129488) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 9150666020136072118318) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1099005860212703327) (lf 1925351) (lf 1925351))) (node (node (lf 1946263557) (lf 3244337) (lf 8560226090190170095654) (lf 1946263557)) (node (lf 1400875) (lf 131948911951896) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9298140915524447191126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 7674692286165279014920) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013707411) (lf 3539297) (lf 1098992666072973360) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 8265105201110486532124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113170) (lf 909832138022010900) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577896691) (lf 7453250294686092181516) (lf 16577896691) (lf 16577896691))) (node (node (lf 51131384569877) (lf 1080987066810892384) (lf 8560226109981379395658) (lf 51131384569877)) (node (lf 450601) (lf 9150666016837537234984) (lf 450601) (lf 450601)) (node (lf 1810525) (lf 7248535600) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 6936741465019331723284) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 7453286336677250744356) (lf 13355835527)) (node (lf 1026915284114751620) (lf 756690501989793816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 138546787188788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 630578721870413832) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3522881) (lf 9002812842170206535722) (lf 1171471)) (node (lf 8633913991695749628042) (lf 1008926169741606936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223439) (lf 105012487651336) (lf 6510223439) (lf 6510223439)) (node (lf 7584194605) (lf 8117504215927661133832) (lf 7584194605) (lf 7584194605))) (node (node (lf 83418980840616371656237074) (lf 3457393) (lf 7748542335944778924082) (lf 83418980840616371656237074)) (node (lf 91882494582086001678942224) (lf 7822194198753371848744) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832803989) (lf 860280998322323492) (lf 14832803989) (lf 14832803989)) (node (lf 112434528969722038816768052) (lf 7674692288364302270476) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121508719763613) (lf 8264843985735028801552) (lf 8560280156475442823248) (lf 121508719763613)) (node (lf 11584825526706189451290) (lf 963864884029063212) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 105181121531399715726983196) (lf 945864779774967878) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792889672658288700) (lf 7674647256766074994708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 155659) (lf 974959) (lf 8560199058696801173524) (lf 155659)) (node (lf 1826977) (lf 7895981161854204739600) (lf 1826977) (lf 1826977)) (node (lf 68723570860061) (lf 8855364991469339918380) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 1098989372571549770) (lf 778319) (lf 778319))) (node (node (lf 756683911430455428) (lf 3490077) (lf 9002920925262728740900) (lf 756683911430455428)) (node (lf 22542605918217) (lf 1134999473395925016) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107521035) (lf 8265123229802647207990) (lf 6107521035) (lf 6107521035)) (node (lf 16577781927) (lf 7674584199774221926408) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 3539279) (lf 846774590507466800) (lf 44531361882121)) (node (lf 59926403915789) (lf 8264916049926136627228) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353743) (lf 860277698176778252) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 7453151215494289850380) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 3383707) (lf 8560226102284798001212) (lf 1677910037)) (node (lf 64324987412517) (lf 963862685005807656) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711868629) (lf 860285396503117862) (lf 16711868629) (lf 16711868629)) (node (lf 16712130803) (lf 9002947933666353479692) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483101701) (lf 2105473) (lf 1098959680724369428) (lf 2483101701)) (node (lf 6509830169) (lf 1008885487811067920) (lf 6509830169) (lf 6509830169)) (node (lf 138551150198956) (lf 1116988373152989230) (lf 138551150198956) (lf 138551150198956)) (node (lf 9445746397716005126304) (lf 1098993765584724050) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11476787339) (lf 3162411) (lf 909818389160394790) (lf 11476787339)) (node (lf 57727649128457) (lf 95662343831576) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315628113) (lf 1080987063388209224) (lf 7315628113) (lf 7315628113)) (node (lf 136904835915945) (lf 909801896485978120) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7674566190327676371080) (lf 3473755) (lf 108858899480624) (lf 7674566190327676371080)) (node (lf 26941189349415) (lf 8264979100320919928860) (lf 26941189349415) (lf 26941189349415)) (node (lf 102157552558725185994768402) (lf 1044912086343999500) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507124957392) (lf 8560027917512914272268) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12550627475) (lf 1116987276527599660) (lf 8560226107782356140102) (lf 12550627475)) (node (lf 11437512780695877238806) (lf 8265069178910537269288) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733439179) (lf 105014769844266) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130793) (lf 7453223277486374420500) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1543577607) (lf 17248952545) (lf 801730896981262372) (lf 1543577607)) (node (lf 1351717) (lf 9298113855443775946768) (lf 1351717) (lf 1351717)) (node (lf 1867908) (lf 1116992771199516724) (lf 1867908) (lf 1867908)) (node (lf 1925283) (lf 5460866824533992112136) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 3277113) (lf 8560280133385698639910) (lf 95117487743115)) (node (lf 102816082665643) (lf 1008906378532012056) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300559) (lf 9150593986731289870426) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 9002857859474782650376) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 3309923) (lf 1044956066809086000) (lf 12013756563)) (node (lf 62125695688745) (lf 8855419025868775440412) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135158293) (lf 936830092729516052) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 846753699786522636) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663781805736280076) (lf 783705503086870544) (lf 945866979670638666) (lf 85837127663781805736280076)) (node (lf 8120623129) (lf 6715398563727063498796) (lf 8120623129) (lf 8120623129)) (node (lf 53332555816989) (lf 909832140035276850) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 801722100888240148) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122313) (lf 3375377) (lf 8560090981101837107236) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 819740897712504856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126458200178887) (lf 1117009263874179124) (lf 126458200178887) (lf 126458200178887)) (node (lf 1892455) (lf 666607514862911496) (lf 1892455) (lf 1892455))) (node (node (lf 5301739535) (lf 3260743) (lf 7674737340853250474026) (lf 5301739535)) (node (lf 26941055131661) (lf 1135030259721961496) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 909832137216704520) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 8117513223126915891208) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 3178869) (lf 7748569357542543196210) (lf 117108525670547)) (node (lf 92487031301390908245950482) (lf 8855211866882985787432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482325) (lf 891802892548751396) (lf 16443482325) (lf 16443482325)) (node (lf 136905641320661) (lf 9002857861673805905932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121508719730829) (lf 756683905725431824) (lf 9003056057440805912656) (lf 121508719730829)) (node (lf 103916399648923) (lf 1116987273641361452) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 1044943978019749958) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245757) (lf 9002812830075578630164) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1204357) (lf 2105583) (lf 8117504222524730900500) (lf 1204357)) (node (lf 1826971) (lf 9150359758868735950864) (lf 1826971) (lf 1826971)) (node (lf 4094009373) (lf 8265123224305089069100) (lf 4094009373) (lf 4094009373)) (node (lf 1827023) (lf 990906273606893648) (lf 1827023) (lf 1827023))) (node (node (lf 92368641532038) (lf 3473695) (lf 936838889694953508) (lf 92368641532038)) (node (lf 57727649128487) (lf 837764092583575576) (lf 57727649128487) (lf 57727649128487)) (node (lf 129206509461643) (lf 8265069188806141919290) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528037642343) (lf 9002749773083725561864) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 82209907356971112272592904) (lf 3195219) (lf 97863783039024) (lf 82209907356971112272592904)) (node (lf 90673421238059478307651596) (lf 783712101901647900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131956429430990) (lf 105012756086796) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695729) (lf 8559955859918876213260) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 3506559) (lf 945859283089244220) (lf 1269787)) (node (lf 7852236853) (lf 1116985074618105896) (lf 7852236853) (lf 7852236853)) (node (lf 15034138836) (lf 990896932522786854) (lf 15034138836) (lf 15034138836)) (node (lf 16577880279) (lf 9002956940865608237068) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9463472261) (lf 1056893) (lf 8117315080136474017828) (lf 9463472261)) (node (lf 10805813393) (lf 927820693310603280) (lf 10805813393) (lf 10805813393)) (node (lf 138551150084252) (lf 1008901980485648430) (lf 138551150084252) (lf 138551150084252)) (node (lf 942183) (lf 120953527591004) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3309867) (lf 91266713255974) (lf 13624500363)) (node (lf 128104447402121) (lf 1080959575597105176) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495254456089575498) (lf 8043744299713359953998) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 136905372803241) (lf 1044909887320358920) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 936836693155217544) (lf 3293533) (lf 990902974870536240) (lf 936836693155217544)) (node (lf 11142328842871013425166) (lf 954848888547246108) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 120410953392339) (lf 1098955282677751820) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 7674593209172499939340) (lf 1990771) (lf 1990771))) (node (node (lf 14698373275) (lf 136350381572148) (lf 8560280150977884684358) (lf 14698373275)) (node (lf 855784546461073558) (lf 9298113868637915480104) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003542139035) (lf 114362027737136) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249018089) (lf 738671709997269012) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 4764917767) (lf 3260675) (lf 936838887815643172) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 9298122862643030704144) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 1116994970222805044) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 630578717843881992) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293082253) (lf 3522875) (lf 1098969576329019430) (lf 95118293082253)) (node (lf 129205167038635) (lf 113254932742168) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 860264503768612872) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 891787500258377736) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 3309929) (lf 1099005860212703280) (lf 1220629)) (node (lf 3288703017) (lf 9298167905236374257692) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 1044940126843371540) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 945832893065068556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386186389) (lf 927820693310210064) (lf 9003002010946742485066) (lf 103914386186389)) (node (lf 8120606745) (lf 8264925065921484406828) (lf 8120606745) (lf 8120606745)) (node (lf 68725718605853) (lf 1044940128856637490) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 936830091722620948) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 40133852209159) (lf 3490065) (lf 7674692301558441803812) (lf 40133852209159)) (node (lf 100616656707719) (lf 1080949679992307736) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575865442438) (lf 1080983764853276724) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047274535) (lf 7453151213295266594824) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3424585) (lf 8117477213021594533930) (lf 9731956871)) (node (lf 59926403964965) (lf 756690502795198492) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434513) (lf 990866691188293640) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 8560280116893024223240) (lf 7449927727) (lf 7449927727))) (node (node (lf 116558232961156) (lf 3252619) (lf 8560235103986494619698) (lf 116558232961156)) (node (lf 133603213598867) (lf 6715398561528040243240) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 945846088077295652) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 891789699281633292) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8117414157133615939724) (lf 7600815242275805528080) (lf 9003002015344788996178) (lf 8117414157133615939724)) (node (lf 102816351084699) (lf 7822257251347178405932) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890928797) (lf 1098987173548294214) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224522429) (lf 8117414150532183326740) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1335431) (lf 2056431) (lf 8117513229723985657876) (lf 1335431)) (node (lf 8191210140627507527822) (lf 8855220860888101011472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68723570810909) (lf 9298167914032467279916) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695200) (lf 122609506025552) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 5033287691) (lf 3227941) (lf 8560280132286187012132) (lf 5033287691)) (node (lf 3288670245) (lf 963864884028997656) (lf 3288670245) (lf 3288670245)) (node (lf 128657491845258) (lf 1080977167783411784) (lf 128657491845258) (lf 128657491845258)) (node (lf 66527500509225) (lf 747672312182259720) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79724190736521) (lf 3342675) (lf 936852081955274800) (lf 79724190736521)) (node (lf 103915460059277) (lf 837755296490618908) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069898670224) (lf 891789698409218060) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225344864161882050265136) (lf 6272631652368769122316) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3959644179) (lf 136350381572120) (lf 1044938474891575356) (lf 3959644179)) (node (lf 33538661720085) (lf 9150404808059149271080) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 1098983323579875366) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 1044912086612508684) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000375941) (lf 8657969249) (lf 6936741473815424745508) (lf 10000375941)) (node (lf 303139) (lf 1080943082922901520) (lf 303139) (lf 303139)) (node (lf 499761) (lf 8265123225404600696878) (lf 499761) (lf 499761)) (node (lf 1892581) (lf 127556167499880) (lf 1892581) (lf 1892581))) (node (node (lf 1140957189) (lf 3457327) (lf 8117477210822571278374) (lf 1140957189)) (node (lf 1044928033423917192) (lf 4832264216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 8265105231896812109908) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425576) (lf 8117369107938839773192) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5570256915) (lf 3440993) (lf 945870276460675120) (lf 5570256915)) (node (lf 855780147877691534) (lf 1134992876326420508) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 105013292957716) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 9002758782482003574796) (lf 7852679219) (lf 7852679219))) (node (node (lf 33537051025429) (lf 116559171977288) (lf 9003056051943247773766) (lf 33537051025429)) (node (lf 9076653868811560468630) (lf 9298140890235679752232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 122610311200816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 747678909252026388) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134560903) (lf 3408135) (lf 90167201628196) (lf 10134560903)) (node (lf 774711505958748292) (lf 9150593946049359642640) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687883271) (lf 119852807815220) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693605) (lf 7674476113383164837896) (lf 7315693605) (lf 7315693605))) (node (node (lf 774698310208405636) (lf 3408193) (lf 936842186350526506) (lf 774698310208405636)) (node (lf 6862972516324592599178) (lf 136347495497752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125265038) (lf 860277697908342792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792478765) (lf 8560199052099731406856) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46731190542357) (lf 3285391) (lf 7453376416366379712562) (lf 46731190542357)) (node (lf 3288670225) (lf 6715389554328785485864) (lf 3288670225) (lf 3288670225)) (node (lf 16443416787) (lf 81371108990996) (lf 16443416787) (lf 16443416787)) (node (lf 68727329169461) (lf 1098955282677366796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88521223348365) (lf 1116971880478343184) (lf 8117513262709334491216) (lf 88521223348365)) (node (lf 11511308763640348606488) (lf 837764092583641132) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 68725987057693) (lf 1044938474623066172) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 81371108605972) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 9002857874867945439268) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 783718697226534936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 1117015860944044084) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 9002677715489687502856) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706443) (lf 3457357) (lf 8560226092389193351210) (lf 13892706443)) (node (lf 33538393350181) (lf 8264898035527627112476) (lf 33538393350181) (lf 33538393350181)) (node (lf 7584096337) (lf 105012488142856) (lf 7584096337) (lf 7584096337)) (node (lf 16175194319) (lf 9003056017858387312648) (lf 16175194319) (lf 16175194319))) (node (node (lf 5838921751) (lf 3219847) (lf 1098976173398786098) (lf 5838921751)) (node (lf 1089973376418857106) (lf 8264925063722461151272) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430134471) (lf 1044940127917113380) (lf 14430134471) (lf 14430134471)) (node (lf 1135041812513980628) (lf 8117477196528920117260) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 270351) (lf 9297915697060171284496) (lf 9003056064037875679324) (lf 270351)) (node (lf 9224227824150620029082) (lf 9297996777246626889772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 945866978798223434) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513900345000124) (lf 7453376399873705295892) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 286725) (lf 1056879) (lf 7674755343157132083220) (lf 286725)) (node (lf 1319063) (lf 774698305577123856) (lf 1319063) (lf 1319063)) (node (lf 4094124077) (lf 1135001672419442732) (lf 4094124077) (lf 4094124077)) (node (lf 794719) (lf 111063493083210) (lf 794719) (lf 794719))) (node (node (lf 79791760605869320014209028) (lf 3391773) (lf 8117477209723059650596) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 1008898681950502936) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1080963973643829302) (lf 6107553867) (lf 6107553867)) (node (lf 16040911047) (lf 6936714436824497684488) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3440975) (lf 9003001993354556440618) (lf 1187857)) (node (lf 59926672416781) (lf 6862963500321660567580) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843385361) (lf 860268902083624972) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040911023) (lf 6567707499954620760076) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429905047) (lf 3506557) (lf 9002920938456868274236) (lf 14429905047)) (node (lf 7852171315) (lf 92363808997416) (lf 7852171315) (lf 7852171315)) (node (lf 135804116066455) (lf 1098968476817285156) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 8117504218126684389388) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 1958111) (lf 9003001981259928535060) (lf 1089541)) (node (lf 6509830173) (lf 927820693310439440) (lf 6509830173) (lf 6509830173)) (node (lf 139100906021021) (lf 95662343880750) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304993) (lf 1044950569250971730) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403029131) (lf 3211559) (lf 1098968476817391652) (lf 10403029131)) (node (lf 57727112224777) (lf 1135001672419213336) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628107) (lf 1080981565829988424) (lf 7315628107) (lf 7315628107)) (node (lf 108807751488355205353373736) (lf 765686710691774472) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114909770817677) (lf 3490135) (lf 936857579513495600) (lf 114909770817677)) (node (lf 103365704237196) (lf 1116978477548339228) (lf 103365704237196) (lf 103365704237196)) (node (lf 63228026200147) (lf 990868890211549196) (lf 63228026200147) (lf 63228026200147)) (node (lf 141303419314385) (lf 7674584201973245181964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537361547) (lf 927836092177694764) (lf 9002920943954426413126) (lf 10537361547)) (node (lf 3691405351) (lf 1080956277062434856) (lf 3691405351) (lf 3691405351)) (node (lf 104575551798932480008470554) (lf 990896932791222314) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121131113) (lf 6567779561946705330196) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1351813) (lf 17249050849) (lf 8560054952304818077732) (lf 1351813)) (node (lf 1368227) (lf 9150512881256066826256) (lf 1368227) (lf 1368227)) (node (lf 15369674885) (lf 100060390408244) (lf 15369674885) (lf 15369674885)) (node (lf 1990887) (lf 134153237332076) (lf 1990887) (lf 1990887))) (node (node (lf 3020136461) (lf 3162419) (lf 936839989206581286) (lf 3020136461)) (node (lf 32438747504683) (lf 136347495333912) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 8855446079352376918102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 8117414143935113560072) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161191059) (lf 3162467) (lf 990907372917112880) (lf 14161191059)) (node (lf 3288719405) (lf 8855401011470265925660) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 909808494965243924) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 8560054939110678544396) (lf 16846332147) (lf 16846332147))) (node (node (lf 51131384569869) (lf 702640708586242064) (lf 9002947967751213940810) (lf 51131384569869)) (node (lf 450585) (lf 9298239969427482083368) (lf 450585) (lf 450585)) (node (lf 53332555817045) (lf 134153237332016) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 7453250299084138692628) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 7674647265562168016932) (lf 11208417415)) (node (lf 1368103) (lf 774704900767711256) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1080977167783411764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007269) (lf 9002641686692668473352) (lf 2007269) (lf 2007269))) (node (node (lf 1140973579) (lf 3547567) (lf 7453331375972059414570) (lf 1140973579)) (node (lf 1417261) (lf 1135026961187029016) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 860285394489851912) (lf 7583965263) (lf 7583965263)) (node (lf 8389501029) (lf 8560226073697495678984) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840614172431630340) (lf 3482023) (lf 8117477217419641045042) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 7895981175048344272936) (lf 1466419) (lf 1466419)) (node (lf 2007253) (lf 105014366699556) (lf 2007253) (lf 2007253)) (node (lf 112434676543674628493180980) (lf 7748479264659274694668) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 103914386137229) (lf 9297861653864642740240) (lf 990906274479308880) (lf 103914386137229)) (node (lf 11585104750433446281242) (lf 981879282806980652) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709890978005) (lf 990900782491205702) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672121417788) (lf 8117369114535909539860) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093889000144529899614) (lf 909808495837659156) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 8043555114444149587984) (lf 1269911) (lf 1269911)) (node (lf 4094074925) (lf 9150512896649229615148) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 1098989367538212938) (lf 1843423) (lf 1843423))) (node (node (lf 79174032212100) (lf 3522845) (lf 7748569349845961801764) (lf 79174032212100)) (node (lf 57727112241189) (lf 783720896249823256) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 9150593966940080570422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 8117306057544056471560) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398541) (lf 3244369) (lf 936846584397054000) (lf 44533509398541)) (node (lf 59927477723149) (lf 8855211860285916020764) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573265) (lf 738667311078342668) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 7674512144379207122956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143619751945) (lf 3408255) (lf 936852083834486844) (lf 18143619751945)) (node (lf 64324987412501) (lf 981877083783725096) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950551) (lf 860290894061338662) (lf 16711950551) (lf 16711950551)) (node (lf 16712130791) (lf 8117513225325939146764) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1409392645) (lf 8658067577) (lf 747687701318516772) (lf 1409392645)) (node (lf 270353) (lf 1080943082922737680) (lf 270353) (lf 270353)) (node (lf 138551150198940) (lf 1135002771930906670) (lf 138551150198940) (lf 138551150198940)) (node (lf 843877) (lf 1044956072647655516) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3195179) (lf 936839987327270950) (lf 13624270987)) (node (lf 7046766601) (lf 927837185984806936) (lf 7046766601) (lf 7046766601)) (node (lf 6241787917) (lf 1135030259721961544) (lf 6241787917) (lf 6241787917)) (node (lf 136905372803301) (lf 936823494652854280) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 936828446616682632) (lf 3490139) (lf 1098987168514752560) (lf 936828446616682632)) (node (lf 26941189349391) (lf 8855274910680699322396) (lf 26941189349391) (lf 26941189349391)) (node (lf 102158438002440724053245970) (lf 1044957718492545036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541456) (lf 738667311950757900) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14698111123) (lf 1135001675037114412) (lf 936857581392625734) (lf 14698111123)) (node (lf 100617327796375) (lf 8855364989270316662824) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 1098983323848310826) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283625) (lf 7674584206371291693076) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 846766893926055972) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 8043744265628499492880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15302557828) (lf 1135007169977434164) (lf 15302557828) (lf 15302557828)) (node (lf 1990819) (lf 6051162634893771505672) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 3359035) (lf 990883184735125542) (lf 95118293049483)) (node (lf 96218878664843) (lf 1080963973643681816) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405666967751) (lf 9298167939321234718810) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 7453376393276635529224) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161240211) (lf 3342691) (lf 120953527566384) (lf 14161240211)) (node (lf 3288719377) (lf 9298140883638609985564) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045589) (lf 945837291984273428) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 891789696731316236) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663780156267462668) (lf 79168327057424) (lf 9002956974950468698186) (lf 85837127663780156267462668)) (node (lf 434217) (lf 6862972516317008347180) (lf 434217) (lf 434217)) (node (lf 6241869909) (lf 945860937054306354) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 846758097833033748) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 13745036271623) (lf 3408145) (lf 9002812838871671652388) (lf 13745036271623)) (node (lf 100617059377319) (lf 85766739034136) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570228358) (lf 1080981565829988404) (lf 117661570228358) (lf 117661570228358)) (node (lf 7449944167) (lf 6567707497755597504520) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154239495) (lf 3293511) (lf 891806191956049962) (lf 3154239495)) (node (lf 59926672416811) (lf 1117024657037197336) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523123217) (lf 909801897895477256) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211023) (lf 8560235080896750436360) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108525670533) (lf 3277173) (lf 8117504239017405317170) (lf 117108525670533)) (node (lf 92487031319405306755432466) (lf 9150359772062875484200) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832803989) (lf 909832139095752740) (lf 14832803989) (lf 14832803989)) (node (lf 139104664576213) (lf 7674737324360576057356) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6936696433977169445004) (lf 6715371526736136437776) (lf 1098992666073202768) (lf 6936696433977169445004)) (node (lf 138001394393267) (lf 1135001672419278892) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733455517) (lf 1044943972181205062) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067049149) (lf 7305757411287486660628) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1335429) (lf 2105567) (lf 8560226080294565445652) (lf 1335429)) (node (lf 1237135) (lf 9297933711458680799248) (lf 1237135) (lf 1237135)) (node (lf 8389107757) (lf 9150566939844758159404) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1004423677142073424) (lf 1843297) (lf 1843297))) (node (node (lf 92368641532036) (lf 3490079) (lf 9002947946860493013028) (lf 92368641532036)) (node (lf 2751782921) (lf 94562832187416) (lf 2751782921) (lf 2751782921)) (node (lf 128657491869899) (lf 9298167921729048674362) (lf 128657491869899) (lf 128657491869899)) (node (lf 66527500754985) (lf 747672308155727880) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 82209907429036952849072140) (lf 3227987) (lf 1098976173398310960) (lf 82209907429036952849072140)) (node (lf 90673421238059478307602444) (lf 8264925057125391384604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123159329751184) (lf 122604942131212) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129722499121) (lf 666609717912698892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1946378259) (lf 774708755769425936) (lf 8560280145480326545468) (lf 1946378259)) (node (lf 3557072917) (lf 1134999473396023336) (lf 3557072917) (lf 3557072917)) (node (lf 16644751572) (lf 1004423674323501094) (lf 16644751572) (lf 16644751572)) (node (lf 16577880247) (lf 8560280119092047478796) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 8658034801) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 15100813469) (lf 954842291477479440) (lf 15100813469) (lf 15100813469)) (node (lf 1564859) (lf 1080959575597318190) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 122610311331932) (lf 942187) (lf 942187))) (node (node (lf 7453250302387237781643) (lf 3326251) (lf 9002812839971183280166) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 1116988373152940056) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495245659191197708) (lf 9298122896727891165262) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1117024664621465828) (lf 74774038839304) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1204243) (lf 3318163) (lf 1044946171204288560) (lf 1204243)) (node (lf 96218744414351) (lf 981870486714122268) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 860277698713649172) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986913395) (lf 8117315066942334484492) (lf 7986913395) (lf 7986913395))) (node (node (lf 8043618171440365453450) (lf 136347495456820) (lf 990900776921169990) (lf 8043618171440365453450)) (node (lf 1107989974220161190) (lf 8855401018067335692328) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410684874907) (lf 122609505796144) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284712) (lf 9002749779680795328532) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 945846087204601892) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 8265123208911926280208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630151028807) (lf 1135009369000722484) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852597349) (lf 6936606350433440595976) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3277117) (lf 846770192460939306) (lf 95118293049477)) (node (lf 102816082649227) (lf 116553870278680) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 630578720997998600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1126030764498567338) (lf 9002902895471056437256) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 15944596496403) (lf 3342697) (lf 134148204101680) (lf 15944596496403)) (node (lf 3288702993) (lf 9298275991627431346204) (lf 3288702993) (lf 3288702993)) (node (lf 16443416787) (lf 1044916484390510612) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 990868890009862156) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186381) (lf 954842291477086224) (lf 1044946171472969802) (lf 103914386186381)) (node (lf 335897) (lf 8855220876281263800364) (lf 335897) (lf 335897)) (node (lf 6510321749) (lf 105015306715186) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 945837291111579668) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541666230281) (lf 3522833) (lf 8117414159328276348964) (lf 22541666230281)) (node (lf 127004935774343) (lf 1116978477548142616) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874311) (lf 1117012562409111604) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 7674512142180183867400) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 3490121) (lf 8560199070791429079082) (lf 11745239183)) (node (lf 33538124898317) (lf 6862945485923151052828) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223433) (lf 1004423672310235144) (lf 6510223433) (lf 6510223433)) (node (lf 7449731119) (lf 990866692060708872) (lf 7449731119) (lf 7449731119))) (node (node (lf 116558702747780) (lf 3277175) (lf 8560280139982768406578) (lf 116558702747780)) (node (lf 837769598262853778) (lf 6862972514117985091624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12617996332616565440534) (lf 990896932388569124) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461525) (lf 9002902897670079692812) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414155484147122316) (lf 8264898028930557345808) (lf 1044950569519480914) (lf 8117414155484147122316)) (node (lf 138001260109995) (lf 8043618180232095678508) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 1098987168514957382) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 8560136008302017871892) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1204363) (lf 2056415) (lf 8560235087493820203028) (lf 1204363)) (node (lf 1318945) (lf 9150368766067990708240) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 9150666019036560490540) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095471648) (lf 1098992666073096272) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 2885902347) (lf 3260709) (lf 990882085223497764) (lf 2885902347)) (node (lf 26940786647049) (lf 981879282806915096) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398212746) (lf 1117005965339246664) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 108807751488355205487820840) (lf 9002758780282980319240) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 114908697059469) (lf 3424597) (lf 990895278289027120) (lf 114908697059469)) (node (lf 103915460010125) (lf 85766739230748) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430928) (lf 909832137485139980) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991998988336) (lf 738667307924226060) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6107127827) (lf 92369915904040) (lf 1098981670956924988) (lf 6107127827)) (node (lf 64325524299813) (lf 9297978760649094119464) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278219) (lf 105014769352746) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 9003056020057410568204) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11074117765) (lf 1056881) (lf 7305676355290286866468) (lf 11074117765)) (node (lf 319523) (lf 1116971880478736400) (lf 319523) (lf 319523)) (node (lf 1441222253529661472) (lf 8855419035764380090414) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1925349) (lf 127550597431391) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 3506479) (lf 8560199068592405823526) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 113254932578328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523139655) (lf 8265123246295321624660) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465768) (lf 9002812823478508863496) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5570453523) (lf 3473761) (lf 990906273405468720) (lf 5570453523)) (node (lf 1071961176664260774) (lf 8855364982673246896156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 981902380739747986) (lf 860285395295158292) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7986896979) (lf 765688905688498188) (lf 7986896979) (lf 7986896979))) (node (node (lf 18143888187405) (lf 123156241842248) (lf 1098987168515063878) (lf 18143888187405)) (node (lf 450613) (lf 8855446054063609479208) (lf 450613) (lf 450613)) (node (lf 9224371956933029675162) (lf 127556167467056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 9002758786880050085908) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11208302727) (lf 3457287) (lf 1098968476816900132) (lf 11208302727)) (node (lf 1026915284316102818) (lf 9298167898639304491024) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821735768226848834) (lf 123151745351732) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 7748263089678137262088) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907479523466) (lf 3440961) (lf 1044928579018031146) (lf 774704907479523466)) (node (lf 8633913991695816810658) (lf 1008919572671741976) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 738665112055087112) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194661) (lf 909801898767892488) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801155093) (lf 3375473) (lf 7748524321546269409330) (lf 46732801155093)) (node (lf 7583703081) (lf 6862963506918730334248) (lf 7583703081) (lf 7583703081)) (node (lf 14295916693) (lf 122605479493652) (lf 14295916693) (lf 14295916693)) (node (lf 112434676557187077582389332) (lf 6936777489418304241676) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914654638229) (lf 702640710196887568) (lf 8560235120479169036368) (lf 103914654638229)) (node (lf 1531963) (lf 94562832252972) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 1098981670956818492) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 1098959680723877908) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 79790579942186610048679940) (lf 3293461) (lf 891802893421166628) (lf 79790579942186610048679940)) (node (lf 8486322024707362447522) (lf 92362466721816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1477237857751474246) (lf 1135030259721961524) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 3490125) (lf 936842188229836842) (lf 11745222791)) (node (lf 26941055082509) (lf 8855193845887406506012) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 74774039224328) (lf 6510223377) (lf 6510223377)) (node (lf 16175194287) (lf 1098953083654602760) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159251) (lf 3375485) (lf 7674737350748855124028) (lf 12282159251)) (node (lf 8929061901273685835922) (lf 8855220874082240544808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134423) (lf 1044925280483532836) (lf 14430134423) (lf 14430134423)) (node (lf 1135043461982748884) (lf 8560199054298754662412) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 221199) (lf 6420241635954756255760) (lf 1098999263142969436) (lf 221199)) (node (lf 9224227824150619963546) (lf 927836086473392172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520860) (lf 990902975072010314) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606779068) (lf 7674737328758622568468) (lf 1153060609606779068) (lf 1153060609606779068)))))) (node (node (node (node (node (lf 90119) (lf 1056863) (lf 7748542319452104507412) (lf 90119)) (node (lf 1319055) (lf 7600833256674315042832) (lf 1319055) (lf 1319055)) (node (lf 4094124061) (lf 7896134299634698403884) (lf 4094124061) (lf 4094124061)) (node (lf 778331) (lf 111057922941002) (lf 778331) (lf 778331))) (node (node (lf 92918464454791) (lf 3440925) (lf 8560199067492894195748) (lf 92918464454791)) (node (lf 26940786663461) (lf 1080956277062172696) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181295691) (lf 1116992771199664182) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 7305649318299359805448) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 3457359) (lf 1044928579286925354) (lf 26939175854089)) (node (lf 33538124849165) (lf 774704902646890524) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 666609717040283660) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 6936642381429482881036) (lf 16040714415) (lf 16040714415))) (node (node (lf 963870385950048390) (lf 3539325) (lf 7748569363040101335100) (lf 963870385950048390)) (node (lf 64325524299827) (lf 927833887449972776) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798001593970114710) (lf 860280998456541222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 8560226075896518934540) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 872488965) (lf 1958079) (lf 1044916484659019796) (lf 872488965)) (node (lf 2214797329) (lf 954842291477315600) (lf 2214797329) (lf 2214797329)) (node (lf 139100905906333) (lf 1008901980485484590) (lf 139100905906333) (lf 139100905906333)) (node (lf 17248821457) (lf 115455969452114) (lf 17248821457) (lf 17248821457))) (node (node (lf 11476770955) (lf 3227943) (lf 765703199339659302) (lf 11476770955)) (node (lf 3288670217) (lf 95661001654296) (lf 3288670217) (lf 3288670217)) (node (lf 6241738765) (lf 1080983764853276744) (lf 6241738765) (lf 6241738765)) (node (lf 136905372803303) (lf 9002776794681489833992) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 114909770817673) (lf 3359067) (lf 990900775847247920) (lf 114909770817673)) (node (lf 103365704188044) (lf 1134992876326256668) (lf 103365704188044) (lf 103365704188044)) (node (lf 50033483997203) (lf 1004423672578670604) (lf 50033483997203) (lf 50033483997203)) (node (lf 1153054011731804368) (lf 7748371178268217606156) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550643867) (lf 963864889196724268) (lf 7748569368537659473990) (lf 12550643867)) (node (lf 3691405335) (lf 1116985074618269736) (lf 3691405335) (lf 3691405335)) (node (lf 104576584825608357357961242) (lf 1004423674591936554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 6936714443421567451156) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1105927) (lf 17249018097) (lf 765702103854563364) (lf 1105927)) (node (lf 1400995) (lf 8265096187314162008080) (lf 1400995) (lf 1400995)) (node (lf 1867988) (lf 1008906378532012084) (lf 1867988) (lf 1867988)) (node (lf 1892515) (lf 134148204101727) (lf 1892515) (lf 1892515))) (node (node (lf 80999653353768227677749252) (lf 3309875) (lf 8117513239619590307878) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 138546787024920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858300615) (lf 9298167937122211463254) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266891) (lf 8560136001704948105224) (lf 8255266891) (lf 8255266891))) (node (node (lf 12013723795) (lf 3195235) (lf 115455969345584) (lf 12013723795)) (node (lf 62125695688749) (lf 9298122869240100470812) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327672045651) (lf 1004413777510744084) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 765688909715030028) (lf 16443662547) (lf 16443662547))) (node (node (lf 85835946946058649289785356) (lf 756683904919994384) (lf 8117513259410799607882) (lf 85835946946058649289785356)) (node (lf 991287) (lf 9298275998224501112872) (lf 991287) (lf 991287)) (node (lf 6510321755) (lf 134148203995184) (lf 6510321755) (lf 6510321755)) (node (lf 16980598971) (lf 8117333085738890510356) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355901063) (lf 3178765) (lf 7748434241857140441124) (lf 13355901063)) (node (lf 56628003266567) (lf 783712100156669976) (lf 56628003266567) (lf 56628003266567)) (node (lf 127008023109831) (lf 1117005965339246644) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 6051198663690790535176) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973575) (lf 3162439) (lf 846770195682263082) (lf 1140973575)) (node (lf 26941055131685) (lf 1080987063388209176) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465169) (lf 891817738707189768) (lf 5436465169) (lf 5436465169)) (node (lf 8389500973) (lf 936823496532164616) (lf 8389500973) (lf 8389500973))) (node (node (lf 83418980840616371454885892) (lf 3506545) (lf 8560199075189475590194) (lf 83418980840616371454885892)) (node (lf 32439284424723) (lf 8043555127638289121320) (lf 32439284424723) (lf 32439284424723)) (node (lf 1745045) (lf 860285396368900132) (lf 1745045) (lf 1745045)) (node (lf 112434676557187076642734132) (lf 8117414146134136815628) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121506572181645) (lf 6346436645261274316816) (lf 9003002014245277368400) (lf 121506572181645)) (node (lf 11585104750433446215706) (lf 1008900880973856812) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103322218715) (lf 990900776048754758) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792886373586534460) (lf 8560090972305744085012) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1106053) (lf 2105595) (lf 9002920916466635718676) (lf 1106053)) (node (lf 1269903) (lf 8264916043329066860560) (lf 1269903) (lf 1269903)) (node (lf 4094074909) (lf 8043744281021662281772) (lf 4094074909) (lf 4094074909)) (node (lf 1827035) (lf 1099000918181838922) (lf 1827035) (lf 1827035))) (node (node (lf 756683911430455428) (lf 3359007) (lf 8117504231320823922724) (lf 756683911430455428)) (node (lf 3288670247) (lf 94561490010136) (lf 3288670247) (lf 3288670247)) (node (lf 129207314800843) (lf 9150666024534118629430) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 8560027915313891016712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398537) (lf 3342673) (lf 990889780730806320) (lf 44533509398537)) (node (lf 90671650296583557193433100) (lf 9150359765465805717532) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132505178595473) (lf 860278797688422412) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926084186217) (lf 7748299120674179547148) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677893641) (lf 3441023) (lf 9002947960054632546364) (lf 1677893641)) (node (lf 4094074917) (lf 1008898681950601256) (lf 4094074917) (lf 4094074917)) (node (lf 16711950549) (lf 945860936248999974) (lf 16711950549) (lf 16711950549)) (node (lf 16712130775) (lf 8560235083095773691916) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 2483134469) (lf 8658067569) (lf 6936723459416915230756) (lf 2483134469)) (node (lf 6509830161) (lf 1116971880478572560) (lf 6509830161) (lf 6509830161)) (node (lf 1135011022429847708) (lf 9150404811357684154414) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942181) (lf 1044956066809110620) (lf 942181) (lf 942181))) (node (node (lf 11476885643) (lf 3244331) (lf 990883183661023270) (lf 11476885643)) (node (lf 92919941079177) (lf 981880382318559256) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315529741) (lf 1117024657037197384) (lf 7315529741) (lf 7315529741)) (node (lf 132506789388457) (lf 945830694041813000) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 936836693155233932) (lf 3539291) (lf 936859778536783920) (lf 936836693155233932)) (node (lf 11142328842871013457958) (lf 9297996768450533867548) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 102158438020455122562727954) (lf 76973062479884) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731804368) (lf 9002749775282748817420) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627467) (lf 116553870114851) (lf 9002947965552190685254) (lf 12550627467)) (node (lf 135801968418983) (lf 8043735271623384268840) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1098971775352168490) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018101) (lf 8117306064141126238228) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 891802890870849572) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 8265105194513416765456) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15302557828) (lf 1008908577555300404) (lf 15302557828) (lf 15302557828)) (node (lf 1089999768121016482) (lf 6124949611188743929864) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 86321394720901) (lf 3391803) (lf 9003001991155533185062) (lf 86321394720901)) (node (lf 129204361732267) (lf 1116992771199516696) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858267791) (lf 9298276029010826690656) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250187) (lf 7748524298456525225992) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161436819) (lf 3178857) (lf 1098999263142838320) (lf 14161436819)) (node (lf 7583703087) (lf 8855446047466539712540) (lf 7583703087) (lf 7583703087)) (node (lf 1531287651155091538) (lf 990873288258060308) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16846315699) (lf 909804095509233676) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736230924) (lf 819734300642705424) (lf 8560280153176907939914) (lf 85837127663781805736230924)) (node (lf 434201) (lf 783720897994670124) (lf 434201) (lf 434201)) (node (lf 8389369947) (lf 990896933328093234) (lf 8389369947) (lf 8389369947)) (node (lf 16846250171) (lf 891794094777827348) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 40133315338247) (lf 3440913) (lf 7305757420083579682852) (lf 40133315338247)) (node (lf 96218610196615) (lf 981870486713761816) (lf 96218610196615) (lf 96218610196615)) (node (lf 126457663250566) (lf 1117010363385823284) (lf 126457663250566) (lf 126457663250566)) (node (lf 7986815079) (lf 6936642379230459625480) (lf 7986815079) (lf 7986815079))) (node (node (lf 5301985295) (lf 3342663) (lf 7674755355251759988778) (lf 5301985295)) (node (lf 33538124898341) (lf 1135039055815114776) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192783) (lf 945830694914506760) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 945830695786921992) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771907383428) (lf 3309941) (lf 9002947954557074407474) (lf 85771907383428)) (node (lf 102816619585683) (lf 9297933724652820332584) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206549) (lf 909817291058266148) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 8117459182130410602508) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117288054694580748428) (lf 6862945479326081286160) (lf 8560280157574954451026) (lf 8117288054694580748428)) (node (lf 103916399583387) (lf 8855256905078282829868) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 108864469827654) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 7453331363877431509012) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138823) (lf 2105535) (lf 936830093601931284) (lf 1138823)) (node (lf 1564815) (lf 783705503489703952) (lf 1564815) (lf 1564815)) (node (lf 8389107741) (lf 8855446056262632734764) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450695248) (lf 1044957723055947856) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 2885787659) (lf 3178789) (lf 8117513238520078680100) (lf 2885787659)) (node (lf 7046766631) (lf 927836086473162776) (lf 7046766631) (lf 7046766631)) (node (lf 119860593516682) (lf 981897974504865864) (lf 119860593516682) (lf 119860593516682)) (node (lf 66528037642313) (lf 8117315064743311228936) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072136) (lf 3277139) (lf 891816085010481200) (lf 82209907429036952849072136)) (node (lf 103915460059301) (lf 8855220867485170778140) (lf 103915460059301) (lf 103915460059301)) (node (lf 131955422773392) (lf 860285394758287372) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129454063665) (lf 9002677717688710758412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959660571) (lf 94568939094040) (lf 990895279363031100) (lf 3959660571)) (node (lf 7852171301) (lf 819747495990444072) (lf 7852171301) (lf 7852171301)) (node (lf 16644833494) (lf 1044940128051331110) (lf 16644833494) (lf 16644833494)) (node (lf 16577781975) (lf 990868891083964428) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074084997) (lf 8658034785) (lf 747687705345048612) (lf 11074084997)) (node (lf 15100813457) (lf 981863889644355600) (lf 15100813457) (lf 15100813457)) (node (lf 1564855) (lf 8265069182209072152622) (lf 1564855) (lf 1564855)) (node (lf 876611) (lf 1098999263142862940) (lf 876611) (lf 876611))) (node (node (lf 1155085) (lf 3391789) (lf 891803992932794406) (lf 1155085)) (node (lf 92919873962120) (lf 1135002771930857496) (lf 92919873962120) (lf 92919873962120)) (node (lf 12249124504285802479628) (lf 8855446074954330406990) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 9150666052579048063144) (lf 7453286321284087955464) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3422724115) (lf 3375457) (lf 111057922768944) (lf 3422724115)) (node (lf 131403384971431) (lf 1008892084880998428) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 860278798225293332) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255348851) (lf 8560036924712169029644) (lf 8255348851) (lf 8255348851))) (node (node (lf 1286173) (lf 1116992774085738550) (lf 9003002008747719229510) (lf 1286173)) (node (lf 1107989974220161174) (lf 8265123222106065813544) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003407790235) (lf 115461539381296) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 6567788569145960087572) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79187223900077411688054791) (lf 3293443) (lf 990882084149395492) (lf 79187223900077411688054791)) (node (lf 95119098552453) (lf 9298140877041540218896) (lf 95119098552453) (lf 95119098552453)) (node (lf 43435608825863) (lf 113254932742196) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047258149) (lf 7305541231908302716936) (lf 7047258149) (lf 7047258149))) (node (node (lf 6346382602072256233604) (lf 3350935) (lf 891806189405732906) (lf 6346382602072256233604)) (node (lf 129205167055019) (lf 123151745351704) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191291231262545068174) (lf 860268901815189512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194667) (lf 7748542312855034740744) (lf 7584194667) (lf 7584194667))) (node (node (lf 46730922074131) (lf 3244397) (lf 8117414167024857743410) (lf 46730922074131)) (node (lf 7583703085) (lf 6420241649148895789096) (lf 7583703085) (lf 7583703085)) (node (lf 14295916693) (lf 1044957719029415956) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867093) (lf 1044912086343614476) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506572230797) (lf 1008885487810838544) (lf 9003056054142271029322) (lf 121506572230797)) (node (lf 991273) (lf 9150368781461153497132) (lf 991273) (lf 991273)) (node (lf 8389402717) (lf 1098983324385181746) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084845) (lf 990873288056373268) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 40133852274697) (lf 3178773) (lf 8560136017098110894116) (lf 40133852274697)) (node (lf 100617059360903) (lf 1134992876326060056) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 1135026961187029044) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 8117233999950018412552) (lf 7986798663) (lf 7986798663))) (node (node (lf 13892722831) (lf 3162443) (lf 909820590465564714) (lf 13892722831)) (node (lf 59927477723179) (lf 7822176177757792567324) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965257) (lf 1044940126038065160) (lf 7583965257) (lf 7583965257)) (node (lf 16175194347) (lf 9003001974662858768392) (lf 16175194347) (lf 16175194347))) (node (node (lf 5838675991) (lf 3449251) (lf 9003001997752602951730) (lf 5838675991)) (node (lf 1089973376620322978) (lf 783718698971414568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248672278) (lf 990882084351082532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135043461982863572) (lf 7674755338759085572108) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8117414157133615890572) (lf 8855193839290336739344) (lf 1098993765584830546) (lf 8117414157133615890572)) (node (lf 7010609527555859234970) (lf 8264979109117012951084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053717661) (lf 936859779543466058) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606975708) (lf 846758101054357524) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1335435) (lf 2056383) (lf 945837292856688660) (lf 1335435)) (node (lf 2214830105) (lf 819734300642934800) (lf 2214830105) (lf 2214830105)) (node (lf 95509714816837451367415836) (lf 9298239971626505338924) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12987084341976450596896) (lf 990907373118521426) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 5033385995) (lf 3309861) (lf 9003001990056021557284) (lf 5033385995)) (node (lf 57727649128485) (lf 1008900880973791256) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241787979) (lf 1135020364117164104) (lf 6241787979) (lf 6241787979)) (node (lf 108807456308923179341512744) (lf 765686706665242632) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114908697059465) (lf 3359063) (lf 1044938474622779440) (lf 114908697059465)) (node (lf 846771849111306380) (lf 981870486713958428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1004413776973873164) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 6936714439023520940044) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6107127819) (lf 1080956277062393896) (lf 7748542346939895201862) (lf 6107127819)) (node (lf 64325524299797) (lf 8855274917277769089064) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626072694859) (lf 860285396771553322) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 1098955282677858316) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1155205) (lf 1056865) (lf 7453250307880231714852) (lf 1155205)) (node (lf 352291) (lf 1134986279256653840) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9150566940944269787182) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 127558314983528) (lf 1990885) (lf 1990885))) (node (node (lf 1946296333) (lf 3522863) (lf 9002920926362240368678) (lf 1946296333)) (node (lf 127554691580040) (lf 119852807651352) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929465414) (lf 8265123247394833252438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117024664621449384) (lf 7305757404690416893960) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10134659219) (lf 3490145) (lf 1044949469739221040) (lf 10134659219)) (node (lf 1071961176664260750) (lf 8855392004271011168284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771796639890) (lf 891817739512496148) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8255332435) (lf 6936741460621285212172) (lf 8255332435) (lf 8255332435))) (node (node (lf 33537050976269) (lf 131952334995528) (lf 7748569370736682729546) (lf 33537050976269)) (node (lf 3691421721) (lf 9150593959243499175976) (lf 3691421721) (lf 3691421721)) (node (lf 9224371956933029609626) (lf 127550328922160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 765693303735009300) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355786375) (lf 3178761) (lf 6936777502612443775012) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 9150666003643397701648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 131948912115764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 8117197971152999383048) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907278172292) (lf 3473729) (lf 93465736511530) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 1080977167783411736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 860278797419986952) (lf 1712209) (lf 1712209)) (node (lf 8389533805) (lf 9002920909869565952008) (lf 8389533805) (lf 8389533805))) (node (node (lf 46732801187861) (lf 3408241) (lf 8117459203021131530290) (lf 46732801187861)) (node (lf 62125695639569) (lf 774711499716657192) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810645) (lf 1098983322371915796) (lf 1810645) (lf 1810645)) (node (lf 112434676557187077582389300) (lf 7674647252368028483596) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 103914654638221) (lf 702640711539064848) (lf 945870278205522000) (lf 103914654638221)) (node (lf 33539064487979) (lf 927836086473228332) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820701) (lf 909835989198389318) (lf 6241820701) (lf 6241820701)) (node (lf 68727329235005) (lf 7305712375291212873748) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 79791760605864921497911300) (lf 3326229) (lf 9002902910864219226148) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 819747494782369816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101532530700077023240) (lf 1117024657037197364) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577798375) (lf 6272631650169745866760) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706439) (lf 3539277) (lf 8117513241818613563434) (lf 13892706439)) (node (lf 59926672416805) (lf 9297915703657241051164) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965201) (lf 1098983321566609416) (lf 7583965201) (lf 7583965201)) (node (lf 16040943823) (lf 6051198665889813790732) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429642899) (lf 3391869) (lf 8560181066288524214332) (lf 14429642899)) (node (lf 4094074931) (lf 9150368779262130241576) (lf 4094074931) (lf 4094074931)) (node (lf 16577650887) (lf 105014367191076) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 909804097791148044) (lf 2023543) (lf 2023543))) (node (node (lf 188431) (lf 774698304234946576) (lf 1099005860212736104) (lf 188431)) (node (lf 9224227823600260169882) (lf 1008900880974020652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 1004423676739420234) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054572732) (lf 8117459186528457113620) (lf 1139548161054572732) (lf 1139548161054572732)))))))
set_option maxRecDepth 524288 in
private def p36880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x250449248c992ee23229a4c06104354d1e37e872887ef0b2c1fb5345834e07b29a1c56302e14d0643e896e8d171a2c34187b4a67f01a43468472a67b03f407c8022a6773f5c88e81bf1ea94c2e9858a81078a2e5a985c3d526154ce621c80f524a14cde1118407032e072299ac1b1266703c410d488d91ca223298ec2312639187e302861ea66300e4226532f8d061aea996c6f90dee193a995c1a300454ca61eb83d9078e29fa993d3272652070c0e28e4aa65339dc0df8e5ea64f39bc72a81c11d894c9633492daa63f204440c87f697371d4498f4acf97362b3a991c1a5019a07b2990c8430ff14c7e0a7853ea63b181441f861b253a10f21fdc43507f54c6e01b805d01154c6636280970c720b1c4a688b591ae22d25cdc3d5078a2e6a227c045089d2b3e56783c315114c5e9889312a62b0df401182d5035e0ff2989c05d05014c46345868710510dae120836aa61f0c0c1868f1ca61b1f1c1fd529590864a52985c3c315914c264a98863926a218a983c68108dd4c16122868304f94c0e074833287fb10d41fe5301886a1f1c1fe52ff834e07ca97ec6d301660b8297dc5f50a394be641687590fc54bde11980d3025d0d0621c834084c7090c3338262a5eb4bd47a38f3f05da3da27a3d20305d23d1a97acf3d1e960bdc7ac52f3867a4bc638287010c9d4bbe11f80970591489691292ef078a0f6462552efa44a2b141e38ab8a5db10d43a2874907f14bae11f80a105914ba6121831d25bd4b9e334804504c14b9609c80310742152c92f92e3a4b2059243ec93510f94b8601e825aa5bf00f413152dd8fea15843bb487f91ae21fa96dc04501c13bc696d854d0a923bc296dceeb0a963bda96cc63d0c7e1f4a914c68d24514b5e377835101d20cc24afc82f0f721b7c2e787e50e3a25fc4c0895ea5ab03d409752d3906208c4968c41508791b8637786e10e394b3e302883b0a0e1872942c65900564a12966c65b0d8a08fc04b9273058e4b2e4558896a59304cc43b52c7a55a2104414425f846e097a962c0a1058d231616682cf093504ce4bc88c4825b04cc103812ca587090c0208260a58303dc09552bf829e150a95ec66301c14aee01e80e0a57302a424b52b78352069424b52b58c22060c01181a304354ace46c88b9931622e2958c209042e04aa957c939110b260444252ad8f861f04327425f81ea04c2070c24304bd037606e801101c109fe122827ea55702a424c5229848a48a2954c6cf0932125400f87c90c9d4a9e2d185a7095207f408a52a58f8a17bc3fe52a3833216a21a5c6ef06961c7a26cc61302021362950c0a909354a7e3e485370b794a76470893f928224fa94dc03b0282008a94cc7bf03420f9294bc4350f9e4a5637b8828a527010c22552918ea2053c1bc41f78e86193c3c6877883eb07d410181f6a51f195c129528d8356008a945c07f25132264430c97b10c14a1e37e872ca50b08ec941c39d06120952940c1b70bfd49fe3e38828a4fb07ac06f527b90861fda93cc2a504a149de31d846ea4eb1f6c2a68764a4e708ec017830b04a949c61f7821a92af25cc4ab526f83be048406b526d873a49ae3ee876490ab21544b68764a4d31e6c0c283b6a4cf1c2c28b52658022112a931c123011949862a5813902cd497e32e83a104a9497611282010c36223c4c58936a4b7059c92cc89d10f7256c43d52578ad205c292ac6fb0e59494e1038205068220841dc52518dfa0d0212ec7c50b7905d6331825c82e305d40098170812b025417f82fd1cc5025672683051d21024e04a800f012549363d587b310511cc60a0816e8e571cac4098730a4931b4c05984988283050409f821a91ef198485048a38d4249244514107820e00ac014924d11ee3e8a26cc70709b10cfe21c833ea413184c38384dc900307440ed80cd043604fc90447ff8ffe203c4005209848a036401181d103b64822910c2492441493e30984d8a49b19a4012844aa49722a4476c93511d923de012924691cf25e447b484f909e239a002c005000219cc134524992f2253a47dc96511f522ae4bc88aa922f215448b49518ce21182428c85112a123a642888e8a48f159c22452458cd2112a452c97b114949063329240a487198422552418ae2113219dc439067548fe452897b115948f62b3844ca47719a43308f2aa47325e445148af92e622ba91bc24304c548d649e887192ca21c2919c233019e07ba0c1c17f0306008a918c18102fa008a917c7c5035216f2916c0e9069a045a915c6e7018212da914c06905011df6043808900451dde3be863f0eed489e1e883bd079a2e6a912c3d1077a0f3c56752239eb63cf418590de9eb70bfc17e82e71e8d2fde78e905b05f240e25fad0a520ba0c147974bf386160bfc7ad45c5881a100c5fa8bf70b8a2fca910c1430e920de290fc1a50352126a90ec207041e07ca128c23b04a14566122864506e20a0a82fd21d20be41ec1c09158a43b0e4c1bf838f20d9486e1c9838f20b9486640b880f034e0fea82fc385072e417a90bc1430045485690a87150e22447a90ad1210e2e466a909d20d241e484665584fd1475483e27a84f909c22902906c4f709f6139464c520b80c24826032821aa40f00fc2275205a40a481c013802b1dfd481e9028e67005e392a902c029005a00c47265203861a0c0c17b8f3ca4030bdc18183092071) (ReplayFast.packedGroup 6 0x4c5a9f8c6df105e4dcc200850d18ce1bb49e18c750fa206cc9f7834f185603d4165833b07fe188413692910b794fbe9da93890e394f0e36f882f0bc206643dc84850fca4f0c2d44987836616fa446c88d130d4fb627c8c60a7a74f049e98c7ea7d7137c09780f718ce138463053e9a2824a1c39682f30dee0b7486d53e789ea31829f2c35306920d6c5f58c2b145e4f8e07a92f6a7c3017413f53df9062175c3739359a6b218729eec68304fd4f6e188843ca7b3162463553d7846a17d431553d58d0213529e9c84b27a3137c63084e124aa319a9e7c1a90b7d4f363468470a797083c09553c98f7216a29e3d2fd18ce30ac080833ea78b25a447193a327594f0e47a8984a78313dc63053bf8dda319a9ded3830e394eee0d987d10b7d1c86161833e8e371c84402871aa773175c30b53b7844a18729dac22327594ece9d093b191c224fc30f53af880208942ec9398a75b20f421e53ab8e86193a188c87311c10c3e118883f087a236c45b830f062212c42579398a75331849d3c231107e10f4470893f09ea187a9d2c0f5067d4e8e1148ac4a74320fc21e539f806e09829ced2af03954e6e30e893f11794db607a936ca73320fc21e929d0c39200e401861ca72f1984997539581d6130a9c9c65f0d754e464b1871ea71f02a406f538da55e18729c5c6ed08a613129c4c8e312d14e1e01b9314a70b07fc0c85383a6ee187a9c0c45308fd4dfe979808ea6fb00e4048536389be4d8a9bdc8e5022e30ac07180eb05960cfc3838c66a6f3137c288850d18fe319c34c86ed0e3d4dde49f8966a6eb2404435537397260f54562537186ba0d6c1a48c7f145e30ac9b7c0f505964db637e833ea6d730ac9b4c707067d4d9e2c48470a6cb0d741ad8c7f0a2228ba9b1c0bf02314d8634086baa6bf0c74970535d8cc2111a9adc117258a1c7a9acc7e5266b256c49c5329a59e4c6691a8116a62f256c3f253158cc60982987c1a918e94bce02c805b0435223e42b888ea5cb08044a552cd822a1c74962c87512d14a9e37d84da8117005c04552a381d6045a94ac6fb0e5d4a3e01b825aa4eb176c30d526f9cce152c749526d8dfa0cf292fc14f0ea20dea92ec7e30cb21f92929c607254d48b61249314a42f08fc98c4f478c0a4972567c43925e5264e122931693230c047a346e1905e1b824c7c65924e9263632e926c9317092490b43f7886a0fda4c4c60f266926063e1929492ff0c24987497ba6522b3a4bcc23b25c925de18592cc92eb1b2496249738c0e4a8a4b2c20924a5254621f8950928300c492f493584764a3a496c03324dd093611d824c859308fc16442c7847e0b1a246c44109192396116922c8c3b181430e445d887e1172231c43f08c509ae11e826a84d308f413442538476094a127c23b049d095611d825486db09041b6452d888614b222fc43f08bd118621f846088cb10fc2324529888614a2298c4430a6114ae221852a8b4b181c2d245a98c0e16a2261c60b0985168e30385a291c7239447148d391ca234a45fc8e5117d21d6472887484032504100488b9282222a47ec94111f924264a0890891eb25044964873928221ca46bc94111e9003646b800c9143235c450486591ae219242bc93510ad24ce49a893290d324d44344919926a246242cc96510b1258e4b28962920f259448348bb92ca22ea48ec977123924864bb892091e725dc479495b930225fa494c981125123e64c088f8919f260446748b7930222da4a3c98b128d216e4c5885a924f262c493491f9316247a480c98b120123364c588cc8f13256c3c4496d92b625b246ac95b11a9232e4ad88ca926325cc498490d92e62432461c973118523064bd88c0912b25e444a484d92f22132488c979122120364c8880c929b2634406494b932620324a4c98f1019251e4c4880c8f1325d43c44639929218e24a2c9470c7122564a286389127253431c488f929618e2100c89504012176449820090b7223c100405790b6015a42cc85d00ad003642c800c90af215c006485390a60032426c84d00194a0e11d865925054d5e021856d0899169e30385a68aef18242bb45758c1215d22bcc6090af1130630584c0897f182c25f44c58c161312297c4430a5d186e302861a8c2f181430b46198c0a186212ec60f04b94c6e157931aa6270914989530d886a4c3296fc24325bd4b8612192e0a59f08bc96752eb8d924baa95fc751257d49ce32d9272a6ab017c93b4175848605d294fc60f253d494621c9250a6a700fc225523d8cc248f247bc66911ed48be2f7922ea48f010c923433d88720cf21a1c43906850986121826084b7090c12d44dd8c26137216dc24705b50b7e12382de85bb091c16e45b98c1e16e226bc61309ad135630984d489b7184c26d43b5886e0ed21dcc43707710eee21b83ba87ff10d41ff43f9886a0fe2140c245050109f6122827c8507091414142e1848e0b821bac24906e90de6124837884f7091413d45878c22161a1d9c43707650ede21b83b686fb09241be437784920dda1bdc24906f50b8e12382e28b83183c2e045bd8c1e16f22ddc60f0b7516fe30785be8c57183431552fd848e4bf2961c66725854b9e12192e6a52309249485269886e49a29a8c03f248549060219240a59304dc1b592c902cd4d3e098806104fd4d3649d888192ee2202448c89104014d2e1628c52924b)) (q (ReplayFast.packedGroup 6 0x10044da89b1278e10942138c5317d620f411686e301824eb40c5831111c2236446d88df1856038c0fe80e701ca03ac43988cd116e258c633811906260c5438e871b0e0e041c161893510120d0c44b83e504da21341b38c4aa78f2b149fc80c3262e08b42008c7f275a23844398c830dbe237c4b1882f0e3a1bb463388db12b620243f285c30bba31ac2e78c7503521bbc6158101046a4dcc4d98119016e03040f78beb02da505a9c2c077022d4c5e63f80c3080231ec41d93d3262e10942138beb04620d5c9d6939911be170c4b186e30b8e1c7463a86eb0dda1bbc3e281a9278e16fa98bcc8318f631fc20085d704624fd4517823126e610044d99399130f0d5c1a7941b17d52376357864e865b1f1c4c340c3a62e0cb463d884501864f049e88c7e81874c5c46e832d18f6211411b9373018631fc288862b0be21cac35784468187030c5f58b25262e23741968c7b018a211411b86e3270a18ac2f88f89275f00fc224538591ba0cb463d80c317d61b8c59284010a1a319c3768357107a4fba196d3e7164a23740618beb26e60cb463f93af26d70d14615933781ea5004928432d81862fac1ab832c9e8f0cec1a0870105c1237651793ed01862fac51783551e8e31fc98b88dd18f62c940618beb145e02f4110840101ba3d442858c6701d6045443588711202237c214843d0f8e20144c3c4c30906121463a85e7130d3d1e0618beb0dc64daa46eca2f09fa28bc0618beb06aa0cb2463c1971113072c44289390c310cb69d78b24838f01dc08c92350c3d062e1ac80e9058a045496b8155917221aa061d31726e6237442181c7145e030c63d82370a2218ac395941d0be21abc22640c3a62e237442193d1164a4dcc98b8423038e28bc2ec883f18a6065c1118401136626d44d893af0c3a24dc49c88cd110a072c99b80c301722b14a0c815503160f146158f47065a03b41f383e310ae1ef4463836a838f4c5c46e884327a24e1463d860d262e23744218b250446108c6299373080226cc0e3834d185610e437e9287268e1abc35492ad105222242e185df0ba21fdc6358c750e86193c167833f067a083c136825d0a661e72444c0bf032e072c444887127ee2b12403c7bf090a16a20e3c8dd262e210c9c28c7b27b22c942118c53032e088c20080bf06220454403886b10da216c44281c703162b129ecc0eb01d2319c615850b250d4e1627e93170846314c59285d9107e2c940cb82230802501c30e48dd98fe318427b88dd270a31ec98b8845046e4dcc9ec862b0be21124a0ec08901a204b29ecc40111ba2c949c28c7b18c231fc9b989b30a1a319c9ec85df18d616246378453283a1bb441e93b527de23842528909097d4f669c28c7b11ba2c9498b8c6118fe108c9b989b327b250761a7941b9856506607a9225282e09b40448257056d505e912826d06760d041668821282748c41dc53d98a1a319c376883d18a6065c1118401276a4fbc4708909111607240e584a9097e114c6378ac502b64f629c2cc7f27a6237463f93170846314c59285d927094ff607784c4a70b20f40cb822326e6100430e9399126e0d3c4668c2b01ea4894136833b06820b0c41083e306ca0ed246ecc7f164a4c5c2118c53032e088c2008a2f06c24ed4470888b27fa23742828c6091bb2c941b093b511c221cc46e888104464d8c9c253fd8b864ff29c2cb25227a2b149fc8119022e07049c2536386c24ed4470887304464d8ca08cc61280b01dc5625317a62e10ca9fdc7d10b814f4e2808c60a62f4c5c63d93e7262e4f4c63f9405085a4dbc615941326e626cc630941118ce1bec07b93fb040a4894a0b88110e59505e1dc83b704e60fa41b79415025a0abc191541581a2032c01153fba7f62044097813101961cac3be922505660dbc1da541389be143c6308c6728232c946418c7b0bb60894418861d126e240437a80ef09861314241848508a631d463787d10366503e2e085bf0a661802a02d3d318fe2c94641931718f620c41129373080228bc21684fd017e5024a02540d832e176c1129407927222149fec0bf03954f4e5928c83262e4f4c63d53f58a0e0d849cc53d38bb620c41129373080213ec36f861d127224f44ad89630fca20243dd871d18a64fd41b08c2b145e0b2c07a940106754e563769394a62f10cc98b884b164a320c9e99373080226cc216883304464ff451780bf280e5024a05d287185550261a680e90621501e59289b326e64ff451780bf044620cc200850b18ce03ac188834d280b30ac37e940385960cf4a00c26d24490c4621e831102294ff642582370a224fee396872b10361bdc37c86af0c9e4fec06880cb06364ff43be802327ff03cc09853fd83560dcc1ff53fb825a022422553f980ee31829fbc50b18c2319c03b80eb02254c5e9e98c83164a100463f882f0dbe4c5c4098433085a4fd461582cb27e60cfc517810106c2319c37693eea7eb1bbc1a793eea7e703d49f8c2cb067d4c5e63f931708654dae5928beb018a28bc06e83591eb14c5e64186df27a62c9498b842d26d628bc1b09140a6d71b7c11b862b27e2319c07b812f063645041a7936aa7e308dc21a86df105e18349b9840113661bb49e193ef18ea0d3c0d985e51856097c07a8089025e086c2ca80cb03054c5e64186df105e2c942f093d3080210b49f88a2f06c24ed49f788db1012) (q (ReplayFast.packedGroup 6 0x4b4a9b5c5d50b8e31ac63a8557245d4d8e350931790a22262987c73b1129039e0d380e68d1f28bc61580e918fe20f43478beb25aa0454110940910d60bdc45c92d6a5ab0304517468f98fe030c615851d107a041c3778a2f01d226cc96a8115044221ac43988b912ce4b5c981871f058609943488297064a0c845c980d504b20afc36f8c83108a17d43fe881910364ab434792dd80be023296ac1071856147411a80c3016e4b5464188450bea07cc97f81a5064a1ff436882e2a5ab31fc061883d0dde28bc36f871d25aa2572959c83b0dde02dc96e8beb25661c744ae89691172238c96b82f527414ace18682f927424acc96b52dd9076030c96e861ea5db4c3c0f952dd926e4b5645c92d712570b0c192422181d21bbc9664107820e2c9451780c3136624ac63f850b18ce49741ad834d172630ac1d38c830bc208821d3c6fd0872212c30693470d5e1aa495687fd264220a42f887430ef108865178b25020e24ac63f850b18ce49741a68c2b0dfa0d545f5835b172603ac30580bf04420e9ca018c52874f105c0cb87bb242e220c466885b07ca0f9c1d382c3189609b419e525d945e03ac0618b25017e088408a886b10da21c4480888511be49746298407242e10f440284c3094a448292ec221018603ac05f811510e2237c4978c8310d6240419688050dd61bd41888c2b08262fac16593f1041e4c0290bc197080e072a497c417106610f2495d363017e1e2461580c306c208842098407082e2fac6298c8305964c0410793f10dd61c1c63380eb065a23f69ba81148f13030c1b0883d04421bbca0486770826101c20b886b10e62fac6298c831172259c3e3884525ae4c0c38f87fd0ff20b0c14b85f125da0c845c982590ef1041e5928c7b0bb228bc05f822111fa2e4c083835b107e1e2430e86fd127a30ac4388676820f23f45c98b2518f6176451780bf044231fc28c835f10764b3c0838c2b0e0e1e2247ecb2518f6176451780bf0442030c4d9851d107e187449e88710cee30ac21c86fd0f120d545f588dd1906210c9a386af0d524ab428a93210c260404414833f0e860b3c32748dd97d624e444282210186105ca0681cb18a6064c0cc82cb18ea234e3e883fc8f13088441f861d127a21c433b8c2b27320454209840701c62fac9f88c528cef03a41a68114896f176c418861c858b0b2c407881307fa083c9f84107927a258c438893711720d7c07486ef06964c0c14c811681cf0b2c9f8881b07f9030e06180e7020e08cc16284df27d607ac25b93e7058b030c083823301ce1e2446982c5096f31ec187c84b0c550b163c480c3020e08cc0739373080219dc5f584b7190610944218c5311ba30ac1a282c527d20c3a46ec6fd01ea1cbc98b8130896f19dc5f58231107e234c3c480c3020e08cc20087d527be175c373842b0f6e1ee489e861d034e31d41a289390b7e30ac47c848325aa02dc25b46778f12030c0838233080226d44d884270842034c97b8c8318a64b5407180f70bae1eec6158c6718c22b1437a867691a71e24061810704664dcc20089b51362170c0f592d5025a04bc615808901c603dc6308ac518ce08a437a87e318f64e641a28beb084e10846418c530f7619da3f1c5f3089119de419860b0452187c49b89391202251c4ad84c5098619dc3f1925d08a6121c39a83c506291e56332844c8f13039c9b98107018610042888c7b18c21e2464184270f2a4e9a3ccc231107e187a3c4c10701ce144463d823126e610042eb93990f121e569b58bea8f13100408380e70a2231ec41f82310bae187449c895b0186108462987bb0fc649743f286d9020e039c2888c7b107e24dc48086050a1e319c6309373136626d44d88ac528320f1461580ef0dea251c26287350cee114c18ac7890c71041e51793ed020d067e41985a6820f28bc07380c30802041c4258235045a067c31593d70b8617a40f485f325ba320c63a8c6b10661ee418a8beb06aa1b9c2d3c43d0fca256c46d43158f7220cc11680e7018610042108c5303420c541a6940a862b3f4c21e91430a96238447a85a6833f08b407380c30a16319c075819f062a20144198c83084e2fac1aa80c1022a21ac48084c3096b120c2428c750f8a4f3a18ac40101ce142c63380eb0cea2fac9b98c61136612d41a68c2b0dfa48941368315067a1e643ca8317059e193c35782b8896b08b425a843c8ceb08b41aa80c10621168e3cd826d077512d6470887301d608b4a028116833f039c2858c6701d6318411680c3080226d44d885c30bea17a42f98c8318ea31ac41987b9090a067421e8355069a2fac2108c530342201c495892f124e23ec48388d312fa12cc25a84c309820f9c1f287e324ba19d439d9216833b12143dc80eb11c2236c47a890911fa256c2d485a30986130425a925d033e067429286f10cea115c05d888e820f28bc63d810706aa2fac073834d18561bf49b989b3244a09b418a833d10221e643ca82cf11ba4d1a98bc2b324a1261e94383679022489418ac26d07720854928410788024ea2073cc7f278231fc9b989b301ce28bc4c38106831724842bc410781ce28bc061931718fe100441e8107084e21145f593d70dc6143463386ed0315041e63f883d0802320c36f810703174f1438e410798fe320c36f80e7145e4c5c3768c670a1a4502073cc7f06c231fc0619373050a) (ReplayFast.packedGroup 6 0xfec0a380230efa033c0944679820e08cc06189b312ce25a449f88e30c3a4e842e38569080a31d406480cf023a314c30781a9245e1f1421a821b07f648c494845a3820e31fc63d82c5164a08cc4d980d30ad2168c615941926e519d60d181a50045168e41d861d127a258c49d8881020e034c11980c313661bbc2d180e303fe04a438f806b18c21a645c98ac50322054c0f6932303461df22b4c0c30ad1168e377883b020e187449b893d1172258c197c5a30e3d0b1641d85d90c3a4e6449b893d080e105c20988b912c6314c6418beb0f8e20ec08380c313660cbc61582c527e60b2c375871f0d221fe419283210cce034433c8260865f20ec08380c313661bbc38f86910b46038c0778c670c26318434c8b930cf20c9433a82c3024e0cbc13282be8cf3048c16082bf06324c040d5941504e6489233ac43502520c9404482d1244a1df491881ab0435168e34880c306620ccc1618265052e0c945c98123057d15a62e185c725d913061d68378896b21c442e43a981864bfc0f98c53032606a463a93d3100e24a448143a78dde17a42fa8c7519064f4c36f890106cf257438e43138d3201e49ad4311834e4c020cec0c30bae171c3a58c82822f48c49104107820e28bc06189b3022e0674306823506b60d841aa834d172631fc5f58c2b074e142c6418621062203540668313041e085407e933d03e2262c0b592250b461652189c0cd01aa10e4928880104de4cac0f8431198ce030c4d9811903e6314c0d492b7081231d42e7848523010676083819d145e045c1aa8beb06b62e4c1a68c2b062203544d985150202505a188c0c306220c9c28a82b10202494208cc0e7040e0462188c367268d067608b8a2f06c231fa08bca2f045a041c08b860d033a2fac188884b0a16318463380c101d60454435886d1172240447c83130752320c2908c2b08721bf425a84c10986114c4028c6f0cea10149128c530f3649fa290c6f527620cb49a543a99066105433a43138b8617a42fa8c75190612149154311833a2fac0618117020e08d4517822d18fe1a3c41e92d50752113c37188c907ee320c4228311080a314c0d3930d0f8e07c40a187fb007615a40b94311845a10f418888db01d622dc63383130e0e1c82227cc7f17d6030c2fa8c830dc60fde20a91208753030c11a8f4b080a10546298c830bea4bfa0cec0c3022e041c11a8a2f045a26cc227884b0a16318463380eb033a02dc06a811510d624043f183a918560ebc62983f719060e9c9528b9318ea4ae403c848501263aaa1fbc83308120c421d7c1a707ee039c0f8814326790ea611a80c30dea4f4c2618c75090606a42dd81f1062b05142ab8172833b045c227850b18ce31840838a2f01860ebc0618235045a26cc4da89b10b8617a42f985f518ea31ac6418833062a30ac08c8c530812067421e431590661bd4075860b136a26c42e185e90be631d463587b927a61214481890b120e23e44948875117e2034259925326060ea433c873d0db21b942908314889f045c08382350c1a28bc1168c7f0d1e1dfc68a8c83108a17d42278a2f1a2a320c11680c30ffa4a9440d8c7525a6038c080811518ce21ac37684851202130a969c0cd01aa10e406189b3068220040f881a3004609bc13b8b931b730f0c625444f822e041c51780c318fe08b4347877f089e345641e822d01861b7c46480e718a6102489048c981c604049df92cc8eff28bc116868f18fe030c08b8107046a26cc05b81190757314c1d5844f990617d41d7d24703e90eae41e80c30dbe1eec20485a70b86173c9764119834e0fdc16580e703da050c18f80412679045e08380c318f61474227811717d604641d58c8310860ebc2e3874ba54a31d21d7c843018644742028c530f8e1ff21d5c5d7082a447208cca2f17d60464061883f045a170c0eb861d273224f4202841510e2314c64181150cee10d43e3930d10864c0407180eb1856029c9288c670dfa036c309882900260ebc3a583788233030c41f822d1a2a344c7a592d3080a320c6298843034e1f1c986836526d6170c30e893b127a232443881150cee038c0ff8c2b24a21bf413288290efe0ebc1d58c4a822f113c63d81070a3a20fc517822d022e035406693e927d636e46dd861d127a21c408a81190cee038c615925110023f5c0c78ac4a7d7030c2eb85c7190631d442192a4a7d320fc4d985c303ae078430e893d10e2045433b80e301d630ac63384390c26086c9d4d2312449045e2278c7b0186041c28e883f145e08b468a8f4b26d6170c08b861d185624f49f588711906045442180e3268e0c9c928866305624cba9b5d36b1eaa175c641444f945e113c9d452d3907e4b4a227c0b70186041c28e8c7b145e08b49f48c2b0dfa113c0fa921d27e2494462993ed1906210c3ff83270e520ac496153ed8bae102488e444f8dfa02dc63d80c30b864e649f58c83108617dc19387290cc6113a9f5c0c30812314c1658324a7d302dc28e8107018626cc08b81f527d2320c42187ff0ffa0c9c961866710364ab43548728a7d3030c08b8a2f18f620fc11685d7223a1874204893d18a64dee438941126f54f663c98828822f28bc11680e918f620fc2e1861d127a21c408b9411145d4f4e24293c78dea130a9e2c74b10514ec637a8330a6d7030c7aa936b03e94ea60608beaa6eb010491b52d3a762)))) (q (q (ReplayFast.packedGroup 6 0x2c9408380c31906064c5f5841d0dce46320c9cb251906105c5928c83075e039c1f38c7f032631ec425844f01a2041c3959287185612de1a48b93032b1abc2254193964a320c1f38c7f1066030c08385e123120b941d782231366185430e86010bfa24e42a2859b110a113c05b81cb039e485c0c9819518a64dc43e88b9307fa0c641699073231a1cac01886e50d5e1aa412a864f112e1ccc29b89110a5e461a227c0e7020e030c227812c87ef0b441fb444f864e046497343e7820e030c36f918c875f041c061841722350eae4d9835d069e506c5c943a9820e030c88d432d91fa130a110c8f50b51045e21e81cb11162382073ca2f020e030c0738beb06aa446c2098415080a2c946418c53034e4c0408b80a7033a0b7c197810701ce2fac517835518fe1b8c8a0419d8c7a4b7c8a0830920a5045e0838beb06aa03047a840e7945e041c08b80e727ca0d841a68b9318fe30ac083898682330c9c15a872a81cf041c06189b32236046406a832d18f608d41d38c830812314c1108c2b075e039c2f4810118ea319c95c819c8443041c1d38c83106608d405b80c3223608b433b886d11f2088463f884b0c56170c2f9877722861f7425c42218dbe0882196c119019a035405b822d020e030c9f4913d0bae17542e38c8318d631d40d4825d0ab61ffa08cc107023231ec19683a7908a4f5a196c235020e030c88d8c830812314c97f85f30eee450c3ee91408233041c061911b13660cb4615811918a61024641832f18fe0e9c2e185d50b8e15a40fa8c6b18ea080c2ae825c874f041c89e92cf0bde24dc63a89270f7e068440385a918ce120c26c432d907e041c7a8822d018603a49598c7f065a210c39683250dd6206c16187fd0662170c9cd432d820e08b441f80c32236320c2048c530bae18749bd893c822f0b94517822d020e2c9408b8361069a31fc615832f19060cb405b83a718f6212c94343a7896e176c46e432d820e0cbc1968c82865f210c943432d8186105c05f8f62822f2c9408380c32236105c2038c8318a6045c61582cb2602083c0d981af067e31d43808707093a319c0cec485225d045e5178b250186041c88d84171906045c05b822d0cee21c449e819d18f621143c48c7f0e5a1bec92e8c66833b20fc2ec861c822f041c59280bf1ea1041e08b8107033a0cb45f58345185603d4928835328022e4a196c107065a30ac56289b307aa50645c9432d820e045c2888c7b107e08c419693eb0c3a24dc48080d30466143c63380ef07524f4c63a85ed0b310cb608381170a2231ec0618231107e143c63389b3164a176430e8937119a249c1968c2b08721bf407a936f24a20cfc62982c3059e065c203880707ce31d43db87bb0c1e320c421932110524c449a3865f27550cb608381170a2231ec0ce883f04622c942ec861d1272221449b89010a1e319c63089b306921bd407793d31726131463a84530c1e31bc19680b7023a034409280cb242e060c62984350e410cb60618327058b096412b844a833b041c08b851118f608c408381170a2231ec06189b3058a2fac1968b25065e10542028c8318a6069c9869301033a0b5407a9251074e2e4c1d580cf1b7209dc1fbc36f00450eae11981ed025200d40a1805d00450e9e08b8107058a4cdc0cec0c317d6041c08b851118f60cb4592832f082a320c2028c53034e4c041618843107e143c6338c2b0dea03bc19888bd033a24fc30e432f820e045c6308511274e31ea196c5d908264e62162c107022e144463d80c3107e26cc1628b2501a64fac30e9399126e22e4480832d185603d49b792512832314c5c984090786320c625884304f24d1c19386630d750cb60838233022e143c63380c301de4f4c9d883a918ea0b0c2f781a9190610244698c52858b041c08b851118f6030c41f850f18ce176430e9399126e105c20388b91202320c629936f185603bc9e993b118ea0b0c0d99300822f041c63f8117058a4d945c9834f18560d5c33c8bea822f4e8c63f883d020e0b142868c670dda08dc30680c313660cb4615843901ea0cbc5f586e307ee1c746418969108a238c9d68413080a2c94629844f034e4bfc3e3821b07f607c406480cf022e1fea197c107065a30ac07a82c5046e31fc061832f164a034c07383aa865f0cb46158c7f107a041c162850d18ce3184061832f17261a649bc896911c64eb449784071906314c9f982cb0e0a4c0435e81b3035e31d424b848522690cbe196871b18550cb608382c50a1a319c197832d26e50cbe0778c7f107a1bb40618beb0dc60fdc38e8c8312ce257448488b90a410cb608382c50a1a319c0778c7f107a318411b80c313660cbc1968b2501a60e9c90e81f302521d2e0d181a50ef90cbe07786ed11c2237c3a5890912c6048c26284c30e3a1c7c23c84a50c423ac2196c107058a143463380ef18fe20f437693b5125e101c6418c53065a242c48088bf12ba0cba3a5c0ef11b222e449593b08e4306cc10d42c5858a31fc1a78c2b06ae2fac1ae8b930e3719e4083468f81ea030c4d980b7242e314c9f982cb10360cec1fe826f0356505233cc9b32831168e06792b4858b31ec118810718fe31ec1628b25046620ec06189b30b462fac37183f7190619e438e871b0dd61bb43778c671856184c07b8439067e0d046308699274e2e4c202826f18a6069c3e382d50436) (q (ReplayFast.packedGroup 6 0x363c6b092c3086a0b142154d8b84b2112a6c3c435086e0e0c1cc8d9b1b160f7e3a48376870f36641ef92411b3610dc21a87b71b16207c40b8d871b1a1fe41c387dd164e364e2038c549b0f49041ef84351b1e3584961881f102e10b421487f704b24d5a1efd241086e10d43db8d8b1b1e3584020881f102e10e46c992370c7a0b746cc8d8707be07a43fb842a9b27366421b84350f6e362c92093d11b0e4b0c6c78d6104b20f7c97481e91a1e12c46c943df9b36207c21a88171b1a1fe41c387dd07be31529e8cd8f1ac20c5c6c493c788763632948c01d02e5363e6c78d8b07024a429e2c65f0ef14f0658d8409164d4efe05382daa757059492c8934a74f11e4338804f08c54e8e018816524b2094a9d0c57b273b1a042385379984a0d3c62f5291886e489494887b126f14e6e0a28172a6f3092c15c92c2a6e719942b29330988b31141e28abaa52310dc91288171046366c3da92911a6e4dcc012923ca6e7366c21b9225102e208c3da92c31b1e362c39d865d0f3e0a14129889d12da1d8c2a2937304960adc9615291886e489496186b11b1e362c39d865d0f3e0a140188253113a25b43b18545088d363e9618285086a10dc1bb92910f6e1d246c78d371b36152c1d080310cba094c44e896d26f21e7c912536b84aa1d8c9b4c96d11394b0e9738d6126d210dc9618b8108724dac61153998072112a9bdc73b0ec54de621a843706ee1ccc3a487631b354b0e9619370a6e719849985235a46a45629b8c3c3078a29f29b4d3690702362a961d3691b164b0c1c08d60a5874da46c592c3070a366a961d3691b164b0c1c18d36a6d70d246c44261806e199c1305369886a10dc1bb83750f6e18fc3a480131a6e09846cd83a11ac14d9621b843900ba09ea459c6ef11654a9e28792a6a6b7091c122833ca6b3211c3598728a6971d3c9e253358c421452995c03104994c063329352a5ff212c11b85110c554bb63b6877525e14b56377850506a21c7a969c0ef278d4ace40888210e514a6e3c181770af1200611780eb1002187a92ec02b054219741cb9253810248ae9448252a44306cc3e885bca42f03c40798022a313065c3dd83e4a30f20fc8acc22f0a06187a6dcc5db039536d60bb87830aed36ce45088929a2b454477c829d2141320e150905898ff029c123929a98f7029c06f4c75844a06642e58c6fa73a186a635cc6b06160c1482c4c6b9eae0bfc7954c67a142454417e8f9a978f1a5c5e34c61830a161a53bc5c914ed314e3dc8788829305340a4821a98971eec9ef4c2b8dc61b7c6104b4d8bae17642e38b4c97d72a9436f8aa095df1b9c3718aee97270c1484e4b518bae176453b4b2580222b1600b8090945f003c00b80de936b1abc39545a790661ee42e785a6936710d40d3821a936317a43154987930e26c465784f3193926c627685051971261e52f8a4509d628f24b4c80f0e5913068ac84c0928f1c1c08084da925f07740a04311884a0c42495c2312741242e27184fd09ea28ca482c1a726191afe2fa823525fd0d9e4a383668d7b1af431d86be918b48d408a42718e0e12e40808341118a09bc138847109b923f607e8277068112d625a811491bb00cc06b48db809a09aa469c81b0b791dfe383877e91931b4417048bf8a2e18aa45bc7b90fc922ce1a8871c911f175c2f08b50911700d4046487582fa0eca16ac33b05aa48c2436d2f3011920161b7933c9003130c3f1c90712791efe0d1816b03dd1ede0a183748f1320c49ac477f82020d023bbc4d925fa12e20c5c18b12091c860d6821a8e3716fc107924e8dcb204440985688d1f0134339888e8cf300ec06b452184da0cf419d88210a4115a6136855b8682148610a83b88337066c1f244b982024da225bc8571165038e03582650d220afa061c0e318fe12dc63d884b27a2030a25bd3e701850ebe11a830e875705040b94193806a4bcc0114119a66a186a083c20f0261039e01c844881c74f04061c10701ce038c08c93e51726030c0698beb068a0d5c0c98c2a8187041c08c80e327ca2e4c0738233018626cc096812f0112021c107921d01e2008c0f6816b0fc6166218cc1a90435067611893988233039c0718233020e030c4d98db51b66446c08c8beb082a10146418c53034e1f1c1fd930106320324067819d05be03d4098821b25e60ea60a3802286331f1c0d383fb046604b497f81ed0bee00d40cac14302e5046607380e30466041c06189b301a64bdc096820f01e203cc0f68035004605ac22440e381ce038c08c8beb068a0d4c1ab8c2b1726064e99b8c7e8233039c0c980e3020e0464068819518fe0cbc61584b70e550656073811901a2064c083819501c6039c1a78c2b06ba2e4c41e8119164a088c2ec861d255e1a3a08cc0e70326038c083812d02320eac63f411981860cbc615811906922e4a071c3af0752064c073810709720344071819598f608dc422862b0be21122071d3730186039c0c9883f164a088c2ec861d127a258c49c8885126e22e41d484b9019603442038c530f8e041c4d9868f18560c640718c7f032a1caa071c6ef0e3e1a4407143198efa48940d5836f07f5038e15f82c104ca0c64199930101c6080c09844b9964a041c7a881c5037e3f4c083934322790ebe1d78bea889f18f4324877887cf096c96d80110c7a0b7a1d7cb25020e030c209911a8327) (ReplayFast.packedGroup 6 0x2502a11c73902720094008800f0a5a14bc2b9859b08e2126c8dc91d5009e0264a1140718e7204e431e86510c7650a491d8e61074201c4a11942d0a5e166c24d848b1ef950b61d0942b8476246c48888a112d62504373876480e304e40278f7108e215cc296891b10fe22840b2807104a5508e1d0823b0e7204e4221884d001a25ac48d9422a8530e64a138739027250a4296891b122221fc4b592610eca263c0db87d52136180431084af212150a6a138573095e424425893d72135509e39c813904760c2c1d08941284b225c44e891112da508e29687630ae650863cf8594a83f409c8148fb11e261ce41cb9273113a25b43b28763283e1f6c3cf85732042164431084af2029507e39c9273112e2274488896d0a521d942cd87d50fb612bc8109015283718842fc52e3a5c649caa0cc79b18c1505e31e863b098e11bc00b84988d7f109435f541184d20d8c46188a6a8135024129540d803a036aa05c65d0e76094c1b594098266225a08bc223022d501609e87410a5d500e5ed8407160525664b68958a6e316742975363831e29fa687cd0f08514cae0db9260a58748e413452b1802e036a935c0332805499e009801d01b1494e310812e9c83013471dc18f00f938b62a5873924d51ede21a84370f6d38a63d287629c4700cc09192dc9c0b228449a4def861609426f5c47b0ce2013c34f807f09e611826e6c04f1b99379623c8d3c9bbf19c43888dde9ba719c46e94ddf88ea1a7a6eac07f26121a7a6e9c4751b9f1c5c34f4dcd897a11826e5c6710d3d37263a3853e9b67197c2b2844c9b5b04e493087650ba614ba6d5c3c507b2321a6d4c7b10d6936961cb82529b4302e44264d9f93fe360e1a68bc89aff10dc9124d7b886a10dc21c82dd280a0b6a6bac8631a7935a61a68b56924701741414907920e248a6b3c5730b29358e9b88b809a7b013c0404d398f4a030a69ac031031e0a84929486790ce031a694c00f003205ca68ed3170d3933de67b84989a331b6444a4d118dae22521bac37706ea191400c828299f7029c1714cf789761182673c6210a390cb63388479009e225c44f8899109e218c4288951010201fc34f822701d61c4c386832c99cb1b4c05982e299c32464296446380560e2c49a4387870e502423186510cd219843328439086e18ec13e82850506017421a863d002e0b8c31f801906fa3384023800f0892339c6728def0abe502c6f2849b094a377a673cd7b1c8238ec6d48dd30aa6159c179838b1c464b0c6a94ce5886a10e41718ce71ac636b46cf8dab0ace157c0158ce5071634e46d2893526d2263a673c671087e08fc6738d831afe359c67285670d8a225469a8d1112d60e344c74ce7847e11e4338843f0056339c6eb8e450aa61b141798e2904a21d046d94ce7847e19c421f8ce519ce0e2c49a8897109e22544a886c90d8a12ec24c8e0499cf339411f8dd50ace157c3628d3d1b9e22541d0896b131d339639d87390aa63732670ccff19f6339c67b8cdb19c23394362843f0ce208ec179873b0716225444b824e9a2f1b1444a4c998c861262231c3871932111c231844a99e304e439c852c99d7245c4754cd78cae4d8c49a4cd387ca4baa231c545281210d421b8439001e00440098025008600e4022803f04f60a0c14286430c8a19ac34182e306fa334c2318deb1b4234fc6b48dc90cae0bc409b838904a2227c43e81670382157c6f24463886a10e417184631aa6352466b8d351a72195c23c804f05e2094444b889f1132213c431885108c201fc34f84bb020a499a231c435086e0df421c82e30a8a118c66d8ce119ca0bc409b8389049a227c43e81670382157c6784463886a10dc1be843905c6502c24d8ceb094e0264688846308f2157c71644638476013c21f8435086e0df468e884f109a118c09c81370ae6150c6e64d118abe35d2685c897113e213443e80b902cd334e21a843905c634a46828d191a2e334c6858d1108f20e240278499126a12ec44b884f12a135b629789199232227a68ec85f112e01fc060932b04a20e2432b8dd2993332642234ceb9a86377c6d18ceb1ada372c21f823f05e2025c0278389026e483c9954d119a52341468c8d171a3a334c6858d11087e09041c48137009e028449a920f90ae227a64cc4df042e209ca0484db102e08242258039007e4ac4485855f0c55242e485920f1932139c51c540b903e08442a9855f0b79502621b8439280f1a340348282a75700c41ca818f2755501632180170505500e04693f9802e03629fbc0430ada11229f8c57b08e14fbe19080dea7db131c924445d8ce211729f5c5ab25414fa6085807ea7cf15ec9f2c05f08e14f7e3328446a7af18842c953578cca4d5a9e3c56b088d4d5e2b59206a5871cec0188255112e04cc09b836b113a25b42a58979247b0f2c3b14d99886a10dc0a7875106f9365e33093989b1f010c91e4d8d92ae1ba26c4c50f0261361e21a8439277d35860228669089934de1e28bf099bf05949a08762870f36249e383871b1e35846c68cdf103e10d440b831d25d210a43338d0f83d61fda66fcd371b0e343c6c48d991b1e35849618827102e10e49ab810919be0ad46cb87290e264f461a68c28a6af36246cc8d8f1ac24b0c4138817086e4d5c15a8d970e521c4c62483c515854d5e69b82170412337c094818f1399366e3898a2c9b1b))) (q (ReplayFast.packedGroup 6 0x11ec085800900fd01262218099095240ac7d9873904760cb444b8911009218c43648fc900963fa409e884d009e40042388573091214c2025d02b1f660cb444c8851113a25b42a390230e72012a18cc3a306f1012e815804b054a35746ac84630f4a50d4350869d200211ec385846f08e2405c2c084cf0c4217e428e860104660c62231d02b0faa118a025c39d06f60fa47fb4049865a22744b6889f10d2225c4738547204608ec39c8d5b0132110c44a866f0cda19c4800846f097612342cd85270b42167c251884d202e012c02486210bf217ec3ea81b70c723fa47168ff7073a0c1c3af80c7045a20e497246398716118e3d2875e865b0a9445a84631fd101c631f863d0ca218ec2218f151dfe3c5c11d82a50e721b5c2a38897113e227444d88991e22213c431896d12ae21440388f090ce237ac44a86c3065901c647482a51a12341423784710ae616040388f0b093616c426384d304363c34312847b0e221a94243c79f0b3101c625d891111ce1ce411d84430d8622542508f0d00e2166c246800b0a6101c668484cf0c4217e42fd87d50dd21c2c349851d0ebe08cc1c589b306f63c12006c63f0c7a194431d802500260044007844300e2003431c84871e2a3bfc78b823b0e721b5c44b889d109e24444b6898d1e0e251478586c3112a19c478484710ae624642948f050b3616747888e2d094218847864945893612642cd84bb0a5237342b984711e1123a617f8f028daf0a9431f86512506118c1288f071e0a0bcc3ae8f00890f18fc31e86510c76110c36b902b1f661ce411d82a511d2400423c804f090e217c44b807f01820942243c671109e22546e684870976126480648e9854a1ce4238857312323fa445a88e9112e40344888951093524661528739027a338423148e9854a1ce445a8897113a24444b685290946129c2cd901720460e5c3b287d5283522d6128830705e23fdc7e4875d87d20dea36bc63f0c7a194431d84af116a1b5c7da8fad0eba3ea4a0b84a91f551d7639c84430ce211e44dc84a909623eac7d7849b0932166c25d8dcd11d623a44b68917128a14a436c85730eba328c3cf85e70b211b5e25782a50616094444b884f0dae4064254900f0932131c25d8dcd20051b5e152830b04a2226442888970476110c39c891909521b5c39c82a50616094444e896d131a225c48884af1fde3fec80284710ae614a42cd84b120121884716c5f90bf610941bd49198e720a941858251112e244442784af093612642cd84bb0a5e14a4004857308e224647fe85930c4212c47ff491382123f3a45ac63d0ca222d444b8913054a37ba489c4af1f5a3e942548fab09361264263859b09763ea4a02867108f2013c48988e908c122d631e863b0886244445a8fb51f4a1ce4120813d280a14b42cd8573093611c47d58fa90132013c42648b5922218f445a8feb280a12a42cd849b201d22d61858651054a094444c8851047612bc31e84430e7222d41c58fe31c5a3f7c36bc67108f2225436b869e9c5b505c2548fe0916b1ce418582a504a222744b68911095e1d943b187d50fb61e7c45a8fe31fca18842c885f90ae625462cd8528916b244409e94050a5a12a42cd85730936402480286210b2118e631f863d1cf2399c73d8e4b0e720e5c9398897113a22ac488896d131a39bc31c8e6d280a166c24d84a91ce518e61bd83dd07d201cc734400d8c7e18f4328863b004a004c008800f0272254439c800d0c723a44726896f1d0a38b448d891110fe22d44b58e57071a3a0c1bd83dd07d201cc73f4e579d221ce49308765131e06dc3ea8e8d0c0218842578e8a9c5b14bc2cd849b0d2b12a474446398e7204e4221823b074238b473186950a5a14bc2b9859b08e2126c72b8e590ce21b0c2ce86391cbe25b443d876524c21b6e3ea92808d2b0e8411d891b122e2444450896b126a25043b287630d2a1b6c31c4e2d874208eca149427074208ec39c8139088614b429785730b3611c424d8ed31dba19c42ce8ef50946122477386390c4221ec99585fa801b194431d800d284937363388479009e11826b3c67108f237324d7c7630f3e359a4b7c39f1c5a06fc4b7887d24c100361cc800c80e71b1417c92ee801b04e4221807312de25c443e800c80e7194439c813908861d8c3cf8d67123621fc006d26102ca316403989af017200326b3c7390272359c29654258e7204e41cc9437054a50941295437873250dc39c8139123614b42b984711e4211e462c5437873204e443f818f02c950b633988da92a350b44a88e64a86b19c423c86a092a304e44a88f2ea86311ec388869ea85b04e4a1690a512a23bf2a16c63f0c7a00940098011285a3a4c1ca9273112e2444a188ebd280a166c24d943389523b7aa18c1391d2649cc44f887d02ce070477b81bf1d960c2c0db8be106f612a425780bf08463b7c7748a270c02143424c542d895e04e431e80112756425425484b12116427c24d8499282e18842cd84bb20fe19c423c804f08c223ac48b852b283f15cc2c953ab8272254615293aa923311e44a840718c7a1944a0f807123fe428c7ce839524e6246409c8025002249cc44f887d02ce07048fd942d0ae614ac2cd849b285f12a48eb542d8b261884a11c4af23d501c631e86510c760094008800f00e2428477c8f9b04760e84a119429923621fc4509261018a) (q (ReplayFast.packedGroup 6 0x12c0378efd1de249bc6808d031cca33fc1ca830b24e6225c44f889b109e21a44ab809b0c6a18cc39e85230e7e12bc774862109523b7c24d84990b5e131c26484bb1daa1194003805300a206340db81bd0372180410087d5090d0636063810500e2147204dd2731132214444b89110272026c77484a11dbe126c24c859b0a6215cc2388ed5128e377c142828d04fe3a7204dd273112e244409c862109523b7c24d859b283e14c2037c00f0022004c01280490a92152c02581390c7a194431d806f1f3e3cbc7cc82a50b22094444b889f1132213c488886310a2149c7ba846f08e212ec2b9836d013614c42cd849b1f0212847c586210bf217ec21383268137152c32885491f320a941288897109e227c431889910a2149c7ba889b12ae21f44738d33027218d4319873d0a4a1cfca188f8b282e18847c0848d000e026c04f83950b3e06240c6859904021e7c231869c8b3f058403e81b7020a180428e87d50e161ba21b6c51f0a9619442a48f991e5e0a9431e859104a2225c427889f10c6226442885271eea18ec23788e70c7e0db431a86330a4a1d047b094311f160e5425d863d282e3e0424680a11e920b841fa83f30b822f921b6cf99054a16441288897109e227c431889910a2149c7ba84710ae621f448881390a62166c24d8f8109420db47c58f610c42167c2fd8f6b036e0e6c0c7816086db08ec09c838906d9149e6f585271f15167e24d8e2d1f0218842508f8a86db244409988ab08860db41b583dd07460b847a486c5112a19c43398f751e7611c41418573065214c44ba859b09363e022c8c13905ca0bcc1848f491ed60b841ee83e90b423d82037c00f0022004c01280490a92152c025806f214a427c31e84a92116126425d8591055641722c8c6510b3e505c310907f0ce211e40278dcd11de213c432894f00fe1a7c08285908b3f12bc84a432d8c42144a037c00f0022004c01280490a96012c31e86510c760a94196806f23b2126425d85b304a2225c44f884f10c621a46e691bd098e47b423d810b010a01fc003859e8b6704e4012801105ca0c1c178919d22120b841ee83e922f616863a0838928120db2037c54b00de0bf48aa406f8132152c2a491fd054a08ec09c8025001e110c1288897113e239c488884d10c621a402791bd08de11c42b9857f0b3e01bc042810922a901be25d804f237a02647228e4908f601bc8f680c70c4213340db85fb0c02166c2d086350919167e0ad806d018d0cb6007801100260094024854b00960a94328830b04a2225c44f889b109e244443188691186255c19645918e161472243c6e908c71c3c386894a865b152c2a4863d0ca218ec23184990976373424384af065a05740af807d000e031a196c4870c7a126424d832d025a1cac6cd9142865b121c3078651282e132c2648df3225a46dc38986210b5e01c428e81290466164c24485730659121e0848487282e44b2231c59108c612a48e94591825a1cac24384a922724714389847b1475121e084810b2285118e2938463021212a489c44638c4212a489c91a508de11c426685730afe1c4c2548e0b2272383c1b18329065a06dc063809721f20b8c16f8421064d0cb630085fb0faa168431a86e8809747fc8518f9d1df60e54939889f10c6012c8a98109065a50bc01294172376013c71d432d9f3a508c8ff404b853a454a024c63d0092409c8148fb11e260e5c2a3830b24e6408444b889f10d212a4805849b093216bc2cd8f130a8e4084254900b12221ce46a98d57095e405431084c9009601c62cc8489108e20a2025cd531aae188428e84c9020a164c24485730659012622180491cf2399c73d8e4b04761ce42a383971cee49cc44b889910a2118c02584a900e239ca025c4a9009639ca231c29f1cd501c632887111cea505c73886711a21012e32884af1cea505c3108e710ce2167a024c63f0c7a194431d80710092012c2318fb5201e0a94185849904a212ec44b884f1b9a400c26384af2031118e31e86510c76118c7d584990b66151c7d78591090d16ce1558fa28b2312ec4a7884f1b9a3ea426384af1f59121e32884af1f5a505c3108fa9090e50d2231c2a50616094444b889f11362264431895710a2118c2c884af200916462a39009109e18842938ffb08de11c426785810b221c4c7e845a18b361f14196c5311052002c1964591a012147c2c885a10dd21f542fc86010b6306a42e04591a012164437485a18c62167e243869c8b23350c6a387d50fba17e43008fef0b66078c10d452788f2013c6e6807f0976041499a4463854a0c2c128889910a222744b6889f10d2225c488884f0a8e1ce424d84990b3612ec6e68463000e002425785310ae611c47ff8ffd0c4216443cf85270c0206dc063810500de147438586a48a4f1e7c3ea83970ebd118e152830b04a2225c42784bb1b9a166c44f88631222151c39c84630a6215cc2388fff27ae3ff423d93e888c70a941858251112e213c25d8dcd0c1e227c4348547001612bc2318fff1a7e3ff42d784c90c42244c1968829091316643c7859288c70a941858251113e21a4257860f08e2131c26984d11a92404c2d885af0b0215fc10d88290c4a0cb40848fd2865b031c0db860110821662025d02b1f66403439c82a5065a126c24c8897113e166c25d884f1222218c6e6900108e2131c2b990170a62) (ReplayFast.packedGroup 6 0x159440e49b980aa19ec230473f8e721cfc930481d903a26e470b481d903a34b42578e3e903b183c30992b91c06127c718855f103926e641288150c1a184c3948512930712544bec63d2731214e48b885292ef183430889758abe164a4a8c545129b18343088592928b1ed42cb4919863a1f9240ec81d102a183430785f90bf607ac3fc49138c22184c2cf453d802614f2474c55f088d22d62a9933090ff1d241bd487b8aca203242cc045248920363078613092e1254008863d08991f9633392de8f03184430792be8ebf0fa4214475d8086159c0b9473fa6821d92120c2410e7e2b8c2ed8ae48e7f172c2e98aea8e7b03bc9d8470f8082098a379d35302511b5e9bb871e8d274e4446f463988da11ac007863b089516ce1d082528b531e7c2cb459f80be11b2298c8310fcd0f763e881b307f90db612282430571099e03493cc848329bc53b8a70837b210c93f40ed8c52049c28d40b984064f2a02bc039008a010c29183dd00ae02e47338399008a00e40218e6702721ce42a28025002206f4744849b0b3614bc48d887f01d906f6022803904cd03b693081c10c7102e602b83dd0e72148c2a280250476197412080b90742118c076836506da06f41788941112e227c44e88ab122221f44b6852f24c21d943b181b9038220b43dc87e5130a25f447a88cd19a616a21b6c3a10e72151401c8025002249cc2d0889703822444297859b0936157c2548ed8837b009412083dd0cba148c2a280b908c60e8411d873908860db44a08979112e227c44e891110fa25b4297852d24c21d943b1860702ee06f40dc81c1105a1ee43c187e51306261449088f50af216a404c885700a208021b6c0ed004a09041ee865d0a46151405c84630742015c01f803900860044172836d0a6221f4930875f05c20fa42af93268a63197444f870f0a4a3b22076c02504820f7429180b900720044076830b0a620db6185836c8a63157c77a40ed804a19742a283a104761ce401c894112f2225c44f889d026621f44b692610ec6070407683cb06d50f9602a826881db157c75d40b984820f7432e80570e72148c2a28039008a010c012801101da189405c82fd1cd503b612083dd0cba015c39c85230a8a00e40218025002203b41cb80b984aa225c488852f0b36126c739859d0171090602180390272148c73c80390086157c2588e76827b48842de81a9085903b6172830705e239bc2928e6880af0f742918039008604f402b81391ce6129c05cc55f1ced015e29183dd027a1ce42a28039008a010c012800f00ae399c739823b0cba02640768897072e02e2076c6430d82110c4888895109a14b42b9845b0a6102e69398e7880af148c1ee813d0072011405c83dd0a46015c1c687390a8a009432e824124e603b4971424187ba19742918057071a090439c85450b6625044bc80ed912e2274099896d247a0daa02bc6930b3e19741d080450072015c1f286430d821ce42a28049004a110c48d8971112614b43b1879f01da19c422d8d0b04a60a1435d8ef881db003c321857308e204f401c8ecd094e03b2349c59f008a00e402b83e5114225042d9c2fd00723ad22cfc045007204f405c43e584763a4202bc13d0072011402b823b0173099c74440578cb21b0439c844300ae02e444a405780ae009432c896f0c9200e40228013112e05e473f8e830eba3a12133c4a70c7105e618589408173009409e86430e72151401c8045001e110c488852d0ae611c405c884d08b63a1c76683a10b3e03b62af8ed08173026474483a10172168202bc0250cb225bc36087390a8a110c11f82f901da015c44a40ed85f208fc44b894101d9015e04b823f11564bbc02b82c6827b00e4022813d1d2203b602280390d25015e2218911109a14bc296817901da099c22d9299119e015a09ec13d06ca00940218045007215142d986d30d821ce4221823b0cba1cf438781390276225c44e8cd91cf239a4455889512da0c2c4c6897725de1d943b186f30f7620b43c0894d119e0f9209ec03900861b5c39e813d027239b239ec5450cba003c0128043008a00e42d987390da61c3c44e896d0ec61d94416823b0d82110c44b88951222190c297852d0c0e15cc3dc84710e7a12c439f875f8abe3a8a39fc7850476025c4bb884d0de605e4076826708b62164406473d9d4a3b4c04b845b10991c3e93982550e1b0bc475246d7808a00e47488693896218e62af8e8c8c4b18941c5838d1ccd189673683a11d0516ce1cb83991ccd0f7601c8045008639ec7498efd07ba225c1ca927287bb00e401280431cf604e40228e930a46151477e865b08c63b2c3128edf0026004445589110c720e2475e83dd0936166c29787330b650f7632486d306f63a9c1ee80728c7300e401280431cf604e40228e930a46151477e86390b41189601c8523094e189231cc1c10c4b157c77b45b386f60f741f480731d4d118e18384628b43496c939459f8a961ce409c81c10b3a49842978591922221da298c4711ce1149e67585288a4b0fa417045238092111a243c7c50b71118e1cd81bf24b60952222c2df0c8609fa1b6c3a10476152c39c81390382498443b887b1222227429789410b3616741788edd1d4a0636369849a8137194c6ef804ba62e0942024c03f00720114021802500260044007851f0c76194431e8665088a198400680490a96))))) (q (q (q (ReplayFast.packedGroup 6 0xae4a49945b244a09b4a3d83d328e9524e4098821292319943da548f86ba51b65ac83cf28d9035e0ea80d6a91b003ca42523fa47e09a2a41c827104a005c9799483284951f6a46871528f9523685087172125522e31087f6a913157c9d75487899a01a42375485814a075406f548387de3d1aa40d0a128de3a42a3fc361140951f63899090a80b0044a02547b869e2a32a3cc3c7152123de47b87a5214951de2a99418a8eb0d3c5eb5455846e18f431d825f28a951ce1f780af1e8d51c61f782e0a8df11e483e546d86ba29e2a35c3d328bd51a6413882506f20ddc1f59467828e086aa32c6df17d9518e053833aa8c3114c2bc545f86c22722a2ec34f06ba2d5aa2dc0c307b22a3aa2cc36113fd5116a229457842a04a2a2ac13101ee1c22984d30900fd514e2f887f6a8a31c1c28c544f86c2284aa25c7a523d951067c481091dcd50ee31f863d104e206c2158433034e077c74e80c905be4fa41ff53d3869e0d844fe502f890a47425e1cbc328765104181944b20ee0d5c81786b1286d40be18182ed207618f418080a705be0cdc817828f27a5512e40988210cce198c3da8357286d51065e1943b2896510421d9077289a2dac3589422a89b0f345f4544984da0ee2a20c43b1026206c83b865f0ff21b7ca2086b12891512e409881b1042199c33187f90f6a512ca11d4231839512e33388211026198c3da86df289330841e88bec96130574584544789924922a22c63d0c76209c9fa81291d3a03d4384544380be4c1aa20c35d16dd50fe1b0835d13cd50f636f8b6ea8772f0c47b542581ea0ceaa0dc93d12c61c625e1c63d0d22506c389942506060bb45e18667060240ec05382a905be0cdc15c93d29787506ca1282ed06061c4c348863d102620843da8669060241ec81d80a70f4a0aa416f8bc328730cdc15c5437a8620f441e78aeca863030ca17c3d9158550b63738c80a84b1994a12542997d20f3c5505427869a2f52a12c71310261a4441087b5183a1c4ca11c3d117d1507e1ab8bc2a83719a421d9078a8230cdc3844bdb97b62fee208840317f5502e07a82330261502605380da96030d3c5805405802e02329fac203041e04a29f4c14706f12f6e5f6840917b54f4e40d8813276219943fc53cd824600cc06d53cb846607b29d8cb6b27231b9c5e2538f80be11ba180d38f06060c04796538f9e3e0c1483c5355899a4d529b8c63d0c764dc212dc04104b54e2e07a9387846604a29bbc1090e2628429b8c33704fe005c16f5365866e0b72110c83304411cfe2a5873e8b4300bc2d04969903625a20e3c227038d38a632a8e28813700bc04d494d8a922532720c2951c814d06329943098a70e2ca054463805e118a4b7c65912dd17262e48c52900313c44004d35872a34d2260c0650981319e6358c669b7308946dc4993a6ca264a753c14b1d4d39ae1178e6a9c93172c7244d958cae36526f7c02f1bdd380e0188e029c77152471d41bd886a06f20bcc23b02f14cfe07793d2900f06844034677845a19da995c4eb27151b8611793f4868f0d1c37052bd85f24af2139c18104e531863cd8c609a7f00ac69f5327853250b28c4c40b231126c611a89b0928308ec4a042b5806e0ad2953c0f7254d48be307922ea5df080c107812ea5cb10ac971c433034e0ffa967c03f271d38fe2a58e3ea57f0a6c1548e8ea57b025c36282c6a50716ac24d52819e8e0b6a93fc03502e549e633e867f105149be15b8663057d498e05380a3067d496e30e87e309890ad615a92bca48b06a42de523d80720232896c39507323a4a7fec82110361d4c9964ecf9ffa11ec23a8ece9ffb46c423b8eec9fd3019c2364fcf841a08140f74f6b8d0a11ba7a4c0630435296627a84f909ee2962139c2730771320e15382ad19053cee11980f304353c2609b8e2c9e0319cc1344ef19de20e241d0916e9de340641c58fe29dbb3b741c5838920053b767ef83a122c13b46768917907423f9a768c38b071240a2766c2b5270d3b2e1c3828b050e338a753c21304223a8e9a5837a9d3b184c07b821a98c315546304e878806101c5904e838da602cc2f7849a9ce3404c84783a123cd39b637f864e9cd70d440748507118a4b3a734c0a705c1395e409881b0fed1c8630787208b4f08dc288812e8443173c3dc88b70b4e26140fc82209c93066411281ca9c8b0f1c1e28ae89c7f00c41d0873e86d71cec1b54e3b82724dc2718c9110a5938b6018925b04a5385e01992629c1f15842fd409b8616026a705c3e9076d380e1ca82529be720dc63a4d9b89ca2eaa476c8ed113d25361cf8d9a8ec715944a6467983ca19e234dc69b0ec534e61cc8d389bd7152c3b14ddf8f6a030a6e7cbbd09d22eb26cdc1c30fbe1cfa6cac2a504a535769b4825290f3218443c4d598cd24d4a6abc0a705bd354643288ee9a2f195c14f8dce99ff08fc3298d16901b33fc6a8855f101935466ac8d57096235426abcd5719fd356667f8d5d1aaf159c4064d53865650426a4c14302dd342e017865705fa0a7c1284cff99fe342c2b1894c9a8f12f44dc4d438ce6013414c82689a7f195c93c4d2d8cae0942685cd470952357267fcd0b19fd344617284329a17159c4a64d0980ba0242682cd95267e37a2681d3770e3933fe6a884a71a8d33ae3a48cd382860dea651c66714ef00dc91b4a6f8c1e184c95c481d929a) (ReplayFast.packedGroup 6 0x3192402c80517fa13cc5024ac5884a1ff246ecd8d113521b60be81a311ba2ed4562886d293d2b1617382ff0496527c3838517293e1c1ca5294ab15892ed61ab88dc958b43f4500c337140123760d18ac511ba28441a6886d17a9237656281a310da4f4a1f2c67b07c921b6019863f10362084436808d280a006402c826f04e623747a381a706f20fea562c1a302fa092c5628a11069a2f5416082b70d6209b460e8bef07962a82562d3d3034605f412582c1056e1ac41368bf128b1280633082ba900b14142758a0683f30d8450041cd829620120d1c1a31c1605f440d81f905fe3d6c17e9365297a4dc419c870728e63ce492482871efe0d5c5d68485177216fca5e8707297217240e685e501cd172609494910259073ea5e945d16d507365d68827104a373c7c49355024e3dcc10d8453176a06145cc41a383f20d4c70581cd046e07e4a5e870702fa0b9c17f82fb0c7a206c2e4922d175a4aac0d18afd158a048c5d281cf28e618842df902f17712b165629454834703d406480cf03462e62916c35703f140be2e8902e839f18ec1329371290e073c33090ed08f2441a2e4c237297a03d4383863d104e206c41290e71cd20d5c5d692ab230612145dc81b30b7e17041fd821b0bca15f45cd41cd83f20d4c0e641cf9d4a4dc474d41cd82fa07e4a5e81cf06ae1c1c17d80b7175a2ef457e8231107e1764271861d127222140e683951721073e70581f9297a03d4383817d05ce0bfc17d863d103608cc06480cf03464aac91681cf03aa07ac2df835705362eb45de84e30b9148b6067823301ea18fc31e881b104a439c73489b3034e0fec0a3922d00b65252312c24b0c4a39ec1c48ebca71b4e3472441f982fa0a6c0fc4ac580662b1406f41cf81ea18ec41388250466032406781d5084a086c0d181ce83f351b45b541cfa9663d1a0e6c1cd03f2073aa00c03104a1068e4138825246226cc10d8f47034609dc011536585f60bfc17e8f689c175274a1f8b6b06b62842687c46f01fa0cea5e1d4bb00d21c1c7b548f78c7a18ec410805d066e4d94705828282fb508ca008d0f178623dc0be9469010e1984a4d54a78ae6165aa4dc2eb0c7a18ec409882105720cdc9b2870905060fa407b83b724d20814097850d290719944a25469a846343c5e1940111ee05f4175949f066e198415c417d902620843338663006e0abc3da9225296e51cc0be42d58b32165c2a8858681db03b4046417d8c7e20844b283b905aa05f41da504986ae533ca534d0f8cc25004824812311ee021c5e194231a1e18f431d881310420ae4a3e94ad28d219943da94b6a8d30ae4383826d066e11bca5a94c908ea511664283c515b141265e1886d2801343e019863d0c76199c33182af2092021c091811b024251143848d0f03aa0294214943b83561df2687c63b104e209410d8d0f030a48c423880a909ad343e31e8d570c7e206c409943b28d2343aa22c11b024200cc091882110261ed4413882528e6509410d80a70306204c2cb85950c56514c0f58432a0930abca4f8033298600cca04833a91ef5004a118bc311ee2084a4e94bd01ea511433182eb26e253141479049024e520c04880111e8e0fa41da949386ae2e62824d4c5051e5274a5e80f5025e0d5c8245445902620849478c670cca1ed45fa87a5283d41264b28b9891ef19845e1942328024d7c019863d293a52f4091812128fa23dca1294731cd20b545cc82a985520a3c81a48f7a6e21994a5a881310421ed4a0f88f70f4a4122a00d42329265114330926f1026208416086670f6a5004a5b5445a9a65274a228237293652f2a69c12d293a527c93783370cd20baaa68d4cf018631241e58ac2a99f533c1e983c11599533e64783bf15d953364fb89f3299713bc4fa5493a926198433482c0a96f0d5ca50834507a2310aa4fc357293d52ce0328280a9271984a494b9997320ef45c854af854e0a3c73e54939786508c9af949d297a524ca5c863d007e25eca5781252966532aa57d49d297a03d4383947d026252dc4b2541f86a6507a175d4af05d5532ea39942505aa39a283fc0551e0141862af84489f5341fc7d4838d20c1532681e82ed20f903b641388250e0e51cc07692f2a94b0d5ca5240d7814a035aa63c0a901b54e461aa8a5e90db501401980d7280a209c4128033125a21b22e4ca87178a4e445de8bb904561722a62d037060a3c62a4ec3572939530e07c80daa983424c1828f24a97b0d5ca5e54b986ae52e2a5fc1b307fd52d6a5a90a0a97b0d4c1a28b7ca97701a413f54b7a96e52cca5cc353174952de31e9455295a0d4c6e7cdcf174952ce31d9371290e5206a59948105da411423c903c85d7411c1758f2ca96b0bb4822504985da4122a31c0f928c552ce74894b185da39faa57c30505da3c6a749c6251d2552b68499041060a0cdc6ab8f24a083424c1769040a9570d542708a42a8a7206c4099452a8e7083ca39833aa953019c2c08470900b0fac1bd42d5900a085416a4805904e2094410821b100a0eeaa53c355145952961aa8a3a9a1f0ffc68754a3868a3102a50c3451851527e1aa8345143552761aa835313ed526e3838512a92b03d438382330a2604c2a48c2370a25508ea4a944d2846204c41086b12921526633082c0a89b51345b554978456187a0bec17d06f52fc61e883bd17e152563348661291e)) (q (ReplayFast.packedGroup 6 0x360c9a781188eb743f417390928233153c07686fd02321d6ca0dc9b50f0d2ab61a284e315591f9e27184f515a51d6e08c80ed0eb61f9a92dc00f002e2dfe11980de8fcf04642a780ed136a1f9a4adc4e324b51f9e07686fd08330f645bf41198a9e03b437e84df0e460464a1184191062204c410841504621b9c2eb861d1272256ca0d87e6a8470d1455844198a9e0d1408c80ed09be153c37e8418823303b4391854f0dfa4dc408c8345079e309a08cc8311026208437384150232506e3aa87b4a6e30f649e9478786a60d1453d4419956a175c41886171272256c20c8aa68317114c3c3818a96ff0d4c1a28b7e93130d4c1a28b76923b165c299c5330b31153e6c180ed0a9e14444da80ed1b06153c28893091239153e076854f136a153c98480ed123b1bf45eb875b8d5a1caa2a7d3091b0603b437d86fd0dd6137c391937113122a3454b8aa3153e2a5407788330462175c30e925b151e24ec2288453123a2a6c2c583bd15322a443ad854f0a3e50624c4c63b102620849e987b50cce1dcc96182b90582164c02e811f024e26240c28282a7a70f3c061537181da1bf48d683d526ab0f3c5ac4bd796da0d245eb4bcf979e2d7a9a7c5110e554c261ec83d1151d4b2e09c8e2ca587521c9c782baa55f154c2c3527d8cc21caa5e7c349179d2f4e5b4834917a546b653c8349151914ce29994189eb74f849a741198bae08ac08c4d839eb603b437e8d83235a0d141e78a16a45b0b9c7524f5b9b0603b437e91ad079e27fa6c1c3551b050bae7ad82ea9b0703b437e906b079e360a915c77528a546b64e490a3868a272a6c1c0ed0dfa360a4fec6fb13f941ae1a68a8c9ad30fa416e4c698df614524fec5150e55106641b84190dce1d642eb87e68a6314c46348353069227f2634c53113ce0d144f4453186b60d546b44119823214c2312c8f708ae11e43124be1a8c63d1a59fcbe1167e2c8a5f0c15902b631a259fc15d167d2c265f08b0916052f860ac815b17c13b4613682b88c374abc30d48f79da223dc83590a2a0cb3bc484a8fad071a4192749c04f274e35466a8807e8c4b1894749506b871a0e84835418b831613128d5c35513b13ec60d5946707f5323e1ec83c5191d2626320863f104e2094410858702921df44c485409f5308cc74e4ee5a93e4f4a604c4fb17a62ffc38384eb18113b7676e82ab053e3a2a76ed091053a3b925f7c83b0c3d2f5641d861691ef3b447d844579dba3ea20e7d49f27a6115a0d1c1cf297a51741a48bd482fb2a341a78aa081db03b4320817d2846068c8d586611eb60cdc12582b881db198431d8bef0c8203b40d191ab0e0e4e3c47b817d28460b9c17f824b024650e488390ed21fa1c5c23a8ad8a35723dca118ab386ae0d1455950c5a45601f266bc67119ad321602793091b9523de8d5864102fa508c17382ff049603b40d1863b11ee3214409864101da05f4a1182e705fe0bec12581a30c7a18ec4138709294603dca4c82370a1a18ac044812f1aae3ce493e90e691ef190407691ab02fa508c17382ff0496068c31d88f7190b1c1ca4c938f0cc20ae419b826d1eb6441c876812321fa11d41e28c8491ef1854409864101da05f4a1182fd05fe0bec12581a30c762084a4c8087235a0ae414190c51ed23d6c47b8185290543160918121218946b635894b6a3570d5ca1150fb87e6086a875c83b2836187a862c11b0112021c320863d0c76209c41288210e120a0c79c877d24620edc861c14b04353ce607b8f38a0ff4184315502f879e0f145ec4f39814a02a474e94a909ad374e77c8edb095239825f7c641034605f41259498942319ec2324a018abe491c2a99021027247ba436c55f236509a60158d3f08f2013c94540ed82fa068c43680ed0e0e527c383826908af509c50840ed82fa068c436824b0c7a18ec384845705fe3d6c17e9365066e198479c863d0c761c2419482850ca2319c15d938f1ee641fc91c894f1ba63e2401c80ec92c306141dc44578cc2145c22b47199ca23d0423c8f4488af05f40d1886d0e3209a45088c01181613b4125896108ae0ae2402c5530891115e31d938f0c7a1c2419482850ca20cdc1368bef140237bc44b8899115648e442892bd08ae20148754a01902620847c386650f6a3e2c3d28c1c92c3068c0be824b05811c661348a111802302c27682850a2e1c62402c3c70ce21a7238cc6510c7647a47c494411a164e3c44c91ad10a219c434e86652895115e31e863b0e124e3c19491ab257a43ec19b83e5218509a61ab866108ae1c4c31d8a0127a61c1c9c7880528fe2fc419482850ca2258438c8def112e48e428b90c304d246aa38cc71327a61c1c402871892c31c4c9e98707100a0ca41428337205d1c6628b8f8688af28049e98707100a51fc03582850ca21bac22b86910d620acca2788350e322584479847f218a48e444b946b049d43169e98707100a51fc5f8832904d2145c8624457940201ac33284569dcf4b0c44b48d78032023222bd3d30e0e2014a3f88130dd620843da944f106a1a5c38c848108ab235c4b3426988ae11541344a0184963b9c7ad8a01293d3b9e33093d30e0e2014a3f8329050a092c32882bb066e3b9c389902f8a2e3e1c87d8def25964af2773c70704960aec1378f6b0a2e363677391e908f246b25f8c361140d2ee67cd8e6308f23dca5daca2d09da) (q (ReplayFast.packedGroup 6 0xbfc17e8f1493431bf40fc89a713420d5c57649a1934e03b437e8a6703f226841aa835313b22a1c4d183c71599269e07686fd14ce07e41ec89a12722507c4d18c8e8a6b14d42c349a589c6326a4d1c26d057e0ae4044923693430d5c0fc499785da40ea442c2ff05ce3f220fccc31179a2f2c35986f90dee03b440988211406163c0fc8885135107e60768c31179a2f2c50186b30df21bec37b81f910261bac41087b50b161dac3b889a7132e26944d089a3135a08ac41887e2940703b46188bcd17961acc5018bcf269e2a7c2c986f90df61bdc5eb4a0381da2f345e586f90df61bdc30a859317a630245018a9098131bdc37d86f90c2a164c5ebd02f17a720841399269030a3dac5e8caaf0b0d2f3e0fc8bd7079e367a5e5cc3103f22f2c5e7858f17a52f3e5e58c3f179a07e40768bd30a224cc461c4bcb83f22f2c8d68bcd0df630c40fc86eb04562f3c2c58bd107aa2d5c5b0883f0fc5268e4d1864e979707e48d68615179a1be437b81f901da208460483c5179530260c08aaf0b2630244b049a7934e4cb24d0c9a1265930fe0fc8530979b2f34a1447e389d2114c3f1861e987719f435c47e38fc64ff261cd35302592f465b2834917a12f2e5e5834916b530de1228243056d30ce32286490e1122365ef848517c907260e4888d25f130c69b8930915453056271933e98234aec070803702592c16a01840f08062c120c0c3b7076a060413f4c0d842a04c2604d4bb28312fc610a812e935b26b43274bd7a0d627225e6c1f928f607e41e78928963300ec0b74b15848a09241da4b138d9a355a55bc81b10261fe254cc34f1799299e33e86b4935700ac9458d3e92530d3c5e449038e0639b20fcc1f90dfa50a229bd34d032107e60fc892901da07e45eb888312064c2438087050e0e206c6018c0d1356299c6108c2b153216242f9846b1822114c8da85cf182a14dc9224a9998422c3c20b93c30bc230542f2929f232e06cc2174a67a5da514a505caa527862a720fcc1f912cb2a7c1e78be68eb72a7c23fc3d9183107e60fc83291626302453380ed0eb611fc4b28a03877a2a3a4b2c23117de24ec47987010e0a1c1c4098821132e280c4b2806b152e2a4454d826d27020ed43488a9892cb2a4407a826d056e259455b4a0396322a4223fc75b03f20ca45898c0914ce03b41158bef127623cc44192f1205e03d43808707102620841368b19284a25941da874906e21ed47348691025201ac23f83cf17c6114c5ef475b83f20ca45898c0914ce1bf438087050e0e03b4410823117de24ec4798a030eb60f1c551475b8d6a265c5488b150eb62a5c551806b15361a5c9c04a03961203b438387050e0207e4441864f0dfa1ad453388210b2e1d6e1368b15030a4e3c1dd8aaf283107e6a2f870706c22c4c1948c0904622fbc410870514ce1bf428d80ed0e021d6c49b88cd1202280c1e281f894072fc41368b19076a14842358a0b06ca1d241b882c308a64cac8d78a0328b207f41c983e297af513c1ec945e963309b44b04b1581ea09b415d92df246e04a400882051e8e0dc41dd4b1396262a523adc3610eb52c4e1e78bdc96130f6469b4ab7a5be04a2557c2490ea2193a556c26d12c9265e4cb864e935726ac32749a5934a193a4d4c9a90c9d2a663a487b494cf1bf44cad48f289925ce01980909253163c481c0ed088d22163b587b48a6b14d42cc4883848e0914a12480396122a3c54c815f14c91d6e4ca864e8b4b0a9c95f418b831641022a7c8131036522a25fc83127710466081821a81db03b437d86fd1036204c25f854f0232169491587750ff21fdc20085c30bd617dca118aad068a299c557883f046203149c645a581da360c2a784bf0dfa1694288941a8b4b03b437e854f097e1e1c357927d023303b42a784bf02321bf41a28ab68a9f12fc08c80ed0df61bf440d8813154a2a3454b854f24561dd454f87e70fee170c2f585f7153a299499f8485044a240c4808929126e200c4b9454f897e03b46c18119154a1bf4a1c91ac897f2f5c1a28bd701da360c2a7875b0d5e1cac28884df0df61bf440d88130dd62214a1f87750ff21fdc20085c30bd617dc1148b13186e30ec58a8485018a06640e588831202249c25f85a508a2114c28f8c390b1650649124b13907e0f64a138b19187e031463a488597ae03b46c1854f0eb61abc395851109be1bf440d8813186608a441f943f0eea1fe43fb84010b8617ac2fb861d18622c4c49c80c5110a3922a1fcd8301da153c3ad94398d5e1cac288927c97af03b46c1854f0eb61abc395851109be1bec37e881b10262f5ca1c87750ff21fdc2e185eb0bee512c2008229287e304c585933f0332240c5f3888502b20722a1fc229107e0f6430e9427126e50fc60a544ba84e0f6460654398d5e49f2a13c8131042509a87ec0ab05bd2f5e1e78bc88eb743f41a280ed1b061d6c07686fd28721ab45eb543981da153c37e8813104250e43ba87b517ad50fe480933e97af0f645eb54398a9e49f64098821284e166287ec0ed0dfa43f493e86ad083149f62a78813104249f4a13c76f0f6949f607686fd083243f637e83d516ad1d6e288927c8a9f04642a7834501da1bf41e78c2c8a9f0f3c5f6418b85fe1d6a0bdc0ef02f6062a08cd0fd01da360c08c85110a9e1bf4a0d50fd81da153c37e90fd0d5a1abc20c50fd81da) (ReplayFast.packedGroup 6 0x434633086b89e7f00e48304f1f82460c9a6cdc3531b350bde17b8f1e9e371b2c24a430da142441c7cd42f7861a0bdc1848f1a9e3f434478f82f31e7d434618590d0a8d32e9427d8ba2a8cf005400d8090a8bb017c7b54c358cfa1c225bbcb7706ba0d2461a543b89ee2ef2929c23724a532de27b84f509c232da6e7c05d28752cf659e945c9a0713ec6814d9b9b9e13ec6cd4ecf9d9e47748d384791dc1518e391812ca8bb2cc42728b38a8a708dc28692c09a0720ec6818bd4a89b03d409450cba8a65134152828b2195515e343827ca8ab0d241ae8c408c3320ec30c4ba7974e0f64540543f950e0d3c53d54118d0e50429d6c65708f2013c8614b6d94f20f645b6538997ee0bcc91150d185f20c3481d4e7f9d6a0a9482d4e519ca20be41858e7e9d373a6c86890a105163be274dd3891d220a3474d5389854a50fa38ed3ad27121c72a29ce971d1a0a347794f379e560a2c79b4e4f9c9e0a347304f199e560a6478c544da1360a648195289a5120932a25d087053240c2a1fd0370532428274ac2a11d293a6632e91549d1f195c8ff4e7da06a3a6474782971cf93a6615182891d3140d61568295054240d2a1dc68704fd500e1459402a8731cec3b24eb39d660a8c74054278e721d9274fceb51d020bcc74f50dba2820bcc86d48898bb208944445423977a0d3c5bd446988d2165aa0fcc0d020e04c474e806296ef2ddc1a78ba4937f2e942728ba0937b270c4de84fb137d270e27a84f71385507637f92a12081506e2f8862a9ca339441798e4ca20f0bc4883470d9cc61c347485403809a430a945c3371a6d430e015928b04a51d4612490c2829f1d440a753fd8cb6094a9dec22527794fe6a6082ff1f120bf4a6053d3a0a60c2c7a853d1a1be4f4286ed05921ba0bcc8a8520185d607e286bd04f05e6435a86fd20121be0bbc82d50d5a1aa0be4890520385ea480c86f53d1a1aa4484179904c918f08944634693907a1a4c9da4b3d89ee138459e4b09961251e455152af8b322ca6957859694d729ac59453bd90764ef29e1cf6921ce0bc483c4a6b87b229aa00fc015003e037a9dec4fb0dc64ef2906c6970e3d39169068caa991b391464683d915951c7641e871c8c33340c30c48879242221a4ccc3d9078e26629d9c231107e4eca94ed29d12554ee69c493ac94e308c4114822314e12ca659483c514e932367228c8c984b0d3461253918abe358293ec827104a1b34171927d0156086a93ac5eb0fed0f8e1b283e297e3497ca0c456380aa09aa12cc259267e2fc42b1520f8916483a416c82d24e9106e26f872a8393106c0e4538da3da18848fe5381873640629a7c0a70641430e8618022a693209c41290a326920a0a0a1c14316312fc61ec834d17e1158e9e98562829f053c2a0534d8bce1fda99fd33f079e0f444ed533f81860f644e64a1180aa2842999c03301194cae2f983aea6134c24208841713b94c264f2840f14614bb6101862a97a72f4c50b4fb186c24f425e9c34f1459158e1a68ab48a6b003c9fc42c583e6158c0f642598a6a096497f82c515bb022483047e78fce2b5c2708adc84b314d491286fb0dee1be49958535244a1bec37b86f917a60b14093811f244a268412c93091f6249c4413882504360fbc976532b936a2f4e5e9859694d70f1c5354fb1864e032c090811b1f614c260918322a187209c412814721854be616880b4a5db209c412907f24fa4cca961c1af28754afe11b80f70a1a04ba93ec0af20fd49c60c28596a45b09240a5877c9f630c847d882470ef93ec6413881b104a0c847d8907ea4571a14239518da31a1c4c8c551ad8dbe1e22820c0f709ad14d68208534a147019461c4b4b8bb2171c5a5507f8d9a0b8a772c66114cd362e11980d30251313e342846a95db0814a2b453581860f3c6c58aec858b26844098535046e0b14a0e907e858b313c29a850d13420b14772863d0d9a4d4c1914d8b869e2ad2162c2c5134114d66c5853526a20b02820c3d907a22b0c1a78aa69d0f18f49a94d8b9342428c29ac5990b2e313c4d08821025a14d419186cd1dca03dc2668129040a4aba64ac2d1085914d64d08f47025a165c62782590a2604b441080f7099a04a4102853512052cbe201840f08222cba606c2051819313e4d08d8b26a24102595ce87192a2cac20d8c4ea083032c068872b0a22165c8d6922b05760914820522b8b2e090c820c183208146b639586f90df64b0c851c25926a541ae191832708420b8a7d0c3d907a22aea6c5c12d0a223e84094820513421c8c37c86fb20823dac961800f1b1541062cc859710424aba7d0c5990b2e1be437d8821042a018c9574f47848e090c1914ee58e123b9434382ba9dcb209c40d8825102649e4533863d0e112cb65968b23080e3142596c40f08062cb261cc827103620944098c389d4b1b2c24c4e6d81ee144a724c0a50146086a6dcc827104a26a487e927080c7018c2374d83a45a3a4269bc6cd05bd323ea4082e705fe441c87684791d4931d609480f5034530fe057821a98734c441414c0983a2037a5ebc64d0a8126860fc937113422f5c0fc834517e30f445534bd7868a2ad2083c203020d2f3e2f892fe979b08145f84bcb86aa428a50ec34506aa28720e4c7b90ba606640e44a038796308a4d6cfa105da3eca30dc5db0c3636e24d4c6cd05b9269e3858ee49347)))) (q (q (ReplayFast.packedGroup 6 0x82c6ff82198c1e184c24a84970c7a4992105c20b1c7219746938219053a36ea10cc0990882341401795110476094444b884d026e2032105c06b1a4e0864306820b0c2604a443d8dff0946145470a4d058c22184c026804f1a09357632e8d5d284d544671a82ff1b7504de09c81372a21207640e829f1b75544e39d87392a2337443c08e20904b209440a8728aa1f04e42a587390a5d48fe91f82c6aa1b195c1528d3f262e50d2773cee704a12bf65438afd02b22e42a7fd479020253823b9c1a9046a17a40f8476b8ee61dac3274c6f844a31ba960c68108d506c60d892c0a7d700cca7f445d88ba4faaa85c65f0d69542600a86410895541e284864f091e16fa22ec56508b953f60d987d107f54fee34093e4a7d74f7c22e44678e06119c26d53438c7e111a960c1ad0045349611992c099f3083c2e047c983664fea284c7c90f9a193a22ecd250a1211749a18cf90a1234942568e2e9a4b349425584ad26a234ba692ccf926a234942578e32a6874d4c69552f781ee136a702c043089937b6058849a8f2703dc97b467f8cfe1e4c327450999f214226edc03925b91426284845d095612bc225803f1a49370e01f80a901b136fea828d768a131174a7e8cf91c6614246e18dbf123622842259293008a356ca828d809b8715142a6844d0086356a6dfc45d29fa540c7138553089a00fc2568d2e99f311744744ca5820a023234dc3991c51142622593532732111c66a805719d11176a7e863b0cc219a422e85091c7a360423a847b1be233f49f3803900be389c07385450ace540c6ad8091123600c41d082851c09142628486610c7e1a6c712804909564184717469b8aa61124073801319f214fc23b857b1bd9142623d84750c763294284869b0aa612bc6914ce98aa633ba34dc44901ce003c67493f119dd142633486510092112434d8508994b19a4328803f275e1424652869ba0c21a6a652d3af0aa600fc83084ab1c3d1a6e2a287392a06246c48888a112d612ac34d890d8ace353a34dc0310d35142683084ab1aed1176a7e85090cc2117465284df0e561c444864ca588ba198426f8dc30e561c5c486c6090c0a32946558589275d1176334845d1b0212bc686445d8c7e24346df84490026010c01c80491a0e335469183a10a7e365444b884f08ba15ec68d4dbf9a5e12ac2af8d24921b24342578dc2921f134c03145098cc214246958661095e38f2284c6690cc235f471e863d29fa14240db84ab094238bc70093eb03ce07ac7128d551bb61f7471f4509807e19a43308d7d1c7a53f430586051b7e1c5417f950701b20414284890f114225046aa84ab268638baa83c0a909423802486c60b0c0a1c5c685810d121936961518da4828707940a15505874236521b5c137074a0daaa81c6070c121ce4294469b87421a6c49a45918b224982a80c1211d394d0e0f39342a9ff02a401154fd9c8e12bc2558d33291238daa7dc0a30152493a22ec60b0c121172701c2a31c0553e62c5935ca9ef181c30481390a552436284890d113553d6477884f1142253c69f86e31b9553ce0228669246d53c641d861ca7c31f7432c86e8917b03bc45e539fa73e18ec9f054ef8ed21dbc48154ed886e1e4441454bb86aa52ea0c6c0b3031953ae28780f524a2538603494e0a9d31ab4353864ea9cf1e3c3da54e590961bec315820709b55036009940ca417482c14154e3a48e07baa70c68d08dd537e1f888c8a9931bf492894c906795376321863d0d75536e9a58376a6d719749b554d9802e03e41409250a9af0c6c06e54d5a29a44cc2548f548e9b1e4c414874d0b0d534e1d08e2ca99f03e419f54c981f20b823a2c68305011d0e3a28743105153162238661268d530e333877aa9831f1c1ff54bb845a4b42a5bc847250d52d64258511250d4b563c6878b0c9d4b16282883d11ca4b1496a53838a161bec425872e86974e0c1a5545990765162a36c8410fed516611785070c3d2df6421872c810b160c033847081070214000808293d327a45be834d13ed4d6ea3682a3052e40b2344c68910514b4e93c86b49f6352b435e4bd39f622f4a4f4c361069e27a2627c26706821c1c627520da6b6008c99e805d06812ed65da920d144613ac512520d8a0a13cc62b4bb5976a317a21ec22d087920d641a920c917b1bd496988bd06650586018825324b205829edd45917d1044611693db022152b615b86830d6952aea528a0506c23002a51ca5f06aa3072a4fd49f17ba1044602549f881a1054631549b8c8a018aa4cc043089152563678494a92317dc3ff548f9036203c394548b9036203c9448728a90f485488d54838d5a1a9c95648bd921222f2944c6a90d5e4ab20b4c8470e5d058e08482fd251201f2001c1690006058aa40c6810d7151fe14e8deea8f7013c3898653055619c423c8dd483fb07f42614af195e20d3c57e4da98cfa36a2a2ac1c1038a3f32827d05920a611d48275423a8aa508a71fc65d1c7d39060148e4092df00b44b744c1828e13025fbc2eb17ed50463669410a8372114a0d4d95805636526f7c65b1bdd25863cd8960a8f31a34a5d4905884a2412037c54500dd0c4e2828312a8db42c4144905897871a1c5e1546b80662f327b5c4cd1ed54f0e11b862a8a6f08ac29b538982461caa911c0130032024217bc2f727852fde5fb938924460bc47ac51078cfa) (q (ReplayFast.packedGroup 6 0x186e418861a8ac719ec2b1533590321fe298bc2a926b53cde2c984890b0d3c6678c82a51e6d4be684f838922ed4af67cc8ef70212453a93fc6fb09a948260809208a42b18ec32286a70f01480e9d7949903dd186627d86df0c3146361aa89f49b27212c28a4b2fa9fe0cfa3b1c763165e364a8c4d095071e463a8bac2670efe167a8b9ca5928d145c67fb9079074246728b6c42d064d45ae2109344a2cf143c3954ba1835e4be2277c4ef1741458e211842107de503c2fe47898bb608943c4515f90821ed43b88592a2bb1b441f882e285530a6c154515b964a126287dc5d70baa2eca870c661290141a602f937c92b72e441a78b7081df03bc37a895a8233392408c506793d60d345b8506393fe0d6c5ac4e35a0c638d27efc35d1fbd38d671a8a2ca0c70d741b089ea9fcf27e41a98a129fcb0eb487d4a73967e29cc0af8ac29fc33f845434fe38cea08cc10d812f019248c271cc77f1d4a38e2278cbad09e22ef271cd24906792b3656683c51c713f861ad89d89fbf271c1b08a86892703ec2494ebb8ed21dbc3274eb998f213f45164eb7846e04ba71cc3bd158530be1df8c2e9c6b0d6c5c84e21a9460d5ca274dff882e1d8a6ecd21523192b3662483cf1599374636883fa9b7716bc1fd400785da001a163cd17262e342a003c32b0d8a3c0400382c694370d741a4835b1435279e421872e93931bf412c4907a69e0c9a249c493249d1e0e07a83408a47148c224469981ee1bec287924e86971a6441d8501069515de421934689871e0c0bb84f30dda03ac26189070aed22ce27f88b29323100497a8991240525fe200897f05f60c024bfc97f20b60c1c7ac407b83f21ca203ac0751b76279c03d89c89b7701e403b8a7880eb2d7c5028075152935b688a83891fb90ffe16987cf07fd149e29393a680a7009c02945af8d9e16bc24d4cff898e538267ac18d0972125a64cc6450c7e1ad22d0c05d05660242006c4b10b42003464c9498801b12c400685a11fce37a47f24c99a52615b433091748b43003425484b10b4233d4923855f1fc9168632984b1001a21642d084af08f2491c7f18fe51f4a0c2c152826929ea04146e684bb2669168600684af095212c42d08c9900de45b49fb8fe299333f7c9fb915e8b4345949fb8fe080df505c263844b001e004464c846e801b12c425484af001a01bc00885a10896157c67f4d278e724daa67fcd2722d91686006855f001a12c42d0856522ed1686258806f0952459405990e1087e00342d08dd10cd21984834917502f219c444b8cff0e7236ea2d0c4b1001a1514027885920d216846dd406f801a154c6ff806f001a12c46b6406f9bb201bc0278859001a151425885650abe45dc2d0906880df0034258806f0abe457a037c06f0c7a112c00784b109520034321846f098e157c8b24e15898e11ba6ffc00d095e12c42af916c9bb301bc31e800d0962157c6e8d3991d7501be006855f096201bc0068dbb8aa645c2037c00d0a8a147c09c8dbb0aca21640374dbb8abe00326b6c55f22e1349e8b2941722bd168609c8443005a08ec1d081790b42368444b406f895212c48b2906922ee45c424d873902f2166c6b64049922214ba006c00d00261122006d3431a4e01ac6b08153095e12a425880b700de36ec6f48dd1088e4f7c224800d22d601248b14dbb80de4d0c6938153095212c405b806b1ac237646e88691088e4f7c224800d22e101be9a18d2700d635840a984a9096202dc6e88dbb22e23764348806e9b77349c0a984af095202dc6f48dff088e1994024916f0a9645aa024c63d1ac2505c2248011009212648b9915d097611e46dd4dff80d635848b1806f888e4f7c03784489ba3358429f857b1ba2376468291671bd319844744dd9a6ba45d26e8cdd108f2457c682915a9ba3194c29f85731ba234146ec90689ba3194c8318dd122b537668af8dd1854a53d49d34d759aea227a6ddc65320ce457415294f51b99369e4278dcc9af312ec6e64d27895212c467a4d058b56150267ac44701ce112431e8ebb1d6e004402492831d71337e136834097e32fc49344269854a09a266dc32b257933460f8935703d91d8e59793c08e871d8c3a146118c224f62649c6610d75314e1c280c286fb4d2c1be4c3f8e7204e466f4c2b846607c25ebc38719b60a446b24117906606642e98116871b0e3482e4a6f9d9a0c8a4ebc2db015630fa4c1c3510daf1bbc41d94590a0e1b5a4a8c6430c920dec0c049138f4a3dd2467c6ab0d62193a0a6c14d17ae19d2448cc2b183a1b9c66846b78c8618f435b487b8c7611c243cc6430c7a1ad2416c43910961bf4414481d8f220eda406c66126c11e0699687288c071ec49c94463a7124cca22cc14124fd082e114822d13ad05ee37a817a8373515478181c31e95059611f8097109904de0b288790101014602888591af1014e084947a80a3014c0288a6f1bfe18343098e350942144c70a4053904a4d44028c20b19ea01446cb881c80a3082c67a860f0c2601444c18dfe80a3082c67a80510cba4dcc71c40519a4e082c67a89131bd220344a893731c72544ca88802f04a222744b6889f10fa225c48888ab013210fc11d860d0c06184c09b83a110ae118c9d181670eca4dac02980511bb2087c0dc885b112224dc467882d0796314c6e891890f024bac7108da70a5a0fa422c8c928417) (ReplayFast.packedGroup 6 0x51c0c3552d872a0e6484a552b9d9a45b2a8fc32307de0c9a6b6c3a11ad9435e86b912a8b67197401885b2a1db1f6c6ae50dba442339281ed251220e0d020c5c18b21b53dce1d08ff09e83547c7cf41b5a58e0de200dc0190036005c35381b485e340f47a08f7305e243b27a0c2f306163d02a94c5090b7d549e35d94dd24f210d41715525886a4cec414510b87360e747ee4381871e0e04885503d9e4241f417c903ca51b06bc94655238df630ea0a6c1a902994b8e79d8a2e99f31cac9a88bab9b2e04b2280c50f24a913be97183f889d733e427589f117464bdc27744eb8a0213ac4fa92f7175533e65d28bbd13ee13a497b8bac8f9b123c3e68cf909b954860328061043553fe10792b7243e1bfc26d4bc3805a07049304b2f97862cbca3c54f5806a1cc2a76c0af0435536e24c84970d9e16f2a1cc12518fd41fe19b907ea44f086c33a873083a3048408d81d1043515ae2b5935c9703489c033cb81078e030a028c05100cd4dfe028937e8d0b0144342534b80a253d23d7c0510f5d4c4602894da8233014408c4fe580a23f927f1c0511fc50eae02883aaa49b014492649d780a2275a1bec05106f9116602884588e9b01443a64ea380a23a8a969c05125a539260288e48a417014490552f380a253b279dc0511e7549e60289278837b01440de407180a201c2963c051269524be028892e936701444d94c7f80a231fa0a4c0510291064e0288192a5630144979498180a2260294bc0512621264e0288992a4ef014496350a780a24a5a398c0510e610506028814090530144414421b80a2086a759cc830b4a3aca0e8c05103a21cc24bbc05100ce11ba10cc05d05664f72028c21912ee014270dc5071755336e44c88511b9504de09c81368ef319143bc456f970a0d6c51144b78abe148a0cac097047e013425b8cda808301042b78194939f0ef44e74a7f877a29fa1e4c3cb079234f2704c32706460b4c2164d31879a0f3c5404d1f806a05ba412c6830d71192e017936a8c2719741c594388c1f1f6c71f460d846253fa10cc2190c1e183430985131a61183e309860f0c96125441293511a3d37e68538c7c902b003c958464b902a49dc3258d1e9a6334c425584a51bf134c6704849f1c35192e31e864b0c924d443c04d1f9a3e34c42538e089a3f12c42528d1ea4ef18f4307861324ca125a493c82126b1201e2248447001e49da089c2270225138e15182a11ba512fe40384e3124e24dc25f551f9e2a0e84796551d8a964d5c8ce537f80664dfa92dcf5b24b609fa61fc399031e30faa8dc55326b954662eb85cf18e1429e59085d318e140b6853902d05e642ca417c82f0dbe22caa8bd10d22860e2c82955159e3a415ca89c4b120b504561178114aa233f747e5838b1f453d2605f81168ef7197c3bd406780ce3d229dbc83b276d53fe1ab871ca9eb064c0f754e58cea07baa67c0b30da60b7aa65c50b109637a494a54bb880a4ecaa51c0ff0045520626c94e0a653141c1179328a6d313cca654e298cba0e5c1518e2926d2093a95cd2ab0c7a481c95c87cd015200fc96780db256e17b4615855d248914be09c852e836b1ab499d8509036951863e287f89813029460452758d4a1ca23e4d2ab0f9107f62e786ed03f922de41786df116d3c6e5f894e112c11a9641088130f69044e075817700ee131408946198bae1862351c42703e91a2602183148c5b1a9431686a28d0b1a143444bf5a4ea2fd267ad24919ea3c6ca67541d8646480293ac2fd05fe3e7a1c6c38d20953c6612e842c8e5f206c39742138422084a30dc2250c351c7e2558f1886971bbc38f4117882e045a115c22b06953b2e3e292749b4b195c6d24da98cbe36a25ebcecb17ad380e32b8e02a75b15949ef420b8462082a9cfc2af273d20b6306882ca6b7142ca724d4b814e4d6a249c6ff0925117622e8d4a9c2711747094d7188ba35c2690c45d1a41386622e8e189bef11746fb4e1188ba384270ec45d1c394cf6a84933c9c8b32dc7225349a83a4bda6dcc6cd1b7126ae15289aa9d2711e474941c78a06071a966c2a527591a1e34393489d03394481682951d01436e86d90529e7b175c0ce49b781ee493a4cdc50b074d266679e82ef1e39030627f80c10dc64b32462c999136e0f141e3899a8c3b03a411784fd118a1872a2cc245048e49b2a2ad4c10851513e41994ba9e3312942588f769c9f3c647278e4c917f204c45f54178c8211324cbc99720f11fee3e287faa45b03dc21b81850f360edc74e922d014a04ba405c2350be607ba262c4531202247c262880b28c1503e2bd8266a7b31b446ab4d8981ee36223d7c7a90f5e20a26a9c2ed1aa54f26103820f03de07c406a842aa78347c47c684a9238d4cee3e587cf29d1286e8f0874122dd06e60dc933a93d3286c4f44fe1830a1e6c16a4fdf9fbe3f829c9c4ff09ca274a162c23305894d864239346a6b70c6ca6f529d824625fa8c3c8470d661ed274ad4e70b2539461448e948e1b3944386415591ca05549814c15a53a461a30fc61f126e240460a534f8f220ee266fc8430e5124264e4872891eb08cc069944c8fc703d466f435f8dea1f8a189c35f062507f648488f509ca12140fe93c8822721ac08953459096144439653438a2614746ffc0f709b91c7e41e834f0e3d349e0178d268427084c41448318f220ed23b1cdff0ec5))) (q (ReplayFast.packedGroup 6 0x1c0495dcebb0d493fa67f492e8a0ef0b94a799076a357052429f518b8fe620a28bfc3ef03aa10ba8bec68508dd45d6aa2833c935b146c90993f88b7f06c42df4885910a26b20c3d40d01b6061c724507d8d9e20a229bc537292d0c0e4d0878304da0c0a83bc2b9097b09b425e506f897253846474fe98c7a39a22a7cebb0a9d268e4d18eff060a3eca7b1c01d030d3b1e27d8a2a9d8710d4926474f8e9e1f4a6c9c72b268e4ce46c94ebfa4d2165a0f8c2e529e607c2742c9610b2d36ee10692c313ad33463be9217016931fe1a28b169813205c413872897c3060c7f44b7f96fe3b1c5f08ec296ff2dfc8bf847723152dfe5bf8be188ea11ec75f4b7f88f245f258cd3f52795186e0cb861a932f265c7b14afd8d4a4d62557c4bd26b248924cbc10d02123b0a2d0c8430e5203b44d0932d0ed21a9225ec357159910ee1ab91aa86a702a424c80df0c864adc180430386ae5342180c265070e086c918920a85f721043fc4065807a03d41328387257618ec31e80ed24c64e9406f82e10cea01944d942e98c524ac20f8c2e50602265c0f882ec85cf0d4caad41f186020ba417280f516fe0c0417d82e901ea265c05382e70872542417281f108760c0c25e443ba6a216820f8c2e505d210e418082fb01ea265c0f88c092a8e53ac091810505ce10ec742907920de00a4a3d935120ed10ee17282e908720c0417d80f5132e07c4604954729d61c2c091810505ce0c0c748907d00524d4421d4675850219d4918821a887742841558c850ca24d4a0f8c30105f60ba407a8997014e0b9c21c82e503e210ec25ed35102463a14092950920ee11e4837803f097916860918e91024a428423c803f20fa12f606f826700d2168a0f8c30126a20c0417d812502460ba407a8105132e029c17384392a120b940f88e8520f241dc1558713174a09bc63f9547005251ec83782670b460dce01f80de83e30c0417d812505d2265c17294b906e612f421c80f504de31fc1368337014e542406f86750b46086c0f882672a5e13746dd92fc86e70c0417494b904de0dcc25ec0cf19a10dce4cb830105d210e417d812501ea31fc053950905ca037c196867518550bee1808997014e0b941b9803305f6036a1fdc01924190bee17485a10efe0dcc57e8301132e029c17382e501ea4ce45f0834101da1c14a2e82fb0d7252e41fd955720ed0fee17382e50b420ba407a834101da4ce43828301132e029c5f0837305f61ae4a3e877f10360feca2e8afd0606547483e84bd21111686180837300ba4ccc18083730b421cac15993648b430c041b9812100662abc2d0837300ba265c1748335060200cc57e80a705ce10e4a8482e522ea0c0c83b8475163241ba8bac05d006610e4850847520fa2c668ba94e1256a4b3c26c4aaf86ae0ba4a5c826d28890dce557837329020adca4e4afd85ce41cc181909286e70ba4557830105ce0b9407a9339020e502c1a0837301da2c64aa38afd056e30ea57ece7d057651f457e4aaf955e5206395935106012abe1809351155e0b9caa794a4955f0ba418082e705ca502c55795612aca0c0c742907308ee41bc9679480aacb1a0c748909308ee198483e803f089a1ad4ab1c58b04cd558617382e9297209b4668907920e61c54a224aaf85ce2abcaa7d5550606553c83b55559d22424c23d90a0955f0b04a5c47c9841e16d610381f0893b49a4160828083c3206440787b483af07840eb821a87f71b4c24e87c90b6a1b4c97e87c9155e0fea4cbc2e72aaa265a604c1251811551e1738fb306063e9a1b9d50917c20d0440d80ed07f60dcc978551d86a62eb2a1cd52d1f591f2605386d325fa1f2424e430185ce0c02873c479190933461ab841316711d46209841515fd0bee40d95090066048404392c30ea20fea173d54705fe0bec17e8f6905d20b94173956101ea2dfe1a080ed26a50b9eab082ff05f60b9c87382e9066a466c32b829f05fa3da405384392a120b94668803f16fe049406f81b726a64ebc980863d0a8a39a40d395212872008c7fb9171026a38b25bfc03f16fe04c2604c03b28723024a904cd1866e0cd48cd8657053e029c21c9509006601749068121026a31fc0a48ff72326037c0db867519a207c48b8951d1c59558617f82fb05ce439c17e8f6905ca0bb2aafc1870435534e09c94d2aabb2c94170555b86aa27c29b2c05d12e53dce7b9918ea5ab4b5493b503b807e036a176c03f28110ba69b282e506020bb417483032a92411a176d36506020b9483c82ed2a9240eaaacd2b10119555e23a906eaaab0ba41819046aaa700a44a655518b0211b2aa7d07308f63a12aa6c63b0505551e17e82ff05f6551a9b2d36505fe0b9c17d82e52a92439aaa5c9b3145d375602686731ba955267438d56aa8f4d447b455458066502283dc39920f5550e4b483fc9adb4a5c1414a279366037a4f0d24d0e5127563ed87e122450e366b6838c938b27544f089cd02be27124f0c15b02ba27724eac9d5144e05644f05541a3ca1c4c89e553fa55a1fda494c92917d154f61ca839920b954ee1ca90529407030c5018aa6aa732a445468a95152e05ec54d4bf386de0b640114801a0ba2fcc8aa46f58dea2002a9bd14d226e129c7ac53d3a7f24f4c8a04b939e522e4c82b5535836216f2a99c211041207baa98c5090b7138c640888210e5921de7188876aa5f) (q (ReplayFast.packedGroup 6 0x10c605484dc868b1a0c90543038b4e10c2121c5a7085503160328d97110a0b940328243018a03d421c950903e24e1c18185c90e0e1f2a181c0c505ca090c18140c580ca365c0f882e5110a216417582d50486019455780c50d6249349328d36818b4fd417282eb299e07c416a8065134221e487e9387025217242a7823709ba03142cb857b0b820d1250ecd4b014e4a2c9264885a6a201923e7c337056d0bfe17f818f11091f2e35887ab0d5649dc926842f0f2f1f2c3e788ce8ceb395c93b424380ca4d4412145a7886a20a4853879684870194359933710b20194121812d0e4a0b9435989a1155e07c417582d5105214442cb879b2449090e17280650d6626849a280650d660acc2cb89612449019617280650b4e14c433a85a7048601949c494bc8ceb0b9412185a7164a019433a82eb12fa0b7a33ac2430b4e0b9494745a785ca169c12187a90ce9035e01980d7280a28bc99947a98066501406d46758b4e2acc121806505ca1ea41758b3f26b201942d386751439248e15c926912452cfea028d368f53090c2d38ab3006e0b941318afd00ca287403286748b4f090c559938910b22acc39585a70a22165c1218ab30e56047c0938c0905ca0bac12380651b76086c0c292250b4f2acc172836d0b420b94559836d00ca090c0438847167e0ae434587a903e210ac21992c3214e08cc9c482eb21fa169c132838705aa43f42ad9297136606145dcc76b0b252cfe559824301120b941318afc8d171a2c3da87910505168e06485a295530f0455442d58da20b52559c06505032acc1e78280945f24b49584993a586060c10d43578fa252fa1a2c1f108020d5c1a28992830f077c0c349898066035c9bf47019c92037a121c2e529e6090a33ac3d917950d561aa933e8487090c03282e5058214c22abc0171ec507260ac81c885ab0fc416e424385ca53cc5178243270e2bb4380872b0a2208cc6c4806503e20b9417590fd1b72190c39480631022211c9fa8aed05a9090e3808c090e5628bc119806503e20b9406480cf03aa0b9c2ab824325d24b84918863b24160afa2abc0650e0228bc11980c9019e07c40ea872b18120b9c1608d8905ca54244c48be10ce90b562cb82d50b32161c2ab8704945f1c0403281f105ca502c53980ed0dee4b6c517920124ca0b7a517c2e503e21c0453980ed25b61cac0328b13145e3dac647898895c3211c93a4aaf8412085c0944a738e52210c219472f901e1cba4fdc2db05ba004431e923693db2cfc5398ae09327310458b8c3d1be6310a47ecd4b07de156a380c8590e011c1611981ee8e03019416094bc8ceb552464745a58c7a112a2add2972415153e1ab8c7e893b154c6b042ff9b060bfca5843fb8fda462a047cd7b040e023a173c125023a086a140c3572941023e87e86432415019655782e707f60194936936d26361bf4140808f00660baa1fdcaaf05ce0194a8481f105ca382c9d294251026206c076899325e227ec18241618cae0582173c065155e0b9c0328aaf05ca52e470583fb28490b9e9b682e700ca49b41fdc065155e0b94992906e860b10ac1b884ee8503005c1fd420b819e19d2032c065268e211c40886fd155e25ec2ad8aaf0416024c19a8aaf041601943959347108e25ec421884b087207c417281270b2e06142d2821a84171c04032934710221bf42ad8aaf05ca4c943808279155e01949a388430a9e1bf447e828110961cac26f81f118ce025415582e7060a082c13383e909390c1655782e5264a0c12380c065268e211c557897a8b4b0fbc215430598ce0c1404a454f850201949a3884303e20b9407a938708650a0617281f100ca4d1c421917f014e211c3958aaf279a0a042a7935f29ae077c2d28e7d20ed169603293471096211c21c833524e2086a2a7c72b2a1210e407a8125043600fc9184281955e01949a3884705ca07c4421917f05024d7c2d289ec85032abc395843926720494a90828105fb18ec9a9406585ca2abc70580f505fa08cc0329387087207c42a7947325624df22a7caaf00ca0b9470580f505fa4e1c02e937c80cb0b945578e0b05fa08cc21c81f103aa033c03292b1012101961728aaf1c160bf406780f500ca0d04076844a80cb029c1728aaf1c160bf40679509046610e407a81f103aa086c91880650b4a524a1b9c6e327610bf655782e51c1603d40f88f2106e60bf48348d9b1772210459294df0a9e0cdc97989928a9f54243bf83410a261c14380854e97730bf41728aaf134225ec47e937c85fb0dcc7908aaf05ca382c07a81f115da3f9c8c694b90b921dfc91482fd17721b8c566518d908210e43c8842907d20fc41dd833710513f9e1728aaf1c1603d41b98129046e07c44bd842907d23afa1b9c2e5014e0dca790c2e5086607c26cdc2e51c1603d475b89471b364c949fc49ef93de20a2182c2fd08f22ee417f8f2085fb0b9417e8305264a319ca3780949897210497949fb8e0a4d924f7c79b0b2d27b61728355138e3f9c1e589ec841727ec0f88401231a0d541058c4b13dd41de1728355138e0f647f34b9d878a2e726c9d297050127ee1aa89fa832705040c947978f96193a1fdc00f07f5184630887970c9d2abea059077155e0abc3bf8d92955f0ae483b86fd04da2aba50fc9cd078a287a74ace950b31502e9e582c0897f175c25f53cb85ca53ca9b2d5091342) (ReplayFast.packedGroup 6 0x144aa8821a85ff0bdc1aa81bd108e091c90a80d705ca4c4c99c82d5164a34dc4f042f780ca344c6e0830b1ac90bae1ab9494856b29f41e88a8884f3030c1ec8a7c837b035c17293250379082e4c8806521aa4bd20dec2ff037a0f1c9b6842f0752047409285110a1e035c1d9806527a20b9415a9035170106f621783a905fe035c21d92b305ca0bdc05382471812047409280d700ca1c2c0828eb305d60ec410581bd0ea2033c91889b2837b4acc42181bd268e34da105c0a7048e035c17293bf1cd24a0413c82771302082c3a842eb814e091c60492b305d60fbc1f482e7076a48c494580cf14e50bae1758e6888773acc5c0442f8752144428780d7085e25ec1d9c3b300ca4f442cb818524d23c6c1f582e6885f035ca6e811d024a14441728d871aae39a499c842f1fca3afa217c6830e8a52ccaa543c780ca3a7a17bc0a7048e0474092850f29d60bdc16f800f0c8611ba1d9c0651b3a37041798d6487530bfc06b82e5155e4fd4576835517ee091c1d486430c7a192436694dd0f0229cc9598843270e3cec21580f504fe0fa41dd8e7d17010ea617f85110b2e0b945fb8355060e0fa49349224860f10a49c582dc85ff035c172928f024e047c091851101ae0d545fb82ff086a0fbc1d4821a85ff048c5fb835501ae0b9418392b3181210ac2bb82fe875349c44bd4307a9ba557217bc0a7277e2f8451340d790b20c1c06b41f19f9a0e8489140d783e20aec17b80d72a120194172872b27a2047409280a725161ca49a9803f0c7a037c6ab8e6904de26cc1d492188763413488f8ea9222e195c01590e6860f1abc9a982f683e307c4359938905ed07c61d881f10e550ace6d58adb078e2b220f8c2b326720bdc06b806505ca07c49e842f781ae0d5217ac06505ee0ecc18382f520710ece03289988763035c091835580ca25fc8268f4b0616448206bc85901ad0c166518afc81af035c18286b327120b02182c0d70d660b0406b86b326b22fdc123872b0a221b341728847268e35a49ac86f9108e1acc9a38afd12462ee2181c6f9291e3aec830927a856b523c15a8813108629cc21589b3098213ba15ac265070e35b4a46855a81af0c14395830501ae0b941aa82b50a220afc21983b10b2d035e1aa8303007a0b9406b82b5060a521460482e71232210c3948e5703d64db415f842909825302182c355060600f417286af246d0c0e181872b056a0c0c15d850f29c20d54092851101ae4db417285970b320c1468883b184ca0e1c12280c903aa033c0c182e6860b210c394830518725234343430598c23f8472b4303856a0c0c6068107056e09941c3835505ca4b8c15a82b70d52035c9b68283060630341328387186e1abc1aa82e512d20d4c2cb93450b2a4cb45e7830486a71aa4357879b24d20d4c21992690192033c011836f08550d4e42189810a0245f45e84303856a0adc61b86a90d5e0d5406b936d05ca143c288811d024a1c8c392859706a60c0c06481d5019e0c021a9c265070e20a433f879b0daa35b40078352856b0d54172812307620ad439543b186aa4e2406b936d04320d5408d81230242022404383b120c24bfa1d8c18b05ca165c4b088c507621bec28094fb102e4ad406f43b18fce0f141ec8c8709c232221aac0d710b22fda1a2c2b32711035e99b80d685ff0b74175c98108550a0632d8e9881af216406b872b0a22302417282470582047c0938dbb0436165c0c292248487048435840d785ca0b5406b92251b2e10dc09694630a221c944f740d7a7960b940f893bf07d20fbc6c386a90d5e0adc06b881110861c942198c0d04660edc1a241f18112091c6c38b13014e4efc090811b268a264c2cb40d79af6091c58993bf07de1cb42d3812505ce0ec447e40c5a87254b41cb9018811700cc0458280812b02bca38406581ae10e404a80c52a1201940f882e51c161bf41aa86ad0d4e211c3d5927704850a06496898881af0b9404a80c50a6102569e580d700ca10bc062843b05020acc04a818f1b1e268a140c065279603e66cb82b681af0a049e582e503e2019407c80c50872035c15b842f087628746c782fe81f312f407c82eb05ca2684140842f018a01940f8904904da0adc1a09405042a21e429283b281f307c4172828113420194158833d068203e4a6f820728e622143319375097a10e421792d30c4621140f78432910b4f2c140842f018a019425e89ad056622124d6d3cb056e0194341842f0cc21ad2442c77f135912f69e582e513420a0421780c5097a45d415b4281885e0a023c3c0131d4510be03286b306ab03141aa4419940610641e98c2e88332aa455a43038d5e1aa440c9289060503b61a282b6818b10bc07a8419018a019417280ed06821a0c868442f88320314a5e44198f0e211c032841926721a0c37e936d018a07c4172842f26262c94a6f92f2885f10643c382e5018a019442386ad0dfa4ce444180f5087222140f89387085e1e4459fc7451567003c22547878832019499c8683018a324a20cc419108e01943568885018a0b9455987230f0e031403281f105ca0b5459f8b251d860b6a59fc1f105ca0b544428065155e4932559c12d0e5a30445928d3724011e1e0ba82ea8833031420c8786945f0ee44bd47cb853a0a4481940ed81da30ea217c6a72a4a49dc21746b1823605043be454f98523124632817b18d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b223a3c42305c51a660a5821a859f0b3c9a88698859f1a6400c8747025a2abc39282cf10b21984225832706464cbc35d80112672457493c42cf8d321ab41678b3f26710b3e34c874728c62abc92686ad003221642258327064600448ae428f80320b3c9b64289870e0a241478d648e8f365c34c46a7a566211c90a87b50ed61d24a614699a56625ec42393ad0f69098695982610c3f211c3da45f98ce20b1a299cb2505c5144602686731aa514065ce8a8a89d3216419344bfa5860c1223fc7ff28c217ea1afd35118110d4e044877d030605242c34305815e0b8a170c2e11d6242bc145905681070064576927d0645006604180191861007e13693388033007c00c80831552053e359836d10863024959921515fa260475d401f803e4ce400c8083029e2c241368b6c829f007ca5a86fd110600640418847029e1acc35686a714f22dbc5b48501078a2d845ad8791097d053e9b0801f803e2a7418240efa60e510c9ff401f8106053c3ad801f0bf213a49b88a8d13c22a5c2998839046203ba00fc083029e13a42fc8437060a1a64953850f299e1a04288941f181a04b40838233016e4b8c00f847112c251e492a880f06a6550c1af847f07b2308450e8b0f0bae231c5fc4511843225849fd4305829e020c182872b09be143c28894e10bf24dc429945f9829e020c58445a790b20b02299c61f0a662662274c4e907b2300c27a8c1889d32a5427a8a9e86bf2a7c4d085f8860b1cac8b3835f0367216415c414f8032020c4238305048a053c3598683260a1ab45b794790f2206049538b61036614443918b69097f4bcc2d3850916ba12fc5b341b38032020ca3c92a716c22d7c122872d1eb62a4c0fc932d04662da41b884e9160a4eca0a7c30504ca0e1c122884716221cac287851129c24acc9ac921515fa1bdc3b585930e8e49a40c294191e361d240a781b329860b04491c127023e086a3a3d0a31872161c02e874729860b02182c01901060c143598aa886bf00640418b6116de20cc53c822916ae2d7c2888b6906be2d944b08922860b2c4415c8305057d2c4600c808315534d5453c46118c2220a2551c84724292a4e11b94b51eb61a0c3954a0394062fb21c6c153071903be22880ee9193070c71647cb85363942058c0b1092d186e06480cf00450b863e58e97050e3a3200cc08312a6186c35386ad15461e444238a930e464bcc46482450b4e00649b686d124ca0b8200ccaa30c362a4c39188c9108e0a1435387910d5a09142d3843727ba006455448c991922a8c30d86ad0f220ee49a98aec91932a8c423861b15261c8c97986a70d5a1e441428b2528ce169c588821911924db2588caa31526186c42382850d4e1e44356872328ce169c911843726722aa675181809527211c142861b0d4e4a1c549812d24b62a8c5498c0d269d2a4e1428aa3108e1cb49438791164a519c6e783b928d6504a30dc61b1d660a14992461ba6c2211c142861b1b9e1ca230dc285251e4c5a2fccaa51526186c53245ad8b5a17e2551c08314f92a766f492fe935b1ce409c89ac9537144467c4a7d87aa0f0c5484a7389ea0672513c7432789287658784171841280e20b8b0293df520c3d893208c3f2a3454f8a97153a20fc118861e9333266454f49e18bae2a924d6cce1128120e641c88331841268e23a8ed493432a9420b8a64933308c441f8a9b151a2a541af8a96932710442078b109323515421949898b2e1e6c957495387ae0f54551492d94f2248e1e28b5a84fb099413e8919870e4a5a47ec76b27bd2316152828b217922161ea83d715b504ae11b812a8b5315cc2d447e7836216ea3a8d0751d8a0a948ca40b5841a02d49184745881a1054593473d8b8e176457c43bb8192033c1dd455b8bae156a36ac40508262c6a0dac3fd035606d41fc43bb886e48c4011821b02960eea2fec5fd0b1e17fa358c1b11bd91a1e68e89348cff17642ea8af68c5b2edc2e88afa8ab7178457d4525879a0f5c06144ef8e7a2e1a260c6fd1b9d12f621a821a88d7542475d87f8887700ac862442f89423df21dfc2f306163d121d8d3730f690b7632b802b05b90c1e14c8dd485ff512c74442dd854a321216acd8d05aa46e423d8ed285ab11d423b8ef8837b00a461f4083810633e2070c3092281035e983846b001e162c226408381ae0b942878511037a211c04180e105aa0b7439486f925c20494091843709be019417283c727a2437c86e82ff21ae11e464182f7a7662e8a16ec2d501ae0b949928bf685ab03840de884705ca0b7416a80a7268e34dc39442dd81c206f406b82e5108e4d1c1f342d581c206f442380d705ca4d1c3948d370022005c04882f681c306f406b86ad01c24d4417292db17ed038604181bd108e1c8c97986ad01ae0b9412386d1267639a416e94c905c209dc00880e101220c1c1aa4083837a211c3cf850f01ae0194172870b020a0b54091812525c20ec460493470e521be45899457078e43749e88e7d05fe435c23c8b85172e18b44a98863077e020a1d8d35105a90bfe7b5948d12ed0b5606b82e5264a2fdc17f82d505ed0c0e332844a85ef091c0de884705ca0d5457693470e521bdc6dc8d3704660044181843285ab035c0de8847048e4854172835505aa0bdc1d843ef9e560be482243b3802e09ea16ad4df29b20b521d8c72324990ea69d98bc086af) (ReplayFast.packedGroup 6 0x2c9c4b9805f1b2e016c00c8105006634249a7931726e61a940f084eb291245048a1946d227a1f6c2804b27909252243154b25964a03146b14b25996e13d44a3942292b3024c033897300b6017c090812300665224592862b102225644bd4b25931225ea2e0c1b10b812c6e3f59278834700640d181c90f052c5e0ef81d5043521d621b869910e92b6e56d8fa28d33051c34c48838b1e0ad2033d37325ce024c441937d00ce016c01c8d091b2e4c5c15a934f0d4a358c3c183cf287d2c5641188170f692c460d48b1095972b2c4ad4b118bda1c12564c32315920c9a033cb2500ce488c3ae406780ce4b9c6cb803926fa342402d9317269e4dcc5788d62951b4a0c3248d04897b2a3c1ea8b588297105c9d9406781ce4dcc03340918296051c25e837680cf220c35e92e7007234240488af1262e019a048c09126fa016c83480930abe26249cc850d0c7a12645464ad5961e126a565c35d1595234e42087b485532b5462c815916650246154906900724e6422490610aa602440498b250c7a01648ad88d309352c3e365907c8a0f27ac5c88507171d23f617288fc93333a944cc4b0583924e940d14afd8892418424d85530b792bc6a9e8fa3072e3f7256dc39f20b90aa66cb8a1d20d2220c15a92e700724dcc0488d090126488c352805b00b20aa49a781050eba3adc6b184eb01892b3e1e78a7895970d24614404b8cae012a2cfc397228514962cf93e50e0626da15ac52526e20ad2564c2cb085907c60f8904c9567051468f4a9d89ae13544a38207042a49f254dcfd30742450a1c6c38d2a212a4e25784a11ef5234e97788d2951b5354a9b8a7d896212947a748d391a6136a537c953299d28765378a7d143a3d6253ec4af09423d3a537cf51225e12a48a04a1d894644da504c34f16e926862ec8b3a901313dc2708bac833f20240cf48c7918e2e6248cce39123126669548828916f22dc1ae8af0932716bc414492d94fa24b235cc6430c7a1ae24accb251a12143a4a9c947249125465929223241a2dda182c1a70609249e7e9854d228524660c694fd19c923f6a678bf6918f0d3c5b983c514f5150e322854289e3533427894cd26d2386a442c885174d22de5788349162d220e00c809290ff3f6482c8389222120e61238bf290032fd440047cd80ca435a0dec54b0379044e276811282c70a740b1478780ca43723b5c6e328c91ab63568b048dab10344c942dd88f20b72356c40d0da9172618d8fe8811f0cd404745ab80ca52ea299c5cf116d13ce03293bc80f7019403d43f3a8b2522a1b1c06527a10d66a848ace868b01941b1428f8dfe1f3213bc4f3272909862d585590c7a126c00e863f0a81084e132891881830d6406041638056058a0fcc0190b9105561a68154839301940fc40d196c60d6c504403780ca3e8c7ed830b1e05007e4a98b6c80332a6c00c401b843e072200cc019051e00dc00d8847003e4d1c39486f901a10606a84941481a31e440c04019806e0a3c3c8801b0032084c06880cb0105084e1098d9715d9092612483cf079a2a12124cac107aa2e3a109c037051e006c40e41258e461c941094083876e2c54918403780363afc147401b868a020c01b8847051e10dc3c8801901a60474065824901a248c4092821b0296505400d8729003e4b9c13b814b10fe1a9200dc8470e46006c4144083803e4b9c01b884707e61ca437b8019268e523c13083270432020c1fb823300220074216887f20c251b21f9c345051e00dc3c888470492007c21b80190e4620a4963952529d21b441918787262909861a28037108e0a3c3c8801f086e00641f993470e521bdc592826107ef0c8c10c82e287e7211c124921500321c8c3568829258e193c3688a6e868b007c3958345262a3b3401e812c868b0064124828f006e211c396872b0d5a4cb41b886f7296e007c9a8834487d725643744345825a14cc191427787d60fcc1904037806e007c953880d22cd00de13b9351006d09de00f92e7051e007c9598019006e032c12480d1246210dc39582e70772052ca0a827707ee0d1419043f782960fcc4a88304868b00dc00c80d1051e032c1249231086e1cac17383eb068900de00f828f003200dc742932f0cc608641a24037806e0a3c9598aed07ee0ee210cc32307d20c9a01bc219003e0a3c00c84371d0a0eb46848923006e547c1a244c1a4920c8a10cc01f051e00645e6812d1c621cac1dc84c104322df49b793e32a551a9e5df83d915090fdea708988868b3c6c2cb401f851e006400f80d101960fdc09183451c62143e58a941287ef0b3c00fc28f003e00647a3850f010e022435386b3108e4d6490a8afd0dee1dac1fb85928e9b1ce471446a78a1e0224043828f003e165c1fbc0191e8e49a44b0939f04320c8c8b383f71e35143e00c8f47051e2bb428786b3103a053c9ac82c10dee1a9a287c28f025a143c2cb859912c25384576879b16510d4e1e78ada859f4d442d3428f86a64d4442c8839059e0d4c2cb8883025a1c942878aed155e518c61b86af0d520adca70874d0c9e0a3c55982829107365c1a9c2cf0b4e1cac9598c09059e0db441c8019024e047c441936d059a53ac1a94883859e021c42c93992a9a0ae21a9c3530b2d20e616786b306da249c8c393590dee211c90a88fc8eb71d6c56083bd15951d6e1e283cf188d1d2662283bd079e)) (q (ReplayFast.packedGroup 6 0x1a4a620ca5522792f8e5ac835d17d10fbe00c83ef025905ee5ee8bdf17c62f640bd8bc8985f19a49cc4c13a4423c625dec30d0e1a11e41784b7b916e1764a114b218cae195432990a48ff71fec6094b1f963e2c82349cafb16f61a4c5de4b29965251a21f7ce6d02510efe00c8c74861b0c341f783bf061913ce37784f2918f094c9fe88c68d271bbc3494b21964217446384ba78ba23322585c19d171d285e5858a1694e309b43bf474588261d1210ec21d03de29c24f0c9e1153d2e5e7928f8b07423c325aac0651b3d2d36a6d85ba8f5b2d345d3429b85361eb24f2c5072765278e4f185d713c92d4e1098282969b54642e38c769693156c5cb8afe94ab2ddc5a68b530b9e2d222c3c58714aa173c52e488f911e2d542ec8cce972f17645e04b0b86b6419a50bc9eb0692285a462c8c50185295e6178b0b18fd161e2eb85c714ad05ce0b9939b0b0d2d3e7378ff5054a3e9a288cb971de60a8c746429396962d3a040c86300120202148c2910a21001e1498006934b32dc4d24bfb8a6a31025bbc5d916ed2a4e2558a92954710345fd45398bda14e23d3c8330f4d023e107808e8d9b191c55143398d9a0ce21ddc233077533460448cd087e30fc48b14d27886e3f8a288c7130a21035e34080d693df54244f74301848a0c020cac027032911ae420846a8bb72fb458185db17cd05b60b6816b00452c2e087810d1cbd161e09f85868ff7174458545e7908a179c3fd4d1380ca4f6a19cc33921f934161368960978f2f1c0614ae58b8e2b921c9cd05072641ec7d3439387260e447da461190221842688d18907260e5c8394d0fa11e479c7c28d2723b5342628c9213018934161ca838f072e3fe267cccf91fba0e448914cf987260e647e64bc787b22a9a462c3d914d10bfe01c82ff178e231402b4b778bc22dda61fce5b00ae3b8226bc4d509ae204c61f4ccd9fe641d41d09198963f171c2ec8b1e8e07493c26b870308e1324e7aa90570c96453a647ce3f227532267268e4b07423992643d2f920490186914920900c1249e493913c990b07340f749d387b2274a641cc83005a00c47924c839f5a00bc7864c3994b230e263fceb102163d5263ed1451fae152c8a74c5998b2452a630cee1211a469ca8691dc98b33ac482b950d224d313e0ee81d32561312693e84dc91af004c46b4a4389ee138427c8a42988b032c1214c43859a30ea22cc45903d93106a84926727d511b6834945d0efe09621acd40709720d6207ecc4f01fa0404236435986b2538431d8d0e987f081c3154b778ba233324cbc99716ed2a766728a9c8b6b136ca7f85b4987b063426e4c3ba67a0cea4c9c9931fad309e3778c269873484427f84fb147130be89e8f8502123b8a4c9ce7702123c42311c623132530863bf87830a2d306625c818d241130465a68df897f30d8463c49a59c8a13ec4d24bf5819a03540114af598be0d84511440388062bd25f9c1091e5d0d6625c94e106b2526c19d4be18bee1a8a5e8c265070d09ee76e9053227e0a947564061a8f209eca2b806109b90ea62ad83a881f703eca51462d8e7a18b25e7c01125212f2e27b84f913ed2f1e76b828b21712f163398ee6977f203c9764bb9978e2f125d6c5df0bba2bfa5d3d51918f927e60d485ba836b06d41bb8c33262106d61fe81b5041e30cc4fc4973a496158a308c8191042208c308409181220de24acc97312b12cce5998eb892e725cc84a839f1f592e8e36792aa973b030c1ec8abc973307443004b9785420ab484d4b1b9706101c57945ab8b562e3a051c0a309b925de26789768c072c6c3014b819aae0d8a4cbc997021a043c72a4b779e96446c0858ea896eb02aca764b7389ea13e450749cf8f4a19540de4761939e287a1ebc3d70ec12dbe944927a93fb27f43944b6d8fd61eba0c3d5090dee1be495d40dd81ba036c00b81868fa701dc1179319292d0fd61fa87d296d7448c89087db22392d9e58792a085f3019417c43539f420d4c0614431814610c217ccfdb1f7e0be4781491981662462056c0ad09352d8627c84f513e902d610a80b495d32d841e78ae896cb1f1c2144b6383ea1c3c3ff4b6181860f645604ae987a22ba229cc539248920de9d98b688deb030c5c38b71171e27ac41b86f48edb1db43ba864e94f7488421649db9c9203621ebc3d507ae276a153c34d14f50a6e14d82a71d152d7601e9314967f003c23843cd8cc238121e1c3c3079a358a46ec8dd04a12ae6a1e8b6a94ff394c02b8eae8fa71b443e949f98d320de228ac0190a2927c690d8b3f22451f2e26d80ff27b91eb682982a11d591e7674087cb295d0d0e38383428ecf27c427e8ba2868704041a14761938e0f644fc468590521a143ce462f8ece18bc3b047a780ca4b421e6c3cf14fd0f0e1e683d507862ae23bdd52127b91d0e3d687a724ee1d0c3bd4b5b8cca4f1a5abc0f521f92cfe1cb904c959f1a641bd44bd897a0f345674b3389fe3b1a593c5610c012c9627d85d7196125ce1ce938092b33dcc83940b1836202c24a8c4a323a1231e32e91fe89d71c1c91541d183c6076410d406790b2024c0338437087200642758289118d019e033897300b6024c01981d110b2019c049812302422564593897300be365c02d801900663424275934f262e4c043528b2512a12ca627a943a8a0313d463c44eb80ce024c091812112b2) (q (ReplayFast.packedGroup 6 0x3fac018810fa22a012e032804b1a2d043642c906d020a003485a899b22f23af40268ab51355026e88a800d216a21648368065050e45ec32d809b112e50049238fea813704348b4809b10b241b400690b5050e48e41f2806f22c1043604d885920da45ec00690b5050e2d9c7b09351007e45e40868897113648e44618f011a862d2c0238ca51d7904368bd84a522ee2164836865b001a42d4143806528024fdc7f5409ba2f625dc00690b50656438c194809b22d2246418d94ce813745ec01f84a51b3d00364cd9179222a0034389917a801b45ec42c906d133645e488a80650136458459f8ebd00720174652800c8137026c5ce9168813701a40068105222a01bc8b7810d021e3d849998ebc801b45ec5c38ebd00ba019c04d800d1c2e3d8204dc99b22f244548bd8713170e3af442c906d053e01941228dd722de1cac5e391690486458423a809b15b6237451d8f61188a3faa121cb871d7a266c8bc911522f61c4c02e885920da0a7c32b8065048a375c346847124d2501c1ac832901660d1446088991a16093ca008f6120be3fac18d82430cf12f1e250917a973b12a42528f61291245da5c3c06b170e266c2d34b8790b241b44cd9179222a019413491611a7e226c461829f28f20ca45a5917a93374d444cd4b67895245ea59fc657054a34fc23c8cda95b7195c66d9400958b11e46e54abf8f22234a55ac0652229266e8bd8977801a3d82001d259000523760328717180122f66ed916083bf077c4bb8b169023373438584bb0a2d068e0d185308f27105c2088af28deb210c70541f183e2442c56d444f9162235420f41f790521ebc22781f68d7f2f3c9914625978e0f441e78ab4834b26943c98c3881ab18940d286650aca0352351c39b1c590696351842717c20692351d2410c4b109ca488d61064e109ca4893ae8beb1bd45c68485170d16d604a8598874f1da446743578b6a4aaa19ec8112669035606a844c834b358419340a38bee4d7204ac8450146542404a81a50f621dbc3b48780834b028c2fa88450fee0254a848119a906523a04ac5f5074e18a492380a300320cf49d687ff084e21143fb87c1034a4c7c04a8fcf01bb0edc91240958bea0e9c31492470146006419e93ad0ffe109c42287f70f8206944cd881f263e1f1404a84df102a075470d8119042a0d5c42c93af26a200fc2c4807b01ba0ed413283530c4a2f1c0618b9d117a12141ec8abe812b4eb404a44558cb623720d2c1a5281a0dea19ec8450bea08463e38ac4834b32140fa40958bea1ffc21280a308724c7c4c08095108a1fdc1f986fd067a4e5c39440a3a48e0e9c26f8629108a17d4722850d014607d40f786bf0d46083c10881a5035221649d68e57263e1fdc7538ad529be13742288b3f0972073c5b38bf701862f745f4845517912d9e0e7838c967f163c2c680db888e112431d8b3e814739141d3850d108a17d471493ad275e00fc2138e57263e1fdc2c48ecb01b6205440f887b16ce028a722c3a70c5221142fa8e29084e1094a7993ad1cae1fdc40f87c3012a39149d79353007e075428b858f0c820b9c70d811d01920cfc91880ed12f539162fa83a7248e18a40f7851727ea4e643208dd49c53491c2fa81f526021ffa04ad247074e18a42fa84271cd2025270dc6290066048caac4e158fee37cc3e187c1119d025604a81ee9c0b0ae40334df985822e126f9c1e10fed37b6017802b1ca5376614280671d6501e64ff8bdd00f22d6217ac2f5037229926eac74b00cd306e2f085d9183537463ff94df28d92c0e38384d9031a0cfa28ac50b24a9144e28a8512898b03ac95184c510d5299653283cf1605264616f89909b9f021c0334dc180ce04b26ddc067026108ae00c822a9b7310dc4bd4dab8d8a0b22115ca8f16b22f745e48be904562f9a64ac34f27720d2a483c323192a241a2edc1c9086633e41aa85da80ab19ec02a4d9fa0c245da4e3c01913d60f3c4e34c69803231a26cec6811c290cb631085150659040e02c810296772cd459d4d9b95560d344e843b398320ecc24d4d8d9dd6015c72f4ab99e3a394c1528f5693af2bb409480f513ad0dce1b98ab89b13397c7ca84791edd05ce0b985928c1b1bbc3064d87846208a45604d83846e506a6bdc6d105bd354e2f887fe966b17842e78b34982f305c6a94b0180322c040ac817c9adb08dc07b850d0261302e27b84e118152b5e00c8ad909f62b5a280c4f70a0121ee43d844a9ad34f6417d4d638abe18025efcbe909ca2f7a6a9cc0109f62ffa4d1cd5308f6268a6a9d1bb08ee3bea6a5cee923d611e48d74c1789ea13dc60b483588f23db2386d13f20a63ab4966912488ab1bbc34b883508aa11f231cc8070b1218e2178c2f1061a3a4c3864aef80322bba5d3c58f275d2d2e389834485270a4c5a58ba68ff717643fd4ccf80322692580c065160133262be91aa93ab1f7c4ea9154996f45343ee914e87eb4b1c1fa882882fb019400c817c80ab0cac02a923e98c7318c36f8c5e925301944944b9fa1fa37444eb4b0d9bb2521a504ca09173d2c1600c8b0481db03b41604b0196022c3263fd1e31dc646a4966908e98eb4c745c74c719cf20a947d94b658fee2d943ff47798c761de22edc6d517ce176c98e4b39831a0c8a583c0fd18311d1659c84fb166d1b5636a8744940710342078b068e8b1d145014693833a) (ReplayFast.packedGroup 6 0x164a374c6e9079e366a374cc2514451a7639589b50d52193a34dc01912150a767308ab9053a3caa335c9a31a9516de98e8c5c89971e4c5ca840f15fd118ea5682c08793240c4db40d180ca034214cc02b006239d208ac503246a0452086c3270e8e0c8a085ce7d05762d7a029c6630219012e1e480530216012c6cb935110b21984223855f204a0a646af8fdd08c640640968a5888c7147428993f515da3ea43bf82b716f50f26029810b0096198422580150022003c9a88f17088e365c73d82991abe1a0c35a855f0f66162c3d59025273a400c23b90190a3a144c9fa83c915aa1a721e4d29f2a0d042e0258d971cf621647da83c90cc2111c225800f0532042c02790030d0211c42c586b48793012c6cb8e7b0cc20a64142828b104a3ef2085c04b1b2e39ec9a88f17021621647da920500fe218444c8def2055042e14c81050216147480c4053809619842258011001e21647da93511e2e111c6cb8e7b0532014c81583c9050a37bc44b884f0b12163c9ce86b510f212a4801866b201e013c67b43c98096198422382990b1e1af2029d02b00961984225800f088e014c801868126cd014e42c8fb50096198422580130022003c9a88f17088e365c73d82991abe11dc80c85890c4e18a42c792d30d7a1ad443c82850d0637bc2548fbd112e403c91c849b0b6e12642b184cb0746557a025c2991abe012c73d80531e2e40ac1e4812326a6147431e94890c524094999926b2562487c252900e879340640298f1720565224255902480a740ac3de804b1e7e39ea025cfdd2052014c78b902b0e260aac0358299079211e4025900287930b3c5d2404ba05611ec025901919fe403ca4486e880a740a48158053200612bc25483c920310a662318e7b20563f7434d8f170fea40a439580530532400a3fac69b1e2e40ac6f487bd8962409234dc69b1ab23ed23a6c4c70a251a6e3a6900f26a23f7403284631cf61c2c34d474d807e1d3234dd0290e562cfc037900288c700e481584631e2e12c4830902488c74e6431e902b0072365c00c8d5f08c6005c02c805b0a6a075c81284a5201e487ca478afc88c7365c23143c980de403a135c28500cd012e02588591f69012e7de804b0d3609ac1e48f17007e01bc807874da0564184374c4a520490f267de869b04d6012c815829980de12a4807426b853219cc026802b1a5a225c91c826b113e218c80184790792543234ec4a7201d012e015901908f63ef414c867300963f7234dc0651fb91a3672d88351f0d19e625491c28abb15ec7c6452590962422287c50f0bc2175c59b450f934232b217ac1f505e9130e3fd8a6488c307d4532441596d6275465b4405908e1a2a1f2c5d715c9079e0f387fe86d3365c1b4892287b701945c98f55061645321b4cbd11c090d662b380e6866f0a64451932683371ef41b4819a84af0b3419b88210f9e095c287431f942e00644ad42c7a6660ac602e8e04851b03d46dd428795460a1c5f6840518a90a1e3ea841517b5093e01f94c6849b171c2e78bc0848703f44a341db82ca219a0c9c7f511a506064f58b8f172239ac5b8414d8e7237aa0a0ca3509fa3282087c663104904361588824800b043c0a08fc5000a43d46cb8ea1031e0a8408690a90d0619841ca80310032041435a879f21b20194126889f113a218c465807d07b6013c1d1835921d100160a08fc51c0622744b680050a8a159487c869b0e72154c8784005800a4f7c87c400582823f1408690a9020a00140738ea0800b1e9432b8395259a06f400290e88283436403281411d42365c87a80e70a8a15c42ae90f90e9a43c20a0c10d2152041403590d900ca092c6c790f5058209a459790e8821b05049d690f904ca04320a0c14126e643e20a0d0d9029a064c6cb90f50ce6092c0ed8f43028206020edd0ef1b2e43d468582c7112e11d448890e9248e14947e285730af643c42a58cf08327365c87a86570ce60a3412580190246436487b8bf706463d0c6f7871311322a8442883d90d3904360868ea0829b05347a1812321de43dc2558181a91243ca0a6d0d900ca365c87a803921ca1d541258019016e0c7c87b87dd0e26307c83087fe828343dc3ed903f0cba01940a692471f8a0e844a0889d113625b44ab87650c6a0504374414d8072368c2a2854d0a8e3f148789331028a2acc0338641189e07940a68cd1011905063898d9721e9043e42c903e821b0414081889f10c642a472092471f89040e32e802b072e0a84129409b80520e84012c2a51ab90036a1a8dcb1b9a4e9c2618d3c800b503c878400190b241b400690b5013645bc4cd9179051a19cc0008ebd005611ec0874001821a266c8bc809b22de000423a88bc800345ec42c906d028200bc7b080311fd60004012810d2a12003485a899b22f219cc1468657013645bc6eb87110d3e253c4279239000a0ca496e91611a8e11848b484bb0152370c08194ff03b6064a0a0c00d216a266c8bc867310b241b4146809b021e45ba086c00d216a266c8bc867310b241b4146809b22de090c8b08475021e04344cd9179013645bc121916108ea006442c906d1bae00c40178feb1ec2048408d911500ce050446e8087030104364cd9179013645bc75e847b0219090e04d916f133645e4121847b1d7a41a442c800d0571090e00690b5133645e4339885920da0a3404d916f248e)))) (q (q (ReplayFast.packedGroup 6 0x83c03f920700c600fc16a92170ace154c184815107d22dfa03fc065028603d408d82e501de533c08e807f1d6a3ab42508eaa8287196c32b915080ff0b940778b570c86019408d811d040e051415f807f009a0a2c859407f823a01940778145057e450401580f101ea046c07982e50512041403f814310bd0afe07a82e501e20b6c032811b023a041418482dd22360fa415f910d215a500c1c495171fa6079492b42dd80560414388830701ea0b94a678065057e128485542bf96ae190c103828b85820a320a2c0f101ea046c07982e501de0a245ab864305b6019407b91510612447c1f48145009e013489490b108e649a40474289850a111473e4145a2220414861887f071607940b8857122a5050e42782e501de2d5c32180f5299e019407b803f028644dc6b380632255050e17280f5299e019407883090956128406f913303d64462077c065023603dc07a811d040e04140c583c7051203bc3c3847b02860a34a3c86430f9a013c0a2802b054a0b7403f871110be213c6b392ab226d05161448143023a081c14686430316019407b80f120b6128424c90508287046c1e3811d031603bc3c3847b05120d8c0328019020a39f4171823d0ce60a2c82d90390e22194c9a086c5133e5424183894f007e225490b80291f46050c0a2904b0e824152145c04d0ce60414015865700fe500c42f88652472255499383c10d4103be065828902360f1c08e818b00ca03dc07a80f1040e083c00c81050ef60b8c02680ef0f9a11dc15f835f00560a2c03f885f109e351c86c82f3226d0d7e82d84a120a10b8e032902c857f032c5d184991d4a0a5e92686b685134d4408d82c0842f1bf4a28420998d214720d1ce03113a25b41ca87a50a9a1f6c3174133913a25b40a640a18d92028207cc65d01030e8404040cb90b20e1c13280cb056e365c15c40cb819603e41c38265087227a41af88590346209c40b8729064e363c144881f086a205c2af85650265032e42c806717ae10e41c3826501f2068c1448435042e082400c8dbb1b162abc3798a0909be22dc05b803f019618f40cb82e327de100444494230b1e36e2144c0f908720a2414b89e900ce4ebc5574297a6ba21641c3826501ce0aea144d35d181104cea9987f7085903e66bf8859052e36f407c8dc51b1e34ec1cc879f070e3594144865d0b66225c44e813312da05346db8d9906d636c207cc2971b7a1ec414b8dbd01f201146d940f9870e099407c8db8852f10d421b82971b620f7c14b8db10f6e34ec6cc8db71b8a19543d28399029a25c44508e0310b2359214bc29724821a446e28b150f4a314a14bc387074a1a4440b88231a760a5c1d893731a72371214bcd3b070e0a5c3488265086e0afc9b18ce28e77188474a47198af637222fdcd9701e2019c1b6877c838b17ec7fb8f15038a408a063c109018d1a3e4e389f681431104050868e8db72adc4f346339ada03622fdc5fb038606fc7cb45fb9ed207048cb44bb97722ea2245c73b2591117e3ef902287d719641f58764870327c48268381072a33ac7e643338dde0cca174d2a101ce154c01c81231b86487c922948f011a0ba428e443b916a18ec9f3430da55a1ff2130c29d095e12c40b1843b061a117c03791e323ba0984223445fa36610bc8d8443b895e12c40b18523061b0c34037886c861b157c8f1429d853a2164795429d82c60a747c384ab1f2a0c347c7842f84c21564226801100262a32186c30d275a3e72186c43b1e2600c414e8f8709563e5432d824b02c60e84433854b0b3606341868941113e2274217887d12da498436d942688770a747c384ab27ee3e521f8c65b12362444450896b0916095214ec45f02c601bc7b8824b07e2039c730804f275a148c22484471f3a3e3c00880130c7a18fc13083a1093214fc7ca84bb0ae610ec14e85b28877225c44e884f12da1194319898e87e30fc42b28f9d128210bc2a98f8e885f22744b683a10e72263c2af8f9487e3092c63541638bf6092c22d8c6702c612a422d842f087617ec36183f108bf491c78943f18496157c31088e901ce2d6c8308523065a18f431f8e611f3a00440098f8f0976150429f89410b3615cc2bd88971ee2482442788e7009e123422f80a10e320b8c16f83f1064d020601885b32746020444f448b8dce509a22dd489087717ec32d823b02c612a425286c308823e5401f843b275e491c2a285530aca280481091ef23f600c44a088670e72225c24588951222213429680470ae6116c43d91b2887701948a54009a746002421d45fb82c612942fd8859213517ee0b184a9291248ec4744163917a228c7be84b1239e157c92388e901ce402c83085230c7e3b6c1ca818f0026472429f857b2346013c0b191348ac3158430085fb0b32122442083fb28c115862b08b270fde1fa424488289147228c923900a91830354a7948a3914622f642c908691474ebc01f930123ae41842a991cf23921f6c43385d11c7d219e1d086590e72152ca15950e8cf32bbc00c8bea885f19e4257842e8cf319e47c3428d851a3d6a06bc66101ad1d1e42287468a2b212c28a42ff808a0bfa3a1c65f0e85180e3f886028b4708cc2d144bf848e12fa430c973137120d627f84e719351fee75d946c8feb1dc4a3647478f8a4d32374c6e900321d1c1e793788f7b163c9ae474795560d3c56c453b8a76) (q (ReplayFast.packedGroup 6 0x389c29f95050af6225c6d38df091cf182430288e71be201bc70384a71c6618842af8cbb0a4615ec71348e791ce38f4005860b126638cc92388591ab6360401681c107421644713855301ce33f46e688ed1b2924ce30286210abe3cfc650847919f9239e6c786611ab623a40168e330382363c6ad800b10b2546c6c08e27074216462c895028fc337842178de68a5735bc6bb842f1ae512361858d3e863b015c67742f38aa6348a12ac5531c21002e723800b10b23612005c2550056196c1798d3326a2390c152800b112e25cc128400b9c3a4d44721860b0c0e182442788e7122237346fa806f1c1a4ebc361848d0a8a12940058e370a56156471542f385e6390c9ae8d8f0a8a012c18e8897122253dc2a98e2a863b0954a3f8dc685e70c2c12a8e1d0c1634fc44b884f1b9a12a46fa806f1c19095668082551a6612c479f8e3684ab3874019812305e6039c923804b04aa377418e8e0d2912129471b431d9c3a048c01994c7063a2fea12ac0310a8a196c30386050736095444b889f122224cca7b8e2b0ab238dc3f081c30bc50bce17282f3281236ba4b9c0651b8d0c7670e93511c8601bc6fa82e5063a07ac6c28dc70e262cfc68093530c7a032a40ec3c3103a0ad23b5c76b285a2fa24adc06517c525560b191e8925f1cbc93d492390b20c8a48cc4af09423de229ec53d089124262918ece91bb1e9468e8da485b7482416d48cb93921cb2463c5a3270d22f69d7944c916f365c6518ed0914702542c9488984661d2c09184588e631a6401143aba5761cc2094c18327ad00ee1d58035007604a243fcdcd009e3542174cc7d05d23f542a3804a90eb24d4463486d80ba48f2432ca5f07b2276242fcd95005635d2174cc7d0a9215348a440cb81960ba22b0c0cb0ac120e60658fa89053032c62741df8196077a413c0cb16e907de06581f68117032c04548238196275a40fc0cb173d205e0658cc887eb032c1fa4675819619d2076c0cb01d9116606584588c47032c311481181962e62404c0cb16d91fbe0658a268c07032c30141d78196075a342c0cb0d091d0e06587428f9b032c56747cb81962b5234cc0cb0d31074606581d08b47032c2d147b781962c5a3d7c0cb13311e1e0658b0e8f07032c49143fb81960fea380c0cb0e010b9e06582e68ef7032c6c9473181964b52390c0cb244d1bf606594f480a3032c02846f381964d2a364c0cb0f5d0eae06583aa86fb032c1be46c581965402350c0cb1d451a6e06592d28cc7032c724460f8196482a274c0cb1e7111de0658e9c88e7032c3904461819649e2038c0cb00e1111606592c68873032c49741498196052221bc0cb256110d6065898087fb032c95a43f981961cc21efc0cb1051086e065821a878f032c42187c524f10f06065950924f626043b643a596ee183a1c4cc0307a62a521c3c39700950dbe1139384837306e41058a6486d718f43318b8106a90d7e065924c86731a6c4d243379832144a176c01105d90c1e32b8bc4859b29c4289425781ea5424290826d10ea0b343c1877d04ad0bb600e8c4285c7004c1b7808285bb0d540dc846085b733946244269850a019c14292e71cf9093e37d89470f9501ae0358ff526a23c1c0358ff50cc2093c4748ff2849f12c47fb406b90b23e9c0358ff70d220b6c7378b4f04d23fc416e8f071bde12a444b8fef109e01bc12788111fd90b761348ff105ba3fcc42c8fa705b639bc0158691169e3fdc1718d2d112e213c9a9863d094a3fbc03792ab1af23fb2171c8591f4e01ac1718ff684d33fdc13482dd9fee0b747f89489095e3c1a16ecff705ba3fdc1278fef291212a478342e385ca0bcc1768fc2849f0b6c73788591f4e01ac7fb806f1fda2cfc172830b049e3c1a16dc0391fee41847f982db09623c1a16dc0cb1fee0b6c9cc803920c23fcc2528fef0c7a1a4417442dd8e263f3216dc0391fee3fc4830826989563fca035c06b04d20a2c7fa42699fee0c1c03582e5020a3fdc16d8f07095e3fc40378fed10b23e9c78f82691cdd0b6e03582e5020a0b6c03781231fda0b7473742db9fee3fc425582e280d73f3419b8e6f00d60b6a19bc06500323fdc0338089066e3fc425784a10956305c7838fef1fe6039c2f992ce866f3fdc0918f07096241847f9406b820a01ac19b80cb1fee3fc40968c0d020e12847f792cf1f524ae219bc02b1fee0cdc7f6947b1fea4d446f48f0709623fca19bcff700de0c1e7f784a9094a3c1c171d4891fe50b7613482db90b23e9a169c1c929564e9437442bf94062f742098b1c84df1ce42a589ae836b292c36f8a48835f19cc19b41ab819600fc4ed403d807a1d8c20086d5052e0c9201ec7630daa100415f8297035600f419041ab8196206c14b83fd035e06ac10183f910262084a84802304de09cc0da426f84de30ea15fc76308021b5414b8b5d06410a5e16582d318690a2e9a884e882a34af425284b11f01051640489be81df44fc8a18d391fa5023e89f86712249018e17294f300c501fe75a915122aa451c4e78fda80c70b9408d80f501e20064077833916ae35ec031807f056e006417280ef16ae018c10a808f028a207443c414581ea0b940778b5701e2023c16d80f3007e20e203fc0cb052d018e17280ef01ea533c032811d00c60d7c829406385ca03bc5ab863d0c8603d407882db048e046c07b811d042a) (ReplayFast.packedGroup 6 0x4e1c9fa882301ea03cc07881ef004205b492094f317ee0f3402194f309be4c7c16083bf106e09a4a3c8172804305ec11993f503de00843ae417baa12018c08f8067010e02240b5823329ca10e43ae416b846654240b585f701ce491c58c416ba43a07cc6ea9386825f27ec157877e80c708cc031812f01e23704096808925de10dc0b58705293254240b6416b8bee1122085c1e503cd018e0bd80d300c63a1c5ab4063819e490c0bd80f304ba018c17e846e80c705ec08d80f5019e0da40699509242e08cc04a9301275e4d4c42c816b0c76018c160828d160a08ac0858a9b209d05ee0bd80c9046636ec09880d32a121df434c890512fa39a20bdc2331b7604c404380c9019e54241fe874b248e02540bd8c2b0bee164a0bdc2331b7604c4064836901a60974a84877d029248bc24b8087019e0ff469381eb02f601948a0913d094a44ba0bdc17b274a4c0472b417baa720f3c0bd425d846603dc6dd81312a1209721b4c233003202541b483a501ee36ec09889bd04bb11740ea81eb010e03dc06480cf04661df41fe81490e0609741e5445d810e03dc06480cf04665424923874b07fa30ac38185ef07974a849a4864327c90e9604a8cce86d304bc07b8cce8283050427a84f9148d0bce00c81c912b61f8c494425580ca006455081c902fa0d743f18a78818f031c6cb866126a6363c42c93ad24864d74902800f0a8a4e742b984a509523c442ae8f291f320e8409c81518e720fc429640c7818e1a0439187252a124d443308d8f10b24eb49cc924326ba2034a8d953f240a003c2a282852a624c1c9ce850b0ae609540328151210a12c4791415180325424a98953f0cb6094444b891105e60c742c387db02a10c768e991c719e24022179c65b04a222744b680192a1254c4a9f870b08aa1b04327844505e6474c309916485e72ddc2c384b102a23de471f8f0a84ab44cc7e8913122720e9482841df83aa077a122cc05142a01dc55240c78e4a36742638017258215fc06341798aaa1c62092c395031e04e42a493a2818f1e1c24c402780ca009c06340cb8bd206a411a81ee80174eb430586070016049406592471a0e05e46b0935d01ce34346958cd52a0a225c42789111b9a346c2248447001e18ec238950f0af6348a0bcc12501960bcc09280cb248e341c0058d2f0c0e21644338d0c819709140bc935100161824a4493af10b2154c0658255063a38947138e1f1ae61294a828dfb1302225a18ec00b2a06246c4508369063a36fc717436980163604a828e3c863b002c39c81790c0e182418e84a51afa35bc293806f1ad509560658179275e154ca44924726a2002c30386091ab635546a68d4f0e7212942938d4500de3502065c179275e154ca4492470016181c30280cb19b2356c6a68d4f0246540c3ed84a5122a0da46a240cb82f24ebc42c82550246032c9d7855310b2522400586070c0a35cc6c08d772a061f6c25289151ade0da64988dc3036e178a065c17902464ebc2a9948900160da471380cb1c3d0da61d080310b2206dc93540cb82f24ebc2a993530c7a52249a8800b094a0c740658dfa863b181c43342558016181c6748cfd10ce3372122c545275d05e670c800b024a348401f817908ba112430393530cd235c4433825482f3159c29186891c2104960928e1902f212c47094179824a38640bc8e11095210bc6fb4179896212dc7094125824a2664473800b02f21a2412284b11a9d091600588e71332216409281790a3e24cc29583a10aa623b20bcc8590a3e182c2e193f7085e15642958d4526ba111c073844902f2380431f8ced0026225c29f884f1b9a15ec3f0412593320c74473800b024a37eca81891b114212c46fe93f710b235140bc8d6e824b266418e88e70016181c037885911d60f2c48b88ef0a26124409284b1048a387c6bb88671219091630486050bda17ac4cd41258a260a3c48b8859024a540c48d88a10962157c2b38d7702f2353a092c58b1bc625cc6c8824506d2389433086830c22142435a855f024a16f21b4c9731b22091430586090ce24e9c2328cef008e00e40d8923d03060da2477c58911dd245e304935d01ce148c712897719dd23be3a3885911ce02dc305860911de492465a86e70646301a477c06f016e1824147850b0a1a23bc48b8a530dbe294248bc609017e2d1c36f8b4491df17a490f823529c50f2e30586070c1218141e58cbf1966142c2868cc1149a1b8c36f80bf181e330c06a8b40879701bc1e58917096223ba48bc5890a4523be3108e1e91d7216447788eb1142245ca8184b10a56387c0bc93f71a990f2ea0c86070c0a32f4645858b19960f2c571499b998e2d0c36f80bf198a006452749998952239a4b9c60b0c122842476c60b1aee25cc939431d8a8a3584499800b11ce182c923831d11da35dc6a7817912e712a444b8dfd109e01bc9ae80e71bce38bc6e68cf291db147c6b0924711d24d7421790611e7e18fc009853f0af626644b988ec933312a429549738c1605e425488971c0237846d38cec863b239c00589330a8a3584923860912e6152c70f8d7326ba05e48308f3f1c4a12a444b831d1bf62606427806f12ef4e9c6f149738a463532499c4b111cd23b62548d4491cf002c473854511da38cc2a692471ab523b66b08d810016182c47493f726ba418479f85230c7e356c71e801319fa))) (q (ReplayFast.packedGroup 6 0x72470586f50b4227bc2b287ee806b010415a803301aa0084a84809510821dc43b787690f621e0401a87c7062208440fb8e8329de4bc428c8b13143900d60208067006623043d88eb30ed2210401095090ede1e0406a8095006a2d645c185070b5500d60208067006623043d88eb30ed2210401095090ede1e04952877101aa02541c085c501da1fa48b981f729de146401a40ed871e415a005c00b06cd038600584b4819f002c4a440a380162172041c00b040101ee005885a80c7002c4a540418146020c031803300821dc403d8021019e02dc41f9225267e0d4c28181c7022a4ecc07480eb081a18945388abc819f00cc3b880d500424cfc1a98503276610045b1897e814700cc0208771012a2ba2041c03300821dc406a8c3080c70354032803300821dc46184041808200cc031884326b21fbc66f40638b6a020c031807b0066008405187eb03ea54243e183a70ede4ab415c82c104ea4cca051c03300821b22041c07b0082035401995090fca199c5b187f10fd607da031c0d500661c3c02080211a52542444582c1056e1a0c3a1950a80830104010809500c6020c39185188107020c02080d5006619f49ae81c92a121db43658a1c810701ec020867d0066197c40d88131042020c3b883c10d35020e01980410cbe481a03dc0330ad60102031c0332a12010432f94ef0df6299a020c02111820ae443682c0806b0e3c1bf839120a644340208fd28067035401a93f7006600d42fb802101c2018c0e78d6115e100ce01a807b03c6076401080e100c6073c2fb8033012a028c0418193157e1e343078d610571020e599808280f700840708063039e025467c833d1666033c04a80210066038401a85f700c6073c03d80ed19f21a44077920706a903be5f38bc913fe1b5c5f440ed99f203b4348836b17ce2f244ff898317d103b679f82c0819f234c041c51d01dd01ee01a85f71ac1018e019814f006a17dc2da40358066542404a87ff01e2109403d803524be3afa01ad31f0066230401a802101c2542472b87ff019e073c57880950faa06dc599851d00c501ee07095090066395c3ff931f019e109407888c100f60dd41bb8c99057101ee460803500420384a8480331cae1ffc98f80cf012a073c5788285036e2ccc28e808a806b00d4085802101c204a40e780950a32484c8a0913d09623d4201ac7ff010600d40ee81d30042542403d88d701f501ee03d821a810700cc04188c10022490c16040838ffe109498f80e10066010c0ee81d301064dd40b5817301d9020e31d863f24de334c041860e82e7262c041416b83ba074c414827301d904a6019950910862dbc72b872881c3038472b812901c200cc98f856882534894070803302335424078c8411c29038608c832f023204a426c80d501e217dc2f78021012a484c6b08d111a2644bc88d905301c22232094c5ef1d0612e467a411981e200cc01092fb07e64c82078c021012a03c410b83fb0fda1fcc2f780950a2612e43bf8c19160e16140b940f18fe6109421385f7250e1ddc6b08021012a484c0f581e9084e100468493d31a2603c44ff40cf87f62dbc66f408b871a414c8868fd3124e0a04784407b80b6222a019c0330216035412d80cf006607a498f82b51b1e234a019c08b0066210c42086bc806704a472b80d5011605d403d8033084a04647e78bf7056a374400e86a11039046606a803300f6022c09487f702321f0c0ba806515e2109401080951cd22ccc28e818a8233542408c82b48253028c045c08b10820ad2045c0d529e605ac0458067240a37641e183a300f60194400803715e204a20b5c16b1bb20f0c03d8033084a100406a8021012a170c3f6817b1352312c15a417b80ca15dc8b98af1161505ae0458bf700f504a603d80650066109420080950faa06dc5c78b8312562364466812902d6122c2a68c7482e70cd40e887f68117008401980d502e64b840458eb282e701ec03280d525c20254010803303d62bc42008b8f1cae1ca44f2416b80023f2c825910f0cba15342d98e2d113a066c42a4129884a2e0c200836524be4a649178b8c80f7035401081291c161bd403d80d50252008470581c92a12007c08c835e8253035409494f315e104a6019840101aa008404a89ff17ce24ac470893f012a2f9c27e879881e302545f385c309fa0672019c0d5006603c408ed4f306a903c606a84bc806700cc55b80d50042498c81d40338ffe170c19e80d50042025429880f1016e4b8440a81f1023a0d8ca0480a71aae35a401984350d6e0a240c0411d8a6227fc5f38bc9107e1872078c0d501e2082c25e40f187ce033e1aa84bc80c7414c7e98c8f2285008603180210252033c3ba8771056a034c3f281230032118a067c0f100c6008408e80c9019e048c06982330ffe395c21281d502d6172496f935f274a18ec180926e82d70084031811d01e21ffc3db931f0192033c0b586450c7e193433a93a882d703c43ff842500424c7c031811d0192033c11987cd01060f0c01080c901e24c7c0678063023a08cc3ff84250f9a020c3db81d51cae048c0698095186e03b40c1833f1ba2165a094c12900c6008406480cf023a03c43ff87b7282e060c45141298042033c3ca40f180c600842fb80cf2a12032408e812903ad00861198095004217dc07383ee804305ac212840101aa018c119809502f6) (q (ReplayFast.packedGroup 6 0xffc6b0805306f2162c09a805503062a9c1e28c2280ab1a4400c80550eb62b348758bef127623cc23e8481087e075c7e38fb9032a3c4202ac1d7073201948db90cf23a644147cc809900a900f60e981c90cc200646cb910711d2395c33e935127ea30dca948193040e363c38281810e0e0744029833b007a0c5c03581d503ae0e648cc41d7879e09020eacc11232e3d9c254918083a7198400c8d97220e23a433e935127ea30dca9481810336144a0e8ce5727ea1c143e783230bb5066e33080191dca365c88388e91cae4d446c793f50e0a30dc3cf8181120621649ae8a550e660f6c57885451925064e9a88d9703020fba0c1c34f0a9d060600c87bd1dc905d6264851282e7175c5db413da5e62d4c15e41298a6a016c09441158f6a07843c8827c81974ebc42380190b1e08249a88728818f15b42b887f6812f0f7c28487ca80fb474c3a691e680af15942af91fc809300c406340379e5a3c547cf9205018e3e4201acd8f1b2e1abc35482850032542442c924326a24d74a8d8de9275a48142a28b6f027a01f402b8049006e032c08a80350032032c08a8097094e12c40b5d089018e4032065c32317ee28542eb85e10b9e283c53280cb1419025e221804b100204e40e084b1094e476403791bd009e0454884809703b5045600c95092492063428a8509030100de1428d971b1e216492193512a364eb49ae854500fa015c024813d0e461c94a848de916de481435786a90e1605ac01b81731f3d00de01b81151e5905ae7878f2702d63e4a0b9d50916de4d742a2935110b21abc3548285022a012c0c98f2e822b00643ed8659094a00dc77f8f1d1e46019450a839906461cfc924851502e900de06380370229015e90280571912398c72e8e6521da393202bc05709623bba024c07d027a1c8c392935d0a8a4d446c78d9710b248149d686af0d520a14024804b006e05cc7d181091dfd05ce08a810909623f6a08ac65d04a222744b695090e163c543ed84550c261b0408a8f04809301f49d6935d0a8a4d446c78d9710b24814a8d82850e1601240b981831f3e3e4c0c9c65b0249060e08484b122a905ce5f9905c80930a140b9818302721ce40c98f2d0fb619641cc873f131e1744024896a83270424a894183a0aa04247934173818e05ac08484b1228d05ae2d9889d12da0e847a98f910fb6263c31a806508a9031e2d9889f10fa225c48883a11aba543c2e9926080fb4d446c78d9710b24eb46f4951b24860f6c6c6807d257a264c0b98183031e25e203ed35d02d604f428a88592a3637a49d69243001e151406393511b2e36341ed84df003200446c792050d660a140c98faf20463ffc7888def009e12a444f900910c6492403e832307b2284a0c9c51510b20f6c6cb9205050a064c9c68f9923e6427c8db84a9088604e432d9401009e474c44b924902ca44120c9c8592a122dbc0c98f29213a425c254896f210a41d4a6d8497256e29ea0c9c3db050a006432e83a10012064c8f88f8d095227fc26091c6832716cc44e896d074219741ec814c82d72164a8d8de9275a490c9ae854526a2365c6c68d8f0d660a140c9816a818f363c3598285273a031c2b9909d23e247f481185b302721ce46704193a57a264c0b985b3112e24440c181390e72061ea53852c830745140848f8c82e73ca4084905682d70064359933e827b00649d68de926ba15149218011001e4d446c78d9710b24814a8d86af0d661aa409e930702e6295c0c1884b121605ac809908f23ca479c8ed8e712352290451c81390e720fc4229852c830738c40c141739b1e4d449ae951b1bd24eb49218011027a25a471880192a122dbc35786b30d5205cc0c0884b0307232c3d78a1c82e7363c9a8935d2a3637a49d69243002204f44b48e312a122dbc42c8d970d5e1acc0b9884b105a4cac465872d0dee3ff41fb8d3708660bd20b9c8590032242c9e9817329b6492495b8323183629920b9ca1d0e3e510209ec969003254245b7854510b2365c359851502e6060409e924503061454574418390b213f42e385d7018a31da09ec88f14aa04f41ec8b50827b4884595813d132d06062c3924502f7278c0bac5d90bc229720b9c5150032295c0b58a5b14ba28ac73887591f3212bc8fe416b82d639c427a83d1147905ae1ed816b09ea288a0b5d013211e479c68791db07b225e20a7c3f70ea504a602c87b6822b1114327410b872a0e1a078cb8f01e200845ca85d7022903c60858b8d171e2e4427d8b71133a2bcc2ec93b7126e24f445c896302522e543e28841063e2c2c078834b0786100434892f307ba2afc16194ef09dd04a65c88b8f16e21bbc579822515961862085cb91171e166c2e38129029e2e543dc810a829f2e3c5b8883b09f6185c49e896310820c7c58580f106960f0c20087c70d221ff47078abe82532e3c2e3811500422e5208acb9116e21bbc36f8acb1a05042e27d86df15e61e4c3c440fb97a60b2c68940f19636103c20140ef864e072417a40ed8b2e1fd42c940418c5208e201ac4a70962472a019ca7507a229a2010c8c10082035401980212a12025401a842501de03c4076851b056a53bc40440ed81da03c40338eb3056a1004a84876f0ed22024a7792f109e226a40c5883681e3337c0c382b481df00cc0208603006903b6a848e0b0c06168201ac033008203540109509006a) (ReplayFast.packedGroup 6 0x6ac172850d12824dac44b879f1222061a067c06f00963bdc8e991fb0d86033c0e58c86819f04e411d8d95112e033c3a0800103970734020c2e70082086a04dc55f275a04ac2a285530ace078c03e93530c7652a40cc806f10b20e4c04d821f0396129422d81a3200d087e3ff901b23e63bac8c887dd031e2b1a04dc06f26a6194442c8451043e026c0258ef7275647ea10fc859072601bc9a98651043e1ce43ed876512e2129422d88a11b2a39cc76080311299087e03793530ca2012c09c84a523ae3b7c8c282a507362322067c9110886225429686730ae6099c867409b888608ec39c821f00d63b148c08751232a04e4a8286c30136225c44e88950fb21f5c488896d0cda19bc29680cf124233349d1929b0299087e184898d12e2228494289411ced072e25291cc8333066480891e123b6068c8ee419985324d4c31e8651016e216422881990396012c8f58ee902720a9411582531c5a225c0e18911231e087c50d8e3b0a5e47142cd92a0843f4d4c31f821e84574d4c31f885912b23bc410fc1cd043e12948e2421fa6a618f431d821e8397114442c80b726a619440cc82990c7e18f431d87db039639d480a82a51aba256477881cd094a401410fc90f25421edc60941cb84f601220ccc29923c639c477191e720260a94129809b0e7204e47168897113a1f749d1821f122225b4a87852d029a066494d88870395018e4928062843b18e4289407d8abe154c095807d03bb077425284b11ef201bc7c141dd9f1a476c254806f238d01f69d6885908a2078c1308b210ace48142af85450256110c0ee807d0b12099c865821d095207c411d8def112e227c450887d045619cc11c806f1ce23b8c8f3901324c2013409c8da0847308ec22190091db2474c04d87390db2224a115d0c100de42ea10ec443240a3e1472f8f111f323ca479a806f2a0a04e411d8867009a483c7bd41dd88a2098425284b1043a08ac0ee8f2300de3c920eec1dd009108ae7c5806f1f010876786806f1e15077672782a529c2396c2638e5880fb4eb442c845103c609842b3855f0a8a04ac0ee84a900fa07c4100821d1dc601bc76c421d8e721514185864b0f3e12a42af85670aa6123444b8911294e0792100c1f11ce20e84037900883e3423c037908483cb0c74296806f0272404a0eed2051cbe3c447cc8f290272026c39c83a10dce0fc4068c0d126d504ae0ee81e30256079420d8c3883cb08040f281dd0abe159c2a28859275a07c42b984af095605467948f111f3204e401883a102a1085e11994e483e3080426f8211025904ae10081dd09be162431c81f101ee04ac108d3990c764f920f8c1dd0b12099c0f188591bb60aec0ee855f0b12078c0f886390402137c12189e9095612bc7aa420183ca07740f1855f0ace137c42c93ad007e4d4c31d94a909561cac10085890c72099c9f2887b04860aec6b680ff0a6a27a40db87b720ae453c7eb84151c7d080626f81dd03c61cac25593530c76190431e803f0abe216410884a10401084642c80670a222ca2100cc39067252a4160805f27ca07a436286b10b161c1c12c913283ef2d843b341f1a70618e20f7c813249d07a6a5484df00be4f949c7858918721b1435889b683cb07740f1855f0aa6137c42c81e503ce07a4255909683d3216426f872b03d21c5425591ef1dd60a7c23d81eb85822e920f4c4ab2289079e9a9863b2952190431e803f0abe154c9d6805f00ce4f949c785890b16376c08d86c5024248b42d181b10d622c0c4db94071cae11b452a914483cb07742af855303d1078e330868124860744007858b2739077642c93ad275e111c2248523100e52649ae80e7240a18ec328800f002252a4238857f0af6078c0f381e503ba07a625784ab1f19079e2578f2683bb079c0ee8711095e3e4c7879505113622644ab88510d3e18c40f480651ea507a622a93e112321f547b284d109a6188c40841e7895e3e3a0f2c1e5054a0a7c53f41e588a209820f1c52326ba039c224800f088e18ec238857b275e1144130847b03bb12bc72e41db8a8a154c2b381d708f647e48fa91ff0092409a0ecd3ad23da47940ec85450aa6159c8ef8049202d076622384490a4618ec00793f123bd075e7778e791dfa012477a41d588322c2453594d109e632320e9c37b1039074635d80350d69066e9c98adf09ce27620cac9471539064e83c80492325060e03587dd08bd06063308ee527aa1ad20bac79706bd057e56186df158d035e54586df150d03462d4852c80eb019403a8019132901d60af80d100ca019c03a93250aca159c06b906282bf382c0af88470a621514a62415f80ca007a06bc10b225a399a040c08101ae29b2030c3b300c105762eb8bec82b700d4497414f806a1caa077c4ed0989035e0ad815f157502060ad815d1639015632a82a5010100ee0b88233007500f600c8da90cfa365c9a893f50cc2208400c910711d230dc0c081752a52363c3828aed1cae00f41dc83b700a60154a08890303360dc48b681c880ab1c14191843301dd00f600c910703a6072401e828b0cc220846cb88e91cae064c10393511b1e4fd43828c37103610b45d080550dfe240c42c951b029d015633080191dca365c88388e91cae4d446c793f50e0a074c0e4803d051610b40c086e90cfa30dca94821d050a137c37580d70e1230cc14b86c11c12))))) (q (q (q (ReplayFast.packedGroup 6 0x376c77782a502a21bec05294fb252a211c06740a5804e522400288590136426401b91f5275e00646ed8eef054a05449d691f7248e407c1d091f126a61904328863b0a8a00fc03784cf0196033c00b80a5014e1f9c020910123261ffc17787df14aa033412240cf81b206dc716813508d2008a013c037248e026c0028859275a00b4830855f1e7e003c00884470a46201c31d8f9123ee426480f91f51dde52a423895050afe227c434816502021bec0b5806f099e033c8e59193013206fc013914682d71cbc03841659f2218848ef84a323961344311412b987214748ef4101a75a2164002809b006e00b42af8f3f20c2003c00880150a46201c223863d248e407c31d847123ee47d477790992a0a226c46182a51f22451c084812b02ca0ca40808707068a1c5c8ef851d118e15820b2c2df021a41ac300412ba28e0c8c0cc40db89f21ba2017c04d06560c1a016c09b000a036c016802e806f078c9ae402f9f2212b48ef806f094e472a016c0db0136001442c93ad0a4615142b381e3005a099c1088e9b240a00dc0958fb31d22429481b8739047a01340178139088602644298e3a8257148c2b388590a8a00149d680db005a084404d81e304ce3a6c01b92050256075a0a8c0050c72087419c81d88257148c0f185670a8a001442c93ad095a129c0ec806f02d500b629181e30ace151406d809b000a21649d6802d025605447cd8e63054a00da0a8d3ad10b2001406d85230a8a159c0f18573005a04ac902815102ca129c0b5d1d523b20a940b54165a75a001406d85230a8a159c2b9802d10b2078c095815100de12b48f482a503b1054673c8efd074204e439c8877178504ae79684a7005f422403784ad212500b629185890ae6078c2b3854501b6001442c93ad273200e402f80671bb619041428217025600bc7968fb3005a12b4253909300de05aa095cf9f095a129c8f6806f23b100be14280490e72409c78a802f0256225c488852d0a5204d42cd859d004605ac05982f90646130a095cd0b1fb5036e04d800510b24eb47cb909d23fa47c429187390a8a159c0f1902323f20e8409c80db0ae614b448d88a11b2a16cc1358ef481b704e42218859213a00bc11d8267042243348658ef5009a16cc44b891102ca2134a8791030132166c0c691d0813715ec2a980da800f00149d691fd10b242740738359087608442a2902323e215cc4d6400590b24eb4228812b000a4e6407383591e7e00e402f8d97087608446ed863b0c7a19042a2846f0ae616042c4858b0032001c03e8217013601bc3f381ab04c21c4c1498151095207c48e98201063a402401883f0835700140738ddb013601bc9d6812b1e7e08449cc863d0c8218ec02f846f0b0216242c5807d14fa535204dc00506b23cfc0738ddb00be4e6432093ad025610ec108863d0c7611bc2c085890b1601f4003857300ce0a142a288591906026c84791e71f0a39c4254873907e2079204dc4b11e4a3e2c0248f0c80fb03dc033805f0072388c36285a30d6206c426c89b71cae09646204007800a039c21d8f3f0256077471181e6800b04ac42c93ad000a4ebc22384490a4652649ae92050c76003c238857b00fa026c003835503563d947c18f8f1cba3d4c3ee806f054a1c4c22a86c31ef106ae42c93af06aa148c19384a9035601bc77091dd025a1cac9bb913a83570c9c8988199858201d204dc12b000a4ebc2918807088e18ec224800f08e215ec2bf94a9002206647c184a9237e243c26881dd0c46026a0ccc12b000a4ebc2918807088e18ec224800f08e215ec2bf94a9099e13340ee80cf8c42026e1fd881080fb47847c9806f09524732003cf27211a01bc2549082800b04ac42c93ad0abe001c0029095213e01bc252908a800b2164095855f000e00140f886c30ace3ebc0f1909b0aa6026c39c854520ae0194389807d20ea0e7c3ee83ea80fb157c42c800720ae04ac847821d099e3a340f1909b00fa4d4c31d94a9007e077c0208203290a06ac18d81050582410c5978291206500162a9855f000e026c0f1856702562164002806f1d1642444e78fac800b001c0958859000a1294840400580fa00fc9a9863b2952033c00381e310b208740ef84cf0082129410194851d12421c82881ab063604141608005165e0a4481840cf8aa6157c03e800701364d4c328856710b212947448fab2aa641c204dc12b10b2425c846806f094a420a003c07d26a618eca54803f03c6157c2b385530a8a04ac42c93ad033201bc10e84cf0136077c0208203290a06ac18d810505822cbc00380cf23de3bac8a290ff0522431a067c4a508b63b5c8789131052242e2003c09b00fa00fc0f193530c764eb409585450aa6159c2af94a9033208742678041290a0c6c42c82c1165e09a4172806f0ca2033c0e5804b2802225c4559239094a475c89c90f9000e42fa0e5c0cf013601f401f81e326a618ec9d6812b0a8a154c2b3855f2952066410e84cf0082521418d81df10b20b04597826905ca01bc31f87db030e12948058e73005634fc6ae8897071622ac91c81cd1f6e3f040038fca819f4eb409585450aa6159c2af81e300fa4d4c31d94a90332026c01f821d099e0104a42831b03be080c0d5885905822cbc082863f0ca2033c0c390211cee3f5c7e382911f710106a5481df0081061e1d0803102721ce401f8203290a) (ReplayFast.packedGroup 6 0x2efc2dc40278aa6157c91080650036001442c8c170672065419140078e56001c032801b000a216460b833918722ce482040078abe159c2b2801b000a21642c78007108a360ca0d82070e56395c3fb84db292a2cf40cd8a93176a3d040ac84ad2045001e39588590036001c27c84f7004a4afc4324007803600143748007183233d454980270946473c8d085f92109009e00d8f96804b13dc2708cb907b22b7a00dc0251e7e4d4c32080e70aa600fc002863d004e00bc02c8067010e1f9c0919041003218fc61793510082006c02d895500de017c34b80c30b1e2c7caa0405f98b6315c02f8b1c80df31945918c7300bf12142e891c080b7001401f9351004a30bc073855326a618fc320802700b2010400d81231e7e18f4017904106722e9c061805b09ee139462b405b803250ba00dc0251e7e4d4c32080e70aa600fc002863d004e00bc02c8067010e1f9c0919041003230bc1ac830326a241941c6845711ee0ce459e871708ea2e9c6c18ca719622b6400d8cae80b3009c93580248083019c090811b01221a643be8663075a3812017cbfb2542019c091806f010e06c2013c025185e4d440138019058d009e0db802526a6190431e80e70aa615146178f3f06b200fc1819351000a00bc03381230242046c06482850e961df403786992542009c045804100bd009e0128c2f007e0c0c1ac802f26a61904033800502463cfc07385530e9601bc9a4828501a600840db86510a8a0194013833917be302c5d38388804f03140138bed0b9e2f92020c4ab093e44da017c02526a618fc31e865101ce154c2a28c2f1e7e0d6401f830326a20014a0287a9008248f446b805900b604a4190802f046a1dcc21b89b325420c1416d88bf241901060498025a6a201f4a44809b007e0c0c9a88859248e4ebc1678eb30aa60094020948f03c230e428e80c504f101062dc92451b8500960029351007e0c0c04d8859248e0b3c75993af0aa602849a9863d254201040128ae10e564acc104851309ba085495740259872147401240a1807e008498f8e571b8603644698cdf24c6121c2188d090be9026e04d82cf00324d4442c8eb316524ebc2a99489248e041401f8303000a029c03a80a500fe144c1b980a100424b3c24340a781360b3c00c935110b23acc59493530c7e4ebc2a99489248e00fc181800501a6029c28980a1244202a40f085bd041a06b40e940a9923a25ea050d3530c7a21649508dff0d4a0282053ceb3020a041c0628c7f00de18b2052c70d0b3e414a050c2c10569026e9a8807d90b20b045d382b480df16f42dd881b01524bdca6d402f80420a14a8483210f9200bc34e948f0412144c9228c3c805f06dc28e8c39005e25643d6802680bf3f5c8a7914b20ae451432a94d2808309340b98bba8063058c8fc402fa48a27e440d8356804f423c80992cb23b5009680991db1dc6478c4e791e6802f0f7c1f686a0801343ec5e085dd1761001e00385d11675001e59a8ca8800b002400b802726a618eca5486410c7a4ebca44803f006e4eb4395800500be08446ed8121271e046c2d1858b08ee1c0403e81b105ca07a40038e5714a900160048037000a2164012802f1a2a0a7c73f402f90b2001401b8027002e0024012872b291207641608b28804b1cac8508e912aaa416ca3e82ab03d5002600b8009004e4d4c31d94a90c8219449d78545291200fc01b92470136001442c93ad00de388c10e84cf014a0094020948505ca0c6c1608b2f00621ce401790a11f663a448449047206e04e4014823f014100be9d68859000a00dc01392470136388c01f93530c7652a4a4493af0a8a19443208009002e01bc0528025043a133c020948505ca0c6c1608b2f00623a6c0eb81870056409c7ed8fc9005e3eea018ce9b1dfa42948ff91552212434c015802e804b00948fe804b233a070c05340258062009406680cb1f66070c84e40cd9cf2070c77a40cb80620e7401287390ffe00ac06588751aba225c0c1841d122204e406840cb9d360a9403491f90fce2952052c1b703be029c0128031a0f2466c76482a501490096012839d073e3eca012c031204e3ecc73c818300560092018c031213a554c7484031827200c4716894d23f20a9477a40a79dfa42948ff804b233a0a9409c86a2802f009c9a9863b295218f49d788590b1218e423880ff002e14343148535102a26cc0ef832101fa33ea052d197032601aa00bc639004e4d4c31d93af0b1211c407f8017042252a431e9489007e491c31987b7046a1dcc31592a103dd002601393530ca218ec9d79489006e491c04d800510b24eb484c901f00121624133821108e23a6c7778047014a477c0ed8d34814b009c04d8005275e00242c48267219200dc8fa82111dde216484c93ad23ee491c80f8e9b0b66225c91c9327074618e49a9863b08e203fc2c794a90c7e522403784cd0c4e143431486850a6a077ca4889f913664b62004c09b275a001401391f7248e407c42c9099074200dc8fa948923e24ebc2a280a5025600240378e231dde451c1609505054a01d444e80d312da156c316862f090e1e7c25d4009800a026c01380a5025604149d691f7248e407c42c9099074200dc8fa93530ca24ebc2a281e71dde0a940c78008814b026c9d68005004e47dc923901f10b242641d0803723ea4d4c3208651275e1514a44803f0032)) (q (ReplayFast.packedGroup 6 0x328c157863d0c7e539c55f877f27d2155c4c8409186aa082c53b812f0c7618f43e3846a80df020c03280670076022400c8401081a104c03782bf0daa1ab4591850110821f1c37191410ff2098c94e406f8802020c03280671b2e0db401d801900421daca4f850100dd020e0338d9706da00ec00c8c170106022c1e783c517b20bcc9d98401012200843b5806f80de4502048c03b1862020c00c8c1701160f3c1e28bd905e64ecc3c88d970daa21041d8408b80322a3c55087991286238c048802114ca103c04593b4812327845528411263a022e1de82551521020e01d896480fb4f4c63d818a80df1d2c08f8123058a222201dc01b00ce365c1b6803b0e9602242249247101500ee01d8067011231ec03e84330daa019c04482370076022c035806f0105022e6a483f902de04fc10780f5103d020e08e8a6480df054c01d92bf249201f421986d500ce022403781590cf253cc225866522e101be0a992bf00321dac0e291832242019440185e5111900ee03e80671b2e0db411b80870112006400d92bf00761b54219820b14ca01bc106820f016206c4390806b010605643b5888d2305020e00c8aa114162a5a037c03b003601f4219820b14ca006436a92bf00ce365c1b6808900de347c668806b1006020c0dc81c503921dac9d28b0081071794050406f80fa00ec2198d9700de022c048811f0bca05c4041406f8076006c03e84330416299436a82371b2e006404b811f0dfa01ac0e2806f07061daa04bc019161a50a2048c01b00fa00ec219820b0bfa30c2045c01b24a500ee00d80671b2e0db404380890122047c045803b0c42085a045c07d046e006c0338d9706da1d2c048811f012e10ac95f8087011217cc405808b19a2026c1f680a50d1254d2052c067011202862d28494813710ac17592e4812f11642f981f28123006c11b8eb70bf6039c045c5f30f7d020e00c86d500d62c344f6407d804221149d68b650be2039a03cd3ad0e8d01be08f8123024e1a648ab81c11eb9016e4238015250d0166341866103a101064e2836113d900f602c8041007a2fa2020cac300820f64061404180822c8c02c8a2d017a2b0c6828c6d0f2215a43838c650226317a02cc04116463414636826d0fc6148401b8a71104207245f48c6504e60ed420984eb0ebe445c2298c5e80832b0c1369509008203d43f180370dca2084a24827307762bb46cb88b707b2377a020c03d1a262fa45168d0518da2b0c0bb822904da50bc01080c319021e44418934f10661e9c0a388e118be24fc03b915901de31e463288490e0e0d0c97983f50fa21a8201eca2d14e23194075822d0a420b2c6288d0518da0b0c13682ed008200846408409285e00f406181a10f2220c4639856924be206c71c85b0808328b45388c6501d608b429082cb18a2341463682c304da2c8c5968197007b2b0ca1781770186020c41888d107c500de5568256805f0d3421e4015a6a219849499399089621642238011002a00bc00c80350e461c949d688e92a3600dc01f803d00ea0b745788a7f29be2fdc03c403d8e461c9401f8035064e0c8c01e80410d9a163c2848336808300fc40c932f06820854517403f86be11840e8403da2ba0d7ca93402f8cc2111c017858f005e1984225801126a21a4428e8513007a03dc01f90e10d7220946ff849b008240f49d69293088e1474588805f0a3a112c00888592732137c02c84cb0d2601d457683f71039016626f805900b5017e4208eca80b7132c1d4405998422dea020c661007e209442c93990f3900fe01786ab0a3a00f4289866108960054008800f007e11c46ff87b30f56025a01fd4f9005f216433093991f61009e257829c804b001c073935d000a4eb42248909088e19ac009863f05aa14fc2a0872b14b216343a38025004e1d5c27c84f714bd009e27c81b4804b13e427b8a60800f15942a9855f000e009400c80270672163c1d7830f1096080c017804102b600fc4424041807e01045198a37147e277c08b8485082e12bc110404189ce2cc464b8f49193d00fe27c84e113a62912017cb4d0b7a004440d92430e4d009e012855f0aa6001437d935b09b6083c013828f253e1cac10785bd10320854a84800529d24aba013c005004a1bec26d927f015a190c31e86cf004e0d7c0e840278e56009601380251871009e0128339000a4bdc410801b004e006c2a9855f000a009419c904125ee2084409881b005e1594352402f9b2e490c05c80110b7a1f2a013cbcd255d00962af80050b1e009c9e1881325ee009401784e515a60f6464e40278b1e009c01f8a3d07b2274201fc4ff005f32bc1ec8ad8804f13e427b8864800f157c2b38565003600140038027005e216440594ff25de2a4c26b8bb5007e127c2568f7e807f2a4c4a88f40805f009c0038065034a305a013c72b000e4cac01085670abe006c0fa80050cc2490c01a833900ea548c26d84212791001e2af801b000a001c6cb88590cc22eac0138035005e0ce40fb9523049e0b845be850f09f205ea017c007004e00d400d8bab0cc2157c2c7830f265e081c92880db07ad009e00392430022006c5d588590abe154c0028c390b1e21e4013849b0302261c1ec819a804f488401740078abe154c00d8005000e4884395802710b2163c017c02f007e251c95f81950646073a01fc02524920c8c169402f8b76) (q (ReplayFast.packedGroup 6 0x143cf858d0a7e00246308621278101f600c8b29046e01f202fc1ff2631000600083970191002602f802100be170c06f800901ca06a411a920281cb037c0728bb30b9a2eea072c5dd0b9e2eba06fc88301be2a2c070c3cf1729037e2eb8248814f0f64053405f81be017c5d68af70bc22eca06fc05f1692038406f8a6281c3017c5a485e101be2a2a02fc0e101ca177c077862d1762017c35340ef81ca177c2e88079175e2a0c06fc58f01bd03960708afb01ca2bdc2e6807915f1039607280ad07b2298a075c015268d0396070858f15f503862e185d90e7a19fc3e28a630fea037e1ec80ac81b71e0c2be93d681b3436c0c640d18822102462840cd92263dc2046c0cd0119009626f80248093151c02440cf89f220d202fc77100bd007600e82e2819b022c0be40cb908237ca064c38507323e92000c04b07060002028c6150196006406680cb2a12033c30a833901ee03242e184df035208cc068849100a24bdc40d853901b2373c09840518192185419c84df0b86032c07b80d1092206a441c8233019e014406d87c5245e14e4042864701b1036e30a833909be170c06480cb01ee0344067823303520144248801901be270c0b680db246621ea06fc0cb00322c92068d24f10364f3a067c0cb0032032430a833909be033c0d4802101a24bdc4db849101be270c4e085dd1375037e11980510b86036c2c940d98c36036206dc83901ee05fc2d180d881a318542e180c90196033c0d4881b248a14ec06840d984661bcc69240d184660ce407b88171071033e06580190c2a03362ec84f50e89032e06486150672170c26f8c39019603342ea8140819b1f1437d871b24f6123ca84876d078e1caa065c4fd0bae13d451f40c989ea13f427d85c7146e006465340bd853a3e6a05cc19f0e3902d680f8711203902c62eb91ac815b4dc454440a7950e2a2434b8a80814b3e0c8468c610616477a04cc859013102861e28c4c813f0f3c53a409b8a3a002a04cc0350581024e01a8092812f211c9c189fc81230ac491e405588660152047c065183a38840459474811b0194a2f8aa08117022c0e480750fc60194584408b811a023c0328a9f00322a8427d808a811f163c047408d878a0232047c23701ce22f2046c1c900ea1f8c032902f1521020e01a852481031a5c018407d89be00646dd80f70289001e26f800680c7024c91e805d185e0ae202ac01b10b20d546cb885900720c9c702805d01060232015c1330b65003632f81d0801702847e9809100aa10bc005914326ae2872005c09720a601f47568029001a0a14048851f074219742d988971132213c428802b227e0aeca079125001611e4031885e80ab024424e800d00fa01548a182c1006a1ec432f8fb080ab003414280a11fa6414c2d9889910a2225c427865d074244f42a6807d1d5a00a4048851f000a4494015913f0016015423c806399ae4e9c6e68dcb0e6e1cd43d18db50dda018a015d51b01210036048951b000a028404d80971fa600347e985450101003689f90530cae08ec03e827b1d5a449423c804f087e00a4048851f1b2a1c3442f8897113e226411381570312213c4318851109a0034072809f01320382005c07d1d5a44fc8298d951132214444f8863112e213c32b802b047609ec048851f224a023c386843f08f250d46e68dcb112a00343d087a30de21b0c363800a8137026c7e980a180860c54048409b80fa025c829815301422a6c04d85530121015623c8054814302442aa809700fa54ec04dc29b1711025e24e80918122025c2b29142812f01f4756809710b2040c829409790b2414c32e807d1d5a00ac44e896d113e21f444b891122761ce43aa80910a8a159c2af8fd3153636b489e4091a27601f4756809122861ce46b09053005619749238fd3153604e42a58097112e227c44e891110fa25b42978167284e166c0db85d30faa17fc89e40979ac2414c048914300fa040c75640919ac2024403e8ead20a600ac14d818f26ba44fc701889f10c637940029124812349047e940819ac254ea03ecd9726e6450c61790530cba0d647e98399007244fc70187a5113a25b40a68805227501be04082a8807701bc01d808300ca365c033801915d20d4c912943709ea1b8c8a091510a261a5c53880c30c4a1034306406f80fa0084041806f012210ac03280671b2e0db401d80870112006404b876b0136137c19c850101ee349c3a4409b81360f146c380670032450428993b3188e31e45388c270e39026e5608ac71576175c539409780ce1d2c0108065011200641e783bd15de025c26f851302461e0c04d8a71246202845758ae715621bbc1a3871d12be25740fd8ae311720cc424882c3016902860ce85c307ca12449dd409b8eb63cf4568409780422bbc0328067010e02248a0833915ae03dc69384f50eb502460328019012101f6037808300ca006403e84330123448457783cf0ed501f6037808300ca00ec6cb80670112006404b807d161a446c56683390f2203dc048915f08ce048427480de80fb025c041803b08521f1ca79884100ce365c1b680891c0a01f41098339013603dc1d5864909260f2406f88fd091e2c0a04bc8410106019c6cb836d0076021c04485130246047c093809108521f1c9468783012e38145fb821301360eac16c82d70601026e31e90610ff5025e420806714ee) (ReplayFast.packedGroup 6 0x1a4405992471e1a16cc44b891101060e8432e889d12da09bc7c1823b0a9a3e142178f771f12110436180890117039c3464089a81e15ec7998b9b0ce64c3c7af40838166157c2a980c11f0901f601b82f6806702fc0194003872a07042a680030b65014601b800a8077195c343402b8cba00aa01cc02d0036370401d8039025a022400384488077006c016803b025900de3748083005a00dc142806700ea370406980b70072006412f83390e8a01f41ae8cab192220fc0288197080e31ba01bc0830dd2022c05180371709028e04186e901160f3c5408037806e1d22041c0a3010634c405180830add028e57a83cf014502ee6b080e70581020e374803526c21cac04182cd0dd200d49b082b281472b641b089d08073006c05180e70aa600b49cc86650ca2039c2a28d9710b202cc9238f3f000a02ec0648039202e477c02491e4819300b4059924710b2320c17280bb04a2225c11d80c923b6478c73891e72352110c6ae87390ce23462064c02d0e3e036419140bb9e4a424c258908e8147006c016812c80d710b43b1806a81031b540d3828680fb1c1c9f9405798e2409a016c859002a376403e8513000a00549d680810d4a37fc923802d10b2015c1608019014623a42af842f0c7e164c2b08f37283223d49f4800101e1028e0168859002a0b0404080090032029c03e8513000a4eb43528dff0906078426f946d04922f5449c88f909661b7c07080d681032164016807d002a0b04051859880af216400a802d058201f404085930abe00549d6859703c203b442c802d248e37642af8553003200241b98057204647e477a89cf23e102069d6800500fa144c42c8015005a137c00c80812412120c16080bb0b32122474a88d3105637640048373096623fc47d88e3127a185c5428bc116d208a43d340bb805a005442c82c100fa162c051c0bb12f5020604080a30b16006c03e851301ee00b400c938703a9028e040857310b2006c0169247240a001400a81050892111c00780110c7618f416f82831cfa0af4178892c8103001403e8859002a00b44b081851312162c2248447001e18ec160827e80fb00b400c850d01e6005403e858d10b203d431085890892111c008863d0932020203ec859002a036c00d850d005a188431393ad00fa163c35287b503c2112429184470f1a1e2c3c8800f0022004c31e853f050604f424c80a280fb1884002885901ea005403e80f30036143401680190192020616080808193492416080c881eb00546ec407d802a00b42d3807c81e703cc4428859005a005416040f38036143401681f901e62bb4424885901b600549d6868b05824d3c98540a3814600249e040db803608dc016944c819322145de801e8103029c00480810159017e03b805e81672164135829a815f04d40bc408781ea344a042c0e906a24ca2016c03b005a048c491402da48e021431080670112091c0438123042e30bc0164055a10a42742548f28805b019c044844b0c7a18ec0168123023e049c6cb805505722b2448384bf060102161238067010e022404280b3031a1b4c3589061023e091c0338089010e008c093847302fe05242de880f01f9021600c800526864dcc6cb86a500ce021c2898019000a4d0c90480af048e0224042881b0b8200b4091859904b2032452a94d48193091c03380870112048c093856729c902be56e8066810b091c9b98067010e022408f81271b2e00640a4877d015e209c06d857d0b2e1a940f093430b7e0212016c0670112112406480ff19ca047c093802100ce048c37e93730112137c00c8f3f089630bc0168e570ffe18fc9a184010f9a163c00c9437006618941a980010446030c34b8c9481ff019c9b98d971e7e395c3f180cb2449032601d824700ce021c044811f024e4b0c06482d10e61021604285830a85036e2a880da81fb4dcc6cb8819128903d600c808b125103be6e590e7129e139c6d340e588f2217a04fc01b1ba63be42588ef30abe10bc2918eec8067231401983d3013d03664a980d8801b0054a8488430e5a1bdc37c800d1bd2395a006cebb0019017e1178503292e017c29b40dfa3f63bdc23c91b6818301247c140bb8b2e0014a3b40a3a196393c25382fe813b07dc00c8b2880f71e9423c8e6480e71f0c3e088cf03c101b641e8361078a01cc46f843d02ee08b407480a307c201b2039c0e9107a0d8427f88711176258c1b788e5066622cc1a586dd035d01b61e7807300f6247c437806c80f720f41b08881124201b4438887311be259c06f843c80db08b40748177079e01cc03d809d06c222e41998901047e0f1427f883d07aa1bbc060836f0cee239405d806d01ca236c45488a7115e0b24975863704ee215c430813b0ae903963c2867b0af1037e11680e902ee0f3c039807b013a0d8445c8333078a13fc41e86ef018222cc417834b1b5622c445688d5114a107c99381bb032101ce11686ef107a03a4060836109fe21ac46c895d0cee10f4459882f017e113c03940c988464c32055c0ab01661372053cb91079e2a1a025c03910b2429201ccd970036029c7cf803900ce0a1483091fd248e012c07381c10a8a154c8fb810b2595029e32d8e8e80fb216400d82e511064d74223844901ce18f40089453025a376403e84990c42032400480ad0032029c01840c98892004c223863f01ce148c9ae88590036)))) (q (q (ReplayFast.packedGroup 6 0x11e006808b008b008442285f116c900ee00683d1011d00d600680888063003408f402b801a022a014c00d011a0f3c043401f895e002a00cc0190015000e9238859001a00a47ed801f1d6a063c82d8395054200ac8a8814301ca11ec895800b003600b47ac914d01d6000c0e0914722aa02bc0b0402b801a007c75a905b05423f6c9d6866122aa3ec43cf802b2a36451a014c00d003e3ad40188029050a0ab414a9151021e42ca014c031001a3f6c00f8eb5031e00a401a9151275a4554029849d27220e64859914705d2013409b40358d22011400f849d060601fa018cfdb003e3ad482d8395054237e400f8eb505423f6c0c793ad22aa497407c854b008e013c8a393a12255007e6cb8c2f20b6050c0988067050a3f6c09a813926e63cfc00d912b00ba45548a68f5921660e842d9854d0092070444b91471e1248e445a91130ac618fc18c40198c42022a006c035002a137c00f801b0032058c018832d0abe532c37d8523001a47d200cc00510b2012c01a84df003e006c04c82ad0012006402a832d0abe532c37d84dd042a3cdc006c0710b3200342d640198132012c1568009275a216459080190036491c9028005006a005400f870b021624d444c885100762b148da91bd065a41843d281212412003c0568673080a42da01dc035002a00149d6801910b2006c923920500960ab459080990012042c01d801f0e160c2c2548b3f234a3fec8d087a5037a41842af88e9015a467c009863f108e539c29f403b803200d400f801b013200ec33986711e6203347b780ad065a211c9048114807724d444c885100361c2c090803b0d3e01ec7ba404b806a0054959801b003e006401a80150096138c42c801b025a3a42025c01f0036006404c8035002a374c9d6861f015a1e947329433009500d601a93ad004a001c9ae83530d4a05a200fc149028a1bec394807d003621640548099108e0c9c00f407d815202640418aa9028a01f49c180990106027401a84c70842025c5f883c28107216400c8eb280fb216400c8eb3028a4e0c200807d0df6337c6b1407d813205149c18009013a00d4263807d0032006c3858d89275a020c06f805b027a02b408487a5013d020e0048083276602fc57d407d813a01f204bc1452706025c2cb40bd8802049a04fc01b013e02f2070c12b01c213f45ff40f181e203842738bfc8293005401a8147800e4d720a2c0a9013212f49248859012102a61728099264a02a41728145000a29ba0a2c01b17ed02a6054801b17ee0b9404c93248153492417292fd031a1f44285944727da051404c80a8828b0d7c04b412d8d2a3932078c4f909c203c2093c0a50da9026600c8098806700cc08b409385823acc049403182c602f401884a723a9049642093ad1be500369d68841001a00d439d80ca819f033c12480a5024a008402d8401275a04b4093946d0b864c72093c7c5024e172c98e412d880230540604127982a028a092c021014a10049d68841024a2c7462e85c30b961fdc3e28c5a819f4eb408c80cf014a0fec3c78974819f4eb472b8de90d4902969d687ff1e7e4eb43ff8021108202942af847e814b4eb46a9858d275a179c3cf8d61088e198422493af000a148c29e82fb0ffe2adc00886210b5e029436d84d5019d0486151812082032fe4080404b80963bf2092c0370b6d018691480608243195446e40b189f602c2076c47910fd03ae150812481cb0a9407240db80ca2a62067c145019e018a064c127079e051a02dc05b02420f3c08f409180360c8a02dc09100b6271a048c091002a0d6c1a4936107aa0322048c847006a4a1c92a803701220d241ad84e101d9024601a8091006d016e423834d00b600d406d803680b7211c075834d00b62dc206dc4df09da4a1c92a8b7880b7211c1e782a700b64d1a05ac0b52021033e06784e501b503ce27c84f701ad024604e812d09c213e428a80f2807300e404840838072020a0a3c0390ec1051601c8a4280e7542403940978072025a012c03900490506a848174808300e402040fb807203ea09fd50917e904f601c868e827754241864139807248f209ac0391bb504ce01c8b54826300e446b412f80722cca096c039179504ae01c8b72825300e498441278072287a091c0391389048601c8fde823f00e471a411daa12142208dc03917a5045e01c933e822700e44d3410780722882082c0391461040e01c8a22820300e451540ff80722732011d509004503f601c89ea81ef00e44ff40f5aa12193a079c03913e503c601c8a0681db00e450c40e18072281206dc0391465036601c8a2481af00e451640d380722832064c0391395030601c89dc816700e428b40a3807228a204dc711004d00ae1d0802a805b00b467340938e56029a045c0391872026a044c02d0a39018e56c83cf18bd00660448019002a018a01ac14f0166002405993ad248e022c01a8e7100360224045814f0032295c4f5408b9bd21caa044c01901261caa01ac0350e55020e0ce89f4806b00d49734051a75a014442c8f2480a33e2c059824b0cba01447c180891b1e3c345cb85b30106225c44e891112da09ba028cf8b2a360142044cf8b00a33e1c02880b3248e3c342d988971222020c1d0865d113a25b41378f830112028c2bd808a814716cc44e896d074219745cd8f5f28424dea045c691248e3c34041808a8113) (q (ReplayFast.packedGroup 5 0xca4022806501ee12f437780851306038c981404f8596003a026c04d004a00cc1ea807f107e009c024803d005a011407487d300c500ce027802a805313fc0068102802f005c113879f01d20d44377802b000a000c41e807100ee14141b7831302aa4b1443582650d2222e42c681b325ae01b45c5401786a2001e01580050106000a002c0070c420012007c01b0649001600280a5005221143ff87790cca04ea002c0050052001c0738d61002a0af409282b4800b015c00280170fd600a4422877b001e1e5200bc8450fee1f0c3a3800500c2005a002c033275a21140148747000e015c2238019089218ec007801104fe1f2c002920880af00a49ae80ba80671e443cd859500534eb4003884500663b2c2c48019001200a45838132806717c442280170b1e162415a8005003621643fb87c31cae3b2c13883230156043200bc019000f005c2c78095000e006c0198050802f005c04a807900de358400d800526ba018c0b8920509ca13fc04d81231cf24004813805701d901be037801b00a202540194079802e111c224935d000a18fc009890900f21502037c09502e24eb43a3858d002e1ef429180050a7a2424031806f0169005e79f88450c5608140988d97275a032c3ff931f1cae005c06e408b81061b7c050406580ca0022044c00b275a2bc402640878dbe000a006c00d01e5018e0068062810700340af407f801a029a03ec00d01a101ee006942880eb0034a184071801a318a020c00d008100f6006803c80cf00347d8405d801a03ea029c00d00a501560068086809f0034080404d801a04ba025c00d104901260068acc808f0034a084045801a046a01dc00d164500b60068c28804f003406b4025801a2b0a00fc00d1901006600680b28013000c006800900320034004801f0036009c3298859005a001479f8f1d1572002c7a68e531bda026c01280ee803312bc00c4027801a007c00480270031007e6f480098012005400584af0956006c7aa4009a75a00ec12580390076092c75982c1008a000c004801b1ead002600f800d005a00248a54045801a00ec1258eb30582029c022800b008e000c3d2800d0076092c75982c1014e01140058047005a006c92380491eaa068c7814049801a00ec1258eb30582029c022800b005a0c2c258800518b1011e006803b04960b04759802d0012453a022c711000500ee42c8045001600ec00187110072024a022c00d10b2006c01695148077216482c40298052003401d8003008a0f4444840458b1e0034045800d00ca305c92394f3009100ee0228047007601d44208073018d0116a79800d008a022c006804500ca305c024c0890189) (ReplayFast.packedGroup 4 0x1400f800d0076105c0078063004a01dc419802d008a03a405f8110801b003c031802500ee0084002801f1066009c03f82350b1e0034024803d0f2200b413988e510e2237ca27802f00f6100403e86bf003a04fc011804322d5009e1ea800f06b6001a007c0ff001e0f5407e400f804200ac07f8229004e00a400281050dbe003c06081290bc202e42c78030801f009c0108005020a1b7c0018021000a04140158055008a00d4051800f006500d642489b1003229c40644033804201140138005020a14cc4c280c903fa29c406c403180420114002804102e2013c035400f8802102400782cb020d00ae06183d901fd008601a802b009a04140228021018200c4019404d8056033c08b40338056041402680330182089408387bb081602c2018c02b009a00a4019814b00620114027c05d0a420322010c02b0042015c0834021809e008202bc02b0066008411880d5020a013420487bb016100ae0268361005500d60268029006a002a010c0210b860194a2d8061006601b40ae4021809a019407b8361151e00cc41d805f00660194547804d01ee0d84a2d806100ae2f2481787912892081437080bd00420204200883b03da02dc0e38bdc80db4eb408c406180ca12f202fc15300be2f72027c421009d015e019804d005208c4a7889371172))) (q (ReplayFast.packedGroup 3 0x34a001c661000e0164ab1844d0022014c6c793ad0002006c025868301220864001907f06bd001e00a86610096016402980651b1e4eb43d98001000a0034003809100f603c400581c90282112c009837d04da044a003c66100b2012c6c78053275a0004002800d00361eac3d98683028e002ca0e8445000e1352006d3ad0d060fa40ca8003008e0d7a003c78701e9000e03986d1023a1d3a000c001000500161c98003803a0084002800d000e030c00b8c2d001e009c5ca83610052000c005808b14e2006200bc017001d0076006800f06c2021a003c3d9001e00341b08006801b01d4013807f001a00f4024400d8042) (q (ReplayFast.packedGroup 2 0x415a400380060006000885900720b02000c8591b2e19840338001056e000e02d80088003363c3308d970d220194341805300b2012c003845129c2099c03493ad27421ecc00d9563002a16340008005089a0d94200800300f602240708037039211f40288c3f028200fc47881090eee036c08e88cd2532) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36880 : (runProg 6 (evenMask 217) (s36880,get4 s36880 0) p36880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h76 h88 h90 h96 h98 h100 h102 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3229 u118 118),(R Z7143 u118 118),(R u1 Z3 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4786,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1500,(R Z5379 u100 100),Z1500,Z1500⟩,⟨(R Z2400 u102 102),Z6619,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z165,Z3434,Z7265,Z165⟩,⟨Z967,(R (R Z4927 u76 76) u100 100),Z967,Z967⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5585 u90 90),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u113 Z2623 113),(R Z6750 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3680,(R Z7477 u118 118),(R u79 Z346 79)⟩,⟨Z1090,Z5073,Z1090,Z1090⟩,⟨Z2047,Z6027,Z2047,Z2047⟩,⟨(R u127 Z2847 127),Z6886,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3875,Z7708,(R u79 Z555 79)⟩,⟨(R u28 Z1290 28),(R Z5222 u90 90),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u108 Z2224 108),(R Z6227 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3023 63),Z7015,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3257 127),Z7167,(R u65 Z31 65)⟩,⟨(R u15 Z760 15),(R Z4814 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1534,Z5417,Z1534,Z1534⟩,⟨(R u108 Z2491 108),Z6660,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u1 Z213 1),Z3496,(R Z7290 u118 118),(R u1 Z213 1)⟩,⟨(R u28 Z984 28),(R Z4949 u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u38 Z1927 38),(R Z5770 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2671,Z6785,Z2671,Z2671⟩⟩,⟨⟨Z390,Z3719,(R (R Z7520 u88 88) u118 118),Z390⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5111 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2084,Z6075,Z2084,Z2084⟩,⟨Z2885,Z6908,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z634 15),Z4254,Z7772,(R u15 Z634 15)⟩,⟨Z1308,(R Z5269 u100 100),Z1308,Z1308⟩,⟨Z2313,Z6314,Z2313,Z2313⟩,⟨Z3073,Z7038,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3291 127),Z7195,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4879,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5503,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6706,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3546,Z7379,(R u38 Z263 38)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z4975 u76 76) u90 90),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z1999,Z5854,Z1999,Z1999⟩,⟨Z2700,Z6831,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R (R Z7550 u88 88) u118 118),(R u65 Z437 65)⟩,⟨(R Z1180 u88 88),Z5178,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2134 u97 97),Z6135,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2932 49),Z6937,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z689,(R Z4586 u100 100),Z7799,Z689⟩,⟨(R u28 Z1398 28),Z5309,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2347,(R (R Z6394 u88 88) u118 118),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z7069,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3352,Z7218,(R u65 Z126 65)⟩,⟨(R Z914 u90 90),Z4902,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1788,(R (R Z5549 u90 90) u100 100),Z1788,Z1788⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6728,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3618,Z7419,(R Z299 u102 102)⟩,⟨Z1074,(R Z5039 u76 76),Z1074,Z1074⟩,⟨(R u38 Z2031 38),Z5970,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2768,Z6863,Z2768,Z2768⟩⟩,⟨⟨Z480,Z3828,Z7604,Z480⟩,⟨(R u32 Z1202 32),Z5200,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 Z2174 108),Z6170,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2988,Z6970,Z2988,Z2988⟩⟩,⟨⟨Z712,Z4761,Z7822,Z712⟩,⟨Z1455,(R Z5333 u90 90),Z1455,Z1455⟩,⟨(R u38 Z2368 38),Z6571,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3197,Z7099,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3238 63),Z7148,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z4792,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1504 32),Z5393,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6624 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z179,Z3455,(R Z7270 u118 118),Z179⟩,⟨(R u28 Z972 28),(R Z4935 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u38 Z1879 38),Z5630,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2634 113),Z6756,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z365,Z3686,(R Z7488 u118 118),Z365⟩,⟨Z1094,Z5081,Z1094,Z1094⟩,⟨Z2055,Z6032,Z2055,Z2055⟩,⟨Z2855,Z6892,Z2855,Z2855⟩⟩,⟨⟨Z567,Z3880,Z7714,Z567⟩,⟨Z1296,(R Z5228 u90 90),Z1296,Z1296⟩,⟨(R u108 Z2269 108),(R Z6238 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3042,(R Z7020 u118 118),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3263 127),Z7171,(R u1 Z37 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4821 u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5428 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u108 Z2498 108),Z6670,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z7299,(R u65 Z227 65)⟩,⟨(R u28 Z988 28),(R Z4953 u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u38 Z1934 38),(R Z5782 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2680,(R Z6795 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z400 u88 88),Z3735,(R Z7536 u88 88),(R Z400 u88 88)⟩,⟨Z1129,Z5125,Z1129,Z1129⟩,⟨Z2104,Z6090,Z2104,Z2104⟩,⟨(R (R Z2907 u88 88) u118 118),Z6913,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4298,Z7778,(R u79 Z648 79)⟩,⟨(R u28 Z1350 28),(R Z5276 u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2319,Z6338,Z2319,Z2319⟩,⟨(R u108 Z3100 108),Z7044,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3296 127),Z7201,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4886,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z5518 u90 90),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2534 113),(R Z6712 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z275,Z3575,(R Z7386 u118 118),Z275⟩,⟨Z1048,(R (R Z4981 u76 76) u100 100),Z1048,Z1048⟩,⟨Z2006,Z5863,Z2006,Z2006⟩,⟨(R u49 Z2719 49),(R Z6837 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3771,(R Z7556 u88 88),(R u65 Z447 65)⟩,⟨(R u32 Z1187 32),Z5183,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2143,Z6142,Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z6945,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z694,(R Z4735 u76 76),Z7805,Z694⟩,⟨(R u28 Z1403 28),(R Z5313 u90 90),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2351,Z6414,Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z7080 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,Z7223,(R u65 Z130 65)⟩,⟨Z940,(R (R Z4907 u76 76) u90 90),Z940,Z940⟩,⟨Z1809,(R Z5569 u90 90),Z1809,Z1809⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6733,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3644,Z7453,(R u15 Z308 15)⟩,⟨Z1078,(R Z5052 u76 76),Z1078,Z1078⟩,⟨Z2035,Z5995,Z2035,Z2035⟩,⟨Z2775,Z6868,Z2775,Z2775⟩⟩,⟨⟨Z485,Z3832,Z7611,Z485⟩,⟨Z1254,Z5204,Z1254,Z1254⟩,⟨(R u108 Z2178 108),Z6198,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2992,(R Z6990 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z716,Z4769,(R Z7830 u118 118),Z716⟩,⟨Z1478,(R Z5337 u90 90),Z1478,Z1478⟩,⟨Z2378,Z6588,Z2378,Z2378⟩,⟨Z3209,(R Z7105 u118 118),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3249 127),Z7152,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z4796,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1513 32),Z5406,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6631,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3462,Z7275,(R (R Z191 u76 76) u100 100)⟩,⟨Z976,(R Z4939 u76 76),Z976,Z976⟩,⟨Z1912,(R Z5669 u100 100),Z1912,Z1912⟩,⟨Z2647,(R Z6762 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z374,Z3697,(R Z7498 u88 88),Z374⟩,⟨Z1098,Z5087,Z1098,Z1098⟩,⟨Z2076,Z6042,Z2076,Z2076⟩,⟨Z2871,Z6897,Z2871,Z2871⟩⟩,⟨⟨(R Z587 u44 44),Z3884,Z7719,(R Z587 u44 44)⟩,⟨(R u28 Z1300 28),(R Z5232 u90 90),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6271,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3051 127),(R Z7025 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3267 63),Z7180,(R u1 Z43 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4825 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1551 u90 90),(R Z5468 u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2514 49),Z6692,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3522,(R Z7317 u88 88),(R u65 Z238 65)⟩,⟨Z1000,(R Z4962 u76 76),Z1000,Z1000⟩,⟨(R u38 Z1944 38),(R Z5787 u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2688,(R Z6802 u88 88),Z2688,Z2688⟩⟩,⟨⟨(R Z404 u88 88),Z3745,(R Z7540 u88 88),(R Z404 u88 88)⟩,⟨(R Z1153 u31 31),(R Z5149 u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2109,(R Z6096 u118 118),Z2109,Z2109⟩,⟨(R (R Z2911 u88 88) u118 118),Z6923,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4413 u90 90),Z7784,(R u79 Z659 79)⟩,⟨Z1387,Z5294,Z1387,Z1387⟩,⟨Z2330,(R Z6350 u88 88),Z2330,Z2330⟩,⟨(R u108 Z3111 108),Z7050,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3320,(R Z7207 u88 88),(R u1 Z101 1)⟩,⟨Z887,Z4891,Z887,Z887⟩,⟨Z1765,(R Z5529 u90 90),Z1765,Z1765⟩,⟨Z2541,Z6716,Z2541,Z2541⟩⟩,⟨⟨Z285,Z3595,(R Z7395 u118 118),Z285⟩,⟨Z1057,(R Z4990 u76 76),Z1057,Z1057⟩,⟨Z2015,Z5872,Z2015,Z2015⟩,⟨(R u113 Z2744 113),Z6852,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z455,Z3794,(R (R Z7564 u88 88) u118 118),Z455⟩,⟨Z1192,Z5188,Z1192,Z1192⟩,⟨(R u108 Z2163 108),Z6156,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2958 113),(R Z6952 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z702,(R (R Z4741 u76 76) u100 100),(R Z7813 u118 118),Z702⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5321,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u38 Z2357 38),Z6436,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3166 127),(R Z7087 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z149,Z3395,Z7240,Z149⟩,⟨Z950,(R Z4917 u76 76),Z950,Z950⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5577 u90 90),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2597 49),Z6739,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3652,Z7462,(R u79 Z328 79)⟩,⟨Z1082,Z5058,Z1082,Z1082⟩,⟨Z2039,Z6014,Z2039,Z2039⟩,⟨(R u63 Z2820 63),Z6873,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3849,Z7619,(R (R Z508 u76 76) u90 90)⟩,⟨Z1274,(R Z5208 u90 90),Z1274,Z1274⟩,⟨(R u98 Z2182 98),Z6207,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3003,Z7006,Z3003,Z3003⟩⟩,⟨⟨Z720,(R Z4774 u100 100),(R Z7838 u118 118),Z720⟩,⟨Z1482,Z5350,Z1482,Z1482⟩,⟨Z2386,(R Z6595 u118 118),Z2386,Z2386⟩,⟨Z3216,Z7121,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3253 127),Z7157,(R u65 Z25 65)⟩,⟨(R u79 Z755 79),Z4805,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1518,Z5413,Z1518,Z1518⟩,⟨(R Z2476 u44 44),(R Z6647 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u1 Z201 1),Z3489,(R Z7281 u118 118),(R u1 Z201 1)⟩,⟨Z980,(R Z4945 u76 76),Z980,Z980⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z5764 u100 100),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2666,Z6776,Z2666,Z2666⟩⟩,⟨⟨Z379,Z3704,(R Z7514 u88 88),Z379⟩,⟨Z1108,Z5100,Z1108,Z1108⟩,⟨(R Z2080 u102 102),Z6066,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2880,Z6901,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z622 15),(R Z4070 u76 76),Z7729,(R u15 Z622 15)⟩,⟨(R u28 Z1304 28),Z5244,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6286 u118 118),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3062 127),Z7033,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u63 (R u32 Z3271 32) 63),(R Z7188 u88 88),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4864 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5495,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z6700,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3536,Z7371,(R u38 Z256 38)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z4966 u76 76) u90 90),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u38 (R Z1950 u34 34) 38),Z5835,(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨(R Z2696 u100 100),Z6812,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3759,(R Z7545 u88 88),(R u1 Z415 1)⟩,⟨Z1171,(R Z5154 u100 100),Z1171,Z1171⟩,⟨Z2116,Z6110,Z2116,Z2116⟩,⟨(R u49 Z2920 49),(R Z6930 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z676,(R Z4561 u100 100),(R Z7794 u118 118),Z676⟩,⟨(R Z1392 u92 92),Z5304,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2342,(R Z6386 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z7064,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R Z7212 u88 88),(R u65 Z115 65)⟩,⟨Z903,Z4898,Z903,Z903⟩,⟨Z1783,(R (R Z5544 u90 90) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2546 49),Z6723,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3614,(R Z7403 u88 88),(R Z295 u102 102)⟩,⟨Z1069,(R (R Z5018 u76 76) u100 100),Z1069,Z1069⟩,⟨Z2027,Z5959,Z2027,Z2027⟩,⟨(R u38 Z2761 38),Z6859,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z471,Z3814,Z7587,Z471⟩,⟨Z1198,(R Z5194 u90 90),Z1198,Z1198⟩,⟨(R u98 Z2167 98),(R Z6162 u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2978,(R (R Z6957 u88 88) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z707,(R Z4748 u76 76),(R Z7817 u118 118),Z707⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5327 u90 90),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u38 Z2363 38),Z6520,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3188,(R Z7092 u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z160,Z3413,(R Z7246 u118 118),Z160⟩,⟨Z961,(R Z4921 u76 76),Z961,Z961⟩,⟨Z1828,(R Z5581 u90 90),Z1828,Z1828⟩,⟨(R u49 Z2609 49),(R Z6746 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3672,Z7467,(R u79 Z340 79)⟩,⟨Z1086,Z5068,Z1086,Z1086⟩,⟨(R u38 Z2043 38),Z6019,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2837 127),(R Z6881 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z530 15),Z3866,Z7631,(R u15 Z530 15)⟩,⟨(R Z1285 u90 90),Z5214,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2214 u44 44),Z6220,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3015 u90 90),Z7010,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z726 15),Z4782,(R Z7849 u118 118),(R u15 Z726 15)⟩,⟨Z1495,Z5361,Z1495,Z1495⟩,⟨(R Z2395 u102 102),Z6604,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3225 u118 118),Z7127,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3232 63),Z7144,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z4787,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1501 32),(R Z5380 u100 100),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2401,Z6620,Z2401,Z2401⟩⟩,⟨⟨Z166,Z3451,Z7266,Z166⟩,⟨Z969,(R Z4932 u76 76),Z969,Z969⟩,⟨Z1871,(R Z5586 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2624 113),Z6751,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z349,Z3682,(R Z7484 u118 118),Z349⟩,⟨Z1091,(R Z5074 u90 90),Z1091,Z1091⟩,⟨Z2048,Z6028,Z2048,Z2048⟩,⟨(R u127 Z2849 127),(R Z6887 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3876,(R Z7710 u118 118),(R u79 Z556 79)⟩,⟨(R u28 Z1291 28),(R Z5223 u90 90),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,Z6230,Z2230,Z2230⟩,⟨(R u63 Z3024 63),Z7016,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u127 Z3259 127),(R Z7168 u118 118),(R (R u65 Z34 65) u97 97)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z4816 u90 90) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1535,(R Z5418 u90 90),Z1535,Z1535⟩,⟨(R u108 Z2492 108),Z6662,(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,Z7291,(R u65 Z221 65)⟩,⟨(R u28 Z985 28),(R Z4950 u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u38 Z1928 38),(R Z5773 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2672,Z6789,Z2672,Z2672⟩⟩,⟨⟨Z392,Z3721,(R Z7521 u88 88),Z392⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5112 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2086,Z6079,Z2086,Z2086⟩,⟨Z2891,Z6909,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z645 79),(R Z4274 u100 100),Z7773,(R u79 Z645 79)⟩,⟨Z1341,(R Z5273 u100 100),Z1341,Z1341⟩,⟨Z2316,Z6318,Z2316,Z2316⟩,⟨Z3082,(R Z7039 u88 88),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u127 Z3292 127),Z7198,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4880,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5506,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6707,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3547,Z7380,(R u38 Z265 38)⟩,⟨Z1023,(R (R Z4976 u76 76) u90 90),Z1023,Z1023⟩,⟨Z2001,Z5856,Z2001,Z2001⟩,⟨(R u49 Z2706 49),Z6832,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R Z7551 u88 88),(R u65 Z440 65)⟩,⟨Z1181,Z5179,Z1181,Z1181⟩,⟨(R Z2135 u97 97),Z6138,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2940 113),Z6938,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z690,Z4710,Z7800,Z690⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5310,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2348,(R (R Z6395 u88 88) u118 118),Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z7071,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,Z7219,(R u65 Z127 65)⟩,⟨(R Z915 u90 90),(R Z4904 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1789,(R (R Z5550 u90 90) u100 100),Z1789,Z1789⟩,⟨(R u113 Z2571 113),(R Z6729 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z300,Z3619,Z7422,Z300⟩,⟨Z1075,(R Z5047 u76 76),Z1075,Z1075⟩,⟨(R u38 Z2032 38),(R Z5974 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2769 38),Z6865,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z482,Z3829,Z7606,Z482⟩,⟨Z1205,Z5201,Z1205,Z1205⟩,⟨(R u108 Z2175 108),Z6174,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2989,Z6985,Z2989,Z2989⟩⟩,⟨⟨Z713,Z4764,Z7827,Z713⟩,⟨(R Z1468 u31 31),(R Z5334 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2371,Z6579,Z2371,Z2371⟩,⟨Z3200,Z7100,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3241 63),Z7149,(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4793,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1510,Z5394,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6626,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z188 u76 76),Z3456,Z7271,(R Z188 u76 76)⟩,⟨Z973,(R Z4936 u76 76),Z973,Z973⟩,⟨(R u38 Z1880 38),Z5643,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2635 113),Z6757,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z366,Z3688,(R Z7490 u88 88),Z366⟩,⟨Z1095,Z5084,Z1095,Z1095⟩,⟨Z2064,Z6034,Z2064,Z2064⟩,⟨Z2859,Z6893,Z2859,Z2859⟩⟩,⟨⟨(R u28 Z568 28),Z3881,Z7715,(R u28 Z568 28)⟩,⟨Z1297,(R Z5229 u90 90),Z1297,Z1297⟩,⟨(R u108 Z2271 108),Z6242,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3045 127),Z7021,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3264,(R Z7172 u118 118),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),(R Z4822 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5429 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2504,Z6671,Z2504,Z2504⟩⟩,⟨⟨(R u65 Z232 65),Z3517,(R Z7312 u88 88),(R u65 Z232 65)⟩,⟨Z989,(R (R Z4956 u76 76) u100 100),Z989,Z989⟩,⟨(R u38 Z1938 38),(R Z5783 u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2682,(R Z6798 u88 88),Z2682,Z2682⟩⟩,⟨⟨Z401,Z3738,(R (R Z7537 u88 88) u118 118),Z401⟩,⟨Z1130,Z5134,Z1130,Z1130⟩,⟨Z2105,Z6091,Z2105,Z2105⟩,⟨(R (R Z2908 u88 88) u118 118),Z6914,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4306,Z7779,(R u79 Z656 79)⟩,⟨(R Z1367 u31 31),Z5288,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2326,(R Z6342 u118 118),Z2326,Z2326⟩,⟨(R u108 Z3105 108),Z7045,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3298 127),(R Z7202 u88 88),(R u1 Z90 1)⟩,⟨Z864,Z4888,Z864,Z864⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z5519 u90 90),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2536 113),Z6713,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z276,Z3585,Z7392,Z276⟩,⟨Z1051,(R Z4987 u76 76),Z1051,Z1051⟩,⟨Z2007,Z5864,Z2007,Z2007⟩,⟨(R u113 Z2738 113),Z6838,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R Z7561 u88 88),(R u65 Z449 65)⟩,⟨Z1189,Z5184,Z1189,Z1189⟩,⟨Z2146,Z6143,Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z6948 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z695,(R Z4736 u76 76),(R Z7806 u118 118),Z695⟩,⟨(R u28 Z1404 28),Z5314,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2352,Z6418,Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z7082 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z141,Z3392,Z7224,Z141⟩,⟨Z941,(R Z4908 u76 76),Z941,Z941⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z5570 u90 90),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2594,(R Z6734 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z309 15),Z3647,Z7454,(R u15 Z309 15)⟩,⟨Z1079,(R Z5053 u76 76),Z1079,Z1079⟩,⟨Z2036,Z5998,Z2036,Z2036⟩,⟨Z2806,Z6870,Z2806,Z2806⟩⟩,⟨⟨Z492,Z3842,Z7612,Z492⟩,⟨Z1259,Z5205,Z1259,Z1259⟩,⟨(R u98 Z2179 98),Z6199,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2994,Z6991,Z2994,Z2994⟩⟩,⟨⟨Z717,(R Z4770 u90 90),Z7831,Z717⟩,⟨Z1479,(R Z5338 u90 90),Z1479,Z1479⟩,⟨Z2380,Z6590,Z2380,Z2380⟩,⟨Z3210,Z7106,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3250 127),Z7154,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),Z4797,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1514 32),Z5408,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6639,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3464,(R Z7276 u118 118),(R (R Z192 u76 76) u100 100)⟩,⟨Z977,(R Z4940 u76 76),Z977,Z977⟩,⟨Z1913,Z5683,Z1913,Z1913⟩,⟨Z2652,Z6763,Z2652,Z2652⟩⟩,⟨⟨Z375,Z3699,(R (R Z7499 u88 88) u118 118),Z375⟩,⟨Z1100,(R Z5092 u100 100),Z1100,Z1100⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6046 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2872,Z6898,Z2872,Z2872⟩⟩,⟨⟨Z618,Z3885,(R Z7721 u118 118),Z618⟩,⟨(R u28 Z1301 28),(R Z5233 u90 90),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6278,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3056 127),Z7026,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 (R u32 Z3268 32) 63),Z7184,(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R Z4860 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5469 u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),(R Z6695 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3524,(R (R Z7318 u88 88) u118 118),(R u65 Z239 65)⟩,⟨Z1006,(R Z4963 u76 76),Z1006,Z1006⟩,⟨(R u38 (R Z1945 u34 34) 38),Z5823,(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨Z2691,(R Z6803 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R Z405 u88 88),Z3747,(R Z7542 u88 88),(R Z405 u88 88)⟩,⟨(R Z1154 u31 31),(R Z5150 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2110,Z6099,Z2110,Z2110⟩,⟨Z2912,Z6925,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z660 79),(R Z4414 u90 90),Z7791,(R u79 Z660 79)⟩,⟨(R Z1388 u92 92),Z5297,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2331,(R Z6374 u88 88),Z2331,Z2331⟩,⟨(R u108 Z3114 108),(R Z7051 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3323,(R Z7208 u88 88),(R u1 Z103 1)⟩,⟨Z888,Z4893,Z888,Z888⟩,⟨Z1770,(R Z5530 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2542 49),(R Z6717 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z287,Z3596,(R Z7397 u118 118),Z287⟩,⟨Z1058,(R (R Z5013 u76 76) u100 100),Z1058,Z1058⟩,⟨Z2016,Z5954,Z2016,Z2016⟩,⟨(R u113 Z2745 113),(R Z6854 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z459,Z3799,(R Z7565 u88 88),Z459⟩,⟨(R u32 Z1193 32),Z5189,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6158,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨Z2961,(R Z6953 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z703,(R Z4743 u76 76),Z7814,Z703⟩,⟨(R u28 Z1410 28),Z5323,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2358,Z6438,Z2358,Z2358⟩,⟨Z3175,(R Z7088 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z150,Z3397,Z7241,Z150⟩,⟨Z951,(R Z4918 u76 76),Z951,Z951⟩,⟨(R Z1817 u97 97),(R Z5578 u90 90),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2598 49),Z6740,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3654,Z7464,(R u79 Z331 79)⟩,⟨Z1083,(R Z5059 u90 90),Z1083,Z1083⟩,⟨Z2040,Z6015,Z2040,Z2040⟩,⟨(R u63 Z2824 63),Z6878,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3854,Z7620,(R (R Z509 u76 76) u90 90)⟩,⟨Z1280,Z5209,Z1280,Z1280⟩,⟨Z2189,Z6211,Z2189,Z2189⟩,⟨Z3005,(R Z7007 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z721,Z4776,Z7839,Z721⟩,⟨Z1490,Z5356,Z1490,Z1490⟩,⟨Z2387,Z6598,Z2387,Z2387⟩,⟨Z3219,Z7124,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3254 127),Z7159,(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z4810,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1519,Z5414,Z1519,Z1519⟩,⟨(R Z2477 u44 44),(R Z6648 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u1 Z207 1),Z3491,Z7287,(R u1 Z207 1)⟩,⟨(R u28 Z981 28),(R Z4946 u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5765 u100 100),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2667,(R Z6777 u118 118),Z2667,Z2667⟩⟩,⟨⟨Z380,Z3706,(R Z7515 u88 88),Z380⟩,⟨Z1110,(R Z5103 u90 90),Z1110,Z1110⟩,⟨(R Z2081 u100 100),Z6067,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2882,Z6902,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z630 15),(R Z4114 u76 76),(R Z7730 u118 118),(R u15 Z630 15)⟩,⟨Z1305,Z5245,Z1305,Z1305⟩,⟨Z2295,Z6290,Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R Z7034 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3272 63),Z7191,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4865 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5499,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u113 Z2525 113),(R Z6702 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3540,Z7373,(R u38 Z260 38)⟩,⟨(R Z1019 u88 88),(R (R (R Z4969 u76 76) u90 90) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1977,Z5839,Z1977,Z1977⟩,⟨(R Z2697 u100 100),Z6814,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z424 1),Z3760,(R Z7546 u88 88),(R u1 Z424 1)⟩,⟨(R Z1176 u88 88),(R Z5156 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R Z6114 u88 88),Z2121,Z2121⟩,⟨(R u49 Z2921 49),Z6931,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z677,(R Z4562 u100 100),Z7795,Z677⟩,⟨Z1393,Z5306,Z1393,Z1393⟩,⟨Z2343,(R Z6388 u88 88),Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z7066 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3342,(R (R Z7213 u88 88) u118 118),(R u65 Z116 65)⟩,⟨(R Z911 u90 90),Z4899,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1785,(R (R Z5546 u90 90) u100 100),Z1785,Z1785⟩,⟨(R u49 Z2548 49),Z6724,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3615,(R Z7404 u88 88),(R Z296 u102 102)⟩,⟨Z1070,(R (R Z5019 u76 76) u100 100),Z1070,Z1070⟩,⟨Z2028,Z5962,Z2028,Z2028⟩,⟨Z2762,Z6860,Z2762,Z2762⟩⟩,⟨⟨Z472,Z3823,Z7597,Z472⟩,⟨(R u32 Z1199 32),Z5195,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u98 Z2170 98),(R Z6163 u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2984,(R Z6958 u88 88),Z2984,Z2984⟩⟩,⟨⟨Z708,(R Z4749 u76 76),Z7819,Z708⟩,⟨(R u28 Z1418 28),(R Z5328 u90 90),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2364,Z6523,Z2364,Z2364⟩,⟨Z3194,(R (R Z7093 u88 88) u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z161,Z3417,Z7247,Z161⟩,⟨Z964,(R Z4922 u76 76),Z964,Z964⟩,⟨Z1837,(R Z5582 u90 90),Z1837,Z1837⟩,⟨(R u49 Z2610 49),Z6747,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3675,Z7471,(R u79 Z341 79)⟩,⟨Z1087,Z5069,Z1087,Z1087⟩,⟨(R u38 Z2044 38),(R Z6022 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2840 127),Z6882,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3868,(R Z7632 u118 118),(R u15 Z531 15)⟩,⟨(R Z1286 u90 90),Z5218,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2217 108),Z6222,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3016 u90 90),Z7012,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z728 15),Z4783,Z7850,(R u15 Z728 15)⟩,⟨Z1496,Z5362,Z1496,Z1496⟩,⟨(R Z2396 u102 102),Z6607,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3226,Z7137,Z3226,Z3226⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3234 63),Z7145,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z4789 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1502 32),(R Z5381 u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6622 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z167,Z3452,Z7268,Z167⟩,⟨Z970,(R Z4933 u76 76),Z970,Z970⟩,⟨(R u38 Z1873 38),(R Z5614 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2632 113),Z6753,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z353,Z3683,Z7485,Z353⟩,⟨Z1092,Z5076,Z1092,Z1092⟩,⟨Z2049,Z6030,Z2049,Z2049⟩,⟨(R u127 Z2850 127),Z6888,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3878,Z7711,(R u79 Z557 79)⟩,⟨(R u28 Z1292 28),(R (R Z5225 u90 90) u100 100),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2235,Z6231,Z2235,Z2235⟩,⟨(R u63 Z3035 63),Z7018,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3260 127),Z7169,Z35⟩,⟨(R u15 Z762 15),(R Z4818 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1536,(R (R Z5421 u90 90) u100 100),Z1536,Z1536⟩,⟨(R u108 Z2493 108),Z6663,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u65 Z225 65),Z3500,(R Z7292 u118 118),(R u65 Z225 65)⟩,⟨Z986,(R Z4951 u76 76),Z986,Z986⟩,⟨(R u38 Z1932 38),(R Z5776 u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2673,(R Z6791 u118 118),Z2673,Z2673⟩⟩,⟨⟨Z394,Z3722,(R Z7532 u88 88),Z394⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5113 u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2089,Z6087,Z2089,Z2089⟩,⟨Z2902,Z6910,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z646 79),Z4282,Z7775,(R u79 Z646 79)⟩,⟨(R u28 Z1343 28),(R Z5274 u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2317,Z6334,Z2317,Z2317⟩,⟨(R u28 Z3086 28),Z7040,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u127 Z3293 127),Z7199,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4881,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u98 Z1758 98),(R (R Z5511 u90 90) u100 100),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2531 113),(R Z6710 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3553,(R Z7381 u118 118),(R u38 Z267 38)⟩,⟨Z1025,(R (R Z4977 u76 76) u90 90),Z1025,Z1025⟩,⟨Z2002,Z5857,Z2002,Z2002⟩,⟨(R u49 Z2707 49),Z6835,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R Z7553 u88 88),(R u65 Z441 65)⟩,⟨(R u32 Z1184 32),Z5180,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2136,Z6139,Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z6943,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z691,(R Z4733 u76 76),Z7802,Z691⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5311,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2349,(R Z6398 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z7074,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,Z7220,(R u65 Z128 65)⟩,⟨Z917,(R Z4905 u76 76),Z917,Z917⟩,⟨Z1791,(R Z5563 u90 90),Z1791,Z1791⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6730,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3620,Z7436,(R u15 Z302 15)⟩,⟨Z1076,(R Z5050 u76 76),Z1076,Z1076⟩,⟨(R u38 Z2033 38),Z5978,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2770 38),Z6866,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z483,Z3830,Z7608,Z483⟩,⟨Z1235,Z5202,Z1235,Z1235⟩,⟨(R u108 (R u98 Z2176 98) 108),(R Z6178 u88 88),(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨Z2990,Z6986,Z2990,Z2990⟩⟩,⟨⟨Z714,Z4767,(R Z7828 u118 118),Z714⟩,⟨(R Z1470 u31 31),(R Z5335 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2375,Z6586,Z2375,Z2375⟩,⟨Z3201,Z7103,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 (R Z3247 u31 31) 63),(R Z7150 u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4794,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1511 32),Z5395,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6627,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3458,Z7272,(R (R Z189 u76 76) u100 100)⟩,⟨Z974,(R Z4937 u76 76),Z974,Z974⟩,⟨Z1897,Z5648,Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6760,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z369,Z3691,(R Z7494 u88 88),Z369⟩,⟨Z1096,Z5085,Z1096,Z1096⟩,⟨Z2065,Z6035,Z2065,Z2065⟩,⟨Z2860,Z6894,Z2860,Z2860⟩⟩,⟨⟨Z576,Z3882,(R Z7716 u118 118),Z576⟩,⟨Z1298,(R Z5230 u90 90),Z1298,Z1298⟩,⟨(R u108 Z2274 108),Z6250,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3049 127),Z7023,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3265 63),(R Z7174 u88 88),(R u1 Z40 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4823 u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5430 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6690,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,(R Z7313 u88 88),(R u65 Z233 65)⟩,⟨(R u28 Z990 28),(R Z4958 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u38 Z1939 38),(R Z5785 u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2684,(R Z6799 u88 88),Z2684,Z2684⟩⟩,⟨⟨(R Z402 u88 88),Z3739,(R Z7538 u88 88),(R Z402 u88 88)⟩,⟨Z1132,Z5135,Z1132,Z1132⟩,⟨Z2107,Z6092,Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6915 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4310,(R Z7780 u118 118),(R u79 Z657 79)⟩,⟨Z1381,Z5289,Z1381,Z1381⟩,⟨Z2327,Z6346,Z2327,Z2327⟩,⟨Z3108,Z7046,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R Z7204 u88 88),(R u1 Z91 1)⟩,⟨Z885,Z4889,Z885,Z885⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z5520 u90 90),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2538 113),Z6714,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z281,Z3589,(R Z7393 u118 118),Z281⟩,⟨Z1052,(R Z4988 u76 76),Z1052,Z1052⟩,⟨Z2009,Z5865,Z2009,Z2009⟩,⟨(R u113 Z2739 113),Z6848,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3774,(R (R Z7562 u88 88) u118 118),(R u65 Z450 65)⟩,⟨(R u32 Z1190 32),Z5186,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2155,Z6147,Z2155,Z2155⟩,⟨(R u113 Z2955 113),(R Z6950 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z696,(R (R Z4737 u76 76) u90 90),Z7807,Z696⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5315,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u38 Z2353 38),Z6426,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3164 127),(R Z7084 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z146,Z3393,Z7226,Z146⟩,⟨Z948,(R (R Z4911 u76 76) u100 100),Z948,Z948⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z5574 u90 90),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2595 49),Z6735,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3649,(R Z7459 u118 118),(R u15 Z317 15)⟩,⟨Z1080,(R Z5054 u76 76),Z1080,Z1080⟩,⟨Z2037,Z5999,Z2037,Z2037⟩,⟨(R u63 Z2814 63),Z6871,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z503,Z3847,Z7614,Z503⟩,⟨Z1260,Z5206,Z1260,Z1260⟩,⟨(R u98 Z2180 98),Z6202,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2997,Z7002,Z2997,Z2997⟩⟩,⟨⟨Z718,Z4771,(R Z7832 u118 118),Z718⟩,⟨Z1480,(R Z5339 u90 90),Z1480,Z1480⟩,⟨Z2381,Z6591,Z2381,Z2381⟩,⟨Z3213,Z7119,Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3251 127),Z7155,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4798,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1515 32),Z5410,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2454,Z6640,Z2454,Z2454⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3465,Z7277,(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z978 28),(R (R Z4942 u76 76) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5704,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2656,(R Z6765 u88 88),Z2656,Z2656⟩⟩,⟨⟨Z377,Z3701,(R Z7500 u88 88),Z377⟩,⟨Z1102,Z5098,Z1102,Z1102⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6048 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2875,(R Z6899 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z619 15),Z3986,Z7727,(R u15 Z619 15)⟩,⟨(R u28 Z1302 28),(R Z5234 u90 90),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6280,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3057 127),Z7031,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3269 63),Z7185,(R u65 Z63 65)⟩,⟨(R u79 Z788 79),(R Z4861 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5470 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6696 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z244,Z3525,Z7331,Z244⟩,⟨Z1012,(R Z4964 u76 76),Z1012,Z1012⟩,⟨(R u38 (R Z1946 u34 34) 38),Z5827,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R Z2694 u100 100),(R (R Z6804 u88 88) u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z406,Z3756,(R Z7543 u88 88),Z406⟩,⟨Z1167,(R Z5152 u100 100),Z1167,Z1167⟩,⟨Z2112,Z6102,Z2112,Z2112⟩,⟨(R u49 Z2914 49),Z6928,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z669,(R Z4415 u90 90),(R Z7792 u118 118),Z669⟩,⟨(R Z1389 u92 92),Z5300,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2339,(R Z6376 u88 88),Z2339,Z2339⟩,⟨(R Z3119 u92 92),Z7052,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3324,(R Z7209 u88 88),(R u1 Z104 1)⟩,⟨Z889,Z4894,Z889,Z889⟩,⟨Z1771,(R Z5531 u90 90),Z1771,Z1771⟩,⟨(R u49 Z2543 49),Z6720,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z290,Z3602,(R Z7400 u88 88),Z290⟩,⟨Z1063,(R (R Z5014 u76 76) u100 100),Z1063,Z1063⟩,⟨Z2024,Z5955,Z2024,Z2024⟩,⟨(R Z2750 u118 118),Z6855,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z460,Z3800,(R (R Z7566 u88 88) u118 118),Z460⟩,⟨(R u32 Z1196 32),Z5192,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 Z2165 108),Z6159,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,(R Z6955 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z705,(R Z4744 u76 76),(R Z7815 u118 118),Z705⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5324,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u38 Z2359 38),(R Z6442 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3177,(R Z7089 u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z158,Z3399,Z7244,Z158⟩,⟨Z953,(R Z4919 u76 76),Z953,Z953⟩,⟨Z1824,(R Z5579 u90 90),Z1824,Z1824⟩,⟨(R u49 Z2606 49),Z6741,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3658,Z7465,(R u79 Z334 79)⟩,⟨Z1084,Z5061,Z1084,Z1084⟩,⟨(R u38 Z2041 38),Z6016,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u63 Z2826 63),(R Z6879 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3855,Z7627,(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1282 u90 90),Z5210,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2211 u44 44),Z6218,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3008,Z7008,Z3008,Z3008⟩⟩,⟨⟨Z722,Z4780,(R Z7840 u118 118),Z722⟩,⟨Z1491,Z5358,Z1491,Z1491⟩,⟨Z2390,Z6599,Z2390,Z2390⟩,⟨Z3222,Z7125,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3255 127),Z7160,(R u65 Z28 65)⟩,⟨Z758,Z4811,Z758,Z758⟩,⟨Z1520,Z5415,Z1520,Z1520⟩,⟨Z2478,Z6651,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z211 1),Z3493,(R Z7288 u118 118),(R u1 Z211 1)⟩,⟨Z982,(R Z4947 u76 76),Z982,Z982⟩,⟨(R Z1923 u97 97),(R Z5766 u100 100),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2669,Z6778,Z2669,Z2669⟩⟩,⟨⟨Z383,Z3710,(R Z7518 u88 88),Z383⟩,⟨Z1119,(R (R Z5105 u90 90) u100 100),Z1119,Z1119⟩,⟨(R (R Z2082 u100 100) u102 102),Z6070,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2883,(R Z6903 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z631 15),(R Z4198 u90 90),(R Z7732 u118 118),(R u15 Z631 15)⟩,⟨Z1306,Z5246,Z1306,Z1306⟩,⟨Z2300,(R Z6294 u88 88),Z2300,Z2300⟩,⟨Z3068,Z7035,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 (R u32 Z3273 32) 63),Z7193,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4866 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5500,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2526 113),(R Z6703 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z261,Z3542,Z7374,Z261⟩,⟨(R Z1020 u92 92),(R (R Z4971 u76 76) u90 90),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1978,Z5843,Z1978,Z1978⟩,⟨(R Z2698 u100 100),Z6817,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3761,(R Z7548 u88 88),(R u1 Z426 1)⟩,⟨(R Z1177 u88 88),Z5169,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2131 u97 97),Z6118,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u49 Z2926 49),(R Z6932 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z682,(R Z4574 u100 100),(R Z7796 u118 118),Z682⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5307,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2344,(R Z6390 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3137 63),Z7067,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3345,(R Z7214 u88 88),(R u65 Z117 65)⟩,⟨(R Z912 u90 90),Z4900,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1786,(R (R Z5547 u90 90) u100 100),Z1786,Z1786⟩,⟨(R u49 Z2550 49),Z6725,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3616,(R Z7408 u88 88),(R Z297 u102 102)⟩,⟨Z1071,(R Z5032 u76 76),Z1071,Z1071⟩,⟨Z2029,Z5963,Z2029,Z2029⟩,⟨(R u38 Z2765 38),(R Z6861 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z475,Z3826,Z7599,Z475⟩,⟨(R u32 Z1200 32),Z5196,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u98 Z2171 98),(R Z6164 u118 118),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2986,Z6960,Z2986,Z2986⟩⟩,⟨⟨Z709,(R Z4754 u90 90),Z7820,Z709⟩,⟨Z1447,(R (R Z5330 u90 90) u100 100),Z1447,Z1447⟩,⟨(R u38 Z2365 38),Z6531,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3195,(R Z7094 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z162,Z3418,(R Z7263 u118 118),Z162⟩,⟨Z965,(R (R Z4923 u76 76) u90 90),Z965,Z965⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5583 u90 90),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u113 Z2621 113),Z6748,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3677,(R Z7472 u118 118),(R u79 Z343 79)⟩,⟨Z1088,Z5070,Z1088,Z1088⟩,⟨(R u38 Z2045 38),(R Z6023 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2841 127),(R Z6883 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3873,Z7698,(R u79 Z550 79)⟩,⟨Z1287,Z5219,Z1287,Z1287⟩,⟨(R u108 Z2219 108),Z6223,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3017 u90 90),Z7013,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z732 15),Z4784,(R Z7851 u118 118),(R u15 Z732 15)⟩,⟨Z1497,(R Z5374 u100 100),Z1497,Z1497⟩,⟨(R Z2398 u102 102),Z6615,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3227 u118 118),Z7138,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3235 63),Z7146,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z4791,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1503 32),Z5391,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z173,Z3454,Z7269,Z173⟩,⟨Z971,(R Z4934 u76 76),Z971,Z971⟩,⟨(R u38 Z1874 38),(R Z5615 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2633 113),Z6755,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z359,Z3684,(R Z7486 u118 118),Z359⟩,⟨Z1093,(R Z5078 u100 100),Z1093,Z1093⟩,⟨Z2050,Z6031,Z2050,Z2050⟩,⟨(R u127 Z2852 127),Z6890,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z562 u76 76),Z3879,Z7712,(R Z562 u76 76)⟩,⟨Z1295,(R Z5227 u90 90),Z1295,Z1295⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z7019,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3261 127),(R Z7170 u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z4819 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1546,(R Z5427 u90 90),Z1546,Z1546⟩,⟨(R u108 Z2497 108),(R Z6667 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3501,(R Z7293 u88 88),(R u65 Z226 65)⟩,⟨(R u28 Z987 28),(R (R Z4952 u76 76) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u38 Z1933 38),(R Z5780 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2678,Z6792,Z2678,Z2678⟩⟩,⟨⟨Z397,Z3733,(R Z7535 u88 88),Z397⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5114 u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2090,Z6088,Z2090,Z2090⟩,⟨(R Z2906 u118 118),Z6911,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4290,Z7776,(R u79 Z647 79)⟩,⟨(R u28 Z1344 28),(R Z5275 u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2318,Z6336,Z2318,Z2318⟩,⟨Z3099,Z7042,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3295 127),(R Z7200 u118 118),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4885,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z5517 u90 90),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2533 113),(R Z6711 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z268,Z3560,Z7384,Z268⟩,⟨Z1046,(R (R Z4978 u76 76) u90 90),Z1046,Z1046⟩,⟨Z2004,Z5859,Z2004,Z2004⟩,⟨(R u49 Z2717 49),Z6836,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R (R Z7555 u88 88) u118 118),(R u65 Z446 65)⟩,⟨Z1186,Z5182,Z1186,Z1186⟩,⟨Z2142,Z6140,Z2142,Z2142⟩,⟨(R u113 Z2946 113),(R Z6944 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z692,(R Z4734 u76 76),Z7804,Z692⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5312,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u38 Z2350 38),(R Z6399 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3154 127),Z7078,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3372,Z7221,(R u65 Z129 65)⟩,⟨Z936,(R Z4906 u76 76),Z936,Z936⟩,⟨Z1808,(R Z5564 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2576 113),Z6731,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3642,(R Z7442 u118 118),(R u15 Z305 15)⟩,⟨Z1077,(R Z5051 u76 76),Z1077,Z1077⟩,⟨(R u38 Z2034 38),Z5994,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u38 Z2773 38),(R Z6867 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z484,Z3831,Z7609,Z484⟩,⟨Z1247,Z5203,Z1247,Z1247⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6182,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨Z2991,Z6988,Z2991,Z2991⟩⟩,⟨⟨Z715,Z4768,Z7829,Z715⟩,⟨(R Z1471 u31 31),(R Z5336 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2377,Z6587,Z2377,Z2377⟩,⟨Z3203,Z7104,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3248 127),Z7151,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4795,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1512 32),Z5403,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6628,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z190 u100 100),Z3460,Z7274,(R Z190 u100 100)⟩,⟨(R u28 Z975 28),(R (R Z4938 u76 76) u90 90),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1911,Z5650,Z1911,Z1911⟩,⟨Z2645,Z6761,Z2645,Z2645⟩⟩,⟨⟨Z372,Z3696,(R Z7497 u88 88),Z372⟩,⟨Z1097,Z5086,Z1097,Z1097⟩,⟨Z2066,Z6038,Z2066,Z2066⟩,⟨Z2870,Z6895,Z2870,Z2870⟩⟩,⟨⟨(R u28 Z579 28),Z3883,Z7717,(R u28 Z579 28)⟩,⟨(R u28 Z1299 28),(R Z5231 u90 90),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u108 Z2280 108),Z6270,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3050 127),Z7024,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3266 63),Z7177,(R u1 Z41 1)⟩,⟨(R u15 Z767 15),(R Z4824 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1550 u96 96),Z5441,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2511 49),Z6691,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,(R Z7316 u88 88),(R u65 Z237 65)⟩,⟨Z999,(R Z4961 u76 76),Z999,Z999⟩,⟨(R u38 Z1940 38),(R Z5786 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2686,(R Z6800 u88 88),Z2686,Z2686⟩⟩,⟨⟨(R Z403 u88 88),Z3741,(R Z7539 u88 88),(R Z403 u88 88)⟩,⟨(R Z1151 u31 31),Z5137,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2108,(R Z6095 u118 118),Z2108,Z2108⟩,⟨(R Z2910 u88 88),Z6916,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4393 u90 90),Z7781,(R u79 Z658 79)⟩,⟨Z1382,Z5293,Z1382,Z1382⟩,⟨Z2329,Z6347,Z2329,Z2329⟩,⟨(R u108 Z3109 108),Z7049,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3318,(R Z7206 u88 88),(R u1 Z92 1)⟩,⟨Z886,Z4890,Z886,Z886⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5528 u90 90),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6715,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩⟩,⟨⟨Z284,Z3591,Z7394,Z284⟩,⟨Z1053,(R Z4989 u76 76),Z1053,Z1053⟩,⟨Z2010,Z5871,Z2010,Z2010⟩,⟨(R u113 Z2743 113),Z6850,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3793,(R Z7563 u88 88),(R u65 Z452 65)⟩,⟨(R u32 Z1191 32),Z5187,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2157 u34 34) u44 44),Z6155,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u113 Z2956 113),(R Z6951 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z697,(R Z4738 u76 76),Z7812,Z697⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5317 u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u38 Z2356 38),Z6434,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3165 127),(R Z7086 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z148,Z3394,Z7239,Z148⟩,⟨Z949,(R Z4916 u76 76),Z949,Z949⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5575 u90 90),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2596 49),Z6737,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3651,Z7461,(R u15 Z320 15)⟩,⟨Z1081,(R Z5055 u76 76),Z1081,Z1081⟩,⟨Z2038,Z6007,Z2038,Z2038⟩,⟨(R u63 Z2815 63),(R Z6872 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3848,Z7617,(R (R Z506 u76 76) u90 90)⟩,⟨Z1273,Z5207,Z1273,Z1273⟩,⟨Z2181,Z6203,Z2181,Z2181⟩,⟨Z3002,Z7005,Z3002,Z3002⟩⟩,⟨⟨Z719,Z4772,Z7837,Z719⟩,⟨Z1481,Z5349,Z1481,Z1481⟩,⟨Z2384,(R Z6594 u118 118),Z2384,Z2384⟩,⟨Z3215,Z7120,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3252 127),(R Z7156 u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z4799 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1516 32),Z5412,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2475 u44 44),Z6644,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z3488,Z7279,(R u1 Z200 1)⟩,⟨(R u28 Z979 28),(R Z4944 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5763 u100 100),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2664,Z6775,Z2664,Z2664⟩⟩,⟨⟨Z378,Z3703,(R Z7513 u88 88),Z378⟩,⟨Z1107,Z5099,Z1107,Z1107⟩,⟨(R (R Z2079 u100 100) u102 102),Z6050,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2878,Z6900,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z621 15),(R Z4058 u76 76),(R Z7728 u118 118),(R u15 Z621 15)⟩,⟨(R u28 Z1303 28),(R Z5237 u100 100),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6282,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3061 127),(R Z7032 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z3270 63),(R Z7186 u118 118),(R u65 Z64 65)⟩,⟨(R u79 Z793 79),(R Z4863 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5484,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2519 49),Z6699,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨Z247,Z3528,(R Z7368 u118 118),Z247⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4965 u76 76),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u38 Z1948 38),Z5832,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2695,Z6810,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z414 1),Z3758,(R (R Z7544 u88 88) u118 118),(R u1 Z414 1)⟩,⟨Z1168,(R Z5153 u100 100),Z1168,Z1168⟩,⟨Z2115,Z6106,Z2115,Z2115⟩,⟨(R u49 Z2917 49),Z6929,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z671,Z4462,Z7793,Z671⟩,⟨(R Z1390 u92 92),Z5303,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2341,(R Z6378 u88 88),Z2341,Z2341⟩,⟨Z3124,Z7055,Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z113,Z3325,(R Z7211 u88 88),Z113⟩,⟨Z902,Z4897,Z902,Z902⟩,⟨Z1772,(R (R Z5543 u90 90) u100 100),Z1772,Z1772⟩,⟨(R u49 Z2545 49),Z6722,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z294,Z3613,(R Z7402 u88 88),Z294⟩,⟨Z1064,(R (R Z5017 u76 76) u100 100),Z1064,Z1064⟩,⟨Z2025,Z5958,Z2025,Z2025⟩,⟨(R u38 Z2756 38),Z6857,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z463,Z3813,Z7584,Z463⟩,⟨(R u32 Z1197 32),Z5193,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2166 108),Z6160,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2977,(R Z6956 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z706,(R Z4747 u76 76),Z7816,Z706⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5325,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u38 Z2362 38),Z6446,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3182,(R Z7091 u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z159,Z3412,Z7245,Z159⟩,⟨Z960,(R Z4920 u76 76),Z960,Z960⟩,⟨Z1825,(R Z5580 u90 90),Z1825,Z1825⟩,⟨(R u49 Z2608 49),Z6744,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3661,(R Z7466 u118 118),(R u79 Z335 79)⟩,⟨Z1085,Z5066,Z1085,Z1085⟩,⟨(R u38 Z2042 38),Z6018,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2834 127),Z6880,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3861,Z7629,(R u15 Z519 15)⟩,⟨(R Z1283 u90 90),(R Z5212 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2212 u44 44),Z6219,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3014 u90 90),Z7009,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z723,Z4781,(R Z7842 u118 118),Z723⟩,⟨Z1494,Z5359,Z1494,Z1494⟩,⟨Z2393,Z6603,Z2393,Z2393⟩,⟨(R Z3224 u118 118),(R Z7126 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3256 127),(R Z7161 u118 118),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R Z4813 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1525,Z5416,Z1525,Z1525⟩,⟨(R Z2479 u44 44),Z6659,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u1 Z212 1),Z3495,Z7289,(R u1 Z212 1)⟩,⟨Z983,(R Z4948 u76 76),Z983,Z983⟩,⟨(R u38 Z1926 38),(R Z5767 u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2670,(R Z6779 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z386,Z3716,(R Z7519 u88 88),Z386⟩,⟨(R Z1123 u88 88),(R Z5110 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨Z2884,Z6906,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z633 15),Z4243,Z7770,(R u15 Z633 15)⟩,⟨Z1307,Z5255,Z1307,Z1307⟩,⟨Z2312,Z6298,Z2312,Z2312⟩,⟨Z3071,(R Z7036 u118 118),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u63 (R u32 Z3274 32) 63),Z7194,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4867 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6704 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3543,Z7376,(R u38 Z262 38)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4974 u76 76) u90 90),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z1998,Z5853,Z1998,Z1998⟩,⟨(R Z2699 u100 100),Z6830,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,(R Z7549 u88 88),(R u65 Z434 65)⟩,⟨(R Z1179 u88 88),Z5175,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2133 u97 97),Z6134,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2929 49),Z6935,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z688,(R Z4578 u100 100),Z7797,Z688⟩,⟨(R u28 Z1397 28),Z5308,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2345,(R Z6391 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z7068 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3351,Z7216,(R u65 Z118 65)⟩,⟨Z913,Z4901,Z913,Z913⟩,⟨Z1787,(R (R Z5548 u90 90) u100 100),Z1787,Z1787⟩,⟨(R u113 Z2569 113),Z6727,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3617,(R (R Z7409 u88 88) u118 118),(R Z298 u102 102)⟩,⟨Z1072,(R Z5033 u76 76),Z1072,Z1072⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R u38 Z2767 38),Z6862,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z478,Z3827,Z7601,Z478⟩,⟨Z1201,(R Z5198 u100 100),Z1201,Z1201⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6166,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨Z2987,Z6964,Z2987,Z2987⟩⟩,⟨⟨Z711,(R Z4758 u100 100),(R Z7821 u118 118),Z711⟩,⟨Z1452,(R Z5332 u90 90),Z1452,Z1452⟩,⟨(R u38 Z2366 38),Z6570,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3196,Z7098,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z164,Z3420,Z7264,Z164⟩,⟨Z966,(R Z4924 u76 76),Z966,Z966⟩,⟨(R Z1843 u44 44),(R Z5584 u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2622 113),Z6749,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3679,Z7475,(R u79 Z344 79)⟩,⟨Z1089,Z5072,Z1089,Z1089⟩,⟨(R u38 Z2046 38),Z6026,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2846 127),Z6884,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3874,Z7702,(R u79 Z551 79)⟩,⟨(R u28 Z1289 28),Z5220,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u108 Z2223 108),(R Z6226 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,(R Z7014 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z735 15),(R Z4785 u90 90),(R Z7852 u118 118),(R u15 Z735 15)⟩,⟨Z1499,(R Z5378 u100 100),Z1499,Z1499⟩,⟨(R Z2399 u102 102),Z6616,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3228 u118 118),Z7141,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36880 ok36880)
