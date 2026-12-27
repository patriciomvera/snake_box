import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s17360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102264782405656) (lf 57349) (lf 57349)) (node (lf 1333122667058085896) (lf 1564764) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 68725987057755) (lf 129756868477016) (lf 68725987057755) (lf 68725987057755)) (lf 8658034753)) (node (node (lf 5033271307) (lf 94569274638376) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 118753631895640) (lf 33539064487979) (lf 33539064487979)) (lf 15906676933) (lf 3506487)) (node (node (lf 14161240211) (lf 9298167925027583557696) (lf 14161240211) (lf 14161240211)) (node (lf 12175328519691862294538) (lf 118756651761676) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1957999) (lf 3178861)) (node (node (lf 10738704524) (lf 76972189777932) (lf 10738704524) (lf 10738704524)) (node (lf 51133264076821) (lf 129750157590548) (lf 51133264076821) (lf 51133264076821)) (lf 13872528070710259515480) (lf 981891933365026870))) (node (node (node (lf 873778601320824964) (lf 9150593950447406153752) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 102816082665643) (lf 122610042732594) (lf 102816082665643) (lf 102816082665643)) (node (lf 778319) (lf 127550328799282) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 9887652997285959254020) (lf 9298113868637915480104) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35738221912093) (lf 630578720796672008) (lf 35738221912093) (lf 35738221912093)) (lf 15503777959) (lf 3195205)) (node (node (lf 12282159251) (lf 119861129461846) (lf 12282159251) (lf 12282159251)) (node (lf 129755929673868) (lf 11140382740) (lf 129755929673868) (lf 129755929673868)) (lf 62129856946257) (lf 3424633)) (node (node (lf 1826971) (lf 122609103093780) (lf 1826971) (lf 1826971)) (node (lf 48934106587207) (lf 11409260586) (lf 48934106587207) (lf 48934106587207)) (lf 16980599003) (lf 1008919579315667022))) (node (node (node (lf 4765048839) (lf 8855274910680699322396) (lf 4765048839) (lf 4765048839)) (node (lf 15906218155) (lf 107764957970500) (lf 15906218155) (lf 15906218155)) (node (lf 140752589668512) (lf 118753430536252) (lf 140752589668512) (lf 140752589668512)) (lf 3195157)) (node (node (lf 5301985295) (lf 136351119769646) (lf 5301985295) (lf 5301985295)) (node (lf 1441222253865320480) (lf 9127297032) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 1117024664621449384) (lf 3260753)) (node (node (lf 14563877001) (lf 8855446078252865290324) (lf 14563877001) (lf 14563877001)) (node (lf 62128917192721) (lf 15570108436) (lf 62128917192721) (lf 62128917192721)) (lf 7852679251) (lf 116561319460899)) (node (node (lf 10805813393) (lf 122606687223846) (lf 10805813393) (lf 10805813393)) (node (lf 53332287348761) (lf 13288128572) (lf 53332287348761) (lf 53332287348761)) (lf 114852675792889672121417788) (lf 83572547584016))) (node (node (node (lf 9739988966106397196292) (lf 138548935098396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11437512784544503480342) (lf 122608835002438) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990887) (lf 118755041181784) (lf 1990887) (lf 1990887)) (lf 3522847)) (node (node (lf 10035389081661512728584) (lf 138550948364346) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11953940565910645915652) (lf 882780301540491272) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13429734148749317144620) (lf 3293533)) (node (node (lf 1286173) (lf 105012487667720) (lf 1286173) (lf 1286173)) (node (lf 133605361377491) (lf 945863679390810132) (lf 133605361377491) (lf 133605361377491)) (lf 8121147495) (lf 963877533110681628)) (node (node (lf 125355869667460) (lf 1826866) (lf 125355869667460) (lf 125355869667460)) (node (lf 9150593986187843240088) (lf 118760544075846) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2056439) (lf 113259361976336)))) (node (node (node (node (lf 548869) (lf 116558433779736) (lf 548869) (lf 548869)) (node (lf 15637749927) (lf 15570108511) (lf 15637749927) (lf 15637749927)) (node (lf 68725718605853) (lf 950364) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873)) (node (node (lf 10403029131) (lf 9297996775047603634216) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550665754) (lf 122610042962008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449944167) (lf 3506491)) (node (node (lf 10182981046451145187346) (lf 117661569302606) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15772377291) (lf 9396191244) (lf 15772377291) (lf 15772377291)) (lf 7449927759) (lf 3309933)) (node (node (lf 778273) (lf 1044912086343999500) (lf 778273) (lf 778273)) (node (lf 64327672045637) (lf 11140726822) (lf 64327672045637) (lf 64327672045637)) (lf 17249018089) (lf 13087801408))) (node (node (node (lf 1409392645) (lf 92369446043676) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654346) (lf 14966226994) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1827023) (lf 1044953867785797682) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 9731940491) (lf 105564659515436) (lf 9731940491) (lf 9731940491)) (node (lf 11658900736126696767516) (lf 74770817384456) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 66528037642341) (lf 3342661)) (node (node (lf 14429905047) (lf 123159932829786) (lf 14429905047) (lf 14429905047)) (node (lf 44535523106831) (lf 93464662720532) (lf 44535523106831) (lf 44535523106831)) (lf 13577380161132323209296) (lf 3187075)) (node (node (lf 1826959) (lf 122610042732564) (lf 1826959) (lf 1826959)) (node (lf 119311441748167) (lf 93463857479722) (lf 119311441748167) (lf 119311441748167)) (lf 16846250203) (lf 1008922877850550356))) (node (node (node (lf 13355786375) (lf 7822284264148849655836) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 1004421477313478724) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 942181) (lf 7785381948) (lf 942181) (lf 942181)) (lf 3326229)) (node (node (lf 13892722831) (lf 113261912113206) (lf 13892722831) (lf 13892722831)) (node (lf 581699) (lf 127552476479496) (lf 581699) (lf 581699)) (lf 7315742763) (lf 3227987)) (node (node (lf 6107144219) (lf 9298276022413756923988) (lf 6107144219) (lf 6107144219)) (node (lf 1513271053890756624) (lf 5369118740) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16846315731) (lf 13087408144)) (node (node (lf 15100813465) (lf 1044957720237375526) (lf 15100813465) (lf 15100813465)) (node (lf 66526426865689) (lf 14496235580) (lf 66526426865689) (lf 66526426865689)) (lf 140754468946156) (lf 9150287701274697891856))) (node (node (node (lf 92918464454791) (lf 8265096193911231774748) (lf 92918464454791) (lf 92918464454791)) (node (lf 1499305) (lf 1004421477716131914) (lf 1499305) (lf 1499305)) (node (lf 1990851) (lf 1062977062656868444) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 720655664502898824) (lf 9298239979323086733370) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12027736550504384708614) (lf 9395404812) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177963) (lf 3440993)) (node (node (lf 33537319477261) (lf 1004410478170505224) (lf 33537319477261) (lf 33537319477261)) (node (lf 8929206034056095482002) (lf 1062957271447273492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130803) (lf 878304193461829676)) (node (node (lf 88859811084653856798556166) (lf 13154115652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 67626206978123) (lf 118760812511306) (lf 67626206978123) (lf 67626206978123)) (lf 2023663) (lf 136349106503696)))) (node (node (node (node (lf 1138821) (lf 131951596797976) (lf 1138821) (lf 1138821)) (node (lf 1384585) (lf 1564788) (lf 1384585) (lf 1384585)) (node (lf 68725718556701) (lf 118753161871410) (lf 68725718556701) (lf 68725718556701)) (lf 17249018097)) (node (node (lf 11476885643) (lf 113260972589096) (lf 11476885643) (lf 11476885643)) (node (lf 137451705688218) (lf 12818743388) (lf 137451705688218) (lf 137451705688218)) (lf 6912794663) (lf 3375425)) (node (node (lf 1237015) (lf 136353267253326) (lf 1237015) (lf 1237015)) (node (lf 15906463941) (lf 76973599064076) (lf 15906463941) (lf 15906463941)) (lf 16175194319) (lf 3482023)) (node (node (lf 1319067) (lf 1826836) (lf 1319067) (lf 1319067)) (node (lf 119311307530437) (lf 1062940778772709414) (lf 119311307530437) (lf 119311307530437)) (lf 2056315) (lf 14631329882))) (node (node (node (lf 1122437) (lf 9297915703657241051164) (lf 1122437) (lf 1122437)) (node (lf 1053944579064422538) (lf 122609103093820) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 53332555800609) (lf 7785381938) (lf 53332555800609) (lf 53332555800609)) (lf 3178765)) (node (node (lf 95118293082253) (lf 131952938975276) (lf 95118293082253) (lf 95118293082253)) (node (lf 516143) (lf 74772964868104) (lf 516143) (lf 516143)) (lf 13282196222757368004648) (lf 3162443)) (node (node (lf 48929945329673) (lf 136354475212896) (lf 48929945329673) (lf 48929945329673)) (node (lf 1071978770998051014) (lf 491540) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1153054011731837160) (lf 3416479)) (node (node (lf 4362346525) (lf 14966226964) (lf 4362346525) (lf 4362346525)) (node (lf 9076798002144061571222) (lf 13153894450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072701) (lf 1008923977362178134))) (node (node (node (lf 13355901063) (lf 9298023790048298139676) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 1062957271447494724) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 942187) (lf 7969939303522319876164) (lf 942187) (lf 942187)) (lf 3473693)) (node (node (lf 13892706439) (lf 136351656640566) (lf 13892706439) (lf 13892706439)) (node (lf 1630403) (lf 945830694041829384) (lf 1630403) (lf 1630403)) (lf 15906726091) (lf 3178841)) (node (node (lf 12550643867) (lf 9298167939321234718810) (lf 12550643867) (lf 12550643867)) (node (lf 102158438020456222141603906) (lf 107756703416340) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 68727597867093) (lf 927848735823216664)) (node (node (lf 319523) (lf 122606955495466) (lf 319523) (lf 319523)) (node (lf 136903762043093) (lf 950332) (lf 136903762043093) (lf 136903762043093)) (lf 974959) (lf 9297915697060171284496))) (node (node (node (lf 684626317392527492) (lf 8265123215508996046876) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1581209) (lf 122610042732624) (lf 1581209) (lf 1581209)) (lf 7852597349) (lf 3408175)) (node (node (lf 87970662154376) (lf 119859653066816) (lf 87970662154376) (lf 87970662154376)) (node (lf 1035941177349128326) (lf 76971182817292) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507057823917) (lf 3539297)) (node (node (lf 51131384569869) (lf 909801897895477256) (lf 51131384569869) (lf 51131384569869)) (node (lf 64327403610195) (lf 129749620490260) (lf 64327403610195) (lf 64327403610195)) (lf 16577880247) (lf 13087653934)) (node (node (lf 819750800968704134) (lf 13557555274) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 138003407855819) (lf 753744) (lf 138003407855819) (lf 138003407855819)) (lf 1958079) (lf 7084252369413516525592)))) (node (node (node (node (lf 1204359) (lf 9150548914451132366872) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 14965768242) (lf 1400875) (lf 1400875)) (node (lf 1826911) (lf 1044942872669356082) (lf 1826911) (lf 1826911)) (lf 17248821441)) (node (node (lf 24740957921293) (lf 131952670539816) (lf 24740957921293) (lf 24740957921293)) (node (lf 68723839311931) (lf 129757338304620) (lf 68723839311931) (lf 68723839311931)) (lf 15638257831) (lf 3506497)) (node (node (lf 10268893331) (lf 123159530176596) (lf 10268893331) (lf 10268893331)) (node (lf 15839346884) (lf 8707836057283482812428) (lf 15839346884) (lf 15839346884)) (lf 16040911055) (lf 3228021)) (node (node (lf 1826977) (lf 107758515421204) (lf 1826977) (lf 1826977)) (node (lf 118761551708356) (lf 1044926379995037734) (lf 118761551708356) (lf 118761551708356)) (lf 8255266875) (lf 16913031292))) (node (node (node (lf 1105927) (lf 7084387479601361141788) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 12818743356) (lf 59926403964941) (lf 59926403964941)) (node (lf 106390194929471084095471648) (lf 107759924707388) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326221)) (node (node (lf 11611119757) (lf 105564793733166) (lf 11611119757) (lf 11611119757)) (node (lf 1564847) (lf 91268592222216) (lf 1564847) (lf 1564847)) (lf 1117024664621465828) (lf 3293515)) (node (node (lf 10330573015638421454856) (lf 138555109113976) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8781650092016033906830) (lf 655380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140753663525096) (lf 3408255)) (node (node (lf 4362346513) (lf 122606687060006) (lf 4362346513) (lf 4362346513)) (node (lf 53332287348821) (lf 15570108466) (lf 53332287348821) (lf 53332287348821)) (lf 68727329366077) (lf 1080987068958376032))) (node (node (node (lf 13745036271623) (lf 119857237147676) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289920813158002606098) (lf 1004418178912763974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1925349) (lf 1044942873474957380) (lf 1925349) (lf 1925349)) (lf 3408159)) (node (node (lf 44531361898505) (lf 8855301948771138011194) (lf 44531361898505) (lf 44531361898505)) (node (lf 1459221260487139394) (lf 74774575726600) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16846250155) (lf 3391835)) (node (node (lf 12550627467) (lf 74773166194696) (lf 12550627467) (lf 12550627467)) (node (lf 118211795902611) (lf 129749620326420) (lf 118211795902611) (lf 118211795902611)) (lf 13724918087124272316500) (lf 1008913529116033048)) (node (node (lf 1384581) (lf 93464864456746) (lf 1384581) (lf 1384581)) (node (lf 136904298930389) (lf 13154091076) (lf 136904298930389) (lf 136904298930389)) (lf 2105591) (lf 102264245534736))) (node (node (node (lf 756688309946753156) (lf 9298167905236374257692) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 2039961) (lf 122609640112210) (lf 2039961) (lf 2039961)) (lf 7852564549) (lf 3227955)) (node (node (lf 3422724115) (lf 138551351017536) (lf 3422724115) (lf 3422724115)) (node (lf 58829174300683) (lf 93467883945996) (lf 58829174300683) (lf 58829174300683)) (lf 16980484325) (lf 3342691)) (node (node (lf 87971467575436) (lf 76972189450252) (lf 87971467575436) (lf 87971467575436)) (node (lf 46734814781461) (lf 127550328897556) (lf 46734814781461) (lf 46734814781461)) (lf 2039929) (lf 981891932828155950)) (node (node (lf 1035927981531652230) (lf 1826896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1126021967331868826) (lf 127557442535506) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8658067553) (lf 9150287705672744402968))))) (node (node (node (node (node (lf 90117) (lf 9297996766251510611992) (lf 90117) (lf 90117)) (node (lf 162734700568584) (lf 778332) (lf 162734700568584) (lf 162734700568584)) (node (lf 53332555816989) (lf 14496464984) (lf 53332555816989) (lf 53332555816989)) (lf 8657969249)) (node (node (lf 5033517067) (lf 7084387486198430908456) (lf 5033517067) (lf 5033517067)) (node (lf 33539064487963) (lf 1044953867785855064) (lf 33539064487963) (lf 33539064487963)) (lf 1941733) (lf 3522871)) (node (node (lf 115459056910483) (lf 9298239982621621616704) (lf 115459056910483) (lf 115459056910483)) (node (lf 99740291233317385788735498) (lf 9395994636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584211023) (lf 3195245)) (node (node (lf 270363) (lf 945832893937762316) (lf 270363) (lf 270363)) (node (lf 64327403610181) (lf 93469628776486) (lf 64327403610181) (lf 64327403610181)) (lf 13872528070710259417176) (lf 13087752250))) (node (node (node (lf 872488965) (lf 9298167903037351002136) (lf 872488965) (lf 872488965)) (node (lf 102815948431499) (lf 127550328660018) (lf 102815948431499) (lf 102815948431499)) (node (lf 1843423) (lf 129749620490290) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 9887652997286160605188) (lf 95669054717996) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 68723839311917) (lf 765686706262409224) (lf 68723839311917) (lf 68723839311917)) (lf 9076870068535266164902) (lf 3227973)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (node (lf 15839297676) (lf 11408850964) (lf 15839297676) (lf 15839297676)) (lf 62129722695761) (lf 3449251)) (node (node (lf 1237135) (lf 115455096930324) (lf 1237135) (lf 1237135)) (node (lf 65426915254343) (lf 127554758180906) (lf 65426915254343) (lf 65426915254343)) (lf 16980598971) (lf 1080977173353726030))) (node (node (node (lf 9597689991) (lf 9150422815860589019164) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 107758515519556) (lf 130303739125901) (lf 130303739125901)) (node (lf 1153045214564909216) (lf 1062968266563715132) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227925)) (node (node (lf 9731956875) (lf 9298113871936450363438) (lf 9731956875) (lf 9731956875)) (node (lf 140750441922720) (lf 107761266884616) (lf 140750441922720) (lf 140750441922720)) (lf 1925227) (lf 3293521)) (node (node (lf 972865490711134344) (lf 9150593983432754987092) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1513271053890756686) (lf 15838576660) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7852679219) (lf 117660831105059)) (node (node (lf 12953329821) (lf 1004418176765280294) (lf 12953329821) (lf 12953329821)) (node (lf 66526426882073) (lf 13556596796) (lf 66526426882073) (lf 66526426882073)) (lf 140754468946156) (lf 6198808649475800924176))) (node (node (node (lf 9740061023700435124228) (lf 8043708243428550230044) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16577388711) (lf 122609103142986) (lf 16577388711) (lf 16577388711)) (node (lf 1892547) (lf 8707908156658962727000) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 79724190736521) (lf 9298113878533520130106) (lf 79724190736521) (lf 79724190736521)) (node (lf 1026937276495052932) (lf 8560199052099731406856) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13429788193594314407980) (lf 3318163)) (node (node (lf 15944730714125) (lf 105012487749640) (lf 15944730714125) (lf 15944730714125)) (node (lf 8929206034056162730178) (lf 972885277557686292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8121147479) (lf 981891931620196380)) (node (node (lf 1368103) (lf 516156) (lf 1368103) (lf 1368103)) (node (lf 1117015867454570648) (lf 13288308806) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2056431) (lf 116557896908816)))) (node (node (node (node (lf 155659) (lf 117657945423896) (lf 155659) (lf 155659)) (node (lf 11342766217) (lf 15571083368) (lf 11342766217) (lf 11342766217)) (node (lf 68725987057749) (lf 129757942218856) (lf 68725987057749) (lf 68725987057749)) (lf 17249050865)) (node (node (lf 11476770955) (lf 105564391079976) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550600218) (lf 127556167467100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7986815079) (lf 3522875)) (node (node (lf 10182981044251920580612) (lf 119860592590926) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14698504331) (lf 76971183144972) (lf 14698504331) (lf 14698504331)) (lf 7449731119) (lf 3342701)) (node (node (lf 221199) (lf 122606955347988) (lf 221199) (lf 221199)) (node (lf 51132995510293) (lf 118758396592166) (lf 51132995510293) (lf 51132995510293)) (lf 17249018073) (lf 13826023502))) (node (node (node (lf 4630618117) (lf 7822176177757792567324) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064430763) (lf 107758515421244) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1843297) (lf 1062968266563715122) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 10537246859) (lf 116559775957036) (lf 10537246859) (lf 10537246859)) (node (lf 532543) (lf 882780298318872584) (lf 532543) (lf 532543)) (lf 66528037642281) (lf 3162439)) (node (node (lf 1253401) (lf 136354072559706) (lf 1253401) (lf 1253401)) (node (lf 61028197556295) (lf 1044928579017981972) (lf 61028197556295) (lf 61028197556295)) (lf 132507192107241) (lf 3219847)) (node (node (lf 8191210140627507527822) (lf 6376095764) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211661586583) (lf 882798991627550762) (lf 118211661586583) (lf 118211661586583)) (lf 16846250171) (lf 1080980471888609364))) (node (node (node (lf 11208351879) (lf 8265006121918684200988) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 107758515617860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 827459) (lf 1062977062656868412) (lf 827459) (lf 827459)) (lf 3424537)) (node (node (lf 11745222795) (lf 116560447045686) (lf 11745222795) (lf 11745222795)) (node (lf 614467) (lf 129751499767816) (lf 614467) (lf 614467)) (lf 7181262891) (lf 3277139)) (node (node (lf 6107389979) (lf 8265123247394833252438) (lf 6107389979) (lf 6107389979)) (node (lf 1728595) (lf 6174425108) (lf 1728595) (lf 1728595)) (lf 137455464243410) (lf 954870333050617872)) (node (node (lf 12953329809) (lf 1062972118746890278) (lf 12953329809) (lf 12953329809)) (node (lf 66526963769369) (lf 753724) (lf 66526963769369) (lf 66526963769369)) (lf 16980590828) (lf 7084306408210998558736))) (node (node (node (lf 84122371432581) (lf 8855392004271011168284) (lf 84122371432581) (lf 84122371432581)) (node (lf 1499289) (lf 111057050501194) (lf 1499289) (lf 1499289)) (node (lf 1089999768121016514) (lf 127551134302300) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3309867)) (node (node (lf 79724123619464) (lf 9298276008120105762874) (lf 79724123619464) (lf 79724123619464)) (node (lf 127008023109831) (lf 76969169551372) (lf 127008023109831) (lf 127008023109831)) (lf 132507057873069) (lf 3473761)) (node (node (lf 33537050976269) (lf 891817738707189768) (lf 33537050976269) (lf 33537050976269)) (node (lf 1744981) (lf 111056849027092) (lf 1744981) (lf 1744981)) (lf 16712130791) (lf 11543085091)) (node (node (lf 88859811120682653817520134) (lf 13289119814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133398212635) (lf 13556744266) (lf 51133398212635) (lf 51133398212635)) (lf 2023647) (lf 138548129792016)))) (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (node (lf 1908905) (lf 950367) (lf 1908905) (lf 1908905)) (node (lf 12839492374438441861204) (lf 127550328635442) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17249018081)) (node (node (lf 13624500363) (lf 116559507521576) (lf 13624500363) (lf 13624500363)) (node (lf 1126004372998013082) (lf 14966227036) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040927463) (lf 3408193)) (node (node (lf 3691192343) (lf 138552290541646) (lf 3691192343) (lf 3691192343)) (node (lf 13624713357) (lf 909804096717406220) (lf 13624713357) (lf 13624713357)) (lf 16175194287) (lf 3506545)) (node (node (lf 1319063) (lf 14965686292) (lf 1319063) (lf 1319063)) (node (lf 118761551708356) (lf 7453367402570055188518) (lf 118761551708356) (lf 118761551708356)) (lf 8389615707) (lf 15033983072))) (node (node (node (lf 13221568645) (lf 94568469331996) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 14965932092) (lf 1417261) (lf 1417261)) (node (lf 106390194929471084095537232) (lf 1062977062656868402) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3244301)) (node (node (lf 10537279629) (lf 136350985551916) (lf 10537279629) (lf 10537279629)) (node (lf 1581247) (lf 1044909887320129544) (lf 1581247) (lf 1581247)) (lf 13282196226605860028456) (lf 3195211)) (node (node (lf 10330320810210796666888) (lf 138553498501216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 999912930287337614) (lf 13153894420) (lf 999912930287337614) (lf 999912930287337614)) (lf 132507124990184) (lf 3539325)) (node (node (lf 6509830173) (lf 12819152934) (lf 6509830173) (lf 6509830173)) (node (lf 9076798002144061472918) (lf 655410) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727732084797) (lf 1117010368419266646))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 1062972120760156228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 876611) (lf 972885277826285636) (lf 876611) (lf 876611)) (lf 3490077)) (node (node (lf 13892968591) (lf 105565599039546) (lf 13892968591) (lf 13892968591)) (node (lf 1663171) (lf 74772965113864) (lf 1663171) (lf 1663171)) (lf 15906726059) (lf 3211609)) (node (node (lf 14698127515) (lf 122606687084582) (lf 14698127515) (lf 14698127515)) (node (lf 102158438020455122562727954) (lf 5369200660) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 112434676557187077582389332) (lf 954870333587488792)) (node (node (lf 352291) (lf 1004410480452206634) (lf 352291) (lf 352291)) (node (lf 119311441764505) (lf 13153992772) (lf 119311441764505) (lf 119311441764505)) (lf 974943) (lf 94567664025616))) (node (node (node (lf 756683911430455428) (lf 9298140883638609985564) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2040001) (lf 129757338239056) (lf 2040001) (lf 2040001)) (lf 7047258181) (lf 3440943)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (node (lf 1035945575395639430) (lf 76971988123660) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980517101) (lf 3162467)) (node (node (lf 85837127663781805736280084) (lf 105012487913480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 64327672045651) (lf 972892974139195412) (lf 64327672045651) (lf 64327672045651)) (lf 16577781975) (lf 927848737299611694)) (node (node (lf 1035927981531660455) (lf 13556768842) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410684874907) (lf 15570108496) (lf 120410684874907) (lf 120410684874907)) (lf 9445859000902036996286) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 8265123213309972791320) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 122608700391474) (lf 32438747504683) (lf 32438747504683)) (node (lf 794719) (lf 1062958370958917682) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 80999653353768227677749252) (lf 136350717116456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33539064438813) (lf 630578715964833800) (lf 33539064438813) (lf 33539064438813)) (lf 16040911047) (lf 3522881)) (node (node (lf 10268893319) (lf 131955623329876) (lf 10268893319) (lf 10268893319)) (node (lf 13557596300) (lf 1044912086343974924) (lf 13557596300) (lf 13557596300)) (lf 16040911023) (lf 3277173)) (node (node (lf 1269911) (lf 122608700391444) (lf 1269911) (lf 1269911)) (node (lf 14295908548) (lf 11408998442) (lf 14295908548) (lf 14295908548)) (lf 8255135803) (lf 954876383787122766))) (node (node (node (lf 2617319431) (lf 102265050841116) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 14966227004) (lf 59927477723149) (lf 59927477723149)) (node (lf 106390194929471083827036192) (lf 6174670908) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3457297)) (node (node (lf 6346382602072256233604) (lf 113261375242286) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1441187619047702560) (lf 93467615510536) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1080992019110461608) (lf 3178833)) (node (node (lf 10268893321) (lf 8043744303011894837332) (lf 10268893321) (lf 10268893321)) (node (lf 62128917192783) (lf 14093533204) (lf 62128917192783) (lf 62128917192783)) (lf 1990771) (lf 3441023)) (node (node (lf 6509830161) (lf 1004410480183771174) (lf 6509830161) (lf 6509830161)) (node (lf 66526426882133) (lf 15838576690) (lf 66526426882133) (lf 66526426882133)) (lf 68727329235005) (lf 1117015865977405536))) (node (node (node (lf 22541129293831) (lf 123155772080156) (lf 22541129293831) (lf 22541129293831)) (node (lf 11289920815357025861650) (lf 1004421477447696454) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990885) (lf 108859436531782) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 44531361882121) (lf 9150449853951027707962) (lf 44531361882121) (lf 44531361882121)) (node (lf 1459212463387459588) (lf 74772965195784) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 15772246187) (lf 3490139)) (node (node (lf 14698111115) (lf 1004393985495842824) (lf 14698111115) (lf 14698111115)) (node (lf 133605361361107) (lf 7785119764) (lf 133605361361107) (lf 133605361361107)) (lf 13724936101522781798484) (lf 1116999920173121560)) (node (node (lf 1876137) (lf 1062972119015325738) (lf 1876137) (lf 1876137)) (node (lf 123709622493337) (lf 127556503011396) (lf 123709622493337) (lf 123709622493337)) (lf 2105583) (lf 7822257235954015617040))) (node (node (node (lf 1138699) (lf 9150666010240467468316) (lf 1138699) (lf 1138699)) (node (lf 16711688345) (lf 1044950569250971730) (lf 16711688345) (lf 16711688345)) (lf 15906709733) (lf 3309875)) (node (node (lf 5570207763) (lf 8855392024062220468288) (lf 5570207763) (lf 5570207763)) (node (lf 12175328519692063694914) (lf 9395732492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 15906676909) (lf 3178857)) (node (node (lf 10738704538) (lf 1004393985764278284) (lf 10738704538) (lf 10738704538)) (node (lf 64327135158293) (lf 129749620588564) (lf 64327135158293) (lf 64327135158293)) (lf 66528440393833) (lf 13087719478)) (node (node (lf 1384489) (lf 14093639762) (lf 1384489) (lf 1384489)) (node (lf 1126021967331803290) (lf 14093811794) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8658067521) (lf 9297861658262689251352))))) (node (node (node (node (node (lf 155653) (lf 8265006119719660945432) (lf 155653) (lf 155653)) (node (lf 1384615) (lf 1826908) (lf 1384615) (lf 1384615)) (node (lf 68725718605909) (lf 15570108508) (lf 68725718605909) (lf 68725718605909)) (lf 8657969217)) (node (node (lf 80396297311661228071944203) (lf 102265856147496) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 67624059232307) (lf 1062968266563772504) (lf 67624059232307) (lf 67624059232307)) (lf 1876165) (lf 3359035)) (node (node (lf 46731190542357) (lf 9298276011418640646208) (lf 46731190542357) (lf 46731190542357)) (node (lf 14698537163) (lf 127552744914956) (lf 14698537163) (lf 14698537163)) (lf 7584210991) (lf 3244397)) (node (node (lf 270359) (lf 972854491702034444) (lf 270359) (lf 270359)) (node (lf 48933972254741) (lf 11140562982) (lf 48933972254741) (lf 48933972254741)) (lf 16712130793) (lf 927848738104918074))) (node (node (node (lf 1409359877) (lf 6862945485923151052828) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 129749620351026) (lf 129205167038635) (lf 129205167038635)) (node (lf 1827035) (lf 1044950569250865202) (lf 1827035) (lf 1827035)) (lf 3318163)) (node (node (lf 86321394720907) (lf 100067101294636) (lf 86321394720907) (lf 86321394720907)) (node (lf 68723839311901) (lf 9126969352) (lf 68723839311901) (lf 68723839311901)) (lf 1908841) (lf 3260741)) (node (node (lf 12282159239) (lf 136353804124246) (lf 12282159239) (lf 12282159239)) (node (lf 44535523139655) (lf 882798990016725012) (lf 44535523139655) (lf 44535523139655)) (lf 111225898279995991999184976) (lf 3506553)) (node (node (lf 1826967) (lf 122609640030228) (lf 1826967) (lf 1826967)) (node (lf 48934106488855) (lf 129753781469226) (lf 48934106488855) (lf 48934106488855)) (lf 16846315739) (lf 963886881576763476))) (node (node (node (lf 10134560903) (lf 9297996768450533867548) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 1004418178778546244) (lf 15906218125) (lf 15906218125)) (node (lf 843877) (lf 118755041148988) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 9731956871) (lf 102266795671606) (lf 9731956871) (lf 9731956871)) (node (lf 1597507) (lf 9127460872) (lf 1597507) (lf 1597507)) (lf 7449976939) (lf 3162451)) (node (node (lf 1269787) (lf 9298167936022699835476) (lf 1269787) (lf 1269787)) (node (lf 1513262256791076880) (lf 950292) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 7718199347) (lf 119859854393379)) (node (node (lf 15100813469) (lf 1004421475300212774) (lf 15100813469) (lf 15100813469)) (node (lf 66526963769429) (lf 655420) (lf 66526963769429) (lf 66526963769429)) (lf 140754468946156) (lf 6862891436130552741904))) (node (node (node (lf 9740061028098481635332) (lf 8265069172313467502620) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1107989974220062870) (lf 945866978798223434) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990891) (lf 1044953868591235160) (lf 1990891) (lf 1990891)) (lf 3424553)) (node (node (lf 88520417976457) (lf 9298140900131284402234) (lf 88520417976457) (lf 88520417976457)) (node (lf 12027736550504854511682) (lf 945830696323792904) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13429788191944845590572) (lf 3375457)) (node (node (lf 33537051025421) (lf 122604673794056) (lf 33537051025421) (lf 33537051025421)) (node (lf 8043744303020015894674) (lf 107758314094612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147447) (lf 1008913529384468508)) (node (node (lf 30239724216359) (lf 1564732) (lf 30239724216359) (lf 30239724216359)) (node (lf 1117015867454554264) (lf 127556637229126) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 2056415) (lf 123154966773776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856968712216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 15839256684) (lf 15637749927) (lf 15637749927)) (node (lf 53332555767837) (lf 15570206824) (lf 53332555767837) (lf 53332555767837)) (lf 17249050849)) (node (node (lf 13624254603) (lf 7822284270745919422504) (lf 13624254603) (lf 13624254603)) (node (lf 104466155389082) (lf 127550328922204) (lf 104466155389082) (lf 104466155389082)) (lf 7047274567) (lf 3178813)) (node (node (lf 10182981046450943836164) (lf 123159127523406) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 129207314800843) (lf 972854491232043020) (lf 129207314800843) (lf 129207314800843)) (lf 16175194347) (lf 3285391)) (node (node (lf 778263) (lf 516116) (lf 778263) (lf 778263)) (node (lf 64327672045589) (lf 11140825126) (lf 64327672045589) (lf 64327672045589)) (lf 16712016089) (lf 14228676692))) (node (node (node (lf 4630683653) (lf 8264898035527627112476) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981860438154) (lf 122608700391484) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53332555800657) (lf 127550328897586) (lf 53332555800657) (lf 53332555800657)) (lf 3391755)) (node (node (lf 11610988683) (lf 119858310889516) (lf 11610988683) (lf 11610988683)) (node (lf 516155) (lf 74772159561736) (lf 516155) (lf 516155)) (lf 13282196226605860044900) (lf 3211591)) (node (node (lf 13745439023113) (lf 138553095848026) (lf 13745439023113) (lf 13745439023113)) (node (lf 43435743043599) (lf 1062942977795899412) (lf 43435743043599) (lf 43435743043599)) (lf 141303419347177) (lf 3375485)) (node (node (lf 2214830105) (lf 127550328922132) (lf 2214830105) (lf 2214830105)) (node (lf 9076798002144061571270) (lf 93466273742890) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846119099) (lf 1117009268907638868))) (node (node (node (lf 13355835527) (lf 8855301932278463594524) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 1044942878508122180) (lf 131403384971431) (lf 131403384971431)) (node (lf 876647) (lf 129750157590588) (lf 876647) (lf 876647)) (lf 3490073)) (node (node (lf 13892706443) (lf 123157516910646) (lf 13892706443) (lf 13892706443)) (node (lf 680003) (lf 9127755784) (lf 680003) (lf 680003)) (lf 16040960235) (lf 3408215)) (node (node (lf 10537361555) (lf 9150593984532266614870) (lf 10537361555) (lf 10537361555)) (node (lf 50033618231379) (lf 127550328553492) (lf 50033618231379) (lf 50033618231379)) (lf 68727597867123) (lf 981891930814890000)) (node (node (lf 15100813457) (lf 122606687518758) (lf 15100813457) (lf 15100813457)) (node (lf 12691900407449987498068) (lf 15570108476) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 17181941996) (lf 92368640737296))) (node (node (node (lf 92918464454789) (lf 9150539909450900865052) (lf 92918464454789) (lf 92918464454789)) (node (lf 2039991) (lf 122609103437898) (lf 2039991) (lf 2039991)) (node (lf 1876069) (lf 129750157590620) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 87970662170764) (lf 113262583201856) (lf 87970662170764) (lf 87970662170764)) (node (lf 1035945575865442498) (lf 76969840640012) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 15906726061) (lf 3490145)) (node (node (lf 51129237020685) (lf 1004411577682149384) (lf 51129237020685) (lf 51129237020685)) (node (lf 51133264076883) (lf 1044946171204288532) (lf 51133264076883) (lf 51133264076883)) (lf 16712130775) (lf 954870334929666092)) (node (node (lf 96218610196615) (lf 13288333382) (lf 96218610196615) (lf 96218610196615)) (node (lf 104576584825608357357961242) (lf 127556905664586) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023615) (lf 9298113855443775946768)))) (node (node (node (node (lf 1597573) (lf 138548666662936) (lf 1597573) (lf 1597573)) (node (lf 15637749897) (lf 1826932) (lf 15637749897) (lf 15637749897)) (node (lf 12839366271999406669852) (lf 129749620326450) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17248952545)) (node (node (lf 7453250302387237781643) (lf 117659019165736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35738222026797) (lf 1062977062656868447) (lf 35738222026797) (lf 35738222026797)) (lf 16577798375) (lf 3440961)) (node (node (lf 5838675991) (lf 117661971955796) (lf 5838675991) (lf 5838675991)) (node (lf 15906463885) (lf 909804098328018956) (lf 15906463885) (lf 15906463885)) (lf 16040943823) (lf 3539313)) (node (node (lf 1319055) (lf 12818284564) (lf 1319055) (lf 1319055)) (node (lf 118761551708356) (lf 882796791798988838) (lf 118761551708356) (lf 118761551708356)) (lf 8389615675) (lf 16107724912))) (node (node (node (lf 1155205) (lf 100066027552796) (lf 1155205) (lf 1155205)) (node (lf 33538124898317) (lf 12818546748) (lf 33538124898317) (lf 33538124898317)) (node (lf 106389051217826615441096736) (lf 972885277557686332) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3260685)) (node (node (lf 11611021453) (lf 138550008840236) (lf 11611021453) (lf 11611021453)) (node (lf 1564859) (lf 1062924286098046984) (lf 1564859) (lf 1564859)) (lf 136905372803303) (lf 3244363)) (node (node (lf 84628054144109948558278664) (lf 136355548954736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1071978770998050958) (lf 13288128532) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 140753663541484) (lf 3359103)) (node (node (lf 4362346521) (lf 14966636582) (lf 4362346521) (lf 4362346521)) (node (lf 9076798001593970114710) (lf 14496235570) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732019261) (lf 1008926176385433690))) (node (node (node (lf 7305658333200028598407) (lf 116558702215196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 122608700784708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 106994141370981130044981282) (lf 107759924904004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 1187857) (lf 7822284280641524072506) (lf 1187857) (lf 1187857)) (node (lf 1728707) (lf 1044909887320375304) (lf 1728707) (lf 1728707)) (lf 16040943787) (lf 3227993)) (node (node (lf 12550627475) (lf 1564767) (lf 12550627475) (lf 12550627475)) (node (lf 120410953392339) (lf 118753161871380) (lf 120410953392339) (lf 120410953392339)) (lf 13724936103172250681444) (lf 963877532842246168)) (node (node (lf 417827) (lf 122606955659306) (lf 417827) (lf 417827)) (node (lf 136904298930391) (lf 115461874925636) (lf 136904298930391) (lf 136904298930391)) (lf 115457138689183988937637950) (lf 95667175669776))) (node (node (node (lf 756688309476966532) (lf 8855446047466539712540) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1384601) (lf 14966227024) (lf 1384601) (lf 1384601)) (lf 7852630117) (lf 3522863)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (node (lf 8486466157489704943750) (lf 1044912086343385100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104396091565) (lf 3228003)) (node (node (lf 85837127663781805736280076) (lf 972852292678778888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 51132995624981) (lf 115454895603732) (lf 51132995624981) (lf 51132995624981)) (lf 16577781943) (lf 954870335063883822)) (node (node (lf 1035923583082487942) (lf 1564752) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1126021967331868874) (lf 15838576720) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105473) (lf 8043483061248158040088)))) (node (node (node (node (lf 1204363) (lf 9150566928849641881624) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 122608834625586) (lf 58827831894059) (lf 58827831894059)) (node (lf 778331) (lf 115454224498738) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 9887652990688889487364) (lf 138549740404776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 68723570860077) (lf 76974940848136) (lf 68723570860077) (lf 68723570860077)) (lf 16040911015) (lf 3547567)) (node (node (lf 12282175639) (lf 136353669906516) (lf 12282175639) (lf 12282175639)) (node (lf 129755929673868) (lf 1062926485121892364) (lf 129755929673868) (lf 129755929673868)) (lf 16040714415) (lf 3309941)) (node (node (lf 1269903) (lf 122608834625556) (lf 1269903) (lf 1269903)) (node (lf 14497259716) (lf 11409162282) (lf 14497259716) (lf 14497259716)) (lf 16980599027) (lf 963883583041880142))) (node (node (node (lf 4764803079) (lf 7822257242551085383708) (lf 4764803079) (lf 4764803079)) (node (lf 1351139265865949196) (lf 1004411581708681284) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 140752589668568) (lf 127550328799292) (lf 140752589668568) (lf 140752589668568)) (lf 3490065)) (node (node (lf 3154255887) (lf 116559910174766) (lf 3154255887) (lf 3154255887)) (node (lf 11806492703664705601568) (lf 8560054936911655288840) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1117020816129425576) (lf 3211601)) (node (node (lf 10805780617) (lf 8265123246295321624660) (lf 10805780617) (lf 10805780617)) (node (lf 53331750412305) (lf 14496235540) (lf 53331750412305) (lf 53331750412305)) (lf 7986913395) (lf 3506559)) (node (node (lf 6510092321) (lf 1004411579695415334) (lf 6510092321) (lf 6510092321)) (node (lf 48934106603545) (lf 950322) (lf 48934106603545) (lf 48934106603545)) (lf 68726792364093) (lf 1135030264486920288))) (node (node (node (lf 22541666164743) (lf 131951865233436) (lf 22541666164743) (lf 22541666164743)) (node (lf 1499191) (lf 122608834805830) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 115456506298450) (lf 1876163) (lf 1876163)) (lf 3473695)) (node (node (lf 44532435656713) (lf 9298023806540972556346) (lf 44532435656713) (lf 44532435656713)) (node (lf 1459221259480481796) (lf 1044909887320457224) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1941613) (lf 3244381)) (node (node (lf 14698373275) (lf 12818907144) (lf 14698373275) (lf 14698373275)) (node (lf 120410819158163) (lf 909834881834975252) (lf 120410819158163) (lf 120410819158163)) (lf 13724936103172250566740) (lf 13087506460)) (node (node (lf 1417349) (lf 122606955954218) (lf 1417349) (lf 1417349)) (node (lf 136903762026649) (lf 129755526299716) (lf 136903762026649) (lf 136903762026649)) (lf 2105567) (lf 105562780467216))) (node (node (node (lf 1006739467) (lf 9298239962830412316700) (lf 1006739467) (lf 1006739467)) (node (lf 1116998272919339160) (lf 1062964968028889170) (lf 1116998272919339160) (lf 1116998272919339160)) (lf 15638241477) (lf 3326259)) (node (node (lf 5570453523) (lf 9150539929242110165056) (lf 5570453523) (lf 5570453523)) (node (lf 12175256455500754599946) (lf 107761535320076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16980484269) (lf 3211625)) (node (node (lf 87971467575436) (lf 12818939916) (lf 87971467575436) (lf 87971467575436)) (node (lf 51133264076869) (lf 7785381908) (lf 51133264076869) (lf 51133264076869)) (lf 70926621122665) (lf 927848737836482614)) (node (node (lf 57727112241161) (lf 14497079384) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224371956382669815962) (lf 14496268376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034801) (lf 94568200896536))))) (node (node (node (node (node (lf 286725) (lf 9298023787849274884120) (lf 286725) (lf 286725)) (node (lf 11342766217) (lf 15570821224) (lf 11342766217) (lf 11342766217)) (node (lf 51133398294557) (lf 15838576732) (lf 51133398294557) (lf 51133398294557)) (lf 8657838145)) (node (node (lf 9597722763) (lf 7822257249148155150376) (lf 9597722763) (lf 9597722763)) (node (lf 67623924949035) (lf 1062972122102333528) (lf 67623924949035) (lf 67623924949035)) (lf 1892455) (lf 3391803)) (node (node (lf 10182728842672787832836) (lf 116562057658446) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15772278987) (lf 129751768203276) (lf 15772278987) (lf 15772278987)) (lf 7449960527) (lf 3260781)) (node (node (lf 270351) (lf 76972190040076) (lf 270351) (lf 270351)) (node (lf 64327403610133) (lf 108862791794726) (lf 64327403610133) (lf 64327403610133)) (lf 16712130777) (lf 1008913531397734458))) (node (node (node (lf 4630585349) (lf 7084306414808068325404) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 129757338239026) (lf 102816082649227) (lf 102816082649227)) (node (lf 1827031) (lf 1062964968028782642) (lf 1827031) (lf 1827031)) (lf 3211529)) (node (node (lf 95117487743115) (lf 102266124582956) (lf 95117487743115) (lf 95117487743115)) (node (lf 68723570745373) (lf 74770146295816) (lf 68723570745373) (lf 68723570745373)) (lf 66528037642343) (lf 3293509)) (node (node (lf 14429642887) (lf 138552827412566) (lf 14429642887) (lf 14429642887)) (node (lf 61028331806791) (lf 93463857414164) (lf 61028331806791) (lf 61028331806791)) (lf 13577380161132323242064) (lf 3539321)) (node (node (lf 1564815) (lf 118753631862804) (lf 1564815) (lf 1564815)) (node (lf 103367511432038939215151126) (lf 11409457194) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16846315707) (lf 981901280086278228))) (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (node (lf 129753983303820) (lf 972885278027612228) (lf 129753983303820) (lf 129753983303820)) (node (lf 876645) (lf 127550328897596) (lf 876645) (lf 876645)) (lf 3293461)) (node (node (lf 11745239183) (lf 105565330604086) (lf 11745239183) (lf 11745239183)) (node (lf 565315) (lf 118756383326216) (lf 565315) (lf 565315)) (lf 7315742795) (lf 3195219)) (node (node (lf 3959660571) (lf 9298239993616737894484) (lf 3959660571) (lf 3959660571)) (node (lf 1513271052884099088) (lf 107756703334420) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16577880275) (lf 878285499884830736)) (node (node (lf 10805780625) (lf 122606687322150) (lf 10805780625) (lf 10805780625)) (node (lf 53332287332377) (lf 14093533244) (lf 53332287332377) (lf 53332287332377)) (lf 17181942010) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 8043735265026314502172) (lf 84122371432583) (lf 84122371432583)) (node (lf 1581239) (lf 972888576562495562) (lf 1581239) (lf 1581239)) (node (lf 1925315) (lf 1062968267100749912) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 720655664502898824) (lf 9298167921729048674362) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12027736546106338197510) (lf 1044909888126124040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13429788193594314358828) (lf 3408225)) (node (node (lf 51129237069837) (lf 882810539452432392) (lf 51129237069837) (lf 51129237069837)) (node (lf 8929206032956583854226) (lf 1044942872669356052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 7986667575) (lf 13087604776)) (node (node (lf 56628540137479) (lf 13154902084) (lf 56628540137479) (lf 56628540137479)) (node (lf 51133398278219) (lf 13556645962) (lf 51133398278219) (lf 51133398278219)) (lf 2056383) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 15838576735) (lf 128104447402121) (lf 128104447402121)) (node (lf 68725987057693) (lf 15838642284) (lf 68725987057693) (lf 68725987057693)) (lf 17249050817)) (node (node (lf 11476787339) (lf 9298023796645367906344) (lf 11476787339) (lf 11476787339)) (node (lf 137451705688234) (lf 129749620613212) (lf 137451705688234) (lf 137451705688234)) (lf 7047274535) (lf 3350935)) (node (node (lf 10182981046451145187332) (lf 131955220676686) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8634058124478159274122) (lf 1044912086343712780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194343) (lf 3457393)) (node (node (lf 86441664369572614215221262) (lf 1564692) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327135043605) (lf 129753513033766) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315186392) (lf 14362894422))) (node (node (node (lf 9463472261) (lf 8855193845887406506012) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578930204810) (lf 122608834625596) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 70925010313305) (lf 129749620588594) (lf 70925010313305) (lf 70925010313305)) (lf 3457291)) (node (node (lf 95117487743109) (lf 123156845821996) (lf 95117487743109) (lf 95117487743109)) (node (lf 516151) (lf 945830694041583624) (lf 516151) (lf 516151)) (lf 13282160193960349040680) (lf 3227975)) (node (node (lf 18143619751945) (lf 131956428636256) (lf 18143619751945) (lf 18143619751945)) (node (lf 113813078204559) (lf 409620) (lf 113813078204559) (lf 113813078204559)) (lf 1153054011731837160) (lf 3391869)) (node (node (lf 2214830097) (lf 129757338238996) (lf 2214830097) (lf 2214830097)) (node (lf 8191327264458147414166) (lf 491570) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9298289549712696230074) (lf 981902379597906006))) (node (node (node (lf 11208417415) (lf 9150449837458353291292) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 1044942872669577284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 942183) (lf 107758314192964) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 11745222791) (lf 131953610063926) (lf 11745222791) (lf 11745222791)) (node (lf 1614019) (lf 74772159807496) (lf 1614019) (lf 1614019)) (lf 16846266603) (lf 3424599)) (node (node (lf 10537361547) (lf 8855446081551400173658) (lf 10537361547) (lf 10537361547)) (node (lf 63228026200147) (lf 129749620244500) (lf 63228026200147) (lf 63228026200147)) (lf 68727597867109) (lf 13087473688)) (node (node (lf 15101075617) (lf 12819185706) (lf 15101075617) (lf 15101075617)) (node (lf 123709622509781) (lf 15838576700) (lf 123709622509781) (lf 123709622509781)) (lf 1056863) (lf 8264898028930557345808))) (node (node (node (lf 92919001391241) (lf 9298113862040845713436) (lf 92919001391241) (lf 92919001391241)) (node (lf 1581225) (lf 122609640030288) (lf 1581225) (lf 1581225)) (node (lf 7315726437) (lf 1062977063193772136) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 87970662170760) (lf 116561118134336) (lf 87970662170760) (lf 87970662170760)) (node (lf 963883583311200390) (lf 882782497342128140) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175177957) (lf 3514795)) (node (node (lf 51131384569877) (lf 909832137216704520) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933972369477) (lf 6174670868) (lf 48933972369477) (lf 48933972369477)) (lf 16577880279) (lf 878301994572759086)) (node (node (lf 100617059360903) (lf 14966898758) (lf 100617059360903) (lf 100617059360903)) (node (lf 104576584825608357357895706) (lf 14496235600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1958111) (lf 6862891440528599253016)))) (node (node (node (node (lf 1138823) (lf 8265105198911463276568) (lf 1138823) (lf 1138823)) (node (lf 15637749897) (lf 12818284594) (lf 15637749897) (lf 15637749897)) (node (lf 12839492374438441811996) (lf 107757508788274) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17248952513)) (node (node (lf 1155085) (lf 123156577386536) (lf 1155085) (lf 1155085)) (node (lf 35738222026781) (lf 127556167565416) (lf 35738222026781) (lf 35738222026781)) (lf 15638257863) (lf 3473729)) (node (node (lf 5838921751) (lf 119860995244116) (lf 5838921751) (lf 5838921751)) (node (lf 15906414733) (lf 76971988615180) (lf 15906414733) (lf 15906414733)) (lf 16040943791) (lf 3178869)) (node (node (lf 1564833) (lf 14965768212) (lf 1564833) (lf 1564833)) (node (lf 14497259730) (lf 8560199068592405823526) (lf 14497259730) (lf 14497259730)) (lf 8255332411) (lf 16644595832))) (node (node (node (lf 1613957) (lf 9297978754052024352796) (lf 1613957) (lf 1613957)) (node (lf 59927477723179) (lf 129757338239036) (lf 59927477723179) (lf 59927477723179)) (node (lf 106390194929471084095537184) (lf 1062957271447273532) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3293453)) (node (node (lf 10537246853) (lf 9298113870836938735660) (lf 10537246853) (lf 10537246853)) (node (lf 1564855) (lf 74774575480840) (lf 1564855) (lf 1564855)) (lf 136905372803301) (lf 3260747)) (node (node (lf 10330573015638421454868) (lf 138554572243056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1071978770998018190) (lf 13556596756) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140753663541480) (lf 3383707)) (node (node (lf 6509830169) (lf 122606686978086) (lf 6509830169) (lf 6509830169)) (node (lf 1777753) (lf 753714) (lf 1777753) (lf 1777753)) (lf 68727329366109) (lf 1135026965952036954))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 909835982755938374) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1892581) (lf 8707908145663846449220) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 44531361898509) (lf 8265006138411358617658) (lf 44531361898509) (lf 44531361898509)) (node (lf 1613893) (lf 1062924286098292744) (lf 1613893) (lf 1613893)) (lf 16846250187) (lf 3359067)) (node (node (lf 14698111123) (lf 122608834625599) (lf 14698111123) (lf 14698111123)) (node (lf 133605092925651) (lf 127550328635412) (lf 133605092925651) (lf 133605092925651)) (lf 13724936103172250681428) (lf 981891931351760920)) (node (node (lf 1417385) (lf 1004421475568648234) (lf 1417385) (lf 1417385)) (node (lf 123709622509721) (lf 118760409858116) (lf 123709622509721) (lf 123709622509721)) (lf 2105595) (lf 100065222246416))) (node (node (node (lf 756688309946753158) (lf 9150593952646429409308) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2039977) (lf 115455097012306) (lf 2039977) (lf 2039977)) (lf 7315693637) (lf 3162419)) (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (node (lf 1663051) (lf 1062926485121302540) (lf 1663051) (lf 1663051)) (lf 16175177901) (lf 3309923)) (node (node (lf 87971467575436) (lf 74773166784520) (lf 87971467575436) (lf 87971467575436)) (node (lf 64327135158341) (lf 1062968266563715092) (lf 64327135158341) (lf 64327135158341)) (lf 16577650871) (lf 963877534318641198)) (node (node (lf 1035927981128999046) (lf 778320) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 999919527894007962) (lf 950352) (lf 999919527894007962) (lf 999919527894007962)) (lf 8658067577) (lf 8264843990133075312664)))) (node (node (node (node (lf 1597579) (lf 9298140881439586730008) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 6375997490) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 778327) (lf 118753162035250) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 9887652997286160605194) (lf 8265096200508301541416) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 68723570860061) (lf 630578718649188360) (lf 68723570860061) (lf 68723570860061)) (lf 16577781927) (lf 3178821)) (node (node (lf 14429659287) (lf 138552693194836) (lf 14429659287) (lf 14429659287)) (node (lf 15839346828) (lf 76973599326220) (lf 15839346828) (lf 15839346828)) (lf 1974385) (lf 3252619)) (node (node (lf 1564827) (lf 111057050353684) (lf 1564827) (lf 1564827)) (node (lf 1761367) (lf 118758665027626) (lf 1761367) (lf 1761367)) (lf 16980599019) (lf 981897981551394894))) (node (node (node (lf 4764852231) (lf 8264979100320919928860) (lf 4764852231) (lf 4764852231)) (node (lf 11611234445) (lf 1004413780731969604) (lf 11611234445) (lf 11611234445)) (node (lf 123709958062240) (lf 7785283644) (lf 123709958062240) (lf 123709958062240)) (lf 3178773)) (node (node (lf 5301739535) (lf 123156980039726) (lf 5301739535) (lf 5301739535)) (node (lf 11806492703664705601568) (lf 9127215112) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1117024664621465768) (lf 3244369)) (node (node (lf 14563942553) (lf 9298140914424935563348) (lf 14563942553) (lf 14563942553)) (node (lf 62127843434513) (lf 753684) (lf 62127843434513) (lf 62127843434513)) (lf 8255348851) (lf 3539327)) (node (node (lf 10805813401) (lf 1004413778718703654) (lf 10805813401) (lf 10805813401)) (node (lf 66526963769431) (lf 13153894460) (lf 66526963769431) (lf 66526963769431)) (lf 114852675792889672658288700) (lf 1117024662070427760))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437512784544503578646) (lf 1062958370959122502) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925351) (lf 1062968266563747928) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 10035389081661512728588) (lf 116560715481146) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11953940565910645915652) (lf 7748515291257270468616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13429788193594314408036) (lf 3277149)) (node (node (lf 8043618171440365453450) (lf 9127583752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 133604958691475) (lf 107757508788244) (lf 133604958691475) (lf 133604958691475)) (lf 2023543) (lf 927848736091652124)) (node (node (lf 1876141) (lf 1564722) (lf 1876141) (lf 1876141)) (node (lf 136904298930329) (lf 13154287684) (lf 136904298930329) (lf 136904298930329)) (lf 2105535) (lf 7822284257551779889168))) (node (node (node (lf 2885787659) (lf 9298275991627431346204) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 122609640308818) (lf 1531963) (lf 1531963)) (lf 1908965) (lf 3424567)) (node (node (lf 14161207443) (lf 9298113881832055013440) (lf 14161207443) (lf 14161207443)) (node (lf 12175328513094792527882) (lf 9395896332) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 9298240007368016167084) (lf 3309929)) (node (node (lf 10537353356) (lf 9396019212) (lf 10537353356) (lf 10537353356)) (node (lf 64327672078421) (lf 1062977062656868372) (lf 64327672078421) (lf 64327672078421)) (lf 66528306077785) (lf 954870335600754742)) (node (node (lf 162730472685576) (lf 14496292952) (lf 162730472685576) (lf 162730472685576)) (node (lf 53332555817045) (lf 127557845188696) (lf 53332555817045) (lf 53332555817045)) (lf 8658034785) (lf 7084387477402337886232))))))
set_option maxRecDepth 524288 in
private def p17360 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc36b470d8e1a1c6a36fc70d0dbd1b7638f86dc8d7f1c7c35f46b58e3e1ad2319c71f0c651b4e39586d28d7b1cac35e46618e52198230dc7290c351b1639486c48bab1cfc2ea46f98e72175237bc73d0ba91bd639d85d48de71cd42ea44558dea1152330c6f308a9197e37c84548cbb1bdc22a418f8cbe063a32dc65d031d195e330818e8c5f196c0c7462d8cae063a042c62d0109188e3178084801b188c006461b8c360032144c2ad05110a2e156828a87db10741f643a7883e0e9a17ec2cb05f90c06165830085f70b2c17d4353859a0d4a21bc41b086d10ce20d8432886b106c21a436f870a0dba5b1c1bd16c51b361038d02841308243664cfb856a33ea171c2cf05c533462138cd099db0ad46764ce38166338a65ec1bb1979060630381809997132c6654d1b839632fa647c2c7191d34660e28442993f0b2464f44e78572139a63fc2b518fd094615c825084af0ae412b433988520ce21fac42507e90c3e169830e866710a4199433188520cc219bc429066d099615b8264851f0ad4147428d856a0a321b4c2d506d10d9616a836485e70b4417943b5884e0ed21d9c42707650ec621383b085e30b4417842ed85a20bb2177c2d105dd0d9e16a8366875b109c1d643af884e0eba1fec42507f90fe621283f887ef10941fb43fb884a0fea21fc423087d10f6211843c8883108c22042f585a20bd2679c48319e50d8e16a83628387070c3074d1781de012c0fa4d158dd2192e391864a84a707c40fb849d04a5196632c818e9a270434688ccc705bd199639186648cff1c8c33f4d0f838e03ba686c55905be342e353871c9a1303e467c4d0783860b0a628c6470e390bd602984a105e9033e06780cb00410b7e16382de96c7106c303843696072cfc5e5816b16050dc65b18371070e0e0c5b04b73852e341a5b1cb7306f60ddc5b14b7396e60e3c6284d07881a33d2682c2b9018e139a681c03119de340622b81e08d9b126465a800f03ed05ce0a38172869b056c06181aa830b17fc20f8cfd069a1b5c36c87370e621b943668cc3030a0e9a67fc47b0979195634e865499eb06f467a4cfd8296166c1a683ec99f7168c147443b883610ea171c03305c5331624c84bc902f0f241e283bb102d3176287850d08d52ac637487218e461c82550c41b0366103421b4a9f953e2a840b7817115352a86558816b15412a7e5548a9f02da2b6a62ac48519892df65be8c5506f2317267cc2c7005a042c66382de99ef26c453f837914a92fee5ef8b4506f22fea67ac41b0c0e10dc652806c99e700d412281e099e3118c00d81f685230ad41484cef808e07da1b1c425084e0d8a12cc1d504b133b62d1829099d713240e98237192918a637f86e30c5133a6168849705e1339e24c81f299cb02f41254ce38382338a149c2b50525338e0a8817c99c3136c049822e99bf070405880ec84ab0ae412a4cdd95f22bec11b8b06896311cc2584cdb84a2336628d851708d50b6e16382da99af074c03f821e99ab0f0c1e0893099a711cc16f4cd1823e0ec2312c2cb099618946654ccf80560b82666c1910336050a665c1d30106087a170c47705c11a9e37186a68c8f1b8c3234cc9858e05b46478ca1198f1aa4324c68f0c91331601b81e08b5f117c23085ae8d0b12843424cc3878a10da30cc6190881073e30c81cf0585330628282b1017a092265fc0c701d9183e30782c2857b17ec15e4cbd8836180c1a084389977072c1614cb9858e11dc16e4c8188ea320265bc0f10c7d19de2ce86090be516262c285890be503c6394867681d703c40ca80ea84bf0abc12f4061804e0b7403086278c4e1a8265ac47f03c1060615581809967009c16e4ba983a607545d44cb188fe32be11f8cad806a0782337c6910c9f1cdc337459f8e62193a2cec59f0b3a11aa655c1cb1953031c0774ca7839603c219ac42901a60cd2652c6990ddb1bbc3764ca3855e06060de82c082ff05fc0c88180992b115464a84e499430e3c07c810c993f124402082e88c4f1cac3134c9d8c16170a64dc4510ab532662db84e4992f115464ac7010e521bca322c4c709c1188635286210c8a0432649c6a30e0b1c7c3824c918c421c6c2ad46b18d621ca434f4c8f88f200b41c782e0991b14b429585f299170dec07d810c991306cc0c784370cae1cdc3724c878e1a1912642c16d01451c9632686ef0e4914e6288853489cf144c12a4079811602ea03bc079001e01da221c4230885138e02781f6888f139c22384e28a6714cc2ed853898ff16ac14743358a3a0cd2335c2b904a51736214851d0671172e2e585d70b99002600480030cd51ae621483348ccf1ae433346ab8e521ac230ec61d0d55001e003800518fd320e39486668d5b1ab43594c818b721392365c6210d95000600480010dfb1234173461f8c3e1bf263fc2810a86096a356c61f0d5919ae26382fe8c4b0bfc312866a98fb1ac435cc7290e01093e15c824e8c4b189435c46638e52198a63dc2cf05c531e633c86698e3e19a231dc6eb024b1c4431d41218246049c010411b824a048401041198236046401042c385660b0a63bc0bd01c11a1602981f6857f1a1439b872c80db0aac15f406980d201b40104819878e0f141dc881898eb06540ce817c98e7177c2eb815105212dd65e7852317990df65dd852317710dbe1b7837d16e931c611d823715f1) (ReplayFast.packedGroup 6 0xae415b81fb03e6117c0f880170462273c4ef80f9142227942a18dbe80cb25744d982d719ce29340fc871f0d5218ac032803d13d501964d981f913d6019409589b305ae339c526871f0d42187c15b82b3040a09f42bc8db7140d339e4d982b7057208346734627804e0b7c31380629a030adc15c81f1001e34026eacdd312b9340615b82b91a0207ca54bc00f03c129366ea8a4d08f22a5a6eac47313cd374e1038db09ba319fc31747258502237a09bc725026d34261c78d089b9f022c1184dcd856a0ae46e5c4db012608c26e4c0db13e9370e2388dc29b8f1084060818e9b87150c6e141f9856e0ae4250805303f10b9624682e49b8b0ea402482f29b8715fc1c385589b7b0ad415c8dbc9b8300dc2428c7a9b7f0a0412d4dbd811608a26ddc16d021936e6246803d05d136de24684b09b6b150c2ac4db388fa0b8a6d8c2b70572174602381f087870f0c2e8490f855a165437947e1921e1f84486833f0fc91f861a0833b0fc1243e3f3890f067a24ba6d7c5950b8136b630a8d029b57073430a84429b5318fc0854da7816636960e0817c994300ec01380650c4e0b6a1fcc15d0b5a0fe22fcc5f91941030e06180c5004134663098d18829f053c0a68d5380d6019c0104cf18c1a110231ec63d05810a260a385950511159e2ba826484c3184c22141178ace045c1304cab854e086c6a946e98396031c6558cf10cd5174608a8563074d149637486eb0e421c3c2c185d10a49346e2dc85b7188d1a0e6cb86830de132ae1338caa99e3176c1614cab84de346c04580c703960b0c2eb85db04aa33c4655802f008e33bc010845f1b4a08bc0aa82909b4b02d468d4d8b9262362c49a4da3867621726cbc1130aca098266ac80f19aa248a409cd97102536866d083bf1256100449c4da190ae103c4934d9f82520ed26a1c1b71a85367620087fa9b3706dc09c480b9b3624941e5880a9b370efc1e088129b27044c6c940ff820203fc0d54d99878e24726cbc3c510113656008801700e9364e2ff81b70796350a6c8c2b502a206aa6c7c151052536361ed8c7a9b170cec4884d898a3a034c19b4d87851601b434386929b0b022c31dc4d3045913063f4833d122112fe25f84570981037e05f81af067a355c31d80de8c970d541d8462d88360f0408a862d087504ce317864b026507ae01d81ea9afb14746be4d8382520eca650c437194216fa6c0c0cf04a935fe16a82d307ed35f606982549aef0c146bb4d7b822e159c63b4d7982ae06aa6bbc5d70bb635d61fd8d73833a1ae26b8c64b0c5d35be0ce83fa9adb128402982f299b7034c66d4d6b80560b7404ec09d0c721aa261ac61f0d412d566228b55071e30d26b4c19d01dd13d627a85349acf030c0764d6588b208b26b1c6d90dcd355603681750ca61a6269bc0bf01bd34c63068d30844334dc11082c3032206546aa46178c2e32ea6a8c1471aa135860a6814f0041354614f8d508c1f072c3074d5b8a0a02f437286eb0c9e04943878cc11ab6037a6afc21b1735357630b82c29ab708e429342ab854a0aaa6acc0bd01bd355e20785f906a134de11085d70bb60a4c0ce8d369aab34dc2f182929aa7051c6a8c5950515353e269822a9a9b18546984d4b8c2e14da6a4c71b0d25351e10d828a99fb33f42934d4589ba0c826a1c43b1a2a04e26a0c60d1a0534fe12782550a2e08ba69ec1c908850ff62d683fc815f13c423540a7815e029c0104d3b89ee14ca69cc1c701cd348e1a08d229a4b14146924d37844219aa692cd250e2a149a69ac1950346050a699c04703e934c60e2844081d306740744d2f829210242c983ee9a5b06fc0bc4d2b816603b2694c15d0b5a0fea693c0b501d934960d886978c0a01b231ec63d0d3119b6063866a847b01b411e866d0d2d33960638ce49a47181c0368ca506a1348668582d89a3f02d41914d1d8b420fea38ac69b0e29340e0e6844099fb1bb421d464d8c9a1a62389cc8500e51bb6376871299cb144c3354cdb8a3a19aa669c50b0495332623e84970979330e1b88bfa99671b2c3524ca38b260fb2650c71b0dcd326631d80e08cbb1a9c32e4c898de61b92316c62d0dc932160218045035531de0c786f68e7f144419b473d88f2343239dc37716651ce62df84750b811cde20d8c88830b158c0c247358572336a030c2c700c11cc62ff8cc28e5f00a4642472b88ea32621a6c42506991ca620e8cfc8e47009c66946258106189230cc2b119c90af6211861885570aac15e42e1858e0b8238fc2c719651c460168cc88dfb185c29a46ef85921bf2371c60719451b6e0168ca08d3b18242e342c185560b02124c2b10491087e0e9821e86070b2c1814439837231da1a8c41b08710b9616482e485d30b241744261855e09820f5c1d103d507a60e881e884970ac412542ff85960bfa12dc1d504b50aee15582ba85bb0b1c16e42d9858e0b62173c2c905cd0b36166835087df10741f746578d3a195a34dc69d0d351a2e34e868a8d071a7434146758d3a19d20c7c6ef031d194e37786528d1f1bbc36d463d8dde18f2326c6ef0c9918e634786388c571a3c315467d8d1e19f2006c6e300191b8637186e08d871b8c36146378dc618da311c7110c451c3e388870e8cdb1c4433646cf8e461b3a042c73101091c6e398872e8db31cc436c46878e621a1a379c7370de518b639b862c8daf)) (q (ReplayFast.packedGroup 6 0x10d21f0c6f10d3606021d1ca6d18a2277212cc54304b10d8e211842512522164207892c86a7081c039432b9322271c1b182f5074626ec1f0847305be1a7c36286ab0656270c37a83e9137e0f9c1a984510ff20bea1f4c363074626ec1f0847305be1aa432483e90d461c1418a8dd51382272c261852309be16f44dc43e98dea36ec4bd417d87ce25cc0be43a38656270c4e382f50332068425289c107d226fc189897b02f205b42f785dd084610a4188896110b50cae1b1832b138a0e944dd847307c20e944dd8427136e1bd421189cd0a86122c67c432b874626ec19589908ff30c944e043a38746264237ac0f9136d0e8e1f0847306c60b7c352870d07450fae108807487c300b44c843a3936e26446e189cc86570edc2ee8423084e06640d085eb084a12944e3832b137e0c4c4bd817902da215c42d8859077e163c1f5432b85ea254c4e389cd076e17742f584a50afe163c195436387461bd41b58423084e10943fc838f070a33dc4e68a8906ca0d8c10283e08ff30dac2118427084a26ec52a8a45040a0e1c1b2836314920f8600c846107c11bd61d1837906f629521d1c3a306d6116c1b186f487470e8c37ac6f515260dec53c46f5871a0dd453f43a386d6109c21283a306c916ce1b58dc0891704ac6d18d0c85eb109c21489ef05ea26d2227c57902560f8a222c00f18f50cb607881d50cc2096c26189f084bb1234247848704ba374c227832d1bba26f4244895b088a2642244c14100663722222c025091a123c530848704ba374c227832d1bba26f4244896d06f61112244c2050846109c212839106ca00641f0c1f704d609b41f04445891e12342438ddd145e29842228a5d02de16ec6db444f891a123c4c8844f071e2982227c48d091e29844c8802d091a123c2458489088a113c2438427085234342be8ddb005a0b7c352870d0ab634343fc8427083210a417a85b30dea19fc50e802d05be1a7c07880f904b2365c67c45b38852109c17a85b3145d1fe6213842912ae0bd44a9425d84ba12342478a610afe0edc2f584a50bba163c2438a59084620843fc8a5c94b306940cc814304ea09ac6488cef137909764c8848d091e29842bf8a59088a113c2ac871701e2121c098895b192226f450e8dd901f209726efc6a30e0a137a52cc48d091e29841bf8a5c92db109c21489c305ea29624adc427085225b417a895a9bbb109c21482ec9bb70bb44de4dd9841633ba6ebc08b04590fa61f383e89bab1094214808d061d367654c8a930b7a28ea6b8c1710141154e2db855296c70a043144a3d850216ec3144041864a01020f4c48f007607f40f4443189a608ba217c1bd0c0e0b046528b6287d7217c201893087d31094214832512150e962138425072236721d1c01318f504d66b88134865b109c214848f091a26ec17a8a3c8657108c2138419084a10a4488893112562494196832b086210bc1f583e9074a0e8c63b4dd3884e10a44e282f514b537261058d0094c3109c21489cd05ea298252ec4270852123c24689c705ea29726dfc02b014218e435482dc9a8b134c27f4621812e351216dc62105b536f639086f48083010424882e69b6f150440d8c8a956306dc2ff84371562160a6d1c57907c5367e1f385b7125936761b283630026116c63d4c91884e10a46734c8799221a924a2c0a10c6a321c087493f88461094437893f08062512628c4250852024e04984db061d25862978c34904700b44b08c8e903f005c05d481d8216206e628855a8ff306640d08425103a100c0bd87f88feb1fd4411881b081e207a411c4030812208a4b0c9610d511b4e36986a0997b180c1a08cbd0ddb1bb42944d5580760182680c04700e9097612e825899cf012417748678802219a65bc5ad02ba0a4a3ffc2a5053e1ffa0fcc4c708ee07e261acda310a51fd63fa8d9d0fed293607c8543021632dc12d4a41986a12ba074c19101d1281e3098d0293e309fc11749b3897612f4288858892fb163425e497388a20d4a4b7c10d190e18d24b5c57f0799259e2d083f492c7123401e82e683d7123c0f549618c92042a4aec5e10bb21712472c5771b3d088e111815905191c9e0d88d548def371c37b46ad8016096a33ec27507c9197e26484e48cbb1a6c393462991ca239c20188448c4b1bfc35382d88be31c3438345c984b619f432f4531891e1972180c23f1b7907e616f8c9309c105f604083e70601019629184ae8013018c31484ae800326cc6e980650a62019400080271baa26ca000c5c902fa137467389b303f217c40d385df032e281c00083130882290419b852f01de1f82000c9b303f227c44f5817d00ca27d419280090d5a00022e4cdd3136505f6032817d1366374c298c95d004625f20bec9b302fa009c6ea417d93ce0c5c506406580ca08144d9406580ca05f217fc6ad05fd05f60be82b5057226cc15b81f308be07c400b8231139d05f650385311366340411982b9056e0ad40f9845f03e2005c1188db103f2069c0cb80e7048e05f44b5896712c2258c188862482fb0ad40cb819f13be27944be828102fa28046e481710f8914c64d98d0119ce17c42ef82450a621722312c28112e625bc19286248b93277c2ef85e70b920ad44fa8a0d13ca280429182810b7a23a2032c9b31ba601944c74a0799ce281a032c9b305ae339c526806512ba1c7c34f80f1056a) (ReplayFast.packedGroup 6 0x17d616982cf08ce117427f8318816f09d405b449d97aa381470140b7838a02dc21f4365893a2f64604838f167d02de6a680b301720f6c1eb83df076e02ac05b81c5039e110469885f50d0e315456f81e1063211640bd8c7302a605346708365061e336c39d88df123623bc45e88ab0b2a060a705c45708be13fa6f0c26b03ed361e039804300920cda34bc04900e51a1e47c89370fd6227449c8927037212ac2b1865d8cba0b02338c4fd0b9502c60ce80b11b490a2e05c817e84932dd45e2418b8bc6175c29a4187896e12d42ce4183852a086c3028505030609240c3818b1b0d060e338864f0d0e1a4414581830d2d043e30885368213043c0028108911f125c25d482585322092441c16d02e22cc243ec827111e0a7c441484b853221f241fc83f1095343649988f3054a216a0c2c3ff030933e62b78de094f3169c53c49b3894233e22e4c1d50b91249621489b29137012468643bf877e226c49883b9124907e601681f898e314ac6384e098bfe10da649cc9305b1381e009801900e9366e0188ade9a2b34546cd4dfb809201d244dc3bf078a226a5fdc49308fa12ea1dfc919123a0efc48a4bd59c060e0c1c28b4495c3199434a464d8502293209cc1390c9a0aea39dcbd50e762fea56fc48303c1127624e8b4507122cca24ec38d07162f7a0a1c49d03e5028e0e380a302851c5638a869695a315fc52c47158e2a37ea55bcb05181a2f6c5a08bb90e2230120fac49d03e92abe2a0854315a10dee01e806086f30de45558aaf06ee2ada1bcc37b071e0de4572437b95c20dec56f4e0598060e3c59e4e0397be2f5c1c38b3297ab2fec1bd838f17a9380648d890706762462699cac717fe07f45c54c71892611ec25d489b8776248a44ac89b112e0efc44a4b999136224c1e288968cfb09dc33e4b9797320c945cb4ba59a66211c454829b11a508e65cd8239179d1fde11a8c71174906de3fb81b69a6734cc1508297114d34ce4198295107507660ec8020900b0f9469983e2836f06dc40248ed91e623b447a4813859e0f9459e8bd717fa0e2c3c64159902605644074dff8c0a0b026fec3b3101537ee30285268e771cec59d48ed867623b267ec60319f9379667d8de519d9239e45783cb0ff91fde0db81b503621fda41fc8e705320a9441f48e791ce0a5c43c4dc9816a0c72668c3e506b20f8a4a6c0b51a4523ae1db894c908723ac14c82a5108523ae43f829711d50f4e66883d31b9117e62a883c5081617e26a8c33d11d922ee19e88ba857f0afc6a8494d929a202a3e2c299054a1f126fcc1bd087537de2b287d69bdf064422049dd8a5637ba480c4c719290566095881313ba0f2448c406982b201a246bc60100d9212e42588d7053e24026fac2991075368e064833299ab0d641d841b7837a06cc0db87f091b326f4405449b89360bb2051c19301452136481884d053e2362405c80b19a925366dd8da2900b20140d6884a902f205c409894c9be702d40754df1848e0a441184def88f6374a043c089010e06aa026c04d05e1135626a822c9ad306446b449dd93ba24c215fc2bf1b5d027e20d809f103104de09b858280f300d403c4ded892612ea2a5c3610a9537ae0dd833d087537a60c983b09bcf32b40f0803101d537960ac822c9bc7103c4194de186ae0ec26eec4f30b85143e28784bc9bb713cc2994dd9899a13fa6eac0b302fd243e2f185db0b8d1cb64878595053e1cb42df4dd3892612e228ac5190a2933461e98cd08b0317dc2a885809b9336ec2354dc782a233b2093c3b1075a049c1784dbb85aa0b441d64db7805e01d26d1c121076533461ab8cd09b3313bc2994d93811e08b26c2c6870cb134ce1c883b49a2f34cc68b4d838bfe10ea094c12904c935e602f8d929aef01241994d2b838234aa6abc40f054a33d26a1c1131a85097e089825e9a7f0f941aa83e29a4b05740aa83668db31b643494d23839a03b2312c579097d12c631284b080d305540344d0d808a0ed267cc05303e933de4088935079624ba32ec65d0b05333e13784be90272774409494d929a250a648c047008a099240fc00f103d039e33f81168147068c073409f8b363222001c0a30006027a549c04919d129fe13984be94f305441484a61818e093a52ec02d071e29662a1873c9493150c07c825a948b290416e44af891e12ba005c10d0016028250ec0f904b127c61bd8db68c5b06dc3164619837218621f3c3ff07cd154e23a855280cb11bc03249538c0a34920c2c3bf030920660d98952902f205c40c49ef80560b7a158c2b11b8d27761e58d98939b06ec691473188361cc20f5c1fd03d50a2614f8288855706c415549cb8366355a4e4c2c7199d1c8e1638722857b072c15e49b5806226d24e3c2431b091cfe064873e86570cac4e449c38322067407649c188e61c7a4dfc47905bd08a669f8228937b15dc6c149bb892612542f9425f8aca097a4dbc08b010e19aa4dac215196925ee0e2843e92e7085c03b496d809a06aa337cbef158e036c5804619857619bc30c4961842201da4adc26d04ee07ca4abc429019206aa4a9c403086d1d563aa846a929b15e466a48218dba1b2240cc819104220641de894c8a2b145423547f9860a1ca66bb8441032206541fd85e30d711bd6045822e8917176c2f185c2886b071c1a68d53084a35e21f4c1cb1a4d0f9e1dc87291ac6))) (q (q (ReplayFast.packedGroup 6 0xc1e130856d1bd10626183813703120ec4197c193087d0c1e09b85d9087906261a1813705be0c1c197843d087e17642ed819305aa108420e841f1242242c1ab83b30d720bac0c4432f868604dc509841d087a184c306832e860f04dc0ca843e83130c1c23541378312107420d813712510ff6308853886ef0cc419985e903460ed209bc377026e0ff40c48415083e106c1d48922882b0ddc09b83f68827107c20d892287fb0cc419985e31add0fde1fa83f70bc635ca1bbc42108360624486434582ba0ff217ec613088106260c48e1d026e1ca470d818994260f540c482df05ca04dc17e8377068a10542108412882b1ae4198819505d6110430a84b886ef284c16f82e5026e0f540c483451ba6277428f89f3141e11d450485b714050bf620c8cf1068a06541bb841505fa1ae220ac421083a242a209c41312210b362d285a908d5062617283b7079e0f540e7891d0ba606242e7865d11dd04de20f8421026e0c144848137060a1084166841507aa244220ac421083604dc182890c859b04dc18282e51426108420a8a8d059a0d1448342cd85ca0dac1aa82cd14f5105609b8305082a35e2259c60b1bb9105609b830508420f3c483841905be15e41bb8a130842104e2a8891286ef33c430685a1032e37745ec4137876e107470e837706860f3c1eb8413101a0b94509841d065e24ac6988859020a174c0c4818d0b9e04da209c3cf1c310b361728a1310420b3454a86cb06220c543528a4f131211e44f743cd81920cda1bbce1d083a106c1ea8928868b2a341c689ac8687107420d8928865f245c496855112550bf62888dd285f712542b7846a85cb0bf417d82e50a46284c210841b06860cbc1b5839114ee0b3463e86c6865f0bec16f832e86870b942918a1305be108420d83430d821b7c659836b065f00dc63d42fb94260b9417d8a4b14260b9417d837685fb284c17282fb0a4611c4210841b13fe15fc1a186bd0d861c0c37f84ad096611340fd84e109be08cc2dc8c5514550bee23883cd0d7a1a8416c8389191e26aa172ca1305fa0bec52882e507122a3a172c47114a21b4c54282d90d3e187436282e5059a297c7088a7c85f70bf419782fb13d10c0e01a80ba85f70c544f984210836284c238841505b21a8435e83430a3e1a9436f869f0d560b7c20e86b105f60c0c26186d109fe27642d88412865f0bf418d834505fa284c23886b30d6a0b6434f861d05ca27b4509897f08e2383c06d895f08e20b6434f86c5059a27ec4aa832e8d6b0bf44f4432f8092107420c841f08360ea46e28ce708c20c14197893b12960da407f83db0026385a359c9e9082b0e241c789aa868b27fc17e8a1308e21b4c4f442fd85be107420d8345141e0c5c18886b5130a2a0453382fd0d6e1acc36f86bd12d625d4171836b082a05b44d346b594261ad436486bb0d561b5417e8987071a25e236aca6b071a267a364c2df0d6a0dac1718a130d920e344bc896b12b11b264c3896b12ed1ad616f8a130dba0b8c36a82cd0d8e1b2435e86b512fe25ac17e89708dab25fc171841f13020bf4532897112d61aec30e8db90daa295a4c0c2e30d6e1acc36f86bd12d625dc171841d083610540b6895892d7108420d8e128dbb107420d83910dba1b24166898314ee29944d182fd02da1adc36f84148dbb107420d86dd12d6261c4bc841502de26024b5c6dd0d6a107420d8e208dab0ea448a46d18842107437a8dd71a520cd44854345941e284c20e841b062e0c441a2836b12d61b4436a86ab0dba25fc710c2fd14d610540b6899e868b0b7c5098421083638841bf898714d60bf435986bd068a036c17189769c430b7c5098421083625ac36886d50d561afc1a2897f05fa036c17189709c3f184c21e46af8d7e1aba709c0db06891ac612286b098fb1af41a146b188e225fc01582fd0d620b72181c421083a020c265830287d700c41f54a09898e384c63e84de9333113426f496b883e106c4b542df890a0b7c4f443778842106c29183430d821b7c659838d13310b7e509846d1412120c16f802d13560e2436982d90d3e387c36282cc85bf120c236837705be0b7470fc69f0d42187435e82e5079a29f452f8a851c230ea470e8319060a386a1e6c4210836384216fc41f08360e0c2bf83cd05bd387620e841f1241386e210841f12111b4e20f841b070615fc16c83cd8da60f3217ec421083a0bf2504c47f1411386620e89169c2b0e245404cb3883a106c70a437786ee0b7c65982cd883a107c2a082cc9c1f108420d83451c1e0b62410c41d083e15041b98e1910420b3270cc41d083616dc1b984129c2f07340384e158b6e104a709c421083a131c17d42e58842107c17242fd81020bf2708c523068535e620d84211219273630a843c8c77090431d44eb881e0a944e643538062011c1a940af89d602ba250c3411af1014e02984a08393072421f44b5896e12d423544a189420bc22b9c5730765032e28984e701960942442c45f08b212f22a4c88500be20022a3c5490a8e17ca065c0cb045d25ce0a08972809b33a424b804d00a6139a707c6bf0d4538360d782a7013205d2669c0c119a515a62b5856908d503860dc80e08c7b09e413a84be81c318f40704e058c0606ec1a0843a87570eac02882f299c315b41d944d189a20c3a5ecc9bb09711a1e01080cf008e095205bc0b702fd) (ReplayFast.packedGroup 6 0x1e5c1ca82d105aa0d3c3d288e50efe15941a8c6f30a0614142fd879a869f041470286e50dae0d040dd841d0b620ffc1a883ed069e157c3a1836d0aca1bcc28185050f3a034c3bb436d820a3814375870f0dca0d040dd82c50eaa1bcc2938cbd0ac2131c2548c9505d6104c06f836c8abf041470286f10dca06ec16882d50dee1d54379855f076a044432b80bd017e1ca23aac5030a0a1ca61dc80d306d91bde0828e050dca06ec2b286f30a0a1dc417580de8ca30b4416a85630aca047a2ffc01f002a34c46a085f589fa02ea271c90f0d610f861f08df888bb041427186eb024a06ec16782d30bea1dc46ac8413012e11743ca45f5820a138c378869b0302037a25cc749067a0d043c585cf0f2911a62ff881888bb13cc190442b859e0b4c2798318882706ec20943c9839e1e221e3c41f083a1eba1ddcdad07750ef616882d31b450eee16782d3063602d42fa4173853e05ca1dcc2d105aa1df4472879c872b0b3c16a839a86df10ac1f1436d85a20b543b788e50eed064e28586f6823f1ebc4728780820b0b3c16a83b7020a047c0c9836d07261ca21b6c193076e041408f8883078d064e1db82d105aa04141d781931b761764221811f11060b3c3ac87bb07920e4c3c341c383861e22082c36f076e04141b686510f250db61b683bb0f1d0dbe3c783b9076e1e421b6c2d5076e0e52110c503097104161db846908ba119c231875b077a1d543d881051a3208843d983c90f4904161db82cf05aa0e4c1de876108ce118c22e84690eaa0b3c16a87a5020a0dbc5b2836d16c10ef61db822107791d6e3ad878e8f2308843c643bb8f2e0eec3c640fd8a8a03f23adc3c10e9d0f1e1e3875a8e531ca43a9466d85a20b4c19d83410cd90ef63a783bd0f191e1e39487a88f0b02fc3a5475b878a1d6a393c2730f1117ee06987748b27164c2fd85be823f0b4416a811e8133026439340fd81fa1d96140825b18f2332a3a8c2710f111b9e0a8828c872b0b3c1ca466d8f16368c3a446518c2634f21b8c2cf05aa300c1b883990f19180e28e801f059e02cc1fb45cf85a20b4c3fe45a9921e19b206fc0df0dd21e22131c26303ed0f5e16882d50836107c21087a10ea21e741eb811e87eb17a4128434585a60b543c183450f21037e3a4878907ea037a2cfc59f0f76180c3df459f8bfa17fc3dc43f584de006c23185a907ea007c2338d070bb631cc117825087eb09bc05c8d070bb6006c2318c750b52095206fc78911ae007c00a80bb07ea073c3ae8097059e0b4c06f859f0b9e13f418c45cf8f6e1ef22cfc78911ae007c00a80bb039e034c3d18bf084430b3c16a839281bf034c3d182210eca06bc2cf85cf0f0e037c3c2459f835e19442cf81250dce272c69b87a08f470b3c169831909ee1e8c3dc833f0f411e8e19e83410f450fd616982d51afe0fd40c888e98bae0b0a3dbc4030f6d235e16982cf06351d963b28409081e1ed23b2c76508021d8a08fc11f075d220e2b68dba90d715b41ea8dba909b0a7c6d7451d85a60b544b340d38a3a0b4416980d30671212e0cd819302f5208605c83208ffb144419847f782a635fa3d6c2d105a6140428183390f351ca61e583c10e521eb42b687a48f870b4416a8113022a1c52394c3b7078236ec3d245cd81a617320dfc1bf02f51c563bf88e50f491bfe0a6817a8ddb06fc6c845f9853217e21b3c5f307e2151c1b346df8a6a14dc24b8cfe899f0ea41cd4261867622420e6c1cd04c1133626684cf0be51b766ab87c28d67144c35946d599b211ac269866a8da721ac47d89411aae251a368c4cd09a619b2365c84d0d96210415288e88d970a5c42546c98ada3352363cb550d8e2d441c18b5a8d8f0e141c38c388d831b045bb838317011b061c2838f18cd1ade16c848f14811ad66498446811f134c04746b38c1614da356c23f1bad08ae2ec85e90a6d087e14086ad043d023e218822b011e0952358c0c704a9090e26982430de9138e0dd8d8287b70f6c0e4411d823a138a333cd11021119763fb8cdc8c9722043e9805f0ff904a62bb81288c4f08942d582928c2b12dc2b4425f8226374412f45d3846e13943338cca8b9f051c14f817484b302046b841e781e207442a180f90cc2186c0f382588b5b11941b345a984ce07da2d2c46108b612f22d0c61509a313dc29a44b9867e1c52220c0c712990fbe15781130cad0e061c0837f16890d461a88d6307dd10662398626882b14143018e0506821bb2209c6031c0a0d046ad43f78636134419143b388ee11cc23c8c6e86c30ae430a85130be505de6b08176814300a40b580a08687220c574816f15f50cbe0e9807f0c350c36213842902b5027604e871e85db17bc2ee853685d738146528dfe816302c466f415b892e0bb20abc15b02ad0b960e6843e85bf16fc6a488d682bb05742d6829083131a6c0364137826e0bac21e82df026e062417583f70bb20cbc1b08a1308420c3448342df826e062417583f70bb20cbc1b082e505be284c2108c7b001e10fc0c983b319d20d0c483432f865e192a1fbc421083e24241b0c2eb0ff206221a1ca83070e26b20abc15700410c36186838306fe292a186ce15148d0bae210841b121a062409b82df06860b5420983610a2a0fdc17582cd08d60c346ba43f78a2a0cc419b830d034615cc235434383120c141fb81898686107c20e81891241)) (q (ReplayFast.packedGroup 6 0x5600a86d4868b00546c04343802a1852166c01505990bee00a82fa82af00540ab4177802a05da18cc0150d0d061e00a8186860f00542b442eb802a12d2057c015015d076600a81d880d3005403442df802a145216ac01508690b4e00a8d52829f00540a740c3802a030a168c01519b1029e00a80a6859f005462e42c5802a1cd2158c0150ced0a2600a859c8237005408d4119802a0462090c0150241008600a802084f70054235424b8b6e111a118c72f0b6e18d431c870d0e16156c228872a836b03e42a185c8827306d409c42218bc614da0dec1bd05d5064e3098192843b0f4436441e788460d820e1c3d5060d06fe09b89f6836704dc52141b1826e287a067c015019d06be0128a4c81c311dc26f40bf817e03820c9c3d9087906360dc822083130a340c888e9051d061600a81c7030a019c6a980a71acd061600a80eb1a1e031405341758366103c70441738932083c6774147875235b2092c291051a13646eb411f87a2338208bc0b518a90416499885b081224a2073cb3d07022cfa06fc5e90bb6163a069c56b094503060198072816f00542d385ab0969027e5578ad90a8a2b92038c407082210344a8405d86862c0a00fcb0b187605b45a9401b913e20ac4468d571141005600a809f003e281c3c9401580ba0304302809f020a0dc400f801501a61e4c3a4878b07be0cfc05f80b701c1005604f8793020a0dc400f801b002a0f7c03880df016f09dc05b40df803e118c13b826d12b62ae43b3877b03ca1dc2060c78904e6007a04fc01f0e4e017433680e680bb017413b801e80bb1e5404f876700ba006c092846303ee037c00f82d10ef61d2439f8d050f161dc4060850b03ca092c339864f0cfe1a4408b86e30f1e21ac3c940df8036118c0fb801f002a037c3c4877b0ee209ec0f280751571027e02e801f0e4e041400a801b01aa01cc1b8801f059e0b5404f879307b20de43c640e7820a047a02ec05d04f2007a02ec0b7020a0dc400d812508c607dc00f82d10b1a1e543b3874f0ef6341402e877103ca2e1c092877b0f2a34143b881e505a21cfc3c582d3028e2e5c23980e6828f0b3c1698b93064a2e52073c1e5003e15e424684ad0df6334c30e867301ce0ba2092c26d003d047e30383e0816f1d243b3805f0e9d027e3a481b9020a12e4303843b013e1bac3c5812501a610e43b8409f817e0cf464c8dea80db168c34e401f813e007c3ae81050f2e047c3c9806d068a11a4378869b016e183c0c08788813f007c0368ce30f05007e0a3801f02e602dc036834f013e1da20b9c11f016e1e5c3c987490972117200fc0b7003e0b3c00a82d3063217d418d4147823e0e540828812823f070c05bc799028e047c20280b6828f047c3cb8551059e0b545be40b780da0d1204fc151037d0266487853480db0e543c6809f02e602641dd80b70fee1e5c0a383c90b2a0a6403681b9036a1d1a036c5510bee041403682df0d2a101439086510b01026604c875c82e71e4c1ca878d0f2e051c13f801f08ce1544205817301be08c46188bad050231220b9c595037a17e20a3c09f0f31026604f8799072a0264208878c81330d441ca81930ea602640d887508133064c0b983d706a20e543cd81850f2e17dc0ba877501be063428185070a1206241ca83510f56037c3a0829f0f2e17dc2ca8147020a0b143788733086e16fc39c884d0f52153422a8dad0e0a1d2c04c84e083130a7c0c4418d8bee165415685d50d360aaa0bac29f0b2a051c15682cf05a6142c2ea86f90caa1c6c0ba8621109905ce0c98351030a0a7c3cb85f70b2a051c1568395058a034c1de85cf0eea1d2c3d581af017a14141bb818d0baa1cb432a86750d16153c0ba81731982092c144807f005203d410e81e71b51064e1a88185053e1e5c2fb8595028e0ab41ca81ad0f860ac41b6877503261e6c1bb83bd017a1d2a1bbc10505a20b4c16a87370f521fe41bb8331078e140463b41938842064a1b6c3950f8606b408280d301be1e6c67a82ab08421ea434c818f08821e12158c351030a0a7c3cb85f70b2a051c13f82ad072a007c233822f0eda0ac43ba80d301be1e6c155809908421a443a586f3018e1eb467287aa85631f0c0d6814719561a2432982b11c1a1e6c1de874a86a30b3c16a873a813f147404f434f859e0b4c27e8820813f070c04f41858f2e0e5416882d50309070e16782d3063617fc18c409f8856027a08fc3950f19027e3ca859f0b620ab43cb8395020a0b1404f87a70e8a1ed4328841b023e1e7c06983bd0ef21d3428281bb0682381420984150dca33f425384a90de6165c2cc8c94823f106c32882ad020a0b4416a850306760d3c37985970b32070c3b181b3028e2a84378835101be1e243bc827101821d5c31683ef023d0d460828b7283870cec28187450b62070c0828df90de21a6c375870f037a0b140368cfd0a520a5425384a919290d3e19d81050dca2a846fc81c30ec5027e3c9859f072a04141a78749077a027c28185050f361dcc1ff842f01bd027e1ca809f0f1906162b185650e29027e2cf834f0e92027c19d859b083a0ab43cb810505a20b540c283ff08661b9437985650ef623943c7409f877a0ab43cb8395020a1e6c0c283b90aca027c301875e869f052c2cd841d055a1e5c1ca810503760d0470286e5069e158c1f38350869f041470286e5083a) (ReplayFast.packedGroup 6 0x11d42db84550cc21c1438b84df04ba154a0abc0c300420da40548157061602521ebc03300ea18f419784990926117c0198075018234144da84f7016a061429a89c3003a175c6f843d5881e100442c43d182aa0082197c03300ea09e419743bd88fa0ef401983a2877b14446f643a58ae633841974201838e031c0d5418184022b840c043a3879a361a130c8990f9a225c1e68260826b0abc0898134865f11f425e42bf88f6223a0b1c0cf04ad013e027804b035500fe23c802b0a860b2407c838f191e06641bf869f0d4a06b439e816301e21c3450e825b0ab6044c2ca85f70b820afc38d832f007e19621bfc38f0db6331c4df41a185720adc0d0800080e313dc68f405180e201421b3c07109990d8e0388366867701c4376408780e2021a195c0710a8d0c860388712861b01c44dd40ff80e203fa17cc07119090bd60388588856301c415842ed80e2323216dc0710be506ae0d5807180e2281212ec51f0c49092e015873c8417118422d84ba834323340f288be80c3036c030419988f234220bec7dd0f8a1faa085c0f902d60b6a079c6ab0d8a05f203dc499097501c60798071040a3154145810a80e301ec1ce807080f703cc0388423084e109403d820b0912011c0a083e31c0e0e6c1b4846104da07da03dc24b00e217bc2f285dd08461094214807b0722066418983170a5e170c17680b30fc229d45378a631b3e29ca0ccc199034205e4085c5e50bba171c176407b80f6092c4c889e1141611cc50a807106d60b64352870d0d5219242a186db0ab605842d882ec80f7092c50580f303c60bd4038836b0846109c52a896908e200f44c880251436075407c854300f618fc38b810b089e156203dc2c904ba1094214861d0c361984377807b09860be41878a3e849703cc0388427084a1634125820d093233142d2847d07360da400c8de085ef00b433342db805a0b6a176c423084a04141b1840308022182125c423084e07e62c683e283a315fc6c541a98ab6114464041a58b6e24da079c0f30426084417681a90846066421480ef03f103ce19d80f305ee17940d082910bba171c0cc817b13220cac5058423084e10940d283e302820dfc4b281fd020a20a4207889c834b17940d08291076e17742e3819902f617ac0d2826513220cac50580710bde108c21284290af20f743fa83a318aa0744119852f049620fc0b78c350619092e038836b147628cc51b84710a46092c2f88320874717940d08291074628ec50c8a5d14590e8e2f285dd0b8e0dfe0b78373877a2182190ca3b1b6a2862186c5e50bba171c211883f02de0c342dd8d9c861b20c441b885103fa181c6a142f781e60cec038839d03a217940d0807105220e7462a85dd0bd6163c2e3819902f617bc0d48423085214bc17b8d270fc10bde2118427084a29c45198da1107d074662a81a90846066421482f681e70cec03881a9084606640d0842508520f440bd80f30af209e42c687f5073a0ddc186823303a20bde18b80ed09ee07e63f089f883a317940d08291033205ec211842703f2074451d8d9d15120c8441f41d18bca0684148819902f60bdc4dc8a19145e28c451b81d10a860b2424884750b6e240217bc423084e16ec41f82f705960c844e28a21150e296c0e8854308ea131c2488c9486430f0449342f7884e29a44d083c102de215a0fcc5e503420a44038836b08460bdc628837306fe11d42db855d0e321c1432f89d113aa275c216883e81e717ac0d282650bca0684148819902f60f4423f833b0846109413e812b01e60ddc18684bf097a08cc27b851f090e07e417b8c5106e60dfc2db83210c52265c4c9828113150dfe2f281a10522108c2128a37144e28f44ed43738bca06841488423084a28a451d8d9d16c60e8a0fcc199034205ec038836b03f20dcc51d8a991b3a05bc22381090c921c2a1b9c321146e16ec0b78860864301c41b584750b6e092c38487070c8e1c34084855b02de150c50c41f99362265c4c9899d135e26842dd81d50a860b2423a890081e704ac23f8071084e1094214839b097e221425e85a50a3e121c1b4801301e6007465a830f046613dc1908cb103f226c44cb899b1326262c4d785bb058e11e42a18cea83f301c41b581f9104628b450d8a53072a274a0fcca55153207e4536433b8bba066416140718bba1794038833b0b8501c61ea807106fe24fa038c423084a01c41b983ff080a21e21b9c425084601c4439840b10e10cee1ea8423084a0e9419d837307ae01c420684f3129d0f5e212885886e70ffc202840710f213cc43a433b874a108c212833b080e1034494433b874a0dcc1ea842307ae0cec42d43d788461094214886507fe218a1b9ca75071a0dca1d2c3d50bca17741bf85c7127d0dfe1ea8423084a0dfc433886886ff108c212840f081224f21b9c37f13620dcc1c489a5074a266a1bfc37f13510f560cc81a102f50f462f285dd0b8d0f266c28d46878f182c27a43bd9bea211a1ddc7ff0fde0a643f843b989d213bc13d43af936626f21d4c49308fa126c1788cf908890e562a184750b7213242ad8717190603c410f437784263152170c479071216dc64382e0829310240a4437186aa0eba028c05112d907060e080b302ed0db62eb85e3016e14ba155c0d1004105260a48ca30db20aaa1b0c04901810d462918bc4869f126424b80550041)))) (q (q (q (ReplayFast.packedGroup 6 0x184405b43f9870e0fe21f7c01d07d10dfe016837e87af169c1474079847e01e21dec23f07dd047e1de811e843b09041eb420185720802091c1230439104e20f8d7a813b009c04e43c78bfa149212fc2af04bd02be27880af059e128a0dac281036901c65e4806998022ed46018395173d0076034826d003901a60348d3b00e210da0c3c3c7097901c60c3841300e201a21d8c32b07610ed61db8dfc8243125424b83e507c604841da8359069d01d66ca8e0700ea0f8c17c889b1a7e057a197c07500920cba205c40b10fa0a9414b8888881720c441288268343068444b43a186e60a94192c29711c1007600e8187864a085c21b4185911622e40f288c682e7061c64e401d886e0c9421c83a102e634144428069030a007403484f70316102a21dc8c103ca234221cc27907430e8430b827c874301a41d08df2886f37cc03443a19b2a0c940b98d050742178c286852b081701a405a89c31be10e8630884d100d10c9669d806883f3061c17a406983f210dc0348275110107e6192821303f10c966ed832501d601a40fc827704de0e840598dad029d0c9610881f883c7078c00081c71ad20c920f9c1f3081607c20a7c8b5115e378c0a7443783f607e221ac4f30131100e2d18c9c87ab22d41528832874301a41db8dab07410ebe1f1857710090e8647388b2829f22a421788ae82530ebc0944069846601a40fc400988e20022010c02f1b6e053c0104105820a0f54430840312590dd60cf83a081e70dd407940958336025408d4083971a2fc45d08beb01062f8a1dfc3b7073a0efa1ffc3ff11f910ce0198dfa8857340c1f14307860e02da214cbe117de2e2c5cf808317d1109e00780171aca0782212c0ff0731108e15d81510821108608d811904f900260fe8008865f365447543258402345a17fc3cb156101060208325065d020e2658083064a0bfc020441d85f206ac09d8db68827107408f42078826081c41c829d10a100fe388803e883b33241de4415989a30dc5ac81991829102e22b8a9685472f3456081fd170908e632e823919b9081e14a82a3108901a6034820709e602cc30b82bb081508561dd87fa840f08446b486170816062c04c8291082101a630b840b046603ac10a82070a6608846828ddb09d210540348d931a560aea20ac0eb042a376c30b84110815104e15082a705362372208c41111f20a74469441185460a54470440d960a08d45d1440b842203ac2058bbf062e084c299440b84222b0406a851f03f6009c1098bcd08e600241028b84880f11cc202c46f17b90266305809887230e446e043f1812208ba1e3ccc50acd0c6623f8cac85df0cac1cc4179892e15ca0a7c119078d029607180e5005e053c05283f0827f04fc0bc42218bae0882027c04f03e10b6e00b831880a3014417741f785720b6c12a83f3093e07da200c3b711b10c66007831887ff21b44a18d5712910fee166854a87f30e3c1c68c5287e715d42b8827a87e304640d5425188b21bd2047c08f04a10fbe356845919590826662826d04110fb628b82d114f208ba1f4c90f1bb1069e0cb81a701dd0f7e26783e28527206c086406980d20a4a05dc0e91b49022604480ba87af120c6a24263893e098a1e3c15503550c6600c8318874b06740ca817a85770e9415d8846874b0a8c1508860868f065437f432f8d5e0d1a165c6bf0cf10ac618382b085770a9c47c425d88e62912004c03b091e00220fccde708fe36620dbc5b70b7a2f42099c0431aed03b60cb81a701d9002e01486470c6e002a040cbf117ce020457f411f83f2085c1eb804504ba019c02189b5016a270c549811f07fe005c6d98133036e0cbc1cb82470126136c1f88df0836f04cc12e89b5016a0c7a099c21707ae09740338043136a36cc6ea80b501aa08cc549813306d6015c18884f709fa01740db8bb315fe083e07c83ee836f25341f481b7094a083c47683ed04062b8415d425d936a085c03b825d09ee18f212ec9731b660e5c10b83f30b4a01dc0fc83d7008a11f425e801900860ffc549811f136a0e9418983691a5209ac4428dcf097e124c37e83c7090e02e41ed836b094a015c1ef8bf117ce2fd45d48bf717660b2c263825c87e7085c13c8076874b04f410b8279063e005c25e8885097e124c18785350bbe0be41f983f88743179c1fd432f8b1a12fc6d683e284c310b442d420f81aa02d4691831f09ee31c413041f9808e1264107832e82cf064c3f04133842e04ca093c56d024d04ce0998077028204cc6d9807707b604cc54983d7008a047c59c8b3d074a2a4c59a898f00ee0064491890d07420c9459d8b3704f2169409e836907e60be2099c9b5016a0f5c021894d07d237540338a93008a047c59c8057166a2ba44c681b7026e07e459e83a5101e248c42d890d022a0ca40998167167d0e962168b3e823f36cc23e811f074a12f41c8849507690ffe2738bfb04a90fe627b8247063e372c1fc809287df00a44b7800287db30d468643e789ae0c3a1f0c4c90ba50f7e1ef83e107ce0fb40c087cd067a22421f6c7d7067a23220c0c1e503010f9e45d87d487c335443ee43df9a1a225c3f288cd121a22fc47981e50a1618621eec7eb12260cf44994081810205b4014894486170b341fd425d8a86097207dc4c7059611d42a08c970c8902de15a80b705b503ce07d816d005203cc31f810c84bb) (ReplayFast.packedGroup 6 0xa643ef4129954a2b0c55f837f15990396147810b093a01a45e88bbf14b22eba00dc39d01ca0ce427e817f03ae09f4094849d102e006c5ff40e581d60ce427e839d02fe075c0ee80e503960a3c19b40e584fa068c0f780e5066d068e1fa81a2867313f46668d351a7234b41ce8ccd051a0cde14f86c7064b21543f1891f1232246c27588ee849f0a8c12742a5819e19aa127cb85158232845df41a3849e068c132429f86e60c94231827f053e0dca0a1c8f5126e0a9442e404b936607c40a1804b06710aae3e688990682225a111c305066e0cf42d7419b851a066c11140cd819a0aaa168c2d1153e0dca1d8c07f01410ebe21787dc85130a242e3411b823609921d1c28f051a175c6f74325864a23e2168c1b5081605f602f817c830b0f5c14682d103090e8625583c686e309e4005436783aa132c298434f84d6002a153c29b054e238219ec19d05190c06016802715510bf657d8bc505f7036c560422384460a340ce834e85f3230c10d88e285770aec1ea42c990660a7c45342c397a22f3c2db8bca857b003c65a42a18f961f3c36e87d0812b068c04a429788ee377c65c4257832631ea0bcc17904f60bec1d8422782320d3a10ac7e312320cf448341b5877608544038297100506160ce8256829f1574224855682730b7c198411790ee1f241a0887a822b0a3c148822707a101b61d08184805f102c365806d095600bc46d829f1209039611183d10519020e232845480d301a422d88ff053e235203ac8ef123e0a9442a406d88161b2c255884280d3116c152829711c501060b7886e80370ffc36984ab003500be421884e801700bc0058cf3141a0c044e784c9000236dc02489eb09220b244c78a1113ca11d40da89de805f01dc0058117001601dc017804101ca0bf2020c00b00ee02d40178273008201dc0058db7005e039417c80b3076e15e422e8ba500da108c0a74041801636dc0248045005e338403b8057093a02cc1ce891911de22ac48a885510120f0408a82a1027100be1b38069039e00bc005807701ca36dc022804906e22012017c00b062e01dc00e84bf01ca36dc022804901aa00bc6808313008101a603b8367057a01dc005802f01ca02cc1b380690dd20ef4161818900e901a60058db7009201dc1b380e5008a00bc6808d950c1e1ba40598083077a127416185d911d601a2020c041076a0dc62ec82c281070c544e38083085204140ac837110150d9e03b800b016a0d9c0058db700ee09f464885d90aee10aa020cbef17162ffc5f08c0117d2148c020436780ee002c072843f00ee002c059800b19e636dc024827d192210045e4895d0576053a1abc523180d0a663f682990fb50cbe2f685df0b1d0c3e5e28bf717662e741ca8bf485c700b46894069979201a46008237173d03f65dc8bed174603f45fc42d996622efc5e8837f175d0ac644088b3095622c2118c25314c101d62ec8074844b0bd425f420f8b5a0c3a085c441005a00ac574404798762c5c0b58b6e8067117c22c84ba80170f340ef800b06d60b8c1b2400b8066002c2c683cd03be011c11982730af208941db823105c60f642e5817f00ba2184423885b036e10ba005c047079a077c11980330af2107c005888f023e127422e810b041e11d42dc82d90e3a1572107cb0717ba2d0c1078bba8017011c0198579079a08cc15885b3008e00cc2bc83cd04660ac406f803100ee381c0618d2302fe0894219841f00160e8c02e846680172f1457f8bf316722fdc5d9816b08de002a112cb07179e2d0c0b5832e8017002c112432f98162c1c6078b431776002c238822485631274118c45d156e042c2038366844b1c746da41cb8bc2175c2c740938126372a019c07701aa381c20f84bf008e0f34119803107d6030c024804503963704691836b006632ec2ec832f100a0892019c07701aa107c25f827d00661004112cb0118022ffc6018b3d08de08c45fe41cb808e0f3403b8e070062030c1238d2307d6012403b80311a02077c20f84bf075e09f415981cb197617642ed832f09460ac41f183e5089e226c112835704f50f3662a83cc875f0fac02483af08020ac21e6c04706450d9e16c871d0aba36d42dc8bba85b31a9c16c8afd166605ac005410b96122d145de810b17bd0ac65e48b0117ae2ed46018b3d041f05ac1bf41cd97a22cc41c78bbe81a72f24580816b1679024e0ae809281630f5c692828c808f011c03b80d51c0e366c1198437083e00c424183eb0186012406982e30162348c188836b066601742338aff1672083c5d940d38906034c2c68ded073a12740e68445079a3802069c0d302fe0d94076c05d10a9034e139839d0b0e162c0bf82410906137407689c3037e0d9c146846b121e034c158446b80ba0dca234c887111a0a644504467986a216a023c04707d5118e15288d288bb2efc5e88b3114ba2eba22dc83d10de0a6442443818702039c1c38c0888ab116c27f43d587aa22a2227c17f00e910de21b807703960acc4e182f907d5111621c8bc4866f0b7c19b444195fa00a459941bf837e2bec4f18bc116622f445d7803f177d10e657f8b3902d610e221ec5e10bc6128a1d7c3eb07c615dc64840339c0e365413e8433006610840618d23075d10e65e98bb317ee0dfc59c42539b62011c2e880c704a510de6cd827d09da13ec1f98c9107d5107e00e8076816f)) (q (ReplayFast.packedGroup 6 0x2cc010406d804200be0748d2c804309ac080811d01c601bc03381c7027600bc0458021016a02a4114402f805e040408e806f0282038c03381c7025600741188087014e006c21282b300d9021e08e8101028200bc1cc81ab010e0acc15a8ba4810f04ec071806f00ce071c04341ab80de04ec0718067038e2794043c2d5010d047608080b5023905f60be8aca82bf0ecc2028c5908ea315a0abcac1170a00ec5df8ac108322f32061cc7f018504fe5d28ced05750476080802f06d6071c095801d0c7a09d4138803503c2115c6548d69023a04945d2824e817702ec6a2410b82160a9c430829d1075042e16488b4820303ac07fc141005e0e72036c5df0bce279c2e28001056a01b40d740c782162b7a051cbdd171e3554565402f814601ac01780670381028e01780b3014600bc074813e805f00bc0a08df304ea3152061c3d704f500be0e3802f00a334d4077402f80de04ec00e839704f209c4135863d00a20d541ac82e518aa030c3388105005d01460378c550ce20e5c172806f00d6019c00e8051005e04141ba835b06ba37340ab402f856a28d40178a8a80a301bc62a8485072e0b9403381c70396030c0828050818701bc62a80b500d6071c06189c30355014600e835f01fe040406380c900a207c40af81d1053e311a0e8c02f188231240e88c3a82bf0a4431381ee815301bc2e88cef04a6080422f83f0810f038c054841d010e03fc0af41cb838e0d741a682d2810f038c043802083932f746078bbb06fe2d0a0decbcb1812301c5db8143174106d65fa8bc5173a08dc18741af9472285c0cc899482fb2aec5608acd02862afa0bdc02b1535011e2a1804682eb050400540c181820e6a0b3c4f70035054e0be81b4822f12dc08b414d876e2f520a1c237072904de138800a824709a41a74021856a008201fc137007d047608e81e2822f184418340fd87da1352079c2af0825037e5e28aff046a2e72066c255011e067467640159c16020c00a404796662cbc5908b23166e2d04163847906ce270200fc01f008d03060bd814d02a60da205dc4d31bca353a04accfb09a63792040c0bd04bd012e04080950036012c1ec8dc08097006c18b805d010202542c683b7051613f4188809d04da09e413b8481009602ec01b8241072203cc0a187e102ea0b4205dc2a1105a20bc0de8826812b006c14584fd010209dc70f8095062e0c4402e8bfb057e0cc405d40958036020406f81cb1c3e0a2c27e831706220274136827904ee017401b8241051e3704025820d012a059c35c80cd0246216c42b83c10fe502565e280951589012e02580bb8fc20a6410e8860812b06d42058131168207f459040818036025405d8141027a10fc1628317062204ac11980810fc204cc06040bb80360a2c27e831706220b1404a812b090208cc05d84bf00ba090401b8d8d1b820e441b581af0fc2045c07980fd02eb0f5c146815505bd03ce57d8b3117862f2c0798bc681fb1b2c07e840a8177025400d828b09da13f418b8311058a04ac2408d35199a072417d836b097e0174120828d035e1f8408b86b9017617a428c83d3041a22540ba81f4841b34cc10640e78702039c601838d17f90bee6e0801a835f2ecc5ce8b3917ee2f145628281035d05d60ba82fb181a2e9c5de84ab0502210217dc57f160a2d045d18bb900461932025c6850b9a012a162c2750129020659c8bf717e20e3404040958036120427681d704fa0fcc18b8311012a075c00d828b09fa0c5c18882c501770cd44d980ba85bf033416f86b8858b0174430829904ca087214ccbc504cb1f1c42e833f10a508765fb85bb17e1044e55d8af901b62e7200fc113003d083633782a083eb2f342bf8bd082eb2b342bf8ac88037006c08582170c7a002a085c01b02ea002c138810a81cb1274072410b8516006c0ba800b028213f408541ef887a09ea0bac211003505c623984b0813b09dc1b8407b97b62d046068199177101464ab805080eb083403d401b803607740ba8075003634640d140759be613f40ba801b08f613740e78171041601ec0f78245093a0e7403a87e3013a0bec57d41ef84820b120bac24502ea006c1398cce82eb006c0ba81dd8b1a068e10984be82eb03ac27e828b093a0e741924095848209940ee809482e3084c00d411382de05c4578401b8036073c00d8113016a329a089c245003609c400d827302fe13f400d81a304de0aac0ba81ef02260d0467b417583ea1f92089c1ef0682099c49b8935119e204442e81750226017c68a41ef8f8e1f9c3f587c10fd2103c25582671bee0bfa0d1c4dd003613f40d1826f03de07d644b892f101e24c402f84ab159107be00d826709fa13740d1826f00ba1fcc414885d10be128441a41a38f8e1f9c3f587e50f821fa44e583cb04de0e843e6414397122fcc0fe8ac481fb12ac07e409d90aa23bc45e89531235006e122817f09fa006c10e809d07460a7a085c245093a03941ce807481a3247444984ab1235006e120824501d6006a05dc333066203440fa401b80360edc0bf84fd013a0a7c6868143087232dc1a08105075d027617e809c803713f400d80e9073a02ec146849d00d2039204ec23315f62f345608b9b177e01fc239809c81cb042c5e88bcd17922efc5688bae80370e7419c84fd003615e40e580e502c2363c24e81d705b22024234812900be) (ReplayFast.packedGroup 6 0x150c5974027990603c40464021804e2d1459885b9004213742e5823f116900860108b45166201e41b58dc1011502362a1821e811716e423a808b011a0f841408b4707122d2a046cb5d07122daa045cb2907122c9203cc18516890086597831306ca13742e58313004202345a28b310b72009c45b814300f208fc59280e3164d00860468b45166216e4013847506d60c4c07e81250a86050c2ad87170e321c14223802109ca148c2268b2716de022c5af4125968e038c5a440fd965e01e65a28b310b72009c23a85430286156c38b87190e0a0084272844d00f22de45958b6701170b8411f8005065901e61098cb1164501260248072804f009c59840518ab6342c39140278466014462a8b4504762cbc5748b330a860c646568b4102f2009c0ba8aa4804f009c1708b3e80a308ec0c68233040a076c1088ae900a2022c03c80fd074a08a412a8151024906365988237164506165918b3102862cba0c0c05d10c105e659e8485166611b41c18d2109062d0c59e857f090a2ccc1c1817882f715fc0a08b3c82f3053c2dc8b3082ef03e42a1881c82ab03e42a18764802b091400a410182aa0a32062c0c50201055e062897282a7115c111411188c2044208cc11915bd052e108800a81970004065413f901e1f041a0881080eb11fc03a411d85b601ca089c0db001104462b783fa81d3216445688f1101a24ac0d680e8809f1f840da402f8586013c01740cf82222efc5e88bcb019e0e2445b4111882222d2067cb9b177e2f445e5838905f102f6005840b02a605f2009c21309ee004608f811d0a5a14ac23d80cf011e004424b86df022202f41dc4011936a32d4008847b022e033c00e808f19e60474274813f023e14b4295801306560bbc2d38cc311be22ac3f188bd0436044a009c11f196a004408b801319e60474274813f003a13a417583b90bc213cc08e852d0a5611ec4e6831b073a088c1b18cc3075a08541df8bee827f14b423d82ed061a0d0c25e411f89ee315208ec21313ea14b40cb844313fa06842168a0082230af417940bd88ca14ac00e8585016e14b423d82f503f20cac0bc8591059a070c0888cc30726246448f88df117a1f8c4558917083606ec14e814b01790466008811780f618ea08ac131070a0bda087c47f0426125c4be410186c2047a07fc21100a103be16e871f02f5038e23b85230d69021e0eb800a809b35f40264053811e005424184dd040a01ec62a8cdb00a6021c077866b033a31d4146810b037d033e1028208810f336c62a8015010e19ac63a844500ba13cc1324087802a144c28d8445010e1f82047c483019e023c2ed85e30b8e03ba067c48300f6061200ac48319e600d400a80e30486022c2d180ff09c60c0c07e80ce81ff07b408a4015806a33cc24180ef136e005400e8303040a033e1a2834704a9005624180ef136e00d427f80150da2065406786ff060503be2898dd881c716a448780e281d3180411e40e3806a26dc33582a5068e0c0a06ac47101a3150c07c82928197002c07540c98002002a062c001042e002a05ec2ad017a0f22039c00b000201ca054c119014708bc11680cf067501ee241824109a602a46798c5515be0044218807b0a260314087824109a602a456f8011086201ec2418cf318aa366c56f8011003a0314289815d001e352c051853704421acc0f38c730576041417e8bcd17a21f943ee87e90afe10ba062c51302ba0ae408b852d097a1b7c1868d8907ce0c6a03dc24101522b7c0088431001e366c62a8cf309060ae46a285a3018a01ec6f68224818b09040548adf002210c42418d4519da366c67980e880f710c46a28ced033a064467884311a8a371c2d184d3019209340fb84450c120174155806d0f8e04a402f807a8153090424180c501523512064cd7d02ba0fda062c2050426134c12084e701960674059c221052102a6102848307d20332053c16704de07ec05380b3018a081405484450fc235f40bf806e818b09bc0fd84f3040a02a40bf82ba8167029c0b3826f03f608140bf80a9057604fc0c88cf081530bf40e68156814f09d44b040a584e209bc03b40a38bc2098c12a808f033a0a4204ac91b11de241c0c687e2810f183427c828880df0aec04a8ba480a3084c028406b84ee0f7c33e40679a3a382c185405181d6019c122820509060fbc13781fb01660c5c3588d69024a0142033c20501aa09bc0eb8d691b4e172c15d806680a32e940e6805080cf2f145c28ac117a22f345988b75004a0022028c0d502ad013e2dd81b7181d00be60385b918110086229844b09c90006010819f1b4e0002010c02100020294010806b00ce00040e38176804300840178000804302cc000c01d0c7a013c043832f00a201bc02b81c7009e021c2ef844313fa008400e8b9900020adc15c82b3034210ec1e280a8810f028c00e812b0042013c028806f014e09e462a8086814f00846e080b51386029a054c89311de22f406889190302232a053c051038e32fc00e801b0276255c12380931b91014602781c700a1028e00e863c810f01ec24e80d0809f05046f9804e80db20a442f84ab10b9013e0a0827501d6071c09580d501de069c6548d69018a032462a8cf3195a0c641de828d04d609c422b846d009e0bc45d2806d01460a8c5df8301170a123c1a8825c80db04ac5ed8ac906f62f92010c0ff00da))) (q (q (ReplayFast.packedGroup 6 0x1b340038010801b001c108803102461b3462a81e108b20034008c12300ae01cc440876b114a005c00c80450192029403b87d3115204ac13c81b91166180416086950d321a4c332868f0e3607fc101848f03ca0ac425588a30a26058c051822f1066057420188ad116a0aec20481490b2634bc07d8414801b00c410880730032005c0f0845918aa26d4003800b047209c40a080a9084e039415d848b0239001e003800d0422366a006c00700223154011800d000a2b3455d8ac1157e0a04524867b0c6e0c5c54e823507610046003800d0906001400a826f0426008c00d8221051e00440b08128802309bc2798010803700f45618acd15822afc1bf816117490056679800d000a005454e816b158100560068128800f090412281d70466003400280cb02ce001c08f8273026e0c4425f802115c62af456e8ad502aa2b9a008c29f15810036006816700360034008805709060e940138cf3002a0c54055826f04ee09d41028023109600ac1ce839b006601ac668805503b100ce1ce8d4d079e07146988083018100ae37383a502c213740158d4d1a6237641b280cf0d72025446f829d115500ae1f2815905b20d945da8725173d009e0bf80108037375400840138202066a008c013001a015c0b3801b008e009c00e84f300220f5c0154011801a059c009801b004e00442798032802300fc01383b9001a13cc00981670036011c008810f092a01443fe815313ca0bb201fc027001a13cc0b3801300362b7c007804709ba00140258ce9088a01445df8afb17a22ebc4f1803f1781014615d81890215012e013800d09e6059c009801b0067011c110801d00ae0a3c015c10b00a60bf43ea87d31abe1f62013c0270026006c0654027801a059c00680130036011c241803d00ae014c222802704ce09c40e78a7f03e6192c037813f0556017c151829b0f8d009e5d28b9b05fa2ebc3e987d50fb21f9c3ee82870305006e006821301fe029a009c00d012e09146798035062a07ec137827704ea0814109802301fe022414680130a3e0d945d28bbf179a2e1423986b68027120c26e806706ca2e9416c80e9177e2f345e58bd1175e102400d400d862e009c102826f002608640068005004a03fc0bf81d70906015c02e8833005600f45d282fd0f8d00ae06f84a50a3e0884147802b0966081a015cbd115f6044c5c24027804e0032009c00d0026009e67980cb004331546798007023e09cc145805d00d9004e0068005004a075c137820500460c5c009851f15f22e9c5c181131739004e241803d173605fc5d2400d801a004c01080238426075c241811700f6024405d80b31a9d00861098ba280270034679804700422e8a006c023002600840068c0d0a862ee2009c023001a091400983770a863032011c21904660ddc5e68317081900360068023048a0ddc5e6402380422f32006c00d002600845dc4013848a0ddc5dc400d800a009407c828104b619ec33c86470cd2332c0068013021a05bc18b8b1b0043084c065811f14fe001a009c31706222c4c1c68b14801b18dc32381d3004a05ac03f8cd70136041c2298059001900165a28013000a09dc13c800b00c233cc023802116ae2bd45a68ab31656008c025823516da132c013863104b22de2010c00504ee01840238cf304f2002c1368579168a11c40108aa912b22a9c54d8aa30a8601fc11a828100662aac0158aad0e7a36fc1b5838306f235ac0b481650162035c4628135100100ce002827704e6018467980508043001413b806119e609cc5a2803315d6150c0288aed168a2bbc0108af280df15243ec4033800a09dc030804719e609cc01980518196001e0038c548097001413b8061008e33cc1888032808f090408c403382ce09e413b80cb0c962cc411a8b22804311c40194005804200145a1403d99f6382c06140338b760e24028401b8a8611cc0284005800a006c0eb826f040a00cc18b817f011e01ba019c20503ae004c5a280ff011e029c4e38315165e011c552401b800a00cc00d816719e604645988aa516462ba459c80db046a021a00dc03319e6004c00d811916622d045918ae9046a0ac2019ccf300262d1462a811f09fa05fc02e806d10c22d5c2dd8b78800b08440028c5500c233cc09b80cb000f047c0254005842205d4108801300422d140198b77169e2d645bf8b6902be150c2bf86c11b6a1cf438b8005005603c412d8af7000e09fc5968caf047e0942019c0310422004c5a28cf3018e366c00e83530d2e08ac057853b16662d0459e8ae90afe01e2009c03d00c200cc00981a2806700f40308013042609cc045801b19e6004c23f8c7100ea00cc27f817f019a01be0378b308117084c67983770196012a03cc383049501860108b42807b00f401081dd00c22dc40108157007a2d1400e8061156a2d642e58b7b0b76022c03c40618426047c599403d80422d1423c810f0b1a055c23f8213097e331403c809701de1a8435e869f0c3a147c59c8b35154a2c8401e80db193e01841a4839f02560dba043c01d09ee1f4a03cc213168633cc5744021810e2d1459885b900f2008404682d706c9023623a855b1a162722043c087004300845744087811a2ccc1088021168a2cc42dc84dd018a31540bf85cb010e02745a0805d02f621fa046caa500422d1459885b909ba172c0758b390117036c3f54079968a) (ReplayFast.packedGroup 6 0x40d9800b1762148c04b85b9004a11c407c80d1071a0e1c00c801b020e002400e87090d8610bc1a4401d8b72111c14a842f14920b2c1a4401b8b7218fc32180f10e0a292413f8281003900262918025012e006400484710b7203441c68543025e006c0788a49143a09fc140801d0e121c1c361870d069215543418730803b111c26f823309861bd45d5401b8a86148c2dc84710d1a1aec380871705520d2426f8555055a0a14262857b0afa3224398401981f2148c2dc802508e2036406e8019020e04b402f805900361bec380899900c9006e2a180f903aa16e423880f11492287415682810506063c32d86810036137c38387030e1a187c2aa84af1b2d006e22984c70c46186a00cc0d90a8603e40ea85230b720094238863f0c86190432380f10e0a187c38e8a4909be1554156828505020a0c2268453098e13142bd857d00ca1be402d80850c35000600980011586005c00080190b6e16e456d401980022b040038dc10b960dac00b8015001a000400e8391003215fc0a7871d00361b845678ad3085a105a00ec4710002027c2ad8abf00371c64382871701e200040028a490036148c562401b8006001c2238233052a31541378533120500660008ac6802f005c003802e802f003400381c9002a003400180070b9637041b58001000e0014565853308e200940688c2306fa24da00ac003000e302c0018001159200541b58dc10006004c5ed4015800a009423a800d0006005461e8c210b72034200ac005004a11d4009800d0006001c00a8d1b01a1005601284751832304c2dc85cb13e230941c88c29185a10b4499897b10c1004e00680030002001c002802d0766005c1c78c8f0d521a94324870d0db606c400a8c1315aa30cc5118c21022a16e42ad814f002614fc29e85fd0b0614846de4015800a005c0068c8f0d52192436d81b1071e00b408680f701ea042464586a50e1a1a7c30e8003000e0ecc000801918462b5c5128c27022a04bc61580151722051c60d8db912c60ca431786cf07860e9c29e8558803300640028017001a323c35486490db61a8c38286a50e1a0e3c0018007076616e42ad845101c2148c5d94019801a0b5c16c40178006001c1d9800505ae2ef407c800d06ca0b8a00ac9c10d5218ac34f8663091e07f401d81e903d605c4650808100c5004e64d8296801b00340018005180a05bc5e6400d801a00145e2816f17e1003600385cb00060014299801302de0924006401386ae0032008c523001f001c2e580030a6600360178936800700340088007042611fc0018497097a09cc0878015073a11fc24b84bd02e6005c6748013001e0c7465a8caf0172030c14f401788fe0ff425e4015801a0044003821308fe000c24b84bd02e61614139810f06ee3704145839707560a7c15a836d016e24941d482ce801b000c109847f092e12f413686850022001c0b98611001a00dc1bb8257002a0c7c1238539009a024a00acdc106d6007465780268027125c674815b002e00640938015041d0036001810f0002003400240118006125c23f82130975000e109800314fe000c109847f003e32b411980b5017232bc01a8001000e001425f863d0976163400980e700e205f4098801b0ce200440c98dc08037172c10580bd001a0c4c09c80228007084c23f801f195a02b405a8caf006a00040038005000616342d284bd198a0b3c24a80130236168400d827d086a00841898dc10ffa0dac0114021825602e4008c29f0021006e2c682711aba06540904003800a006c1b58dc10005006e00280070002084c23f801f195e32b400d80b903160264147802100d237040064021803e084c23f8cad000e32bc04c801b016a27340108611004f14e4011c1b5005e0f72010c21308fe007c65680ad195e00d40008007084212f40c3827d199a34d4113810306ba02e408281bc803709cc00d401f82fe001c2e5802f0301006e28786fc802b0c24088827a801b004456081311791002e00383228003084409b80010422002c0958175001a077c003800505160e740018015195e03b200ac5cb005e06f402080108007380c1fc814d07163182000c211001604f40008175001a077c0038003195e0c4c21f80c50a6600c46e0807306d604cc0274003801a0844005828b018a09e40958175000e00146e0836b00060e5c1a58015188231145868c11188616dc014847502ed00566e085cb00020f6c18f80150036312c6238b0f0b6e05b4430401b8afe23dc49c893110be052400f892b060a130200acb11189230fc0b682608007001c6e085cb06d608440058001001a04f414580310092031413c812b02ea08cc0918005002a006c01081090c7e190c30e86330006001c2e5800d05160844062827910c216f4637853300d9000e01080730072015c5488b1f18da316c635832100060284246814500fa211c41a885f10c20b9c17481b90c0216d405f832701e500860b7816b163d006e00d816f02d62c6c58e857f0b7224e200dc1090c86191c382871d003621842dd8c691b8630ba00ac0d30212190c32387050e3a005400d8b1918be318c61580290b76035200dc5b908ea06a200acc6118ce31942de806d0a3e111a008cbd1175e06645df400d842200c462a8007001a0324008814b04e204ec0398043103e0cec0b085cb08220b62008c2110062078422c8c550246)) (q (ReplayFast.packedGroup 2 0x148c6074001801a001c002801508e2005c0008025001237041b585cb001616e44f880d10026004460e8391183d004e2bf8131127209e440a400b800e172c00b80030a6609240d28bca801300240098bbe801300140008025002e00542388013001a16e40048c1701a20e346274009800a00340098015002e) (ReplayFast.packedGroup 0 0x45fb8001000630340008007001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17360 : (runProg 6 (evenMask 217) (s17360,get4 s17360 0) p17360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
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
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h88 h90 h92 h94 h100 h102 h104 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s17360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4992 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R (R Z6386 u24 24) u88 88) u110 110),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2351,(R (R Z7559 u24 24) u88 88),Z2351,Z2351⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z5198 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,(R Z6675 u110 110),Z1452,Z1452⟩,(R u113 Z2573 113),Z3578⟩,⟨⟨(R u65 Z450 65),Z5749,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1896 u38 38),(R (R Z6954 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2806,Z3810⟩,⟨⟨(R (R (R Z723 u74 74) u94 94) u110 110),(R Z6059 u94 94),(R (R (R Z723 u74 74) u94 94) u110 110),(R (R (R Z723 u74 74) u94 94) u110 110)⟩,⟨Z2149,(R (R Z7172 u74 74) u122 122),Z2149,Z2149⟩,(R Z3094 u28 28),Z4452⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5052,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1051,(R Z6432 u89 89),Z1051,Z1051⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7615 u89 89) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨(R Z272 u38 38),Z5297,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1514,(R Z6727 u110 110),Z1514,Z1514⟩,(R u113 Z2636 113),Z3633⟩,⟨⟨(R u79 Z550 79),(R (R Z5774 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R (R Z7054 u24 24) u74 74) u88 88),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z2862,Z3860⟩,⟨⟨(R u79 Z750 79),(R Z6140 u74 74),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2191,(R (R (R Z7407 u24 24) u88 88) u110 110),Z2191,Z2191⟩,(R u127 Z3153 127),Z4636⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5135,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1109 82),(R Z6542 u104 104),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z7723 u94 94) u110 110),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3413⟩,⟨⟨(R u15 Z320 15),(R (R Z5471 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z6795 u24 24) u88 88) u94 94),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R Z2699 u100 100),Z3692⟩,⟨⟨(R u92 Z611 92),Z5847,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z2050,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2050,Z2050⟩,(R u49 Z2920 49),Z3946⟩,⟨⟨(R u79 Z786 79),(R Z6268 u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2249,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2249,Z2249⟩,Z3201,(R (R Z4741 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5156 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1366 u28 28),(R Z6600 u122 122),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2531 113),(R (R Z7845 u110 110) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3467⟩,⟨⟨(R Z378 u24 24),(R (R Z5671 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1737 u38 38),(R Z6847 u122 122),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2776 u38 38),Z3747⟩,⟨⟨Z671,(R Z5978 u89 89),Z671,Z671⟩,⟨Z2121,(R Z7131 u74 74),Z2121,Z2121⟩,(R u63 Z3023 63),Z4168⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R (R Z6352 u24 24) u88 88) u89 89),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2291,(R (R Z7534 u24 24) u88 88),Z2291,Z2291⟩,(R u127 Z3253 127),(R (R Z4860 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5014 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1000 82),(R (R Z6391 u24 24) u88 88),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2358,(R (R (R (R Z7563 u24 24) u88 88) u110 110) u122 122),Z2358,Z2358⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z225 65),Z5257,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1470,(R Z6688 u122 122),Z1470,Z1470⟩,(R u49 Z2595 49),Z3595⟩,⟨⟨(R Z482 u26 26),(R (R Z5762 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u102 Z1905 102),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z2823 63),Z3816⟩,⟨⟨(R u15 Z730 15),Z6091,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2153,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2153,Z2153⟩,(R u92 Z3115 92),(R (R Z4516 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5063 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u81 81),(R (R Z6448 u89 89) u122 122),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7624 u89 89),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357⟩,⟨⟨(R u102 Z277 102),(R (R Z5363 u36 36) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1523 u26 26),(R (R Z6737 u74 74) u94 94),(R Z1523 u26 26),(R Z1523 u26 26)⟩,Z2658,Z3641⟩,⟨⟨(R u79 Z557 79),(R (R Z5779 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1984,(R (R Z7078 u74 74) u110 110),Z1984,Z1984⟩,(R Z2884 u24 24),Z3866⟩,⟨⟨(R u79 Z755 79),(R Z6152 u74 74),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2217,(R (R Z7416 u89 89) u104 104),Z2217,Z2217⟩,(R u127 Z3164 127),Z4660⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5141,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),Z6552,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2511 49),(R (R (R Z7729 u94 94) u110 110) u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3420⟩,⟨⟨(R u79 Z335 79),(R (R Z5609 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6803 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2707 49),Z3701⟩,⟨⟨(R u15 Z622 15),Z5852,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z7100 u74 74) u89 89) u104 104),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u113 Z2955 113),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u79 Z791 79),Z6284,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2258,(R (R (R Z7517 u24 24) u88 88) u94 94),Z2258,Z2258⟩,(R (R Z3227 u94 94) u110 110),Z4766⟩⟩,⟨⟨⟨Z173,Z5174,Z173,Z173⟩,⟨(R u92 (R u90 Z1422 90) 92),Z6612,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2537 113),(R Z7849 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3521⟩,⟨⟨(R Z401 u104 104),Z5706,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1789 u36 36),(R (R (R Z6887 u24 24) u74 74) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u102 Z2782 102),Z3760⟩,⟨⟨Z685,Z5992,Z685,Z685⟩,⟨Z2135,(R Z7135 u74 74),Z2135,Z2135⟩,(R u127 Z3045 127),Z4268⟩,⟨⟨Z940,(R (R Z6363 u24 24) u88 88),Z940,Z940⟩,⟨Z2303,(R (R Z7541 u24 24) u88 88),Z2303,Z2303⟩,(R u127 Z3257 127),(R (R Z4866 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5018 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z2367,(R (R Z7583 u89 89) u94 94),Z2367,Z2367⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5269 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z6698 u110 110) u122 122),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u49 Z2610 49),Z3614⟩,⟨⟨Z512,(R (R Z5766 u36 36) u100 100),Z512,Z512⟩,⟨(R u102 Z1956 102),(R (R Z6991 u94 94) u122 122),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z2840 127),Z3830⟩,⟨⟨(R u79 Z742 79),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2164,(R Z7330 u89 89),Z2164,Z2164⟩,Z3124,(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5072,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1075 u81 81),(R Z6504 u94 94),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2467,(R (R (R Z7629 u89 89) u110 110) u122 122),Z2467,Z2467⟩,Z3372⟩,⟨⟨Z287,(R (R Z5379 u36 36) u100 100),Z287,Z287⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6744 u74 74) u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2671 u36 36),Z3661⟩,⟨⟨Z580,(R (R Z5784 u36 36) u100 100),Z580,Z580⟩,⟨(R Z2024 u104 104),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z2907 u88 88),Z3875⟩,⟨⟨(R u15 Z761 15),(R (R Z6168 u74 74) u122 122),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2238,(R (R (R Z7491 u24 24) u88 88) u89 89),Z2238,Z2238⟩,Z3177,Z4680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5147,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),Z6563,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2518 49),Z7754,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3455⟩,⟨⟨(R u79 Z344 79),(R (R Z5615 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6812 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2732 113),Z3725⟩,⟨⟨(R u79 Z647 79),Z5865,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2104,(R (R Z7118 u74 74) u94 94),Z2104,Z2104⟩,Z2977,Z4092⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6308 u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2271,(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),Z2271,Z2271⟩,(R u63 Z3241 63),Z4783⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5183,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z6636 u104 104),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,(R u49 Z2543 49),Z3538⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5712 u36 36) u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1814 u100 100),(R (R Z6894 u74 74) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2792,Z3764⟩,⟨⟨Z691,Z5999,Z691,Z691⟩,⟨Z2139,(R (R Z7156 u74 74) u104 104),Z2139,Z2139⟩,(R u127 Z3057 127),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R Z964 u81 81),(R (R Z6370 u24 24) u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2338,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z2338,Z2338⟩,(R u127 Z3261 127),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5045,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z6408 u89 89) u94 94),Z1023,Z1023⟩,⟨Z2401,(R Z7594 u89 89),Z2401,Z2401⟩,(R u127 Z3300 127)⟩,⟨⟨Z261,(R (R Z5274 u36 36) u100 100),Z261,Z261⟩,⟨Z1504,(R Z6712 u122 122),Z1504,Z1504⟩,(R u113 Z2624 113),Z3618⟩,⟨⟨(R u79 Z539 79),(R (R Z5770 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z7029,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,(R u127 Z2849 127),Z3845⟩,⟨⟨(R u79 Z746 79),(R Z6131 u74 74),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z7380 u104 104),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u63 Z3139 63),(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,Z5127,Z88,Z88⟩,⟨Z1086,(R (R Z6530 u94 94) u122 122),Z1086,Z1086⟩,⟨Z2478,(R (R Z7696 u94 94) u122 122),Z2478,Z2478⟩,Z3380⟩,⟨⟨(R u102 Z293 102),(R (R Z5454 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6765 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2694 u100 100),Z3668⟩,⟨⟨(R Z590 u28 28),(R (R Z5788 u36 36) u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2029,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),Z2029,Z2029⟩,(R (R Z2911 u88 88) u104 104),Z3882⟩,⟨⟨(R u15 Z766 15),(R Z6252 u94 94),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2243,(R (R (R Z7498 u24 24) u88 88) u89 89),Z2243,Z2243⟩,Z3195,Z4712⟩⟩,⟨⟨⟨Z146,(R (R Z5152 u36 36) u100 100),Z146,Z146⟩,⟨(R Z1259 u26 26),Z6580,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2526 113),(R Z7767 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3462⟩,⟨⟨Z360,Z5660,Z360,Z360⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6817 u89 89) u122 122),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u113 Z2744 113),Z3735⟩,⟨⟨(R u79 Z658 79),(R Z5959 u74 74),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2113,(R (R Z7126 u74 74) u94 94),Z2113,Z2113⟩,(R Z2989 u26 26),Z4108⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R Z6335 u110 110),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2280,(R (R (R Z7527 u24 24) u88 88) u110 110),Z2280,Z2280⟩,(R u127 Z3249 127),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z193 u100 100),Z5189,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z6660 u110 110),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,(R u49 Z2549 49),Z3557⟩,⟨⟨(R u1 Z414 1),(R (R Z5716 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1887,(R (R Z6932 u24 24) u88 88),Z1887,Z1887⟩,(R u102 Z2796 102),Z3774⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z6031 u74 74),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z2145,(R (R Z7167 u74 74) u110 110),Z2145,Z2145⟩,Z3071,Z4352⟩,⟨⟨(R Z969 u81 81),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2344 u110 110),(R (R Z7554 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3267 63),Z4919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5001,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z6387 u24 24) u88 88) u110 110),(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨Z2352,(R (R (R Z7560 u24 24) u88 88) u122 122),Z2352,Z2352⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z213 1),Z5247,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1453,Z6679,Z1453,Z1453⟩,(R u113 (R u82 Z2574 82) 113),Z3579⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5751,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1897,(R (R (R Z6955 u24 24) u88 88) u110 110),Z1897,Z1897⟩,(R u63 Z2814 63),Z3811⟩,⟨⟨(R u15 Z726 15),Z6079,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2150,(R (R Z7293 u24 24) u88 88),Z2150,Z2150⟩,(R Z3096 u28 28),(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5053,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1057,(R Z6437 u89 89),Z1057,Z1057⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7616 u89 89) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3325⟩,⟨⟨(R Z273 u38 38),(R (R Z5317 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1515,(R Z6733 u74 74),Z1515,Z1515⟩,Z2645,Z3635⟩,⟨⟨(R u79 Z551 79),(R (R Z5775 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R Z7068 u24 24) u74 74) u88 88),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,Z2871,Z3861⟩,⟨⟨(R u79 Z751 79),(R Z6147 u74 74),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2197,(R (R Z7408 u24 24) u88 88),Z2197,Z2197⟩,(R u127 Z3154 127),Z4640⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5136,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,(R Z6543 u104 104),Z1112,Z1112⟩,⟨(R Z2505 u104 104),(R Z7725 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3415⟩,⟨⟨(R u79 Z328 79),Z5493,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z6796 u24 24) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2700,Z3694⟩,⟨⟨(R Z613 u74 74),Z5848,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z7093 u24 24) u74 74) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u49 Z2921 49),Z3950⟩,⟨⟨(R u79 Z787 79),Z6272,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2252,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2252,Z2252⟩,(R (R Z3224 u110 110) u122 122),Z4751⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5167,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u92 Z1376 92),(R Z6604 u104 104),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2532 113),Z7846,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498⟩,⟨⟨Z380,Z5692,Z380,Z380⟩,⟨(R Z1762 u100 100),Z6860,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2777 u38 38),Z3756⟩,⟨⟨Z676,(R Z5986 u94 94),Z676,Z676⟩,⟨Z2130,(R Z7132 u74 74),Z2130,Z2130⟩,(R u63 Z3024 63),Z4172⟩,⟨⟨Z917,(R (R (R Z6357 u24 24) u88 88) u94 94),Z917,Z917⟩,⟨(R Z2293 u100 100),(R (R (R Z7535 u24 24) u88 88) u110 110),(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u127 Z3254 127),(R (R Z4861 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5015 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 Z1004 92),(R (R Z6392 u24 24) u88 88),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2360,(R (R Z7564 u24 24) u88 88),Z2360,Z2360⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5258 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1471,(R Z6690 u110 110),Z1471,Z1471⟩,(R u49 Z2596 49),Z3596⟩,⟨⟨(R Z483 u26 26),(R (R Z5763 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u102 Z1906 102),(R (R Z6985 u94 94) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u63 Z2826 63),Z3817⟩,⟨⟨(R u15 Z732 15),(R Z6112 u74 74),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2154,(R (R Z7315 u24 24) u88 88),Z2154,Z2154⟩,(R u92 Z3116 92),(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5066,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1071 u81 81),(R Z6495 u94 94),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2454,(R Z7625 u89 89),Z2454,Z2454⟩,Z3359⟩,⟨⟨(R u102 Z282 102),(R (R Z5375 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6738 u74 74),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2665,Z3642⟩,⟨⟨Z565,(R (R Z5781 u36 36) u100 100),Z565,Z565⟩,⟨Z1989,(R Z7079 u74 74),Z1989,Z1989⟩,Z2886,Z3868⟩,⟨⟨(R u79 Z757 79),(R (R Z6155 u74 74) u110 110),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2230,(R Z7449 u110 110),Z2230,Z2230⟩,(R u127 Z3165 127),Z4664⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5144,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z6555 u110 110),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2512 49),(R Z7730 u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3434⟩,⟨⟨(R u79 Z340 79),(R (R Z5610 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6804 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2719 49),Z3703⟩,⟨⟨(R u15 Z634 15),Z5853,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2083,(R (R (R Z7103 u74 74) u89 89) u110 110),Z2083,Z2083⟩,(R (R Z2961 u89 89) u122 122),Z4024⟩,⟨⟨(R u79 Z792 79),Z6288,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2261,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),Z2261,Z2261⟩,(R (R (R Z3228 u94 94) u110 110) u122 122),Z4773⟩⟩,⟨⟨⟨Z178,Z5175,Z178,Z178⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z6615 u110 110),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7850 u110 110) u122 122),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3524⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5707,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1808,(R (R Z6888 u74 74) u89 89),Z1808,Z1808⟩,Z2783,Z3761⟩,⟨⟨Z688,Z5994,Z688,Z688⟩,⟨Z2136,(R (R Z7148 u74 74) u110 110),Z2136,Z2136⟩,(R u127 Z3049 127),(R (R Z4273 u36 36) u100 100)⟩,⟨⟨Z941,(R (R Z6366 u24 24) u88 88),Z941,Z941⟩,⟨Z2304,(R (R (R Z7542 u24 24) u88 88) u110 110),Z2304,Z2304⟩,(R u127 Z3258 127),(R (R Z4867 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5019 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R Z2369 u38 38),(R (R Z7585 u89 89) u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5270 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1497 u94 94),(R (R Z6700 u110 110) u122 122),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2621 113),Z3615⟩,⟨⟨(R u15 Z518 15),(R (R Z5767 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1957 102),(R Z7012 u110 110),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z2841 127),Z3831⟩,⟨⟨(R u79 Z743 79),(R (R Z6120 u74 74) u89 89),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7354,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u63 Z3127 63),(R (R Z4576 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5078 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z6508 u94 94) u104 104),Z1076,Z1076⟩,⟨Z2475,(R Z7630 u89 89),Z2475,Z2475⟩,Z3375⟩,⟨⟨(R u102 Z288 102),(R (R Z5380 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6745 u74 74),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2673 u36 36),Z3663⟩,⟨⟨(R Z586 u28 28),(R (R Z5785 u36 36) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z2025 u104 104),(R (R (R Z7085 u24 24) u74 74) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z2908 u88 88) u104 104),Z3879⟩,⟨⟨(R u15 Z762 15),(R (R Z6238 u24 24) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2240,(R (R (R (R Z7494 u24 24) u88 88) u89 89) u104 104),Z2240,Z2240⟩,Z3184,Z4688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5149 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),Z6564,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2519 49),(R Z7759 u110 110),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3456⟩,⟨⟨(R u79 Z346 79),(R (R Z5653 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6814 u89 89) u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2733 113),Z3726⟩,⟨⟨(R u79 Z648 79),Z5890,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2108,(R (R (R Z7121 u74 74) u94 94) u104 104),Z2108,Z2108⟩,Z2986,Z4096⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6312,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2272,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2272,Z2272⟩,(R u63 Z3242 63),(R (R Z4789 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5186,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z6648 u104 104),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,(R u49 Z2544 49),Z3539⟩,⟨⟨Z406,(R (R Z5713 u36 36) u100 100),Z406,Z406⟩,⟨(R Z1815 u100 100),(R (R Z6897 u74 74) u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u102 Z2793 102),Z3765⟩,⟨⟨Z694,(R Z6002 u104 104),Z694,Z694⟩,⟨Z2142,(R Z7158 u74 74),Z2142,Z2142⟩,(R u127 Z3061 127),Z4340⟩,⟨⟨(R Z965 u81 81),(R (R Z6371 u24 24) u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2339,(R (R (R Z7549 u24 24) u88 88) u104 104),Z2339,Z2339⟩,(R u127 Z3263 127),(R (R Z4911 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5047,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z6412 u89 89),Z1025,Z1025⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7603 u89 89),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨Z268,(R (R Z5275 u36 36) u100 100),Z268,Z268⟩,⟨Z1508,(R Z6713 u74 74),Z1508,Z1508⟩,(R u113 Z2632 113),Z3619⟩,⟨⟨(R u79 Z543 79),(R (R Z5771 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z7031 u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R u127 Z2850 127),Z3847⟩,⟨⟨(R u79 Z747 79),(R Z6132 u74 74),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z7400 u24 24) u88 88) u94 94),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,(R u63 Z3140 63),Z4624⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5128 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,(R (R Z6532 u94 94) u122 122),Z1096,Z1096⟩,⟨Z2479,(R (R (R Z7714 u94 94) u104 104) u110 110),Z2479,Z2479⟩,Z3395⟩,⟨⟨Z294,(R (R Z5465 u36 36) u100 100),Z294,Z294⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z6779 u24 24) u88 88),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R Z2696 u100 100),Z3689⟩,⟨⟨(R u92 Z599 92),Z5838,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z2038,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2038,Z2038⟩,Z2912,Z3883⟩,⟨⟨(R u15 Z767 15),Z6256,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2245,(R (R (R Z7499 u24 24) u88 88) u89 89),Z2245,Z2245⟩,Z3196,Z4716⟩⟩,⟨⟨⟨Z147,(R (R Z5153 u36 36) u100 100),Z147,Z147⟩,⟨(R Z1260 u26 26),Z6584,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2527 113),(R (R Z7793 u110 110) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3463⟩,⟨⟨Z366,Z5661,Z366,Z366⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6835 u94 94) u110 110),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u113 Z2745 113),Z3739⟩,⟨⟨(R u79 Z659 79),Z5968,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2115,(R (R (R Z7127 u74 74) u94 94) u122 122),Z2115,Z2115⟩,(R Z2990 u26 26),Z4116⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z6344,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2281,(R (R Z7528 u24 24) u88 88),Z2281,Z2281⟩,(R u127 Z3250 127),Z4842⟩⟩,⟨⟨⟨Z194,Z5190,Z194,Z194⟩,⟨(R u92 Z1439 92),Z6663,(R u92 Z1439 92),(R u92 Z1439 92)⟩,(R u113 Z2568 113),Z3560⟩,⟨⟨(R u1 Z415 1),Z5735,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1892 u38 38),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u102 Z2798 102),Z3793⟩,⟨⟨(R (R (R Z720 u74 74) u94 94) u110 110),Z6040,(R (R (R Z720 u74 74) u94 94) u110 110),(R (R (R Z720 u74 74) u94 94) u110 110)⟩,⟨Z2146,(R (R Z7168 u74 74) u110 110),Z2146,Z2146⟩,Z3073,(R (R Z4432 u36 36) u100 100)⟩,⟨⟨Z970,(R (R Z6379 u24 24) u88 88),Z970,Z970⟩,⟨(R Z2345 u110 110),(R (R (R Z7556 u24 24) u88 88) u122 122),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3268 63),Z4920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5008,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,⟨Z2354,(R (R (R Z7561 u24 24) u88 88) u110 110),Z2354,Z2354⟩,(R u63 Z3273 63)⟩,⟨⟨Z218,(R (R Z5248 u36 36) u100 100),Z218,Z218⟩,⟨Z1454,Z6683,Z1454,Z1454⟩,(R u113 (R u82 Z2577 82) 113),Z3589⟩,⟨⟨Z472,Z5752,Z472,Z472⟩,⟨(R u102 Z1899 102),(R (R Z6956 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z2815 63),Z3813⟩,⟨⟨(R u15 Z727 15),Z6083,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2151,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2151,Z2151⟩,(R u92 Z3106 92),Z4484⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5061,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1058,(R Z6441 u89 89),Z1058,Z1058⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7620 u89 89),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3326⟩,⟨⟨Z275,(R (R Z5342 u36 36) u100 100),Z275,Z275⟩,⟨Z1516,(R (R (R Z6734 u24 24) u74 74) u88 88),Z1516,Z1516⟩,Z2647,Z3637⟩,⟨⟨(R u79 Z555 79),(R (R Z5777 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1978,(R Z7072 u74 74),Z1978,Z1978⟩,Z2880,Z3863⟩,⟨⟨(R u79 Z753 79),(R Z6148 u74 74),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2198,(R (R Z7409 u24 24) u88 88),Z2198,Z2198⟩,(R u127 Z3162 127),Z4652⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5137,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1121 82),Z6548,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u49 Z2509 49),(R (R Z7726 u94 94) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨(R u79 Z331 79),(R (R Z5588 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1659,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1659,Z1659⟩,(R u49 Z2701 49),Z3697⟩,⟨⟨Z618,Z5849,Z618,Z618⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u49 Z2932 49),Z3954⟩,⟨⟨(R u79 Z788 79),Z6276,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2254,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z2254,Z2254⟩,(R (R Z3225 u94 94) u122 122),Z4756⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5168,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1393 u89 89),Z6607,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u113 Z2534 113),(R Z7847 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3510⟩,⟨⟨Z390,Z5701,Z390,Z390⟩,⟨(R Z1786 u36 36),(R Z6873 u122 122),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2778 u38 38),Z3758⟩,⟨⟨Z679,(R Z5988 u94 94),Z679,Z679⟩,⟨Z2131,(R (R Z7133 u74 74) u110 110),Z2131,Z2131⟩,(R u63 Z3025 63),Z4176⟩,⟨⟨Z922,(R (R (R Z6358 u24 24) u88 88) u94 94),Z922,Z922⟩,⟨(R Z2294 u100 100),(R (R Z7536 u24 24) u88 88),(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u127 Z3255 127),(R (R Z4864 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5016 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1005 92),(R (R Z6394 u24 24) u88 88),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2361,(R (R (R Z7565 u24 24) u88 88) u122 122),Z2361,Z2361⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z227 65),Z5261,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z6691 u110 110),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u49 Z2597 49),Z3598⟩,⟨⟨(R Z484 u26 26),(R (R Z5764 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1911,(R Z6987 u94 94),Z1911,Z1911⟩,(R u127 Z2834 127),Z3823⟩,⟨⟨(R u15 Z737 15),(R (R (R Z6113 u24 24) u74 74) u88 88),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2155,(R (R (R Z7316 u24 24) u88 88) u110 110),Z2155,Z2155⟩,(R u92 Z3117 92),(R (R Z4564 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5069,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u81 81),(R Z6496 u94 94),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2465,(R (R Z7627 u89 89) u110 110),Z2465,Z2465⟩,Z3363⟩,⟨⟨(R u102 Z283 102),(R (R Z5377 u36 36) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6741 u74 74) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2668 u36 36),Z3644⟩,⟨⟨Z567,(R (R Z5782 u36 36) u100 100),Z567,Z567⟩,⟨Z1990,(R Z7080 u74 74),Z1990,Z1990⟩,Z2896,Z3873⟩,⟨⟨(R u15 Z759 15),(R Z6159 u74 74),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2236,(R (R Z7485 u110 110) u122 122),Z2236,Z2236⟩,(R u127 Z3166 127),Z4668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5145,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z6558,Z1168,Z1168⟩,⟨(R u49 Z2514 49),(R (R Z7732 u94 94) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3437⟩,⟨⟨(R u79 Z341 79),(R (R Z5613 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2727 113),Z3718⟩,⟨⟨(R u79 Z645 79),Z5858,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2084,(R (R Z7104 u74 74) u89 89),Z2084,Z2084⟩,Z2966,Z4032⟩,⟨⟨(R u79 Z793 79),(R Z6292 u122 122),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2263 u36 36),(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R (R (R Z3229 u94 94) u110 110) u122 122),(R (R Z4774 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,Z5176,Z179,Z179⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z6628 u122 122),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2541,(R (R Z7851 u110 110) u122 122),Z2541,Z2541⟩,Z3531⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5709 u36 36) u100 100),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1812 u100 100),(R (R Z6890 u74 74) u94 94),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u102 Z2789 102),Z3762⟩,⟨⟨Z689,Z5996,Z689,Z689⟩,⟨Z2137,(R Z7149 u74 74),Z2137,Z2137⟩,(R u127 Z3050 127),Z4288⟩,⟨⟨Z949,(R (R Z6367 u24 24) u88 88),Z949,Z949⟩,⟨Z2318,(R (R Z7543 u24 24) u88 88),Z2318,Z2318⟩,(R u127 Z3259 127),Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5020 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1012 82),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2370 u38 38),(R (R Z7586 u89 89) u94 94),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3298 127)⟩,⟨⟨Z244,(R (R Z5271 u36 36) u100 100),Z244,Z244⟩,⟨Z1502,Z6703,Z1502,Z1502⟩,(R u113 Z2622 113),Z3616⟩,⟨⟨(R u15 Z519 15),(R (R Z5768 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1960 102),(R Z7015 u122 122),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z2846 127),Z3832⟩,⟨⟨(R u79 Z744 79),(R (R Z6126 u74 74) u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z7355 u104 104),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,(R u63 Z3128 63),(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5117 u36 36) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1084,(R (R Z6518 u94 94) u110 110),Z1084,Z1084⟩,⟨Z2476,(R Z7692 u94 94),Z2476,Z2476⟩,Z3376⟩,⟨⟨(R u102 Z289 102),(R (R Z5381 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6746 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2678,Z3665⟩,⟨⟨Z587,(R (R Z5786 u36 36) u100 100),Z587,Z587⟩,⟨(R Z2027 u104 104),(R (R (R Z7086 u24 24) u74 74) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z2909 u88 88) u104 104),Z3880⟩,⟨⟨(R u15 Z764 15),(R (R Z6240 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2241,(R (R (R Z7496 u24 24) u88 88) u89 89),Z2241,Z2241⟩,Z3186,Z4696⟩⟩,⟨⟨⟨Z139,(R (R Z5150 u36 36) u100 100),Z139,Z139⟩,⟨(R Z1180 u88 88),(R Z6568 u122 122),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z7765 u110 110) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨Z353,Z5656,Z353,Z353⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6815 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2739 113),Z3727⟩,⟨⟨(R u79 Z656 79),(R (R Z5899 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2110,(R (R Z7123 u74 74) u94 94),Z2110,Z2110⟩,(R Z2987 u26 26),Z4100⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6324 u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2274,(R (R Z7525 u24 24) u88 88),Z2274,Z2274⟩,(R u63 Z3247 63),(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5187,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z6652 u104 104) u122 122),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,(R u49 Z2546 49),Z3543⟩,⟨⟨(R u1 Z408 1),(R (R Z5714 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1817,(R Z6898 u74 74),Z1817,Z1817⟩,Z2794,Z3769⟩,⟨⟨Z695,Z6011,Z695,Z695⟩,⟨Z2143,(R (R Z7159 u74 74) u110 110),Z2143,Z2143⟩,(R u127 Z3062 127),Z4344⟩,⟨⟨(R Z966 u81 81),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2342 u110 110),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3264,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5049,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R Z6416 u89 89),Z1038,Z1038⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7612 u89 89) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨(R Z270 u38 38),(R (R Z5276 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1509,(R (R Z6717 u24 24) u88 88),Z1509,Z1509⟩,(R u113 Z2633 113),Z3620⟩,⟨⟨(R u79 Z544 79),(R (R Z5772 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z7032 u110 110),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u127 Z2852 127),Z3848⟩,⟨⟨(R u79 Z748 79),(R Z6136 u74 74),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z7404 u24 24) u88 88) u104 104),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,(R u127 Z3151 127),Z4628⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5131,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1102 u18 18) u24 24),Z6536,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z7715 u94 94) u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3397⟩,⟨⟨(R u15 Z308 15),(R (R Z5466 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1629 u28 28),Z6790,(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R Z2697 u100 100),Z3690⟩,⟨⟨(R u92 Z608 92),Z5843,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z2039,(R (R (R Z7090 u24 24) u74 74) u88 88),Z2039,Z2039⟩,(R u49 Z2914 49),Z3885⟩,⟨⟨(R u15 Z768 15),Z6260,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2246,(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),Z2246,Z2246⟩,Z3197,Z4720⟩⟩,⟨⟨⟨Z149,(R (R Z5154 u36 36) u100 100),Z149,Z149⟩,⟨Z1341,(R Z6588 u110 110),Z1341,Z1341⟩,⟨(R u113 Z2528 113),(R (R Z7839 u110 110) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3464⟩,⟨⟨Z371,Z5662,Z371,Z371⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6836 u94 94),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2753,Z3745⟩,⟨⟨(R u79 Z660 79),(R (R Z5974 u24 24) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2116,(R Z7129 u74 74),Z2116,Z2116⟩,(R Z2991 u26 26),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z6348 u122 122),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2284,(R (R Z7529 u24 24) u88 88),Z2284,Z2284⟩,(R u127 Z3251 127),(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5191,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1445 92),Z6667,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u113 Z2570 113),Z3561⟩,⟨⟨(R u1 Z426 1),Z5736,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1893 u38 38),(R (R Z6949 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u102 Z2799 102),Z3794⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z6046 u24 24) u88 88),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z2147,(R (R (R Z7169 u74 74) u110 110) u122 122),Z2147,Z2147⟩,Z3082,Z4440⟩,⟨⟨Z980,(R (R Z6382 u24 24) u88 88),Z980,Z980⟩,⟨Z2347,(R (R (R Z7557 u24 24) u88 88) u110 110),Z2347,Z2347⟩,(R u63 Z3269 63),(R (R Z4942 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5011,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z999 82),(R (R Z6390 u24 24) u88 88),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2355,(R (R (R Z7562 u24 24) u88 88) u110 110),Z2355,Z2355⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z221 65),Z5251,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1465,Z6684,Z1465,Z1465⟩,Z2594,Z3591⟩,⟨⟨(R Z480 u26 26),(R (R Z5761 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u102 Z1900 102),(R (R Z6957 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z2820 63),Z3814⟩,⟨⟨(R u15 Z728 15),(R Z6087 u110 110),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2152,(R (R Z7311 u24 24) u88 88),Z2152,Z2152⟩,(R u92 Z3107 92),Z4500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5062,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R Z6444 u89 89),Z1063,Z1063⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7621 u89 89),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3352⟩,⟨⟨Z276,(R (R Z5353 u36 36) u100 100),Z276,Z276⟩,⟨Z1520,(R (R Z6735 u74 74) u89 89),Z1520,Z1520⟩,Z2652,Z3639⟩,⟨⟨(R u79 Z556 79),(R (R Z5778 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1983,(R (R Z7075 u74 74) u104 104),Z1983,Z1983⟩,(R Z2883 u24 24),Z3864⟩,⟨⟨(R u79 Z754 79),(R Z6151 u74 74),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2212,(R (R (R Z7410 u24 24) u88 88) u122 122),Z2212,Z2212⟩,(R u127 Z3163 127),Z4656⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5138 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6551,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u49 Z2510 49),(R (R Z7727 u94 94) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3418⟩,⟨⟨(R u79 Z334 79),(R (R Z5598 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6801 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2706 49),Z3699⟩,⟨⟨(R u15 Z621 15),Z5851,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7097 u74 74) u89 89),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u113 Z2952 113),Z3976⟩,⟨⟨(R u79 Z789 79),(R Z6280 u110 110),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2255,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2255,Z2255⟩,(R (R (R Z3226 u94 94) u110 110) u122 122),(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨Z172,Z5173,Z172,Z172⟩,⟨(R u92 (R u90 Z1421 90) 92),Z6611,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2535 113),(R Z7848 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3517⟩,⟨⟨(R Z400 u88 88),Z5704,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1788 u36 36),(R Z6882 u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2779 u38 38),Z3759⟩,⟨⟨Z680,Z5990,Z680,Z680⟩,⟨Z2134,(R Z7134 u74 74),Z2134,Z2134⟩,(R u63 Z3037 63),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨Z937,(R (R Z6362 u24 24) u88 88),Z937,Z937⟩,⟨Z2300,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2300,Z2300⟩,(R u127 Z3256 127),(R (R Z4865 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5017 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R (R Z6395 u24 24) u88 88),Z1006,Z1006⟩,⟨Z2364,(R (R (R Z7566 u24 24) u88 88) u122 122),Z2364,Z2364⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z232 65),Z5267,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z6695 u110 110),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R u49 Z2598 49),Z3613⟩,⟨⟨(R Z485 u26 26),(R (R Z5765 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1923,(R Z6989 u94 94),Z1923,Z1923⟩,(R u127 Z2837 127),Z3829⟩,⟨⟨(R u15 Z741 15),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2156,(R (R Z7318 u24 24) u88 88),Z2156,Z2156⟩,(R Z3118 u122 122),(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5070,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u81 81),(R Z6500 u94 94),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2466,(R (R Z7628 u89 89) u110 110),Z2466,Z2466⟩,Z3366⟩,⟨⟨Z285,(R (R Z5378 u36 36) u100 100),Z285,Z285⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6742 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2670 u36 36),Z3645⟩,⟨⟨Z576,(R (R Z5783 u36 36) u100 100),Z576,Z576⟩,⟨Z2016,(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),Z2016,Z2016⟩,(R Z2906 u104 104),Z3874⟩,⟨⟨(R u15 Z760 15),(R Z6164 u74 74),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2237,(R (R (R (R Z7490 u24 24) u88 88) u89 89) u94 94),Z2237,Z2237⟩,Z3175,Z4676⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5146,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),Z6559,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2515 49),(R (R Z7750 u104 104) u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨(R u79 Z343 79),(R (R Z5614 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6811 u89 89) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2731 113),Z3719⟩,⟨⟨(R u79 Z646 79),Z5863,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2089,(R (R Z7105 u74 74) u89 89),Z2089,Z2089⟩,Z2976,(R (R Z4084 u36 36) u100 100)⟩,⟨⟨(R u79 Z794 79),(R (R Z6294 u24 24) u88 88),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2269,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2269,Z2269⟩,(R u63 Z3235 63),Z4780⟩⟩,⟨⟨⟨Z184,Z5177,Z184,Z184⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z6632 u104 104),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2542 49),(R Z7852 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5710 u36 36) u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1813 u100 100),(R Z6891 u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u102 Z2791 102),Z3763⟩,⟨⟨Z690,Z5998,Z690,Z690⟩,⟨Z2138,(R (R (R Z7154 u74 74) u104 104) u110 110),Z2138,Z2138⟩,(R u127 Z3056 127),Z4320⟩,⟨⟨Z960,(R (R Z6368 u24 24) u88 88),Z960,Z960⟩,⟨Z2319,(R (R (R Z7547 u24 24) u88 88) u104 104),Z2319,Z2319⟩,(R u127 Z3260 127),Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5043,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1016 92),(R (R Z6406 u89 89) u94 94),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R Z2374 u38 38),(R (R Z7590 u89 89) u104 104),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u127 Z3299 127)⟩,⟨⟨Z247,(R (R Z5273 u36 36) u100 100),Z247,Z247⟩,⟨Z1503,(R Z6706 u122 122),Z1503,Z1503⟩,(R u113 Z2623 113),Z3617⟩,⟨⟨(R u15 Z531 15),(R (R Z5769 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1969 102),(R (R Z7018 u104 104) u110 110),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z2847 127),Z3842⟩,⟨⟨(R u79 Z745 79),(R (R Z6128 u74 74) u94 94),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z7374,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R u63 Z3137 63),(R (R Z4584 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5126,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1085,(R Z6528 u94 94),Z1085,Z1085⟩,⟨Z2477,(R Z7695 u94 94),Z2477,Z2477⟩,Z3378⟩,⟨⟨(R u102 Z291 102),Z5402,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6747 u74 74) u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2684,Z3666⟩,⟨⟨(R Z588 u28 28),(R (R Z5787 u36 36) u100 100),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z2028 u104 104),(R (R (R Z7087 u24 24) u74 74) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R Z2910 u88 88) u104 104),Z3881⟩,⟨⟨(R u15 Z765 15),(R Z6244 u89 89),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2242,(R (R (R (R Z7497 u24 24) u88 88) u89 89) u110 110),Z2242,Z2242⟩,Z3194,Z4708⟩⟩,⟨⟨⟨Z141,(R (R Z5151 u36 36) u100 100),Z141,Z141⟩,⟨Z1181,Z6571,Z1181,Z1181⟩,⟨(R u113 Z2525 113),Z7766,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3460⟩,⟨⟨Z357,Z5659,Z357,Z357⟩,⟨Z1712,(R Z6816 u89 89),Z1712,Z1712⟩,(R u113 Z2743 113),Z3733⟩,⟨⟨(R u79 Z657 79),Z5918,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2112,(R (R Z7125 u74 74) u94 94),Z2112,Z2112⟩,(R Z2988 u26 26),Z4104⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z6332,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2275,(R (R Z7526 u24 24) u88 88),Z2275,Z2275⟩,(R u127 Z3248 127),(R (R Z4828 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z5188,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z6659 u110 110),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,(R u49 Z2547 49),Z3553⟩,⟨⟨(R u1 Z411 1),(R (R Z5715 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1871,(R Z6899 u74 74),Z1871,Z1871⟩,(R u102 Z2795 102),Z3773⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z6015 u110 110),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z2144,(R Z7165 u74 74),Z2144,Z2144⟩,(R u127 Z3063 127),Z4348⟩,⟨⟨(R Z967 u81 81),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2343 u110 110),(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3265 63),Z4917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5050,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,(R (R Z6423 u89 89) u104 104),Z1048,Z1048⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7613 u89 89) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320⟩,⟨⟨(R Z271 u38 38),Z5294,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1510,(R Z6720 u94 94),Z1510,Z1510⟩,(R u113 Z2635 113),Z3632⟩,⟨⟨(R u79 Z545 79),(R (R Z5773 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z7033 u110 110) u122 122),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,Z2859,Z3854⟩,⟨⟨(R u79 Z749 79),(R Z6139 u74 74),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2189,(R (R Z7406 u24 24) u88 88),Z2189,Z2189⟩,(R u127 Z3152 127),Z4632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5134,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1108 82),Z6540,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R (R Z7717 u94 94) u104 104) u122 122),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3412⟩,⟨⟨(R u15 Z309 15),(R (R Z5469 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z6793 u24 24) u88 88) u89 89),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2698 u100 100),Z3691⟩,⟨⟨(R u92 Z610 92),Z5846,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z2040,(R (R (R (R Z7091 u24 24) u74 74) u88 88) u110 110),Z2040,Z2040⟩,(R u49 Z2917 49),Z3886⟩,⟨⟨(R u79 Z785 79),Z6264,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2248,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2248,Z2248⟩,Z3200,Z4724⟩⟩,⟨⟨⟨Z158,(R (R Z5155 u36 36) u100 100),Z158,Z158⟩,⟨(R Z1364 u28 28),Z6595,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2530 113),(R Z7844 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3465⟩,⟨⟨(R Z377 u24 24),(R (R Z5665 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1736 u36 36),Z6842,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2774 u38 38),Z3746⟩,⟨⟨Z669,(R (R Z5975 u24 24) u88 88),Z669,Z669⟩,⟨Z2119,(R (R Z7130 u74 74) u104 104),Z2119,Z2119⟩,Z3018,Z4160⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2287,(R (R (R Z7530 u24 24) u88 88) u122 122),Z2287,Z2287⟩,(R u127 Z3252 127),Z4852⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5192,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,(R Z6672 u122 122),Z1447,Z1447⟩,(R u113 (R u82 Z2571 82) 113),Z3575⟩,⟨⟨(R u65 Z447 65),Z5737,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1894 u38 38),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2801,Z3799⟩,⟨⟨(R (R (R Z722 u74 74) u94 94) u110 110),(R (R Z6047 u24 24) u88 88),(R (R (R Z722 u74 74) u94 94) u110 110),(R (R (R Z722 u74 74) u94 94) u110 110)⟩,⟨Z2148,(R Z7170 u74 74),Z2148,Z2148⟩,Z3085,Z4444⟩,⟨⟨(R (R (R Z991 u18 18) u24 24) u28 28),(R (R Z6383 u24 24) u88 88),(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z991 u18 18) u24 24) u28 28)⟩,⟨Z2349,(R (R Z7558 u24 24) u88 88),Z2349,Z2349⟩,(R u63 Z3270 63),Z4991⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17360 ok17360)
