import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s25681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939367452) (lf 9003074065242245660740) (lf 57349)) (node (lf 32439284424723) (lf 1116998268757737500) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057749) (lf 1004413776705437704) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 882780298319003656) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13624500363) (lf 1008913531129298998) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150619963546) (lf 117659019165780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906709733) (lf 108864469516324) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 7305757406889440149516) (lf 17248821441) (lf 17248821441))) (node (node (lf 12550627467) (lf 1135026963804553306) (lf 12550627467) (lf 12550627467)) (node (lf 14430036103) (lf 8265006136212335362102) (lf 14430036103) (lf 14430036103)) (node (lf 68726792478797) (lf 105015977410608) (lf 68726792478797) (lf 68726792478797)) (node (lf 3350935) (lf 1098993765584617508) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 8855301925681393827856) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 136347495596108) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549875) (lf 945864786217418822) (lf 16980549875) (lf 16980549875)) (node (lf 3228009) (lf 7748479285549995622450) (lf 3228009) (lf 3228009)))) (node (node (node (lf 872488965) (lf 107214062026798) (lf 9003074085033454960744) (lf 872488965)) (node (lf 134153036562610) (lf 136347495596060) (lf 134153036562610) (lf 134153036562610)) (node (lf 16913268957) (lf 860278797688422412) (lf 16913268957) (lf 16913268957)) (node (lf 139104664395965) (lf 8560117987306438590472) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9731956875) (lf 107215269298240) (lf 9731956875) (lf 9731956875)) (node (lf 16980123837) (lf 1135039058768003184) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 129749620613156) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 8707809035685718540300) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614215221262) (lf 79170474573840) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 9298023806540972556346) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 1004410480989077554) (lf 16175194347) (lf 16175194347)) (node (lf 3227975) (lf 846770192460939306) (lf 3227975) (lf 3227975))) (node (node (lf 1044936279962468488) (lf 1080943082922999824) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241820741) (lf 8265105228598277226574) (lf 6241820741) (lf 6241820741)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247)) (node (lf 3342709) (lf 7305793459875714990136) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11208351879) (lf 123158389915744) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 1135002774884286510) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 909832137485139980) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 9002956938666584981512) (lf 2105567) (lf 2105567))) (node (node (lf 10035244958226898321416) (lf 123158389325900) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 96718788228421268288241696) (lf 7896071250339426730030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257833) (lf 1004411579695415334) (lf 15638257833) (lf 15638257833)) (node (lf 3227941) (lf 127550328537124) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 1134999474738790416) (lf 2214830097) (lf 2214830097)) (node (lf 59929625469003) (lf 963875879145537600) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194349) (lf 1044940129259290680) (lf 16175194349) (lf 16175194349)) (node (lf 3195219) (lf 909828284765110320) (lf 3195219) (lf 3195219))) (node (node (lf 12684976269) (lf 11274911772) (lf 12684976269) (lf 12684976269)) (node (lf 8120885333) (lf 8265123247394833252438) (lf 8120885333) (lf 8120885333)) (node (lf 8121032761) (lf 1062964973599031378) (lf 8121032761) (lf 8121032761)) (node (lf 107212047613968) (lf 9003074058645175894072) (lf 107212047613968) (lf 107212047613968)))) (node (node (node (lf 11342585993) (lf 981880387217866798) (lf 11342585993) (lf 11342585993)) (node (lf 12953526441) (lf 105564391243840) (lf 12953526441) (lf 12953526441)) (node (lf 1925315) (lf 1098955282677751820) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 882782497342357516) (lf 8658067521) (lf 8658067521))) (node (node (lf 1761431) (lf 117660831105108) (lf 1761431) (lf 1761431)) (node (lf 1613893) (lf 1135002771931168814) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 105014769352746) (lf 8255266891) (lf 8255266891)) (node (lf 3522863) (lf 891820483057057828) (lf 3522863) (lf 3522863))) (node (node (lf 1400995) (lf 8855256889685120040976) (lf 1400995) (lf 1400995)) (node (lf 13893165199) (lf 8855446067257749012544) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 1004418178778546244) (lf 16577880243) (lf 16577880243)) (node (lf 3244381) (lf 1062958370958917680) (lf 3244381) (lf 3244381))) (node (node (lf 91277957943850287122137102) (lf 864791188308672540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956933029675210) (lf 74773166325768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 1062977070374420584) (lf 8255135803) (lf 8255135803)) (node (lf 981874338628845584) (lf 8560181070686570725444) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 548869) (lf 13086916636) (lf 8560235114981610897478) (lf 548869)) (node (lf 11289920815357025861650) (lf 117653516156956) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057693) (lf 990866691188293640) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 828737101985349640) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 42333143965709) (lf 102265520750650) (lf 42333143965709) (lf 42333143965709)) (node (lf 68723839311931) (lf 138549740404820) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 111057050353700) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 7748515293456293724172) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569869) (lf 1117015865977405536) (lf 51131384569869) (lf 51131384569869)) (node (lf 13356277897) (lf 1080963973643862070) (lf 13356277897) (lf 13356277897)) (node (lf 13429788191944845590604) (lf 122608834625584) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3473729) (lf 1099005860212703268) (lf 3473729) (lf 3473729))) (node (node (lf 6715398561535624495238) (lf 79170474967056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020456222074355730) (lf 1080981565829988428) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549861) (lf 990900776048754758) (lf 16980549861) (lf 16980549861)) (node (lf 3244397) (lf 9002893911361545863218) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630618117) (lf 105564391891008) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508531) (lf 1135030259721961500) (lf 65424767508531) (lf 65424767508531)) (node (lf 778327) (lf 105012756086796) (lf 778327) (lf 778327)) (node (lf 9445872513900345000124) (lf 8117414143935113560072) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 11745222795) (lf 11745222795)) (node (lf 532543) (lf 819750795330633774) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 860280998456541222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 8707908114877520871436) (lf 3375389) (lf 3375389))) (node (node (lf 1564833) (lf 1134986279256293392) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 1080966172667117626) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 7231970447087142141994) (lf 3162443) (lf 3162443))) (node (node (lf 10994520702000933650442) (lf 8855401004873196158992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1761367) (lf 981902372551442516) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 1044946171204460618) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3219847) (lf 8560172056890246201400) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 138549740404771) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416639145) (lf 100066833104950) (lf 12416639145) (lf 12416639145)) (node (lf 942187) (lf 945832893937762316) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 8707908112678497615880) (lf 2056415) (lf 2056415))) (node (node (lf 9731956877) (lf 138549404860492) (lf 9731956877) (lf 9731956877)) (node (lf 1153027620231151800) (lf 9298023799943902789678) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712016101) (lf 945860936248999974) (lf 16712016101) (lf 16712016101)) (node (lf 3162407) (lf 945853783786012708) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 783705505100316688) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 1116998268757835840) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952557) (lf 882810542942093372) (lf 17248952557) (lf 17248952557)) (node (lf 3342675) (lf 882808885621522480) (lf 3342675) (lf 3342675))) (node (node (lf 12617859212) (lf 131952670539804) (lf 12617859212) (lf 12617859212)) (node (lf 189122443133012) (lf 9150593984532266614870) (lf 189122443133012) (lf 189122443133012)) (node (lf 136905641238713) (lf 1098993765584724050) (lf 136905641238713) (lf 136905641238713)) (node (lf 878297594512916496) (lf 8560172059089269456956) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 1138699) (lf 1008901980485607470) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 1116998271979421760) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 105014769303588) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 990868890009862156) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237129) (lf 131954482479188) (lf 1237129) (lf 1237129)) (node (lf 97926681115943859833552900) (lf 8855446057362144362542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 882798991828877354) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 1044942872669356068) (lf 3227955) (lf 3227955))) (node (node (lf 1315106069256880132) (lf 7600896307069098344464) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695889) (lf 9298239982621621616704) (lf 1695889) (lf 1695889)) (node (lf 9224480056519836713138) (lf 1044942878508122180) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408225) (lf 1062960569982206000) (lf 3408225) (lf 3408225))) (node (node (lf 1071961176664260774) (lf 864793387331960860) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 105012487651336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 1099008064269221996) (lf 16980598971) (lf 16980598971)) (node (lf 1080971122617221136) (lf 8117477227315245695044) (lf 1080971122617221136) (lf 1080971122617221136))))) (node (node (node (node (lf 286739) (lf 123156241842204) (lf 8117513259410799607882) (lf 286739)) (node (lf 1089973376620322978) (lf 136347495530524) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718491165) (lf 1062954524547579912) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067049149) (lf 945830694041813000) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 9731940491) (lf 1008908582051905594) (lf 9731940491) (lf 9731940491)) (node (lf 1423205656064114716) (lf 1135024765116842070) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047274535) (lf 122609640030244) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 9002893890470824935436) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 1135039058432458864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1908933) (lf 1135007169977679926) (lf 1908933) (lf 1908933)) (node (lf 16980517101) (lf 120959097602096) (lf 16980517101) (lf 16980517101)) (node (lf 3178821) (lf 846767993437683750) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707295297670) (lf 1134986279256686608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133055538421954) (lf 1117015860944044108) (lf 133055538421954) (lf 133055538421954)) (node (lf 8121147447) (lf 1044957722384859206) (lf 8121147447) (lf 8121147447)) (node (lf 3408241) (lf 9003056040948131495986) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4764803079) (lf 11275624524) (lf 4764803079) (lf 4764803079)) (node (lf 65424633159703) (lf 837765199477293102) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827031) (lf 1004403881369075724) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 8560172030501967134728) (lf 1056891) (lf 1056891))) (node (node (lf 13892968591) (lf 1135012670153392192) (lf 13892968591) (lf 13892968591)) (node (lf 1581247) (lf 837765193303277614) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 1004400584578973734) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 97859890708516) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 864783497096069136) (lf 1564827) (lf 1564827)) (node (lf 1053962173398212802) (lf 1080966172667183162) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 1062947375842844722) (lf 16040714415) (lf 16040714415)) (node (lf 3391821) (lf 8560172049193664806954) (lf 3391821) (lf 3391821))) (node (node (lf 11745452171) (lf 9298167898639304491024) (lf 11745452171) (lf 11745452171)) (node (lf 118211661586583) (lf 1080983764853276756) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393785) (lf 1062972121162809418) (lf 66528440393785) (lf 66528440393785)) (node (lf 3506557) (lf 8707755016679445807160) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1188959098322862084) (lf 864786796906020910) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 136901614297257) (lf 1135007172930797622) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 1004423672578670604) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 882782497342259212) (lf 2023615) (lf 2023615))) (node (node (lf 3422740499) (lf 981897981551394894) (lf 3422740499) (lf 3422740499)) (node (lf 565315) (lf 1080959575597350958) (lf 565315) (lf 565315)) (node (lf 16175145129) (lf 990883183862710310) (lf 16175145129) (lf 16175145129)) (node (lf 3195179) (lf 891813885987192868) (lf 3195179) (lf 3195179))) (node (node (lf 1843361) (lf 8855220860888101011472) (lf 1843361) (lf 1843361)) (node (lf 12249124504285601103884) (lf 9150512907644345892928) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679251) (lf 891820491177246788) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 945863679390810160) (lf 3277145) (lf 3277145))) (node (node (lf 129754989936780) (lf 864786790262095900) (lf 129754989936780) (lf 129754989936780)) (node (lf 104576584825608357357961242) (lf 9298276037806919712880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284664) (lf 1044957723861254236) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 878307490117713936) (lf 7748542341442337062972) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 9597722763) (lf 1116999921649516590) (lf 9597722763) (lf 9597722763)) (node (lf 67623924949035) (lf 119858042454092) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 97862910623780) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 9002812825677532119052) (lf 17249050865) (lf 17249050865))) (node (node (lf 1515657) (lf 1080981571400237142) (lf 1515657) (lf 1515657)) (node (lf 12027736550504854511682) (lf 9298239972726016966702) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 909832139498405930) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 1044943972181000228) (lf 3522871) (lf 3522871))) (node (node (lf 10846928735012479320070) (lf 9150422809263519252496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1843345) (lf 981897974504865868) (lf 1843345) (lf 1843345)) (node (lf 112434676557187077582389332) (lf 1062957271447494724) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3539297) (lf 1044956066809086000) (lf 3539297) (lf 3539297))) (node (node (lf 35737416622097) (lf 1116994970222805020) (lf 35737416622097) (lf 35737416622097)) (node (lf 68725987057755) (lf 882810539452432392) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 7231754255613330292744) (lf 16846250171) (lf 16846250171)) (node (lf 11275624476) (lf 8560235113882099269700) (lf 11275624476) (lf 11275624476))))) (node (node (node (node (lf 1597575) (lf 136352529055772) (lf 8707854105766852788298) (lf 1597575)) (node (lf 2007219) (lf 1117005965339246620) (lf 2007219) (lf 2007219)) (node (lf 15034196186) (lf 1099000913752653832) (lf 15034196186) (lf 15034196186)) (node (lf 141304224653501) (lf 9002812823478508863496) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1140973575) (lf 105564055633984) (lf 1140973575) (lf 1140973575)) (node (lf 1548475) (lf 1080987067146436704) (lf 1548475) (lf 1548475)) (node (lf 16577798375) (lf 127556167467044) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 7748542315054057996300) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 819734300642738192) (lf 270351) (lf 270351)) (node (lf 127556637982856) (lf 8043645209526441345082) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584211051) (lf 134153237332016) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 8560118003799113007142) (lf 3293509) (lf 3293509))) (node (node (lf 128105521160329) (lf 9298086833846011674640) (lf 128105521160329) (lf 128105521160329)) (node (lf 7852433491) (lf 963883575726997582) (lf 7852433491) (lf 7852433491)) (node (lf 16712130791) (lf 1098987173548294214) (lf 16712130791) (lf 16712130791)) (node (lf 3539313) (lf 7748479288848530505784) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9597689991) (lf 13087604820) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 95668786593838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 1004410478438940684) (lf 17248821469) (lf 17248821469)) (node (lf 115457138689183988937637950) (lf 8560199052099731406856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 26939175837705) (lf 13086916684) (lf 26939175837705) (lf 26939175837705)) (node (lf 1581121) (lf 9150422825756193669166) (lf 1581121) (lf 1581121)) (node (lf 1621361844068098148) (lf 1004406082137194534) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490079) (lf 108856349163556) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 963862688898400272) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 9298167921729048674362) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 1004410481391730744) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457359) (lf 1044932977064558640) (lf 3457359) (lf 3457359))) (node (node (lf 15771984011) (lf 95668786282524) (lf 15771984011) (lf 15771984011)) (node (lf 1108007568553951382) (lf 1135030259721961556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 1004423677276291154) (lf 66528306077753) (lf 66528306077753)) (node (lf 3408255) (lf 9002956965054864048184) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9731907719) (lf 927848737299611694) (lf 9731907719) (lf 9731907719)) (node (lf 16711688377) (lf 1116994973444538426) (lf 16711688377) (lf 16711688377)) (node (lf 1990887) (lf 1062954524816015372) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 1044912086343516172) (lf 2105473) (lf 2105473))) (node (node (lf 3691175955) (lf 1080977173353726030) (lf 3691175955) (lf 3691175955)) (node (lf 1614019) (lf 963865983540953134) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 1062954526560845862) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 1062950674377408548) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 7084369458605781860368) (lf 319523) (lf 319523)) (node (lf 13893198023) (lf 1116998268757901376) (lf 13893198023) (lf 13893198023)) (node (lf 16846332147) (lf 909834883244310596) (lf 16846332147) (lf 16846332147)) (node (lf 3473755) (lf 909835981346619440) (lf 3473755) (lf 3473755))) (node (node (lf 61026184060971) (lf 1008901980485435420) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510733439131) (lf 134155384815679) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 1098999263142862940) (lf 2056315) (lf 2056315)) (node (lf 927848735286345744) (lf 9003002003250161090620) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 11476787339) (lf 878307492667850806) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550600218) (lf 138549740404812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 103360468844580) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 8117396131735627300876) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959660571) (lf 1008926176385433690) (lf 3959660571) (lf 3959660571)) (node (lf 14430101703) (lf 837769591886659638) (lf 14430101703) (lf 14430101703)) (node (lf 9224444023324234301610) (lf 1098983323848310826) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 1062960569982205988) (lf 3391803) (lf 3391803))) (node (node (lf 100617059377319) (lf 864770298930003984) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 117653516222540) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 1099000917779185732) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3309923) (lf 1099005860212703280) (lf 3309923) (lf 3309923))) (node (node (lf 1369129474381430800) (lf 963875879145439260) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 68725718605901) (lf 891787499385962504) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889558125) (lf 8707493781512778776584) (lf 70926889558125) (lf 70926889558125)) (node (lf 102265520603164) (lf 8707854102468317904964) (lf 102265520603164) (lf 102265520603164)))))) (node (node (node (node (node (lf 90117) (lf 13086851100) (lf 8560199086184591867974) (lf 90117)) (node (lf 63225878437907) (lf 1135012667535654940) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555767837) (lf 945860934235734024) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 1044909887320260616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7453250302387237781643) (lf 1080963977066709046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227823600260169882) (lf 123156577386580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 108858027065380) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 7748479264659274694668) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14698111115) (lf 1135026965952036954) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 8855301946572114755638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930637) (lf 107764957872176) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375425) (lf 1044956066809085988) (lf 3375425) (lf 3375425))) (node (node (lf 100617059360903) (lf 9150449830861283524624) (lf 100617059360903) (lf 100617059360903)) (node (lf 102157552558725185994768402) (lf 138546787287116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028069) (lf 945864779774967878) (lf 139104933028069) (lf 139104933028069)) (node (lf 3309929) (lf 7305793456577180106802) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483101701) (lf 102265857007674) (lf 2483101701) (lf 2483101701)) (node (lf 1499191) (lf 138546787287068) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1004393985764278284) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 8707691939896383438856) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 9731956871) (lf 963877535526600768) (lf 9731956871) (lf 9731956871)) (node (lf 16980123837) (lf 1135043456814514296) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 134153237332004) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 9002956940865608237068) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 1008885487810871312) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 927843783054819386) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194343) (lf 891817741525762098) (lf 16175194343) (lf 16175194343)) (node (lf 3260743) (lf 6936777505910978658346) (lf 3260743) (lf 3260743))) (node (node (lf 1044936279962468488) (lf 1116971880478834704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7852499029) (lf 8855401038958056620110) (lf 7852499029) (lf 7852499029)) (node (lf 16577781975) (lf 990902975072010314) (lf 16577781975) (lf 16577781975)) (node (lf 3252619) (lf 7453367412465659838520) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 131952670957680) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023607) (lf 837769597523804214) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 909804096918732812) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 8560280116893024223240) (lf 2105535) (lf 2105535))) (node (node (lf 10035244966473436872716) (lf 131952334995532) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 96718788228421268288176160) (lf 8265006131814288850990) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136905372803301) (lf 909832139229970470) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 129749620228132) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 6715398548333900709904) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688525) (lf 981890277923455040) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194345) (lf 1062954527768805432) (lf 16175194345) (lf 16175194345)) (node (lf 3227987) (lf 1044936275599491120) (lf 3227987) (lf 3227987))) (node (node (lf 15906349227) (lf 113260972589084) (lf 15906349227) (lf 15906349227)) (node (lf 8120967255) (lf 8855419057754612645974) (lf 8120967255) (lf 8120967255)) (node (lf 136905775554793) (lf 1062964968028889170) (lf 136905775554793) (lf 136905775554793)) (node (lf 92369916657680) (lf 7305793462074738245692) (lf 92369916657680) (lf 92369916657680)))) (node (node (node (lf 1187977) (lf 981891932828155950) (lf 1187977) (lf 1187977)) (node (lf 136902151184553) (lf 981890283158061120) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925283) (lf 1099000914021089292) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 891789696731316236) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 119859854393428) (lf 12282159239) (lf 12282159239)) (node (lf 11953940565911115702338) (lf 8855401021365870575662) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8255266859) (lf 860285396771553322) (lf 8255266859) (lf 8255266859)) (node (lf 3244337) (lf 909834881834975268) (lf 3244337) (lf 3244337))) (node (node (lf 1466531) (lf 9297978747454954586128) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 9150593972437638709312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 990899682979577924) (lf 16846315731) (lf 16846315731)) (node (lf 3277149) (lf 1098987168514752560) (lf 3277149) (lf 3277149))) (node (node (lf 91277957943849737030778894) (lf 100060658843676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191345281055680184474) (lf 860278797419986952) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 1099005865245966440) (lf 16980599027) (lf 16980599027)) (node (lf 981891930814890000) (lf 8707755023276515573828) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 90119) (lf 117660831105052) (lf 8560280150977884684358) (lf 90119)) (node (lf 12550856883) (lf 119852807847964) (lf 12550856883) (lf 12550856883)) (node (lf 68725718556749) (lf 1004423672310235144) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067245789) (lf 882780298319101960) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9887580933094851559428) (lf 107214866579514) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723570860061) (lf 1008923975550238806) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 122609103093796) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 8117450174931155845132) (lf 3285391) (lf 3285391))) (node (node (lf 10478020867438799962124) (lf 1135030262339436640) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1908935) (lf 1116992771199696950) (lf 1908935) (lf 1908935)) (node (lf 16175177963) (lf 111063492804656) (lf 16175177963) (lf 16175177963)) (node (lf 3506497) (lf 1099008059235991588) (lf 3506497) (lf 3506497))) (node (node (lf 8486322024707362447522) (lf 1008885487811264528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1089990970954113218) (lf 1117010363385823308) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 1004423676470984774) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3260781) (lf 9002902918560800620594) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4630814725) (lf 105564391104576) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508519) (lf 1117024657037197340) (lf 65424767508519) (lf 65424767508519)) (node (lf 778319) (lf 860285394758287372) (lf 778319) (lf 778319)) (node (lf 9445872513899808129212) (lf 7453367386077380771848) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13892706443) (lf 1080969474624847936) (lf 13892706443) (lf 13892706443)) (node (lf 516155) (lf 8264961095818015064110) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 105014500917286) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 9003074034455920082956) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 783718703803252752) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 1135009369000869946) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 1044940128856637490) (lf 16040943791) (lf 16040943791)) (node (lf 3195211) (lf 8117414162626811232298) (lf 3195211) (lf 3195211))) (node (node (lf 10994736874783047434250) (lf 9150548910053085855760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839151175) (lf 1008923970718318676) (lf 5839151175) (lf 5839151175)) (node (lf 2039929) (lf 1044957722653294666) (lf 2039929) (lf 2039929)) (node (lf 3375485) (lf 8707746009480191049784) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 138549740724348) (lf 1122313) (lf 1122313)) (node (lf 1515703) (lf 1008906383364194358) (lf 1515703) (lf 1515703)) (node (lf 106994141370981130044981282) (lf 1004418175020449804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 9003056017858387312648) (lf 2056383) (lf 2056383))) (node (node (lf 9731940489) (lf 138551552344140) (lf 9731940489) (lf 9731940489)) (node (lf 9445602264933595545760) (lf 95663149383726) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638241449) (lf 945847187588923430) (lf 15638241449) (lf 15638241449)) (node (lf 3211559) (lf 1098976173398310948) (lf 3211559) (lf 3211559))) (node (node (lf 6510092321) (lf 783705505637187600) (lf 6510092321) (lf 6510092321)) (node (lf 59928551661581) (lf 1135012667535753280) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952553) (lf 882808887433527356) (lf 17248952553) (lf 17248952553)) (node (lf 3178841) (lf 1044938474622779440) (lf 3178841) (lf 3178841))) (node (node (lf 15839232170) (lf 136350717116444) (lf 15839232170) (lf 15839232170)) (node (lf 189124053827670) (lf 9150593986731289870426) (lf 189124053827670) (lf 189124053827670)) (node (lf 141303956185273) (lf 1099000918718709842) (lf 141303956185273) (lf 141303956185273)) (node (lf 819744752043212816) (lf 9002893916859104002108) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 2885787659) (lf 1008913530592428078) (lf 2885787659) (lf 2885787659)) (node (lf 33539064487979) (lf 1135012670488936512) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 93464864047140) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 1044912086343614476) (lf 8657969217) (lf 8657969217))) (node (node (lf 1515671) (lf 136352529055828) (lf 1515671) (lf 1515671)) (node (lf 15302435010) (lf 9150593962542034059310) (lf 15302435010) (lf 15302435010)) (node (lf 15906726091) (lf 1004410480452206634) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 1062957271447273508) (lf 3277107) (lf 3277107))) (node (node (lf 1315106069256880132) (lf 837748701165731856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16175079631) (lf 9298276011418640646208) (lf 16175079631) (lf 16175079631)) (node (lf 2007157) (lf 1044942872669577284) (lf 2007157) (lf 2007157)) (node (lf 3473761) (lf 1098989367538040880) (lf 3473761) (lf 3473761))) (node (node (lf 1071961176664260750) (lf 102259682131996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 74773166424072) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 1099008059235991647) (lf 16846315739) (lf 16846315739)) (node (lf 1116999919636250640) (lf 8560199085085080240196) (lf 1116999919636250640) (lf 1116999919636250640))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325852) (lf 8707809069770579001418) (lf 77978150488493595035746308)) (node (lf 1515699) (lf 138546787221532) (lf 1515699) (lf 1515699)) (node (lf 105181121531399715726983244) (lf 1062924286098661384) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224719085) (lf 990866690986606600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9664831626) (lf 1008913531397734458) (lf 9664831626) (lf 9664831626)) (node (lf 12953559227) (lf 1008926174573494362) (lf 12953559227) (lf 12953559227)) (node (lf 7986798663) (lf 120959097602084) (lf 7986798663) (lf 7986798663)) (node (lf 3211529) (lf 7453376395475658784780) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038606860) (lf 1135043458626453624) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613961) (lf 864793388137316410) (lf 1613961) (lf 1613961)) (node (lf 16980484325) (lf 122610311200816) (lf 16980484325) (lf 16980484325)) (node (lf 3195205) (lf 6936777503711955402790) (lf 3195205) (lf 3195205))) (node (node (lf 101716168335497) (lf 7896134284241535614992) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089990970954113218) (lf 1135030259721961548) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896951) (lf 1062958376529264710) (lf 7986896951) (lf 7986896951)) (node (lf 3457393) (lf 9003074055346641010738) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2617368583) (lf 11274911811) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407757334) (lf 864786797241565230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 860290892316508172) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 8707745983091911983112) (lf 1056863) (lf 1056863))) (node (node (lf 7600842263877932630150) (lf 1135014321366990912) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564859) (lf 837765193840148526) (lf 1564859) (lf 1564859)) (node (lf 1621357445551800420) (lf 860288695038050342) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359007) (lf 101158828245028) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 92368641032208) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 1116994970223018042) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 1098983324385181746) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457357) (lf 8560199070791429079082) (lf 3457357) (lf 3457357))) (node (node (lf 15772016811) (lf 9150666003643397701648) (lf 15772016811) (lf 15772016811)) (node (lf 135804116066455) (lf 1117012562409111636) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147497) (lf 1098989367538212938) (lf 8121147497) (lf 8121147497)) (node (lf 3539325) (lf 8117477220718175928376) (lf 3539325) (lf 3539325)))) (node (node (node (lf 145136138895364) (lf 878307492130979886) (lf 145136138895364) (lf 145136138895364)) (node (lf 16711622839) (lf 864793394311331898) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 1044940126306500620) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 891789696731217932) (lf 1958111) (lf 1958111))) (node (node (lf 3422773267) (lf 1008919577168183374) (lf 3422773267) (lf 3422773267)) (node (lf 581699) (lf 1116988373153185838) (lf 581699) (lf 581699)) (node (lf 16712016041) (lf 1004423674323501094) (lf 16712016041) (lf 16712016041)) (node (lf 3244331) (lf 909828284765110308) (lf 3244331) (lf 3244331))) (node (node (lf 12953329809) (lf 9150368766067990708240) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 981890277923520576) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 891820484734795844) (lf 7852679219) (lf 7852679219)) (node (lf 3293529) (lf 990899676335603760) (lf 3293529) (lf 3293529))) (node (node (lf 15839232140) (lf 95662612267036) (lf 15839232140) (lf 15839232140)) (node (lf 104576584825608357357895706) (lf 12818571300) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933496) (lf 1062970471157170268) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 89619861962768) (lf 8117513251714218213436) (lf 89619861962768) (lf 89619861962768)))) (node (node (node (lf 10403029131) (lf 1135002774548742190) (lf 10403029131) (lf 10403029131)) (node (lf 94902964506261946789871642) (lf 123156577386572) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258149) (lf 122607492284452) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 7231952416195958210572) (lf 17249050849) (lf 17249050849))) (node (node (lf 101165808402568) (lf 1117010368419266646) (lf 101165808402568) (lf 101165808402568)) (node (lf 12027664488512300269574) (lf 9298276001523035996206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 1004413778987139114) (lf 16846250187) (lf 16846250187)) (node (lf 3211577) (lf 1098987168514752548) (lf 3211577) (lf 3211577))) (node (node (lf 10847144912193109418018) (lf 9297996761853464100880) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1974417) (lf 1008919572671742028) (lf 1974417) (lf 1974417)) (node (lf 13724936103172250681444) (lf 1062972120760156228) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3162467) (lf 1062970465587003440) (lf 3162467) (lf 3162467))) (node (node (lf 62126769446959) (lf 105558217064476) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332555816989) (lf 882780300131205128) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 7453115184498247565320) (lf 16846119099) (lf 16846119099)) (node (lf 13087604764) (lf 8707809066472044118084) (lf 13087604764) (lf 13087604764))))) (node (node (node (node (lf 1335435) (lf 138549404860444) (lf 8707908148962381332554) (lf 1335435)) (node (lf 1548473) (lf 119852807913500) (lf 1548473) (lf 1548473)) (node (lf 138553499295962) (lf 105012755988492) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224522429) (lf 7231952413996934955016) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3154255887) (lf 107215269232704) (lf 3154255887) (lf 3154255887)) (node (lf 16980091067) (lf 1117015864165466208) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 127550328922148) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 8117477196528920117260) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 837748699420655632) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 8265006138411358617658) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 134148203995184) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 8117414160427787976742) (lf 3342661) (lf 3342661))) (node (node (lf 101166412513416) (lf 963849490866536464) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995625029) (lf 981897974504915022) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 1098987168514957382) (lf 16712130775) (lf 16712130775)) (node (lf 3178869) (lf 8117414170323392626744) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10134560903) (lf 117660831776854) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 1008901985317683246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304993) (lf 891817738975625228) (lf 15101304993) (lf 15101304993)) (node (lf 2105595) (lf 8707773004689676255240) (lf 2105595) (lf 2105595))) (node (node (lf 26940249612301) (lf 117660831105100) (lf 26940249612301) (lf 26940249612301)) (node (lf 35738222010417) (lf 9297996778346138517550) (lf 35738222010417) (lf 35738222010417)) (node (lf 136905372803303) (lf 882810541465698342) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 111055640854564) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 1008898685172187152) (lf 1826959) (lf 1826959)) (node (lf 51132458688581) (lf 9150666026733141884986) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242032) (lf 1004411580903374904) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3490127) (lf 1098976173398310960) (lf 3490127) (lf 3490127))) (node (node (lf 102816082649227) (lf 100066832859164) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108007568553853078) (lf 1117024657037197396) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131065) (lf 1044950575089516626) (lf 8121131065) (lf 8121131065)) (node (lf 3506559) (lf 8560280143281303289912) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11342520455) (lf 95668451049518) (lf 11342520455) (lf 11342520455)) (node (lf 1515689) (lf 1135009371954053178) (lf 1515689) (lf 1515689)) (node (lf 1892547) (lf 1062926485121916940) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 1062926485121433612) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 1117005970372755534) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 1008901980485746734) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 1062972118746890278) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 1098979471933243428) (lf 3408175) (lf 3408175))) (node (node (lf 352291) (lf 819734302119346192) (lf 352291) (lf 352291)) (node (lf 16040714443) (lf 1135012667535818816) (lf 16040714443) (lf 16040714443)) (node (lf 16443662547) (lf 1004413780731969604) (lf 16443662547) (lf 16443662547)) (node (lf 3490139) (lf 945864778902454320) (lf 3490139) (lf 3490139))) (node (node (lf 25841409253391) (lf 1080959575597105180) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139083) (lf 860264503768612872) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 1099000919389798492) (lf 8389615707) (lf 8389615707)) (node (lf 89619862028304) (lf 8707908141265799938108) (lf 89619862028304) (lf 89619862028304)))) (node (node (node (lf 13624270987) (lf 100066497495094) (lf 13624270987) (lf 13624270987)) (node (lf 7010609527555859234970) (lf 1080977171541786702) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564549) (lf 107764957872164) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 8560117989505461846028) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107144219) (lf 1080983768276009050) (lf 6107144219) (lf 6107144219)) (node (lf 15503843527) (lf 8043618185729653817398) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 1098971775352168490) (lf 1941613) (lf 1941613)) (node (lf 3473723) (lf 1098989367538040868) (lf 3473723) (lf 3473723))) (node (node (lf 96218610196615) (lf 7896071233846752313360) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618231379) (lf 119852807913548) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250566740) (lf 909835989198389318) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3342691) (lf 1099008059235991600) (lf 3342691) (lf 3342691))) (node (node (lf 1369155863667154990) (lf 981890277923356700) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 51133398229021) (lf 1004411577682149384) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727329366109) (lf 74770012209160) (lf 68727329366109) (lf 68727329366109)) (node (lf 107214866432028) (lf 9003002007648207601732) (lf 107214866432028) (lf 107214866432028)))))) (node (node (node (node (node (lf 155653) (lf 113260637044764) (lf 8707773038774536716358) (lf 155653)) (node (lf 11289920815357227327522) (lf 113254932774940) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725987057741) (lf 945830694914506760) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672121417788) (lf 7231889363602151653384) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1155085) (lf 864793393975787578) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 131952670539860) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 122608834625572) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 7305793435686459179020) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 1080987066810892384) (lf 14698373275) (lf 14698373275)) (node (lf 1630405) (lf 9298023804341949300790) (lf 1630405) (lf 1630405)) (node (lf 13429788193594314408036) (lf 122608700391472) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 1062970465587003428) (lf 3408193) (lf 3408193))) (node (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438002440724053245970) (lf 981902372551442508) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582645) (lf 1004418178912763974) (lf 16980582645) (lf 16980582645)) (node (lf 3342697) (lf 7748515314347014651954) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630585349) (lf 107214867333178) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796967) (lf 1008926169741606940) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 860280996711710732) (lf 794719) (lf 794719)) (node (lf 9445872513900345131228) (lf 9002839845076273135624) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745239183) (lf 981891934036115520) (lf 11745239183) (lf 11745239183)) (node (lf 2072765) (lf 6863008546213539004462) (lf 2072765) (lf 2072765)) (node (lf 16577781927) (lf 134148203995172) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 8560280119092047478796) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 1080943082922541072) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 102260219150394) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 1004411580500721714) (lf 16175194319) (lf 16175194319)) (node (lf 3293511) (lf 9002812842170206535722) (lf 3293511) (lf 3293511))) (node (node (lf 127555698237576) (lf 1134986279256752144) (lf 127555698237576) (lf 127555698237576)) (node (lf 7852433477) (lf 9298122896727891165262) (lf 7852433477) (lf 7852433477)) (node (lf 16577781943) (lf 1004423676739420234) (lf 16577781943) (lf 16577781943)) (node (lf 3449251) (lf 7748515317645549535288) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 131954482937968) (lf 13355901063) (lf 13355901063)) (node (lf 171531867463734) (lf 864791195288076342) (lf 171531867463734) (lf 171531867463734)) (node (lf 876647) (lf 1004413776973873164) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 8707854069482969071624) (lf 2056439) (lf 2056439))) (node (node (lf 10035244966473436872712) (lf 131954482479180) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 96718788228421268019740704) (lf 8855301942174068244526) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175145189) (lf 909818390569893926) (lf 16175145189) (lf 16175145189)) (node (lf 3309861) (lf 134148203610148) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 6862972500923845558288) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710733) (lf 1008911876090331200) (lf 59928551710733) (lf 59928551710733)) (node (lf 141303419347177) (lf 1098983324787834936) (lf 141303419347177) (lf 141303419347177)) (node (lf 3277139) (lf 1062950674377408560) (lf 3277139) (lf 3277139))) (node (node (lf 15906201741) (lf 11274977308) (lf 15906201741) (lf 15906201741)) (node (lf 8120967253) (lf 9150566962934502342742) (lf 8120967253) (lf 8120967253)) (node (lf 136905775456441) (lf 1062972121699680338) (lf 136905775456441) (lf 136905775456441)) (node (lf 107213659176976) (lf 7748515319844572790844) (lf 107213659176976) (lf 107213659176976)))) (node (node (node (lf 11342585993) (lf 1008901980485435427) (lf 11342585993) (lf 11342585993)) (node (lf 16711688377) (lf 1008911880922333248) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 105014500835364) (lf 1990851) (lf 1990851)) (node (lf 8658034785) (lf 909804095509233676) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 123158389325908) (lf 14429642887) (lf 14429642887)) (node (lf 11953940561512599404548) (lf 9298122879135705120814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 846770194809847850) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 945863679390810148) (lf 3162419) (lf 3162419))) (node (node (lf 160531180961796) (lf 7084387473004291375120) (lf 160531180961796) (lf 160531180961796)) (node (lf 1843407) (lf 9298167925027583557696) (lf 1843407) (lf 1843407)) (node (lf 16846315699) (lf 990899676537126980) (lf 16846315699) (lf 16846315699)) (node (lf 3318163) (lf 990902974870536240) (lf 3318163) (lf 3318163))) (node (node (lf 131403384971431) (lf 100061195714588) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675162) (lf 1004393985495842824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 1099005860212703327) (lf 16980599019) (lf 16980599019)) (node (lf 1008895936393117712) (lf 9002902928456405270596) (lf 1008895936393117712) (lf 1008895936393117712))))) (node (node (node (node (lf 155655) (lf 119857706909724) (lf 9003056051943247773766) (lf 155655)) (node (lf 16308953267) (lf 123151745384476) (lf 16308953267) (lf 16308953267)) (node (lf 51132995575837) (lf 1044940126038065160) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245757) (lf 891787497708060680) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9887797105876965343236) (lf 107214866645050) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 68723839311901) (lf 1080981569588297814) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 115461539381284) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 8560172032700990390284) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875817996) (lf 1135030264486920288) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630345) (lf 1008906378532257846) (lf 1630345) (lf 1630345)) (node (lf 16980484331) (lf 122609103093808) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 801731996492890150) (lf 3522881) (lf 3522881))) (node (node (lf 8486285992611741450374) (lf 1080943082922934288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119861130453186) (lf 1008926169741606988) (lf 119861130453186) (lf 119861130453186)) (node (lf 2023543) (lf 1044943978019749958) (lf 2023543) (lf 2023543)) (node (lf 3285391) (lf 9002920932959310135346) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 107215269986368) (lf 1105927) (lf 1105927)) (node (lf 30239992635415) (lf 1135043453861691420) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 860288693293219852) (lf 1843423) (lf 1843423)) (node (lf 9335178535360133824700) (lf 7748515291257270468616) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745222791) (lf 1080971125838446656) (lf 11745222791) (lf 11745222791)) (node (lf 516151) (lf 8855256906177794457646) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 122606686961702) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 882798990016725028) (lf 3473693) (lf 3473693))) (node (node (lf 1269911) (lf 819747500822282256) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 7896134307331279798330) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 1044957721042681906) (lf 16040911055) (lf 16040911055)) (node (lf 3244363) (lf 9002857878166480322602) (lf 3244363) (lf 3244363))) (node (node (lf 10994736881380117200906) (lf 8855446040869469945872) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7986667591) (lf 1117010363385823316) (lf 7986667591) (lf 7986667591)) (node (lf 66528440393833) (lf 1062960575552520266) (lf 66528440393833) (lf 66528440393833)) (node (lf 3391869) (lf 9002893914660080746552) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1188959098322862084) (lf 138549740404803) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16711622839) (lf 1080963977402253366) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 990896930777956364) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 76969035464716) (lf 2023663) (lf 2023663))) (node (node (lf 10805715085) (lf 113262784577614) (lf 10805715085) (lf 10805715085)) (node (lf 1153027620231151776) (lf 963865983540887598) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712081641) (lf 1004418176765280294) (lf 16712081641) (lf 16712081641)) (node (lf 3227943) (lf 846777889042399268) (lf 3227943) (lf 3227943))) (node (node (lf 1319057) (lf 7895990169053459496976) (lf 1319057) (lf 1319057)) (node (lf 59929625468941) (lf 927847081992372288) (lf 59929625468941) (lf 59929625468941)) (node (lf 1153054011731837160) (lf 891817742196850748) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3211609) (lf 1098981670956531760) (lf 3211609) (lf 3211609))) (node (node (lf 15839084684) (lf 138549740404764) (lf 15839084684) (lf 15839084684)) (node (lf 1794139) (lf 9150666044325327929434) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 1044956072647655516) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 837759150552727568) (lf 7453376421863937851452) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 5033271307) (lf 1080959579020197934) (lf 5033271307) (lf 5033271307)) (node (lf 67624059232299) (lf 113260972589132) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315726437) (lf 12818186276) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 1062926485121531916) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319049) (lf 981902379597906006) (lf 1319049) (lf 1319049)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 891817740988891178) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 1098986069003108388) (lf 3309875) (lf 3309875))) (node (node (lf 1315106069256880132) (lf 8264979093723850162192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16174932113) (lf 113255335444556) (lf 16174932113) (lf 16174932113)) (node (lf 66528306159701) (lf 1044957722250641476) (lf 66528306159701) (lf 66528306159701)) (node (lf 3490145) (lf 1044950569250865200) (lf 3490145) (lf 3490145))) (node (node (lf 1071961176664227982) (lf 102260219002908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555817045) (lf 860285394489851912) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 630578717843881992) (lf 16846315707) (lf 16846315707)) (node (lf 1134996725959720976) (lf 8707773037675025088580) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 1138823) (lf 131952334995484) (lf 9002956974950468698186) (lf 1138823)) (node (lf 16443187379) (lf 963883575726948380) (lf 16443187379) (lf 16443187379)) (node (lf 139103322218715) (lf 1098983321566609416) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 1062924286098276360) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1171471) (lf 1080966176089964602) (lf 1171471) (lf 1171471)) (node (lf 12953559227) (lf 1080983768611553370) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 120952655151140) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 8560181039900245147660) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020239958028) (lf 92368640638992) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15637979273) (lf 7600923351756606799930) (lf 15637979273) (lf 15637979273)) (node (lf 1135039063399416036) (lf 127556167467056) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227973) (lf 9002812839971183280166) (lf 3227973) (lf 3227973))) (node (node (lf 128105521160359) (lf 8043708236831480463376) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241820755) (lf 1117024657037197388) (lf 6241820755) (lf 6241820755)) (node (lf 7986667575) (lf 1062958370959122502) (lf 7986667575) (lf 7986667575)) (node (lf 3482023) (lf 7231970454783723536440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 13087604812) (lf 2617434119) (lf 2617434119)) (node (lf 135801968418983) (lf 95668786528302) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 882810539720867852) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 9002893888271801679880) (lf 1007727) (lf 1007727))) (node (node (lf 1187857) (lf 113262784528460) (lf 1187857) (lf 1187857)) (node (lf 1564855) (lf 8264979110216524578862) (lf 1564855) (lf 1564855)) (node (lf 1621361843598311524) (lf 1004403883113906214) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408159) (lf 103358119936036) (lf 3408159) (lf 3408159))) (node (node (lf 1564823) (lf 927833891879370768) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 1135009369000935482) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 882810542673657912) (lf 1974385) (lf 1974385)) (node (lf 3359055) (lf 9002920928561263624234) (lf 3359055) (lf 3359055))) (node (node (lf 12550758539) (lf 9298239956233342550032) (lf 12550758539) (lf 12550758539)) (node (lf 1108007568553951430) (lf 1135026961187029076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926621122665) (lf 1099000918181838922) (lf 70926621122665) (lf 70926621122665)) (node (lf 3359103) (lf 8707773031077955321912) (lf 3359103) (lf 3359103)))) (node (node (node (lf 145136608681990) (lf 95668450983982) (lf 145136608681990) (lf 145136608681990)) (node (lf 12953526441) (lf 102265856294970) (lf 12953526441) (lf 12953526441)) (node (lf 1876131) (lf 1044912086343999500) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 909804095509135372) (lf 1958079) (lf 1958079))) (node (node (lf 5570453523) (lf 1008919579315667022) (lf 5570453523) (lf 5570453523)) (node (lf 614467) (lf 1135002771931103278) (lf 614467) (lf 614467)) (node (lf 9150666052579048063144) (lf 1044940128051331110) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309867) (lf 990893079265738788) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 9297942718657935556624) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339945998) (lf 1008911876090396736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 1004411581708681284) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 1062957271447273520) (lf 3359067) (lf 3359067))) (node (node (lf 1433647) (lf 95663149137948) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 107764958093380) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186360) (lf 1062970465587028060) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 107212048007184) (lf 9002956967253887303740) (lf 107212048007184) (lf 107212048007184)))) (node (node (node (lf 11476770955) (lf 837769597188259894) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550665770) (lf 131952670539852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 105015708942372) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 7453313345080875483148) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269787) (lf 1135024766928781398) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 7084387493895012302902) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 1004423674591936554) (lf 16846250155) (lf 16846250155)) (node (lf 3277113) (lf 990902974870536228) (lf 3277113) (lf 3277113))) (node (node (lf 10847144907794593103878) (lf 864770298393133072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16175079569) (lf 1080977167783411788) (lf 16175079569) (lf 16175079569)) (node (lf 13724936103172250681428) (lf 1098986074036666436) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3195235) (lf 1098999263142838320) (lf 3195235) (lf 3195235))) (node (node (lf 62125695688721) (lf 927847081589604380) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398294605) (lf 1004410478170505224) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072701) (lf 8117197971152999383048) (lf 2072701) (lf 2072701)) (node (lf 95668450738204) (lf 9002956971651933814852) (lf 95668450738204) (lf 95668450738204))))) (node (node (node (node (lf 1597579) (lf 138551552344092) (lf 9003002015344788996178) (lf 1597579)) (node (lf 2007225) (lf 123151745450012) (lf 2007225) (lf 2007225)) (node (lf 138553499295962) (lf 76972189581324) (lf 138553499295962) (lf 138553499295962)) (node (lf 139104664527069) (lf 7453313342881852227592) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301739535) (lf 927847087293972544) (lf 5301739535) (lf 5301739535)) (node (lf 16980091067) (lf 1135030262674980960) (lf 16980091067) (lf 16980091067)) (node (lf 15638257831) (lf 127558314950692) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 8560199054298754662412) (lf 3293453) (lf 3293453))) (node (node (lf 221199) (lf 864770297587531792) (lf 221199) (lf 221199)) (node (lf 50033081294923) (lf 8855301948771138011194) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 8560172046994641551398) (lf 3162439) (lf 3162439))) (node (node (lf 127555698237606) (lf 981863889644453904) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327672045651) (lf 1117005965339295822) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 1099000917913403462) (lf 16712130743) (lf 16712130743)) (node (lf 3277173) (lf 8560136028093227171896) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208302727) (lf 119858043052122) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 1080959579355742254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 891789698409218060) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 8117513223126915891208) (lf 2105591) (lf 2105591))) (node (node (lf 26940249612297) (lf 119859854393420) (lf 26940249612297) (lf 26940249612297)) (node (lf 35737953509409) (lf 864786791067549742) (lf 35737953509409) (lf 35737953509409)) (node (lf 16175145191) (lf 1004410480183771174) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 115454224236580) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 1080956279210246160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710789) (lf 9298276008120105762874) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323209264) (lf 945857083193573432) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539279) (lf 882806686598234160) (lf 3539279) (lf 3539279))) (node (node (lf 129205167055019) (lf 102265856147484) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798001593970114710) (lf 1135039055815114836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034793) (lf 1044950569250971730) (lf 8658034793) (lf 8658034793)) (node (lf 3539327) (lf 8707854095871248138296) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122439) (lf 107214061338670) (lf 1122439) (lf 1122439)) (node (lf 16711622825) (lf 105564391178304) (lf 16711622825) (lf 16711622825)) (node (lf 1892515) (lf 1062972117002059788) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 1098955282677268492) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237127) (lf 1135020366734786638) (lf 1237127) (lf 1237127)) (node (lf 1663171) (lf 1080959575597416494) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 1098983323579875366) (lf 7449960523) (lf 7449960523)) (node (lf 3457327) (lf 882808885621522468) (lf 3457327) (lf 3457327))) (node (node (lf 417827) (lf 819734302656217104) (lf 417827) (lf 417827)) (node (lf 13893197967) (lf 8855401031261475225664) (lf 13893197967) (lf 13893197967)) (node (lf 16443662515) (lf 945863686705791044) (lf 16443662515) (lf 16443662515)) (node (lf 3539291) (lf 990900775847247920) (lf 3539291) (lf 3539291))) (node (node (lf 61026049810471) (lf 1116988373152940060) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733373595) (lf 630578720997998600) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 1062977068226936936) (lf 8389615675) (lf 8389615675)) (node (lf 107212048072720) (lf 9003056046445689634876) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 11476885643) (lf 107214598144054) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029098) (lf 1117005968560816206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564517) (lf 107758515421220) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 8707691942095406694412) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959644179) (lf 1080983770423492698) (lf 3959644179) (lf 3959644179)) (node (lf 13893165191) (lf 864791189114060854) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930667) (lf 105015306240048) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 990907372917112868) (lf 3506491) (lf 3506491))) (node (node (lf 127005338443943) (lf 8043645186436697161744) (lf 127005338443943) (lf 127005338443943)) (node (lf 63228026216531) (lf 123151745450060) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 909835982755938374) (lf 139104933028083) (lf 139104933028083)) (node (lf 3178857) (lf 9002839868166017318962) (lf 3178857) (lf 3178857))) (node (node (lf 1369155862660497424) (lf 1008911876090232860) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 68725718605853) (lf 909832137216704520) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 828737101985251336) (lf 68727329366077) (lf 68727329366077)) (node (lf 105564055535644) (lf 8707908145663846449220) (lf 105564055535644) (lf 105564055535644)))))) (node (node (node (node (node (lf 286725) (lf 113262784528412) (lf 8117513257211776352326) (lf 286725)) (node (lf 11289920813158002606098) (lf 5637767196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555702301) (lf 990896930509520904) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792886373586534460) (lf 9002776794681489833992) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15944059559941) (lf 878307492936286266) (lf 15944059559941) (lf 15944059559941)) (node (lf 35738222026781) (lf 136350717116500) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 111063492804644) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 7453367388276404027404) (lf 3187075) (lf 3187075))) (node (node (lf 119859250946186) (lf 1080987068958376032) (lf 119859250946186) (lf 119859250946186)) (node (lf 15637995717) (lf 100061195894838) (lf 15637995717) (lf 15637995717)) (node (lf 13429734148749317144652) (lf 108864469516336) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3440961) (lf 1098999263142838308) (lf 3440961) (lf 3440961))) (node (node (lf 127005875298439) (lf 927820693310636048) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438020455122562727954) (lf 1008923970718318668) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114405) (lf 990900782491205702) (lf 16712114405) (lf 16712114405)) (node (lf 3178861) (lf 8560172053591711318066) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483134469) (lf 105564391079971) (lf 2483134469) (lf 2483134469)) (node (lf 31339772796951) (lf 1135026961187029020) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 765688908842614796) (lf 778331) (lf 778331)) (node (lf 9445872513900345131196) (lf 7231970428395444469768) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13892722831) (lf 1008911880586788928) (lf 13892722831) (lf 13892722831)) (node (lf 1564735) (lf 7084369475098456277038) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 134155384815652) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 8707854071681992327180) (lf 3522833) (lf 3522833))) (node (node (lf 1319055) (lf 1116971880478375952) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 1008908577555447866) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 945860937054306354) (lf 16175194287) (lf 16175194287)) (node (lf 3342663) (lf 8117396148228301717546) (lf 3342663) (lf 3342663))) (node (node (lf 1400875) (lf 8265105194513416765456) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 8265123242996786741326) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 1044946177043005514) (lf 16577650871) (lf 16577650871)) (node (lf 3187075) (lf 8117450199120411656248) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 136350717468792) (lf 13356032135) (lf 13356032135)) (node (lf 171531867521081) (lf 100066833039414) (lf 171531867521081) (lf 171531867521081)) (node (lf 942183) (lf 945860934504169484) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 9003001974662858768392) (lf 2056431) (lf 2056431))) (node (node (lf 10035244966473436856328) (lf 136352529055820) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 869299194305118368) (lf 9150449847353957941294) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789388457) (lf 1004413778718703654) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326245) (lf 891810587452260388) (lf 3326245) (lf 3326245))) (node (node (lf 4362346513) (lf 7084333429808762830864) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468997) (lf 1080969471202000960) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175177961) (lf 1099000916973879352) (lf 16175177961) (lf 16175177961)) (node (lf 3293523) (lf 1098979471933243440) (lf 3293523) (lf 3293523))) (node (node (lf 15906349197) (lf 123156577386524) (lf 15906349197) (lf 15906349197)) (node (lf 1549304248956272724) (lf 9298140915524447191126) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141303956283625) (lf 1098993770618060882) (lf 141303956283625) (lf 141303956283625)) (node (lf 783715955024183312) (lf 8117450201319434911804) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1384585) (lf 1008901984982138926) (lf 1384585) (lf 1384585)) (node (lf 16711622825) (lf 1080969474960392256) (lf 16711622825) (lf 16711622825)) (node (lf 1990819) (lf 122606686879780) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 945832893065068556) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429905047) (lf 131952334995540) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565910645915652) (lf 8265123225404600696878) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 882810541734133802) (lf 16040960235) (lf 16040960235)) (node (lf 3195187) (lf 990899676335603748) (lf 3195187) (lf 3195187))) (node (node (lf 160535408844834) (lf 837748700628860944) (lf 160535408844834) (lf 160535408844834)) (node (lf 1974479) (lf 9150666030031676768320) (lf 1974479) (lf 1974479)) (node (lf 16309182643) (lf 1004423676336767044) (lf 16309182643) (lf 16309182643)) (node (lf 3375457) (lf 1044946171204288560) (lf 3375457) (lf 3375457))) (node (node (lf 855780147877691534) (lf 1080963973643681820) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029609626) (lf 860280996443275272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 1099005867393450088) (lf 16980599003) (lf 16980599003)) (node (lf 1080953530431176720) (lf 7748542345840383574084) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 155659) (lf 119859854393372) (lf 9003074066341757288518) (lf 155659)) (node (lf 16308986035) (lf 131948912148508) (lf 16308986035) (lf 16308986035)) (node (lf 68725718556701) (lf 1044909887320743944) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 909801896485978120) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9887797112474035109892) (lf 963877535123947578) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1423205656265465914) (lf 1117010366607327318) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7047274567) (lf 115455096930340) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 8707745985290935238668) (lf 3326211) (lf 3326211))) (node (node (lf 10478164998020239958042) (lf 1117024659922944112) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15637995657) (lf 1080963973643927606) (lf 15637995657) (lf 15637995657)) (node (lf 16175177957) (lf 115461539381296) (lf 16175177957) (lf 16175177957)) (node (lf 3547567) (lf 828753594659766310) (lf 3547567) (lf 3547567))) (node (node (lf 8486322021408760414342) (lf 1116971880478769168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133055269986498) (lf 1135026961187029068) (lf 133055269986498) (lf 133055269986498)) (node (lf 8121147479) (lf 1044943972181205062) (lf 8121147479) (lf 8121147479)) (node (lf 3375473) (lf 9002956961756329164850) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2617319431) (lf 11274911779) (lf 2617319431) (lf 2617319431)) (node (lf 65424633258023) (lf 819750800967778350) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 828739303625916428) (lf 1827035) (lf 1827035)) (node (lf 9445872510601273245884) (lf 8117450172732132589576) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 13892706439) (lf 1116999922857476160) (lf 13892706439) (lf 13892706439)) (node (lf 516143) (lf 7084387489496965791790) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 860285396503117862) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 1098971775351734308) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 837761899331797008) (lf 1269903) (lf 1269903)) (node (lf 129207314768011) (lf 9150512904345811009594) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 1062954527366152242) (lf 16040911023) (lf 16040911023)) (node (lf 3342667) (lf 7305793452179133595690) (lf 3342667) (lf 3342667))) (node (node (lf 12550791339) (lf 9150593946049359642640) (lf 12550791339) (lf 12550791339)) (node (lf 135804116164807) (lf 1008926169741606996) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147509) (lf 1062960569982378058) (lf 8121147509) (lf 8121147509)) (node (lf 3416479) (lf 8560181064089500958776) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188959098322862084) (lf 837765199141748782) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416639145) (lf 1116992774421282870) (lf 12416639145) (lf 12416639145)) (node (lf 1925349) (lf 990868890211549196) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 828739301008506892) (lf 2023647) (lf 2023647))) (node (node (lf 720655664502898824) (lf 963883583041880142) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1153027620231119008) (lf 1008901980485681198) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803241) (lf 990896932522786854) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 882806686598234148) (lf 3162411) (lf 3162411))) (node (node (lf 1581217) (lf 8264925050528321617936) (lf 1581217) (lf 1581217)) (node (lf 12249124504285601153036) (lf 8265069192104676802624) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1990771) (lf 909830485197799484) (lf 1990771) (lf 1990771)) (node (lf 3227993) (lf 909834881834975280) (lf 3227993) (lf 3227993))) (node (node (lf 129754989936780) (lf 837765192095219740) (lf 129754989936780) (lf 129754989936780)) (node (lf 51133398278219) (lf 9150666047623862812768) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 1044956066809110620) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 864780748316999696) (lf 8117459208518689669180) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 5033517067) (lf 1080971124630487086) (lf 5033517067) (lf 5033517067)) (node (lf 32439015923739) (lf 11274977356) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 105015306240036) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 1098955282677366796) (lf 17249050873) (lf 17249050873))) (node (node (lf 1515681) (lf 1008923977362178134) (lf 1515681) (lf 1515681)) (node (lf 47834057990151) (lf 9150666020136072118318) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 1004411579963850794) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 909835981346619428) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 8855274904083629555728) (lf 1368103) (lf 1368103)) (node (lf 1974497) (lf 963883575726948428) (lf 1974497) (lf 1974497)) (node (lf 68727597867093) (lf 1062957277017636932) (lf 68727597867093) (lf 68727597867093)) (node (lf 3514795) (lf 1062964968028782640) (lf 3514795) (lf 3514795))) (node (node (lf 8781505959233624260750) (lf 1008908577555300380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817037) (lf 801715506838388744) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 6789032397843495747592) (lf 16846250203) (lf 16846250203)) (node (lf 1135014318145765392) (lf 8117513256112264724548) (lf 1135014318145765392) (lf 1135014318145765392))))) (node (node (node (node (lf 1335431) (lf 131954482479132) (lf 8560280153176907939914) (lf 1335431)) (node (lf 1548467) (lf 981897974504865820) (lf 1548467) (lf 1548467)) (node (lf 138553499295962) (lf 1098953083654496264) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224653533) (lf 1098953083654111240) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1140973579) (lf 1135014320964337722) (lf 1140973579) (lf 1140973579)) (node (lf 139101174472891) (lf 1117012565630582874) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040927463) (lf 122610311200804) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 8707754992490189996044) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 783705503086903312) (lf 270363) (lf 270363)) (node (lf 1908873) (lf 864793388674187322) (lf 1908873) (lf 1908873)) (node (lf 1957999) (lf 129755190755376) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 8117396146029278461990) (lf 3260741) (lf 3260741))) (node (node (lf 128104447402121) (lf 8265069165716397735952) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704933445) (lf 1135039055815114828) (lf 5704933445) (lf 5704933445)) (node (lf 16712130803) (lf 1062972120894373958) (lf 16712130803) (lf 16712130803)) (node (lf 3506545) (lf 7453331383668640809016) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4765048839) (lf 11275624532) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 927837192024866862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 882782499154460684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 8560181037701221892104) (lf 1007711) (lf 1007711))) (node (node (lf 26939175854089) (lf 5637767203) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564847) (lf 8855274920576303972398) (lf 1564847) (lf 1564847)) (node (lf 1621361844068098150) (lf 860290894061338662) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473695) (lf 107756703318052) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 92368641097744) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 9150566947541339553850) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695729) (lf 882806688410271800) (lf 62129722695729) (lf 62129722695729)) (node (lf 3408207) (lf 846774590507466800) (lf 3408207) (lf 3408207))) (node (node (lf 15772115115) (lf 9298275985030361579536) (lf 15772115115) (lf 15772115115)) (node (lf 999917328870719638) (lf 1117015860944044116) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131113) (lf 990907373118521426) (lf 8121131113) (lf 8121131113)) (node (lf 3383707) (lf 8117513249515194957880) (lf 3383707) (lf 3383707)))) (node (node (node (lf 145136608681988) (lf 107214061273134) (lf 145136608681988) (lf 145136608681988)) (node (lf 1581241) (lf 1080966176425508922) (lf 1581241) (lf 1581241)) (node (lf 1925351) (lf 1044957718492545036) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 945832893064970252) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237015) (lf 1080977171206242382) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 8265069182209072152622) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1044957720237375526) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 1044936275599491108) (lf 3326251) (lf 3326251))) (node (node (lf 303139) (lf 6863008529720864587792) (lf 303139) (lf 303139)) (node (lf 12322920488879339913230) (lf 1080969471202066496) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 909834889686761540) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 1098986069003108400) (lf 3391835) (lf 3391835))) (node (node (lf 26941189349415) (lf 963865983540641820) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139091) (lf 108864469721158) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410180968632) (lf 1062972122370768988) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 927831143100301328) (lf 8560280145480326545468) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 13624254603) (lf 864791194952532022) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550665754) (lf 136350717116492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 105015977410596) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 7748461250260765179916) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378259) (lf 1008926174237950042) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504384708614) (lf 837769591349788726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 1062954526829281322) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 1044946171204288548) (lf 3359035) (lf 3359035))) (node (node (lf 10847144912192639614982) (lf 7600923328666862616592) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131956429406352) (lf 1135020364117164108) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724918087124272316500) (lf 1098986069003329604) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3228003) (lf 1062977062656868400) (lf 3228003) (lf 3228003))) (node (node (lf 62126769446929) (lf 105558753935388) (lf 62126769446929) (lf 62126769446929)) (node (lf 51133398294557) (lf 891817738707189768) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 8559919828922833928200) (lf 68727732084845) (lf 68727732084845)) (node (lf 100066497314844) (lf 8560280149878373056580) (lf 100066497314844) (lf 100066497314844))))) (node (node (node (node (lf 106663500660870) (lf 95668787241006) (lf 8707908158857985982556) (lf 106663500660870)) (node (lf 2007229) (lf 131948912214044) (lf 2007229) (lf 2007229)) (node (lf 16913244378) (lf 122604942032908) (lf 16913244378) (lf 16913244378)) (node (lf 139104664527037) (lf 8117396129536604045320) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5301985295) (lf 927848738507571264) (lf 5301985295) (lf 5301985295)) (node (lf 1581245) (lf 1117024660258488432) (lf 1581245) (lf 1581245)) (node (lf 16040911047) (lf 129755190755364) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 8707773006888699510796) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 79169937702928) (lf 778267) (lf 778267)) (node (lf 58829174317131) (lf 9150449853951027707962) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449731119) (lf 882803389875388466) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 8560199068592405823526) (lf 3211591) (lf 3211591))) (node (node (lf 127554691580040) (lf 1008885487811330064) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327135158341) (lf 1135020364117213262) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 945866978798223434) (lf 16577880279) (lf 16577880279)) (node (lf 3309941) (lf 9002857885863061717048) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355786375) (lf 123156577935456) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 1116988376374771758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1004411577950584844) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 8560235080896750436360) (lf 2105583) (lf 2105583))) (node (node (lf 10035172900632860393480) (lf 123156241842252) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 70922862534705) (lf 864786791604420654) (lf 70922862534705) (lf 70922862534705)) (node (lf 16712016103) (lf 891817740720455718) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 120952453464100) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 1116985076229275664) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 105558754033728) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107241) (lf 990896933730746424) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162451) (lf 891813885987192880) (lf 3162451) (lf 3162451))) (node (node (lf 8633913991695749628042) (lf 105564391079964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510272597) (lf 1135043453861691476) (lf 6510272597) (lf 6510272597)) (node (lf 8658034745) (lf 1044957723190165586) (lf 8658034745) (lf 8658034745)) (node (lf 89619861569552) (lf 8707908139066776682552) (lf 89619861569552) (lf 89619861569552)))) (node (node (node (lf 11342520455) (lf 963877534318641198) (lf 11342520455) (lf 11342520455)) (node (lf 2039993) (lf 927847087629516864) (lf 2039993) (lf 2039993)) (node (lf 1990891) (lf 1098983321835044876) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 828739301008605196) (lf 8658067553) (lf 8658067553))) (node (node (lf 1499287) (lf 1135020368882270286) (lf 1499287) (lf 1499287)) (node (lf 1728707) (lf 1116988373153251374) (lf 1728707) (lf 1728707)) (node (lf 7449960491) (lf 1099000915765919782) (lf 7449960491) (lf 7449960491)) (node (lf 3506479) (lf 990895278289027108) (lf 3506479) (lf 3506479))) (node (node (lf 1368227) (lf 7896026197850478526480) (lf 1368227) (lf 1368227)) (node (lf 16040714439) (lf 9150566950839874437184) (lf 16040714439) (lf 16040714439)) (node (lf 16577880275) (lf 945863680263340100) (lf 16577880275) (lf 16577880275)) (node (lf 3178845) (lf 1044943972181000240) (lf 3178845) (lf 3178845))) (node (node (lf 91277957943850287122169870) (lf 1135002771930857500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410684874907) (lf 105012487553032) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 1062977062656868447) (lf 8255332411) (lf 8255332411)) (node (lf 963877532305375248) (lf 7453376426261984362564) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 13624369291) (lf 1008906383028650038) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150620029082) (lf 1135020367070330958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 122608700391460) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 9002839847275296391180) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107389979) (lf 1117012567442522202) (lf 6107389979) (lf 6107389979)) (node (lf 15503909063) (lf 864791189650931766) (lf 15503909063) (lf 15503909063)) (node (lf 62129722712141) (lf 105015708942384) (lf 62129722712141) (lf 62129722712141)) (node (lf 3277117) (lf 1044950569250865188) (lf 3277117) (lf 3277117))) (node (node (lf 100616656707719) (lf 8265006115321614434320) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033618214931) (lf 131948912214092) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 1004413780866187334) (lf 16712114419) (lf 16712114419)) (node (lf 3211625) (lf 7231970451485188653106) (lf 3211625) (lf 3211625))) (node (node (lf 1466419) (lf 1080969471201902620) (lf 1466419) (lf 1466419)) (node (lf 53332555767885) (lf 909801897895477256) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727329235005) (lf 846751500763168776) (lf 68727329235005) (lf 68727329235005)) (node (lf 107215269134364) (lf 9003056050843736145988) (lf 107215269134364) (lf 107215269134364)))))))
set_option maxRecDepth 524288 in
private def p25681 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a220f4c2b703d107be15b81ee86c710cc1b143e1885e0f82175c2d905d50ce616e833886670b74199433185ba0cc211cc2b5047108f615a823c847f0ad411f428385660a0a13ec2b304f909ee159827a831f057c0c7418b82be062a0c8c15f0321442616f8392871b0b7c1c6418982be06221dec43107790eee21883ba877310c41dc4237856a08da11dc2b5047508460b18210837f05840df430385b60c0a19ac2dd06690cde16e833687230b7c1c843b588620ed21dbc431076d0b2615882c8858f0ac4163443d885a10f21f4c42f07d10f9621783e487c710bc1f143e7885e0f9a87bc2db21ed43d612990f487170b7c1c5504d88624132831c2b520c507ae0c4818f094207aa883c5d9031e127418c47a587b204f235ac6b502411bbe3d286eea20b149c2a651038aee1e7e17387190f3d44060a782cca1ff122417550fd82a203ca87dc1030e3943e601e8047063143de02384a7060502a605680a9003d0b9e16882e6a1eb0ad42ce80df047521be080886e871f0b7c1c750e381c2438a879c143050e03e408750f1828a1dc408786b18e1e1ac2877c0ff0bc20dec1e850ed8bd209f2545c3c507822a2a875c5230a4211a2874c2b501be08da873c49d09a90e3e2b3838ea1cb19c42888626a1c710c42d182ff0775438621681510ce610f213fc2b304fd437e0a8843c8daf1c0436b41bb8422007c0dd810105010e2e21784310715437625284a10cad436e0d7827c840f057410350d983ea2b1a86bca2116660a1c5ac50d58bd209fa869c2df071d43463c186978eca1a5a82ec15f093a062a165c2b1029e0a8416546d9a0ba1b62867c09b03c10a061598280a19b0acc2f4828083db0adc0f650cb88e212d2864c1e9218b14bc2958468a187056c03581ac9d4f0c641af8302859f1a041674e8ba1864314745833d1d4d431686190c506763a3a863c47105cd43161a090c39d3e3a6c1a38e86a183191431d85d4a05b03841dc4ff986860cfc7fc4e4780521dda71ec15b00de06b23bbc47705d11c663b287188da7048c09680f28d9b38f4723839f1c5d1a8e1a383491bf11766253902c8b270ac43408155059503660a48669084a1474157809b04d21d9c3b587b70f2a1acc36c87b50d461e4c85d81e10186031429d853d034e1244017806b0042136c23681ad0daa1b4c3b287a30d1a1ddc3668013089605dc06c8593024218e407a85d9050142fe34090bd82aa0b3285dc51d055e07d404d81dea17319742ed850307f2181429d87ad0f5e1e4285bc675059942d633082c0a16710943348436a163054c16650af88ea42b60118168a15711d42fe8508a153424c33786568b970b6c2198431060517162e285cb0cad429e03781aa8dcb1e9c3725001a14e11f423c9000a14f3bac23a8eec8d271a4c38950a5804a0b92851c07706654286381909f8f6e1b6284ec425086e043484dc7690d571ebc355509981c203ca84bc669084a146c1ab853d212b417439a50938bca178c234418d82be0632848c077066940b60af902ca11f0ac4167508d823a030a845c0fb07a5422603b8336a10b10940a59085086e421e385876d8ede1db2842c14b0589420e2f080ff04ed420625f85cca0ff125401b82f6a0fb0534079507b82d241e602890778d7e1a4e3d48692a0eb032c049416b82ae1af40b545d78bd2195a2e9c5d70c7a174a839c7890d8141c62fd834d0a1141be3438710a0db055c013816ca0d71364283506985ca1424833c7150f131e8c3c450658bfa15e2831c5a701ce08ea394c7290f4e1c42830c7290f4e1af282fc0ed01d204f2827c46508a20baa826c5a701ce0ee2757c5c30b8e195a399c52703d91c762f383e48d930b7427b808106691a262f8827c801302dc004904f05b20bac01184891d8518be39986c8801302dc04d809d016a0024317904f0046024c03a868908da0c1475c848f20b63abc38e504b856e07aa823c4330a620d8a317d04d209d18b6316863b0c5d1c963b287248013027401280230042394416c8009208e3972004c009209541763db878e9de71e9c39446878d0e1c72757c6870efa414a003c007000212440ba47338f4e1df238fc7950e651a268228eaf20ba1b44344871f20b60c14779504585b2411a367c7a70d9d1cae82b872a801311b40118021004a39440048001060a394c24782f50b6e1c743d3877d096a123c822505d800e000c26d81aa8e8b038409e468b8d161d1282dc0090002416624782f48eff1a243bf504d86224132375c68b0dd5415e344871ea0ab16dc73750538b6e12d2828c72d0f461d0a365c6cb0f521b9a827c02500463ada826c0231d81412e0128023004239441888e588f0f142439487a70f0d41263d486caa08f122c17541e7856e079a822c3051ca5410e36587a90da141063d386c8a07f1ba481ec7a30da540ee24884b4a0731dac81bc7950d4540d6072801ea067038c00f503181ba007a166c2b1059940be04d81f1018940b6023818e933f1bdc3db87aa85870aa4161499b9346267c1e1899a9f4740b47da834b1f4540b61a2833f1f5540ae0af801908b606420b4c15702d121be321863b036a0a023e4c7c9115a1f440fa88528f931f2443781f10fd140a60f981f712891f260f981f70f91409e0208043027940960f981f712a52f2e5e583c507822f025e5cbcb077e2f12811c14b0581) (q (ReplayFast.packedGroup 6 0x101c1f78a26a3eb085c8a551f3880a101c1ff8a22a3e30a8485b470584f20b0c37c8704a24f052c89351ef828e42ec335909f0e060b128f6c1410cba02248b9478f8eea1e3a846c1410d4a1abc8465179811205048bc91eba072030a8f4c1af0501479e056818303d9469e8d380c2a3af14c48eb51e5828a45e28f1c5db0c0947860fa853aa39b473408751df8e721daa8eec0e70775436e32f90daa3b702a40f651d985be0b741f151d7816207b28eac6b30e79474e06d85950ef1474602580c4a39f1ecc08851cd8d5e1bf28e5c6f90db544ee07c85dd227604428e4c1b12095471e070909c87a303ec1e851c58efe112a07ec0fd04ed0b3614a82cca22702c488951c38efe1c4a8e0c4ab034546fe2f881b7050146561599194807300e400f51bd8d560442892c14b224946ee082827ea3731d5c3b451b7858646d608891b38d5e1c2a8d8d16705cd45ce2819186859b45d40d782cd0246049c8b951af8c8e4502858c67f216146b60d3917181f245c28d5c0e1077545c61459170a16f054c85b51a98ab6434a8d3d0370d6d46963ab87368f1f1e3c29d51a38ce617a431551a18cc20a248a3519f9cd2398419d8e64a33b0cfc7aa519b8b3e195a8ccc31d232f147c1aa51958bda09fc8c9c5610cad464628f81dea31f12d48c6c77f0d7d3d967b2834906863d3a7b2cf53067e3d928c5c5f1050146262f384150c55461e04d851d0d4d46160d79141025e43328c1c0f9050e04428c0c28d0cc20b0a8bfc14122fb45e48a9c28b22a545ee04d81f1018545e620491778cbe10da8bac1af0c7618fc140812f228103660fa80d8a2e745043238280a2e3177413c474588621d128b7c661058618143ce8704a2db05e411e81330e651a06340915aa27f19ac89f516b82de067a8b4c11d228d459e363871aa2cb105421e51638bc20c741e95161836613e2819d0330479457e04f8356a2bb17cc1f4515b829e098484751598a1e11a28abc091003d455621083e6a2a703e420490f0a2a301848a7c14d019d45360fb9124a297037c11d51238a36448a8a4c1f10136451e161912b0185451628e81f3227d450e0529141835e412a89fd12f0f3214ea89ec5030cba104407d85db063a181438083d2a27718143d9c6b10f6544e60df81cca26f037c11e50dba1b610da846d08d022144d624e818c8f63146c1aa47018e021ec2899c1050be60f9a898c64d077544be0a1912d8cd60b0a895c6a50e1544a6052904aa24f19b416151258cda0b0c843d087086d448e04e8354a2431e4c29e511f8222426c21b511d8bce0f9a3ccc70d0f31446e07d85db06f60f4288cc437222f1db43cb51158a4e412a889c5312095444628f81e0a20f382c1d28e16a1ff1a2c38b50ef826603ca86dc605219f1e743b4415585620552864c0ab027900ee36b86ba807300e401d813ca18f120426a50b5829e423a3bcc1210ef11a9e061853b0d4e1e62853c47b2205429624090e6a13b0be41dd508b9d6e11ec76250858a4e07a206cc2b301b106ee0b181baa10311ec0b5506985a241a20f5c15f03d541c60af9106a0b30adc864502f828a4272811c02320f53fe623a90709c8f0aa484247bd884e43ba3ddc3451ff11ee61a58e468f6f009486347b5855e433a3d7c2b721b51eb615490b48eef0b443bb47a985a242923d3c4e5214d1e8e213908a8f2b0b4c82c476f8b3242023b2c47302d105960ab8164858b0aa416241df855e077a0d6c15b035906ae0ad81aa86570b54195475b828e40ba21bc425086d0bc616982f085ef0b4c17b4233855a08ca0bbc15902ed05ce0ac817282eb05640ba417182b205c20f0c2af03c10c9e16a832684eb0aac13a41e3855e078a0b3c15702cd06a60ad81a884130574104420582ba0812387c2a920450b0615482c085cb0b4417242e385a20b8a174c2d105d10e1616b838485e70b4c17942f585a60bd21c0c2d707010e2616b838887070b5c1c143d3884e0f4a1aac42b06a91ace38786b28e1b1c3c38646f18e1e1bc2370c70f0dc11a9e38786a682431dbc09046af8ede1aba39dc76f0e751c063b7875a8d4b1dbc35240138e02004a363c7010d8d1a6638086988d1b1d9434647538eca1d4a34ec7650d391d1e3b287468f271e543c947398f2a1ce236ec7950db91e763d787ac8eaf1ebc3ab47318f5e1cc237cc7af0df11dd63db87748d1f1edc34747558f6e1d5239ac7b70e691bde3db86f68f1b1e343ce47638f1a1d8a3a8c78d0ea11bfe3c686fe8deb1e3437a47618f461d82396c7a30e591b8e3d186e28d371e8c34d474d8f521d32379c7a90de51dce3d387728d0b1e9c342473f8f4e1cfa31cc7bd0c711dee3dc86388ef31eec31c47758f6a18e2225c77508951dce3b9844a8d771dec22546b98ef2112a090c6b902411ade35b81208d671aec090468f8d660482009c68f00251a3634680128d0b1a14009416d82ae11d40b64273855609ca13bc2ab04ed09e6155827887a3109c1e8435788560d5a192c2d506490ca616a832886470b54191438785ae0e1a87dc2d921fd43b621790fa8e3b0acc87642cf885e1c720aac155059d437e21690dea05b10c481650d585664352887c257059544360a490b29c7b139471e50a385ba428a1c9c5670725422616e9088a21711e483650838556420a848c2dd212141fe169907e8e670adc39946898566) (ReplayFast.packedGroup 6 0x14a92ec3471926496e1ea839099bb00940188cdca4b300c46f4c023240915de011857699f3008c35e876499c70acc15b8cd989ee02040df4ccf82d21afc685877f0a6e12ca5f3cca3005612222bbd24b0e3512260189204890b0a3c66182b3056a0adc175844d08d6113c2288485091612240c8802d002a00f40df821117ce15dc6cc8de31a66328c6f48cf905a6123c0ae802309b605a435e86870ee60bdc2aa83a921a6371a2bbc2b3056a084415b81bf0aee348c6378d2b19c634bc169848f02ae008c26d81690d7a1a1c3b982f70aa2333a2bbc2b3056a084409a865102ba154c1dd90d319b249642bb83991b0149662db82b3056e06fc2479251096a31a492b877c99b3154c6c68c991b76008c1d5839901aa05a466c8384a4af123c16986870ee61e5427284db06a60cd46d651c58d7a059a5f3cc1518222fdc6068bdf17ce2fb426d82d3091e16dc0ab8553238a12d292ac76524a746342595251891e12d4927c785244b1b1c91a45779b1a32046918d990046154c2db8577244a1d9255ec1f703ea2af2925c6c70ec948f64ba894903e626328c7c473231e1d9291ac0230ec942263c286c702cd41de83b80529a4f10ac04f812099bb1a5c0294cd98e8e1b1266ac6850d22014a667c3a921a6349a346c68d0d89330e15a82b7197f129c0238190997732ec2e085bb1bc532ee6a085b71a8932a626685cc98cb0ad415b83310666115c610c01503212f8e2759088851f0a3c65d904519ba48d4632831119aa11cc6548ccf074616dc2bb87a10d8e3084011831317c532ce00a809298431d94632428f9952333c1478349067630846618077012631946548ccf051e0cec661834918420d1c66c84eb005648f4362869721220d6465f80b501962f8c0188050851f32a4667828f24960e9c659524b98ca4856015847f242948e63638168999346cc0874ca998ca32a466a923f197611fc01581690d8a1c649258c65005611fc09a865107760b9c1cb83a5199246a466e4cb399ba087410f92391965492e654830b19a948de1ac86c8995332a466484ab18ca04d43218651077246c465d904519ba173418285b7073232fc1d58baca36311cc0158397196f46c40b44ca998ca11cc25586430ca232a41758cbb005605a4362871905ce0b941d28cdd043a156c2ea83910b160f5430e8cc3067a3362657c48f05e132ae30e822099533194239845121a60e441ea8cc3195232ec01581690d8a1c64632802b08e60b9c17283a5067a33742438cd8995304d43288305077515ce1ea9088851f0a3c66a8cab043a33742db8c65051e33542398ca902ce1b0c3c68cab04ba087466e9235043632dc15982b1163e15cc1458a00995332ac10e8cdd246a084c657821b196e31941478cd508e60acc15b82b12496059c91b8a530d8a1b0c135869d0f1a32a42b984ed038a0a2c0df8c2100d2020401390fb011e330c19f8cbaa49b1b0c3c68572a49708742db8cdc99570a3c66a8cb30b8232ac15982b1249e294a655d24d043232bc632828f19aa11cc0b3821f196e1afc3bf86550c860ac41358ca902c2492c2c2857f0b0e493c4168cab24a2299c258854d0a16123423452518a6a14dc9058cd8a49f0a3c0ce524b851e0ac4925524d851e335465986430ca20ac466e85cf0b72492e0ce8a68a493156c2c552358aa648d4657524785660ad4922c5670421490e2758514a47f1214175523585660ad42a78210851f48d4147821f19ba319423e821b196605a436186f5048e0a3c10f8cdd043616ec659428f98ca0acc15a828f195e084c10c8cb319ba084423e854f247e48d40b486c30f1a49062dd8576a46b3194011802b246a2f8a91fc2b3056a08442b38cc904320e6466e428f862e0a3a91ec16518c940fe0018005035a40fc1045235862a32ea147ccab17c604e409482b1051e308406780b9247624c2147cc6517c6008c0b286c30dfe1af43678cb7246a32a40e5826b090238f41478cc30bea01dc27590910a2a0db40495235996e31945f1802302ca1b043c482b3056e0ac40e2807519b206fc23c923508ae113c91d9237247e48f4529523f94d614142c2853509a948f6158828b137d48de66c8cb70c96190c158923719b948ee12d819aa47332dc15d8caaa46f189c2fe8a6aa46b0acc15b84d709b206fc0408cc2a187136c8615233891e00c417b523180ce03ca917c6430ca21752916c48f219548ae2aa80d5070948a632186510ba1489e0b48577244b1e3436152238aa615da910c55b0721487e32186510b99487615a82b7007a06228f0c51d23c1486e15585dd0ee94866335814703ee451a90bc02b242b0b8c8b3d16702d1484e0b0815f03d1404616f889b113e228c45288a106f60c741fa9010a42319dc267854ca32715948c9520f8bba18128e4c01f015247220bed04b03da06cc0be8468a41b0544070843d0c7a0eea8e8c4ab0a6e474418c520b89da14528cbc09f232d482631e864d0a990b1e0a782c6a40f008c23e920580a6480e83b8168a40304142f983e4a3ff19e42e851fd8142028c00f512ba2560b128fdc0f90bba09da866c29d219916562ca80db046547e6208913aa3ef095c80cc1532031433e23f82e68c0f433c303513b851644ea810d0350775406614f82c69f7f40647df85bb204140662db85c11f813fa674587bb1fd20d2c80c4a27880a))) (q (q (ReplayFast.packedGroup 6 0x194411985ab09c6173c24385850db20ad415b802b02d215dc35f877f0a32012c148848d034a062a28cccc3056a0adc9348bf7096200f429a81910a03115c28a44e3851e121466e4291805605a435f877f219508ce14784850d76055c18f829119020b4401581690d7a1b1435f86e50d2e1c643bf8cb70f521edc65d8d07219612cc2d685b50ada1dcc28c86b904820a3c66182a717ae140467682130436138c6918d4d0c7209ac3788209040a03441194d07856a0adc246825b031532ee15a82b7197612340c8802d240d32ee2b58cbb219532de18f86bb005605a435f877f0ad60ad415b9269196e00f427f8191089a115c22c8c03096614d41528514996f330c5fb85b70aed32060b386bf0efe0a3c66184851aa23046247905298072d0c11046ff805632da36cc28f198612146a8848f02ae13ec15a82b702ce1af436286bf0d9e1a5c3bf84b5096614d4331851508ae13ac27681911aae339c016803d0f4e2fc428e80230db20142148c28f090a1aec844828f090a330c1488d51091e1bfc25a4795890e162c22f85148dff12146ba821d0b8234d2148c28f090a1aec18f8cc3005605a436286c30e321bfc17382e50f2a36642808ced0432087c6018d231a9a361c135840d08160a423cac48f09660a3c242831f0d7615dc01581690d8a1c6417282e70d2e1af434386b90f2a13fc603c21d18291e5629a82b5056e1e5401e8191089a115c28a82a5056a0adc01e819108b22d0c1108c030742170469f4b4385660ad41084795982a300c603833b034a1e5236cc1f523c21b643da46bb863e31ec64c86bb168632046088ca299f307dc0fa8abe9903330c64085b72459337666184ff0631304610e8c751986333c6404b439986320464c848f0efa1e0c34387191822324c5a18ca3074e0b9c171802920b60cec60d8353190e319627590909687330c64082b5056e40ac0af8487043a087c63a8c7716860b9c172839b06760d246468c871836156c275807708d2007c01692549687330c640864b02620ad415b82b1000200a401282f718362f7c1d4803d18da064415d845924aa434c64383e9191a0cec1e78b42982332643c187190efa30446518c03890e300a608c6871986320424782d10c9604c415a82b7074a1edc17382e317be0004014905b007a13fc17b8c1b032231d41d4845924aa16e48698c8707d20c745d94c03856a0adc10e861d0b1611640c58191007a06925f3c4870f0318742c546bb8c86194412f85d48aef00ac2bb81688d7300c40294501838a338c61d833f1af513fe0c9921c863f1e04661831f1aa235a463d8d6f091e13fc5f8802324e205a227fccc31aa2123c90e81931a0634d429b85b902ce4634258431f8f02330c28085531b4e0c7c6408d931a0e330c6c992670d76300c26d8ce319d90c7e6d384ff193e00ac18f8c11243a064c6a181690b7215de35f877f24590c7e015848f0aa60574168803119f215dc343877305ce0b9417a83a7073e0d4c18f8dd31b8236b41ea8c6489ff369c2a984ff17ce2f7c247815d05a2498c6438ce318d2136c66e86b897cf15ac32a86430ca20adc158921d032615346368c750b9e14dc2dc8aef16ce01940f889b28a031e042808c991a5600ac92390811b7514061688cc317ce32046918d9302ae00ac9238d810aa20e7c0b486bd0d8a1b0c38c878d0f6e1ddc2bc92690a021dca5f3d26b248e2f9c64f8dc1005642061cf8cb697cf491c15982b5056e13fc6468551073e49b416882b3056a0adc0168015007a08445ef845f0f6e06fc3888c6902b6495a27fc02b02ae123c168816921021b1435f87190efe0b9c172922d096615b427f87728f03330c15982b50f02492c935926f007a08442ae8d751b322f9c60a526fa4de49aa938c6bf0efe12cc29b8d02a4df0acc15a82b724db064422c8210a4d7330c68e8d2318de34bc0158765091e1afc3bf84b30a6e33f2925cde3043234aa3c0c7811ad2369e64c924b1b4e30326eec075037d369e6618d8d006232640158ddd1a2a05a436286970e3201443d480b501720cf46298da724c301dc049525588ae1234848835305e9492e0158ddd056a0adc815815f007a05a4362871905ca0d2c19e8c531b4e01dc00f4bfd80d602323c0d2610f0249a45fe8d6f1a0614dc670d25302cd2ff6661802b17fa30446c9921d0326350c3b286bf0efe333e2e0922c97fb00ac93492671806338c5fe84db19c214dc92a4bfda4ce300c35d854f0aaa2ff2601c02b24d2333a5fec02b17fa300c0b486c50e320b941a3925b180d2ff60159269056a0adc01e819108ae05a436286bf0e321dfc25985371a1e0b941a3834b1a2215cc61446bb80560b44934815d24961aea3caccc3056a0adc0c4818b243a00b400a845717ee2ff419a83530f2949a666182b5056e12342478191007a2fda933c33d24bb00ac0b486c50e320b923c0d26119860ad415b8c7b17be320464f803d091e31b40c8853708b212cc3be87810f1249746439265867a41aa92ec2d102ba338c63484db0ee6141c2aa925d1919498666192611aa232046c98d078056330c0b486c50d7e1a5c3bf92650a6e341a932c2b5056e12cc2468191005a014a930d25918f6327c9319261190d498e0128031067a497a930c025091e00c4169815d19c631a426d8cdd0d72153c2aa8c8d24ba497e172871b0d32) (ReplayFast.packedGroup 6 0x10b42178d8107360e7c6e88de70c42106a6c0c02708f2459c3dc4d4d87560c146c84d43885e10cc198844f05d5341e0fb8d42997710c42178d0697970d241744bc3813e46425d1ccbb086d1d361e4874d0e252e262168431085e10cc5c48ba117462f025c4cb89086210cc69f8b991b7e0e641cb8bcb1bcd2e265c4843117862de432084310c9e0f1469f8b8b1b7e17341cb8bcba08a35b25e1cbc31ba20fbc5e54bc3885a10bc5e18d6d1a9a36ac19e8de11af7144420e4d4d885e10cc8518cdd18ae0d2c6f04bc3885e10cc5e182eb063a113c1988daa971310b42198377171210bc2188bc31ada34fc5d483971b7d2f2e218842f085a2f041ff8ba8978710c4217842d0c82193c82285cd17962ea25c4c42d086210bc2198b8917422e8e6a68b8697132e243348431085e10cc5d190a31b5635ec18e8bc307da2de25e1c433085e428c6d58d7b063a02142188bc3141135ee042843108662dbc1f78a15178703ec8174ba380c604ec09580ce971310c4217843317462e245e18d4d863a36ac851833119ba315c2278de106960bac6b64d438cd6146c0a38c63058933b6334910d1977445c29e4c63a2421c22625c021017230c690180568f07315c63187830b82087461847839896315c2388cbb0f061c6467682e698970e5c69f8c4a98c7315c2388c63074a16dc6a18ced2205350e218842f0a9e15448848c4a9a7f10c4217838c9a47156c1c54d0785be0e4a61fcc3f21ee308a676c02b183d33762178433198713ac1984cbb88e210c4219922d187e43dc81d8c22996f104404481410cba0a340fb9169236d32662f9810505012f5e26c847717ad324e7b2919e991b053c132908e990f057c0ce4c818536435263bc6770ba9175e33885d698d3093c11e4c5985c6314e8e184b2989b11c4623c5c10969309601b81748b5b01b41a185ac86f30de41f58c248e9348e43a44c338b6e0f1a616c5e707c130961f083cf06862dea606c4eb06692fde2b88503095d0cde27b833697a701b41a2808c95fb01b426c8afc85eb123c01882f495fb0d1419349e386960b923cfc6450c7a1e2e2c486268f0f01b426c83450f0e0c9a2aec027004637c2223c1b5020209ea147c0d5041215740b44131985604c410f8c3282630874015847f02d21af436786e5040a1e2c6128ce302c20a3c7799041032e192c32181310ca230b4112879f040e1124223854f0aaa05dc623800b05be0e441e683e706520cf462c848709da18745f384690a2a12ec2ea479f82c2065c007800d01aa05dc6238445091a124416f855b0722314c1e68483065211a419e84ed18b11e2e1358e3d18820e841cb8c4d188e1d1e2ad925a8dff089461646ed8056433a365c47d0aa605a4103855d8dca1af20b9c55d0d7a05a4221843f040e1b2c0b9455da0821b942ae46e9867a316236cc143236d17fe1128d428b6b03542da45fd88fe00ac0b445b58aaa0e1a26bc00f0411081623f86fe81a307e463d8c1b01a21e7c069cc7718ea31bc10e8ca308f6154c1d280d318d2338c2da86d9190e327c26b833d0bfa42ac2bc878d0f15034e63a821d19460e942a9847b18ee09ac2ff80d30dd215e43cd86e5040a31dc1358c7517a6065c15982b705622acc58b89ed03ae076c0a1825f13c51ba615982b113da0a3458b45ff84d6154c10486ed0dd21b943a3903d0f3615e42fe85ff193e324c71e8c8717c60f341ea838719192bde22182e693c7065c153822d02421c2c12d82b30562294c52c866705891e7e0fc8c7b01a2086c63a46f18f3e15e2068cc1b01a22fdc6378197044a3034378839719191bc6378855b0722327c1ea8c87043e0cf463b82b3056a0ac44f18afd050e2bda5fbcc6f17ee30361d28ca297ef16d46348197044a0acc15a82b1043e31dc636826b05762bd2378c3a1192503466378197044a034423d86f1194503466378197044a306c5e98bf701a6034460682a7056a0adc1588aa915fe257404d81f1028e469a606c241032e05bc15a80cb033629225fbc197044a1bc46518553040e1b943cd924095f3051c8d046f185660ad41588aff15f2087c63b828713c915760b98447040d07e60fc855d03f2306c63d8b43248e084c10b8c7518ee117c36c8c69191a0e7c3788c6c97b741040ba455d85660ad4651855d042107e60fc847f08fa08646ba4bd785d2419c28347b785162bd23c0c02f09111aee2a8906483f32d0c22f8213042e1aec61a8d3502ce1af436086cf0dc61b646738d49032e1e0405a8d0303ae0aec0fc47819a061b64673819702b2075c3d392611aad1aee10c92470d761bfa378c197056e0ac415d81d7157d1b6615982b71bb91aee1d283971b8d1a9e28186a68b6b0acc15b84ed1bb916b61e783288aef41cc283456d84d640fa28cc519004a008461a451997e200a45ed428f984a338c6204233891e12ca0cbc28f032e08ca27fc02b004a2f7a271c06b00da339c6718d56832f0ad415b905d032a065c18f4489804a0b9c3498050890b074c0e484ed037d0c7e09a812901e508ce242823305230a44239847118f50a466b4847f193108ce242828f19860c7c35d82331ad23634015829109fe122460642918056330c6c681690d8a1a5c14886b918190a4601581690d8a1c6415a82b7007a06442268459245e0b9c1d283a11bc61e046e64233851e121435d831f0c86)) (q (ReplayFast.packedGroup 6 0x1c943624137826e10c421982ee826f04dc373802308e605a40ae837f08e604ac35f877f20a505760ae84310866342487b8cac82bb12ac09b815d082e10c4219833921ee411418c43398956194c320854d033e336c29b8a8482bb10b4218842f086634fc375815d21ee0ce46aa839b0832362a19ccd3f0dd6411419c415d9a7e1bac0ae833987320dfa0aecd3f0dd610b42179045197a0e6c20c8cd2826f0c341898d55190a11cc0ae813708ae12ac37085b5067235fc20b8d3f1b2e1bac19e8397242d0df62398ce082bb04dc22d843108660dfc237837d02ba43dc1848cbd0b6e0e943c18c6686fb10c421785510aa61bac1c9837c82bb32140ab8cc1007a0dfc237813708ba116c22c8457025612ac0ae81590b6a0e2c19c86eb1afe0b5c3b984e519de01d400f415d8efa11bc0959052826f361c642813706fa11cc0ab8cbb0dd60b5c6c3812b02ba33bc37085b5083635fc272821906fe15443b991c48dc312ac0ac415d895605642da813b80ea41d209bcd87198200f4329813b026e193c0ff80f1047606448258c8508e6057409584ab02b216d469f86eb0aaa13dc6bf82d502ce1af43b984d9038a365a1bec43108661c4a095c48f09221b841bf85b70c9e12ac32085cd06fa04ac12d8a868dc30874095437d891e1244370837f1a464114375839706f91b862478491073234fc375412b891e124469f86eb02560e5c1cc837d208a0dfa095c491091e1b8425585c10c9e19042ea8137025648c454347838056440a389cd2521ee32c2375c4310866333487b8d848dcf10c42198bfb21ee2f92370c431086634ec87b8cb48b6b10c42198c3e89fb056c0eb87a6882f0564194842f1a7e13f46488c1f17c6411420b8c8b18fe325c238833b073616d417146398d321c9a27ec4fd043a360227ec63909fa0ca482284731a7e0df46b08cbd043a34e410c8d210aaa035411282070dce1bac82486c302ee00040b44685805e481227ecd3f0c7213f48228d6089fb10cc21890f70c7208740ac84fd208a34e48228d55085e2f8c6ad8329082e359c1e78431085e17041d58bc48c730ca42398d3f02b210bc015878302d22f8c362871905ca0b9c20b83971b720cec6d045bd8f0630e219cc42f086601dc19c45b387560e645d645ad8b6e15c227ed045187112be27e84ae89c31ac431c44dd805e408a0acc15919ba056427b848d810a0732224cb1d03ea2aba0accc9d02b10c9e248802f02e90bbe63390f71909056619382ef02b2112424683431a7e1904327842f0b9a13741e78395176513766e583a317011236177832702b211241a18d3f065216dc216842f1b960f3c5c68431085e0f0c5c24449865236d424685b708911236320864f0b99112669f8da1085a10c421783051afe0eac5e28bc907de2e2a211d1d506a90df621884330922123c65e90f71aa9056617783270652190432785cd02b2356c6bc85b707460df41e78d3f1ac10df62178bb2864343dc18c41598c9e0c9c32085cd05de0ca40ac85b70641056619481590922123c1bf4159865200a423883a117961c447798db506fa1c4c3bf871b0d320b4432786410b9a0c842de85b30b82351c224838b08b2056417680f1063105665ec90410652108c1bf8d9d02b21dcc27284dd09c218e437085cb061a00b460c84b300a242ec0ba4449885a10c42178dcb079e2ebc1e18ba886ff10c42198cdf21ee3672190c3211b6a0e8469f842f1b960f3c5d9437d886210bc224854f0b5a44246e54321805211c4216842f074e2f2c38b878d17662edc1f8857a85df0c9c17780290042359c1898c0a85df376c69f8db90aa20ca42378da500da12341be90fb1ace0e7c19f8431085e10cc5bc8b7b16da0ba41bf832105de1c42246cd3f1b72375c1a28ddb0652190432785cd073216dc5c0437d82ae325a1bcccd321ee362a193d0451ada0de41be8d6685df3bcc16a82ef064d0df619f8029065211c46918db900da0b54218842f086634b45bc8b7b16da22dc174837d06fe0c8438882ef8d0a1dcc01682ef091934b669183971b710de66b68379074234b2639c42d085e0fdc6394d2d868634b21bcc3431a461924216842f1ac20f3c1bc8b8d0806282a6b6cd231b4236946ad839b069234b6216842f16f62df41f98a0698e7100c5c64bb588e641b2246c48d0b96362a5c4c26b1c7916d61e787110e7e16d410c8c72883710bc21990a2870f1cb457e4329883636ac5c484d9176a35b419e8c9d1ba234fc6df83cf073636446968de70aa20e1c007800506521ca43bb4d2d9a7e36fc64e8dd1083636ac1e78bb51ada0e6c5c48d910b6a08646964d91867a13643a1868b0e5a1c5c19480030eed361e01f85ca976b10b4217841917693276216842f08312ed669f8dbf208a379c5c484fb083636ac3248641085e3744312839d079e17ec5da4b89993a10b42178b89083237425c4cd911bce106c6d58b89079e0e746c34d919bc2106c6d58b89085e105c6e883cf072a0eac6c8830516f60cec6b644178c3a10b421784169b1b0cfc1744d87885a10bc5d786410c9e17341e18bb2993b34fc6df441b883636fc62bc431085e10cc198845f2211106e21784330836428c62b441b89ee33740428c9d083607426c0c6410c9e17526a6c69d0d8a05a227bc42f0866020427b8338883733746f08b89083635346b6441b85ae) (ReplayFast.packedGroup 6 0x139c937c51308d1481e0d2819d007a45a2553caa703ee481a936ca0103e2277205fc0bf086d49ae57981f116d549a632390730a2225848755267a06203ca931c1f3122d495e17c8bac954f2a9c581524b8c7e456c12d80670336057c89084d10f92132c24b864d24ae40ec8a5878308d213c492552579966064292ad2050395492e10b81caa48327fc91cc1f513a12da65b481f515912d8624b8b6092c30a943c5494392b2250c4b04aa783ea2a9a916c01d0125260633386631301485e3f381f30f9d481e0f88aac928707cc4a150d995a207c45a349b592aa07cc4da4b6189ce0d94299497b92f625324d4cb61135126b64d681f503e22d725b0cb6103ee48b24d6cac103ee2b8a4d4d217135925ee4bd81f31351409657581f116c52d865b081f115d126ce4d9902516ce07c45775025a04a43624d9d207136548b60fa8ac2a457052c77c5217929e07cc4bf5207a04a260a902c0750125480e00d8092a3f726bc4db8409124d47d615281d2a243019489044478532082c22351ef890e14528f1c581041a08828d0c07d2341477e33382c0a3bb27f458d828b16c927ae14489eaa31b139c1b4918d0a65475624f8302a397140c86d51c98cca199c5b051c5814601228e1c031204546ee0119079a0f205928dbc04322d1468627881be9a4f04946935073854a16048725021a0e640828ccc16103994486890919901220da412d9167a1e2459c83e853308c640c28cfc25b034946660a691510266464612d80f29d4f3a9c24f8318a243096c890907d01ba45a42a181a2a31b125c250819e9b4305146d04b3781f603e459b469388ee1a4a8c3c64d00920ef416f801ea1e3116c87851698caa191c329863f22d1460e2778334a30301cc038813ca2f7101c5375169a1ba064281cc64d207241cc8625167892e12840d14e519ca21c0a8b1c20b190204b411d514d82de07fc0f191cb04e50a8615090bea293101c81751478482066a2b4c5810ad1451612c8154a243018406f824f20f9446e12b8154a22f057c0cd510f849640ea855c42b18ce17848554239841e46ea071c23b0472038c0c64e55881e3952881c5850ba143c62308532a1970d7c1dd50b582be058c11c4c1f8852307c2ed90ab8eae1dea847c49709a942262078be5051603e48e6452d804641e491a45298a5a14a2843c20f04fd4206033825b0f7141961339064a0e70b7c16d83b4a0d3058c16f856708d1419631f864d20b7134c2ea42cb84aa0b2a829c24b2295410e12f85d0a07f037c129907ca07708348a550398caa1d140398464a0570c0c18c4fa382c2057c6704f6584b63c1603381a49df3051448e4eef87220ed2770cc67234a31a272ac6030f671ecc0874e518b22486a724c20b20c5391e2488e3da4a617f26f3c2572169378687884369bbb199454f4dd38cda421c3874dd1882a0f9a0a9c25502a53736247918e9863008c6184dcb9f4639f4739833d1ce9371e7248e39068a37da6e0c7a71c751dde19e87769b7f04141c84dbb804648d401890789b6b039c11e4bdb97b61af26d5c0230056381205fd039017d309624a8c249b4f406c754833f1ff935360a187ad851a1eb25fec0271a9a2ff208ac0fb239e478a089c113022e04523c5c6470c7e1e2a6d0c40923ca426c08a4d9d80020b925ddcbbb16ae090c5874d9994ce090c5264d918086063a6c6ceeb1cb60cfc77c4d099a123be4775833b1e09361e023818c8c5f1244193862f0965361631f864d0ba9360618683ba9af30da42994d6d867a1ea20bad04302e935861a283549a8f3b8419e8eee9a7716ec7844d398e221a1c17b4d278266033a0a9c153211d349629883769a4718fc32685cc9a4305e45fd4bd38d3a2f4a684cd091dce0d047714d09867a0d1c77a4693804a1a4a677c10507d11a4e02886930f51338605281e699bf1dac3c9853899b7336c77183451ca1336e1a5833d1ca9335e091812f019d314e62982e4999b07d4259428f8aaa0a3a663d213239105f6862817c998307d48c34cbd828e451a65dc47720d111962cf8464826307e40984bd7867a2f5a65ac24b23e932c63359144995b051c8a44c91874a2eca3c1c4970f051c4e0a48712991b00a46c645d78566175a626c491189932161578d2698e707dc8f74c69813e4662633c0ff22c530fe0a3917a984705248a64c1f87ee446a5e5c47f179505fe071817e983310346394bfb81be31a22aec02b0ab92f9614591fa97c7050c8c047b982a24262168c2d10f711e9e0ad87a68e1f19b43874bd98cea443a0acc15919ad2f2e01582e4979311c43d44bc589b606aa5d9c47b05cd11962338465206a007c18083ba975b169c8ee4ba9892e126432b4b85835e3262540c07500e2412a2d7c5af0c0522de21b91df06ad181e33485030c0e47923c1c4e7090211a20bfc17f04791c962488174826304c461a45298a5211a2389c1f5013647ac88646eb8cda391a373c09d0a360d5a370c66f0b99193e33d8c8c8b6b146c676448b828a043a20dc14323050e4e2a9820687170eac915437f95020f0c541433980020b9a0acc339197a05646638137086210bc64e8cd3074234fc66683ab079e2ea219cc339193a334a19cc159198e43ec66d83410c82193c25582eb08a2122c1c585cd19be0ce4666839917010566255841b02b2308a19cc5b719bd0bbe0d790cc82bb)))) (q (q (q (ReplayFast.packedGroup 6 0x28b6052914e940729dc52e8243148d14ce693907c86bf127c1af853293e31e6489649ef94ca292c1218a9a9317052c0a289be8f331e643d9478ba1da30323b7c3a707363902315ca3914c207cc542456986e615a44f78065108a1dbc2c2908f0b021c3c15281cb09e2058431f86470c560244862878b08d206fc8c1849f01920dc44c5841921a633ba2b4c63f054a191c4f7862b00ca21143b78585211e0bac2b449ef80ca21143b78585211e0bac27381c513de33844f849ef80ca1614847858102be128438792708edf0a9442286470c7e189c27381c513de3384501876f1af1280e323863f054a189c0e28ce109ce019484790fb13e30c641b48aa693df191c31f82a50c4e43ec31f864d2086191c31f82a50c522114032908f0ad312841b8870f21f23a9c06480cd031e15a420c49e1894206324d8c02b135b12448c74961a11611f423f8f56908b144c4b0482d953207cc51d4821908a20840f9882c9333366454f49978b0a1b824c5d035230d26162b3839092f711e40b4497388ee4002032c37300ca0534030825b06d203cc69382a50122072c0cd81e522cd25b615590aa8f17191c31f86270f161604294496986d243c2440c66b18c644ba3d2c3f316f515a632a8653209a039c3d241538c8e19342b440658c7e054c27386470a2e193403285311f4602940a680611a42096c8a8919f0336424424081e502f6024400f82df20ca0dc481c86d3219a0fa420c90111102242447983bf11d52206154866711020f141e188e09103220446a88131182224c47c859107f642aa4b1c66b0589255e19f892988fe497248dc0fb01f22bea3d9c66b0a750196288806523191dee3cc912c8e1f0b6c16c83188e031c04144828d13dd1c0659c828714510fe61fc87008c0b177407c86048dfb0a940d7820f0e3918163d986048df706bc14c81ca892f14bc24b858124e11b7612480650335196e0f2819a892f0a94323863f0c4e25842c090c488931124144828d13e1112651682871679078e0f185410c7e456c24b81510cb6037c127864d216a078c2738bfb030214cc89087c902fe1b74224924b196a072236ec6550ca6007c08090c88cb7078c2a0849703c62d8436e449783c6125c29f8f64892f448431f915b092e193412790b50f92078c81d87831ec9125e890863f22b626a424b91210c7e456c4d9864d04b6019c0cd9169008e1bea24bd1210c7e456c4d491210c7e456c4d981e309ce193436e84970cb614ca37dc3c3235626b236ec25b240d196e1e191c712f514960968133010640c2263c4ef06b60cc2224c6550ca613c40df91a100f204f213ad27b03ee2da20f1d24b0caa194c12d81d3039a0a6427881bf234201e40f18151027a037c8db827380ce066a0f1d24b039a13c40e98299037e468466c81a7050a47d412d91990c7e456c89085170c9a09cc48d84c7089214944b1865b0dfa0aac2ee827513fa49fc5618b4f22e210ac37d86f90dba1dec0f1859102de2fec58042758cb618fc8ad8647084a09d43b3870f07d610241f883e713f51c3e0a4843684eb177432d85170c9a1bdc90d917104ea16440ff914b13c11bf632d85250c7e456c28b8b1513d22c6c557809d0282102421b8767213e078c0b784d1033911264d49241089216c68b886fd0eda4792263c63f22b644843238517055207c40a3866112ae14944b184c713b22ad456b91710bba10ac37b86f90e061eac3bd91df0b62180c1f583fd15cd131e00e8517098e051c387840924e51c3e2ee84250cc224a2263c661028e096c32689cf081210dc3b8870d0e1e090c552903b21d6131c7b24963a04a454c936495783ee07c44d489db22fe2ada48dc63f22b644849358b650cca246c5018b2101f2122c5a5491b8cca07c44ef8abb01f216be56a848b8292447a139d24b039a069c0e98299050a47d412d863f22b6448428b8e8b0a4a09cc245891d12fe251c4c1896522e21024212865f055e177437b86f90f5616bc3bd448ba496096c8fa81d3050a0a640e681a71d161494139863f22b6448424585250c7e456c28b891b12ae258c93b892292c71024202891e92af19844ab8923129e265c8b886fd0dee1abc39d87ab0836465c90783451315255e2ee8661084a48ac494c4370ece1da43b8921b0f3a1c3430185b10e1d246e28b864d123625b44b4894523ca027c3b38771213e1c340f1870f02de090c5fd89568917409449391fb12e245c407c86fd0d5e122a139c63f22b6448428b864d125249ac4d8898512aa26644b9814501f21094154809f04e61c0c387824312c62fec8a6914a84e7145c326909f0dee1a3c0f1827302de08b45fd89629d17448431f915b247a492c8fa81cd03a60a648d08cd91d1610743dd8fe9a47e3d92745c64722a91eee7458fe90f760d341a48fec8e0319841448c670e02483a88fc089080e447a943c161039149ae93589b6a50b00dc0bb4b6596ca07c45765153a3ca4a140f8915315714a168a98b1ea507114493a51ad8dee46b293ed27d123a0a2c4b252818a06483a553c49f0a65250e5538942a497492c7b2527f813a026c56b4b01960207c45555025a04a26ba573c3e715cd49f6144828d123549e667c927916ad49ee5b481f115e149e60f88adca4ef10444c549a192f226840f9894aa4eb139c28a428185320a02939c40513a526d64da8984a4e3) (ReplayFast.packedGroup 6 0x59c35e86cf0dca135c0d440079a06065c6a481c319ce0c240038bf1005e071c61a851924e231ea003cd031a92001c0e1830919ce071c61a8c7b02ea009c6ab87a70d9e1af40b240079a92065c0b7800704360672003cd49000e071c61a40079a06065c6b48d4903860c2467380331aae1e9c36886cf20921af463d80070ec900ce2718d03032e35a42488bd505660a9c15a82b705620c6c6718ce7061228c45178a3318f60a44013876524e21af436286bf006e00d401986cf0d3a1dfc6a881ab09be02ec05a808b06b2050c07c8423146d02ee5199079125640ec28880bb0962290412186671ca2477a0bacce318f6009c27181971a0605d401b8379861e35420bacce7032e05d4184c19703ae339a16bc24b226d0b462c29042840f136c2844157940e2e0c2048b7c8027124411284b50efa41043728177001a081a000cc9705a20ca400080131ace10b4219831306ee302c05a81570a590b4600983788003000423c84731bae151c19440018a6a004c6b3800106220ca2000c0131ace04ac259877d0f0a1a1c3638169246a000460583091a7e362c6dc83ab05ed004e009847f05ae0b4492e842f0866428c6d28547067a375a168c2d70a6a0b44605847f065204ac27bd25324690b5e1688c0b02ae11fc015842d086641ec1bb42d188fe00ac0098317065204ac0b486bf0efe12cc29a8051885a10cc06583768027004c60580510626359a028cc51004e11fc0b486c50e320b4464680511b490b461d28d2d1bb501461688cdd1bad004e0098ddb08fa31440ab802702d21b1434b80510172344a009cc511a2602e416b8d8b1b760ca40098da512ae0de61888d668027055c217843309ee004c67a8bfd08f2330c6eb42d782ae009c218843321ee334c16b8da509ee33d40eb927085af0c144ab8d6682af10c4219802f00620de2009c027085e10cc66e833118ae0ccc6eb84571b7201a400a834b0b960b5c0098d671b161c9c1888329075648ca009c1570026035410c8d28a4e301ac0bad271088210fc0ba81aaa4e305a45ed86bd088a1b3c0d5525188e649425edcbdb02d10f461fb83d0a4df166c1da452f856e14bc32b425584aa164a936c55b205949ae0448b70859f1054167524b8432418a081c103003d473e8e78602a48304142f9827e84cb0994164509d8b364272233c45508ce162a915c4830b15463616e84872319489e2ac855b0aae04d41dc5225874a0e8c1cc8d6507aa357a821c66f208546ce8d982c0a40f0e946b5515d8bce0fa22f7c10522b917ae2f585ef08d1473623d91cc8b3f12642cf8468800710ac2138002a3f70e8c6b251b7995e2fe2619ccaf236e30ca8e3d1c7239147b691a8c94a31b13ac23442e58052463439482e489cb48d463e406f8856109c03784e50655477668f82131a6d1d7e8d0875f0825173633b85cc986710a42128c32864b16ec8ad40038e421a1c3968711064a000c172518d8856109c8c64413884e109420951cd873e0b9c87f91c9884e10a42a88380882717ec20951c78e7e1d2a8dbc7510e454686215842709b20c8a8c7c02f00a532be2158429195d463603683248ebf3bcc3af51878b3640b283ec03105e519d633a82c887b30f641c8838d0b3e46aa02cc05920f9460e0108050a0f702d483d5169a44a1c9a8b3c409051a308a0adc67921bd00ee0ad803a9ba7052c6e95159856a167432b43378a164562040c081066d409e8138190a2bf168c1dd515b88fa489a8a9c0f9239a45c2056c0ad031d157e2b1855f0cad0ef62cf86570ac60ef2772c39d1dc93bf61cf8efc83f72ed436086e303f5453624e818e933f17748b8899f0c0515662ac85570cad444604f9110a25f16642cb8468a2571434937512189a609740d2511f8a3614ea887c147221d094e2ce90f504a608648ff45cd8b36173288cc4cd18ed443e89580c4a1e307dc4b150c9897e132484950918cde1892845c30d0f711b862be86e080af166c1dd405580ae000402a5079a07628f449e81f114cd3dd67ba83a11ead268693c89a0a0e7128c32b503ba07607dc0f9892aa07728cc0fa8930a07329a449f81f7153d07be0af81eea06b051c4f85025828e0b0a382d12b01851be627983308db7191c31d854c84f312f4262909283bf18ec32285cc822f19ac28e811703be046408e8704822f1b6c84f86f90e0609e408b912c8dbf1cec36f5011817241e27f6c48108ae13a42e284d48d1b055c017868d02c92e8e3348145174526f614489bc981b0b6c6064ea7937e29ac1458a528e031c048ee4e8b83ca2d82720c1f523d92c860da8b2092e713ec4b94dd18cc647226dac5e71ba1178e2f19072859719d416542398be608e26ccc51f22bd32460128c909b0f16848874d798b4e36d2677c4a71b0d108e215842299bf1c3c7534c6383e628d2606c49f08d12fee83382e2975f3d1c7598f3d16f70e941024b698b7617047bc4b65938229541438a5c8dfb1bf486240a380c6028a5b0c03d13c12d3e3b08714967b0fec2038bae96732acc55f828713a92c86080828096370a9487240a386e6028a524c24314912c560a18798960302940674afb835e0a0201dc4e500761e9a4b4c669223214ea416ca43050e26ea2b4c82d14c9028e1528569029a4a1c06780a1014602944b4801e8f331e644b14ae784161c7256bc25f218d2a9e3348cdf086d)) (q (ReplayFast.packedGroup 6 0xb7416f8c2c9bb717741458cf49aeb35d4207840911c935d64048401102507ee0fd85271ae935ee3d891a50f4507ee0fd88a906de35d20fdc7d111360b7416f814903f60fac6bd88a50bde221c6ed88b30cbe10dc3b486ab0ffe379e04486d09bb70b7c16e8d7b114a17bc443842f03f60fac3e8889b1aea0adc33885e70ffe195c450808901f2376c4578665205d376e2cd83bf114536e63e88d8b913602243ff4d7b83f610d46ba83cd1af635bc44f889b03f60fac3e881491aea02746dc84371b161d9a6dcc6590cca441426688ae9b1735bc44f831d0e6a1d541aa86350f461ffa0fdc89b1aea00740498d6f113e14d40ea82d905ba1eec2a38c931b1622941f7831d1d36405c0fd8ef49b170b7416f85ef23b20f8444387ff025e179c88a88b3034e16c26bacd6f06ee1f4444f82dd05be36e46ba8d8b114a179c20a83e09baf0edc4514d759136227c45688b3011a1974281889b0fa2007416e82df0ffe024c208808922763a7c443831d1ae936e60a087fe9b4b027419f834b0f62425488f4d8d8516483a6c5c7d1003a0b6416e82df1142226c04987ff1af30c740448e99072e3a1a6b7c5311add35d62f788a49adf0b6c16e80b106c535a607885d29acf0b6c16f8d6381c20eda3d9c1f70f65357616c82dd0f7622e242ec2db05ba026c04e885c9aaf0cfc45c485d919a411c42e44bb889a116425d800e8b9b13342e64cdb99b636321e9c40f141903fe07f83d29aa309347244c8d991a29d26a4c6170c1e195a69ac5870ba534b633f8de69a53157c1c84cab995624ca68eca3b03e22992689c14507e6378250dc3ef080e0ffc50d4d0386960cfc6d64cf58812051486d4ce78cf2175241bc83710620ffc41f4ce39086207c0f9882899a7139c27486569983027c28f88b6995729740f88a34992f0f1449d4501889a1402646ca5d03ee24ca25ac1af096931ee862846909da412a633c21b0391318e33785d498af139c276912898a307940e64925924a07c44ed457d8afa160c2344c47853e074a61ad1d70d91306e0fb8a60951f0f141df8a8e98173e941cc8fac931b43644c64bfd872e3a825fbc3d50839029e12b80a68eb3117c3ac4bf1968a0f1459f40a7853e0b1a050c0a701420cd25eaced70b6e3b6a5e9c55b23192d0e14f8392960b24c4121892c949729941218a4a9607074c552c075039528de28881ca93e3187492149578c3a47ba422c14507e610da3dbc67122091e9e06f8d908027154c00947598366416237cc491188d15c636481cc898705341bb44af898644ba225c07b06ba0cca1edc3ab1f050e161ed86f885ef0e647c442d3831e4174020904a80230eac24782d30b6e0e642a883850022003417b87230d0e415c3c6877d089612bc2b843858aa2123c23a83ab0b6e0e143a0873f0efe1e6c5fb473986263862392c15101be093c91846fd84c20b1a372c1410112330236cc41122761b4427d86a9235a072a368c0f90516044208ac3fd0229099633d82648d1b25040fb8a6a8ceb12042a385148b97075c19345778862466a28cd1930421142632e86a689c7114428a44df83ee27c226bc8450df9046618e85e101fe319c1e9875902321ce41aa44b585320722258c3b30605031e14c8b848183030408c80c6891b198407d83fd0db1119e04e921887a710dc8dc83d28847026c06143938cfe0b221bcc5ed210d0c261518674854f1974940423d8b0a174a104c59d0ba9080644d8899003d07be3268b61047904c60988c1a839f29746318a748353119c1104199930a48841104175817646620b9c47f08e63ea20b8c397074a3a8a084c4810212145209dc081039d042622b844f09a902ee23184550a29023623084530a29022e0b081ee809b2eb46778d78806b0adc33e85270cad003e875854c800f001c01a81cb0436001c6b78c7b08f200d40e5804d03f2347467384db1a060c240cb8d35044a059c35e821f0d9e1b946ba81ab001e0e4a026c035000e123201bc0b9011900d663d8d03006a30d401b80b917e2022c15b82b319b2355c0038d6f068a13640cb910b009a1af429b90411ad230941bc408b856e0acc66c8d57000e35bc01a8c35068a1364681803703ea31ec026c4790aee442a01bc035186a0adc1598cd91aae001c6b78c7b2216009c5e986c4806b001c6b7819700ea31ec23c81670d8a1a5c09d809317e202d40178023009900ce1458b12800f340c0198309038a30d40038c7b004e065c0788bf1005e4042003cd0300660c240e28c351a06065c63d8027000e34d40b286c50d3a0aec15982b7061233646ab806d050a0ad41588037011604246b180351a3a08943db8197056a0ac40ff822519562c1201bcc7b000e34d468182bb004e065c0b782b5056207d401a8d1d044a29145818547033900d615982b5248a08645a18d5d1aea153c1cc83248067340c0cb8c7b000e05bc15982b7056200cc6738cd9038a355c61a82d500da00d469a82bb04e628ca01acc35004e065c1098d1d006a05940b986bd001a41040b84035986a009c0b286bd20821b9401b8035043a154c6ba4037832e009c0b286bd208230946a882010d1a0c345f84035986a340c0cb82b3027204a415b8a31041200343928d6903322fc406780b9128900ce0cb8c7b050a0acc15a82b7034e072404281f91a3a09ac55282251a6a08746ba847d0aa6) (ReplayFast.packedGroup 6 0xdec1d29014902f0eac742480785b20b6c16e82df11511fbe1a5833d101d1fa616c82db05be3fcc1d58fe28fbf0dec4388e890c3a0cf45fe47b18fbe201c46c87b111bd1f7e3ef87e30fd21fbc18e85030cf51f7e3ef831d0cf6203c04488170a062072407c2db05ba0b7c74983ab1d311f7e40789030fbe23f2405cd6707b51f7e7208cb70232218a3d8c7d91c8232dc08c885887b7202c17b88ef06de23c41b887df11760f6c1b288ce87b70f6c0a080890f610f6e0fb81f507b51ec628d809d0a12030c47a869f202e1cd4476831d0f610bde47083c511e60bdc033883a85ef1c3c269883a84b3359c12c82f71015202646083bf11710bde17b82590f821fee40983bf10111f0616c82dd05be1fec80b88091006203c1e0837b10320dc41b7836504ca1f0440b880703f60c7433581f71fce369474c47fb903a1fec1e088088ff7200c40c87eb05ba0b7c20f82650bde07ec14487fa8cf70b6c16e82df20260eac802425990be096433d83c110691f761b887dc90bf096433d83c310af0f0447247eb90f2227c19f88a48cf709646b3867b11de0f14470467b85b20b7416f867b11ea405c45d88ed11c20dc41b287df1af2233a33dc8bb0cf60dbc4788e41196e0f6e08c885e84b3359c17b888f07b623cc47088570fd6096242bc2d905be224c7e28f7f073208647e547eb851a23d42c288bb10e2022433dc3710fbd0f6e44782f7115e42fc1ed81fb0fd619ec41ac8b9115a0dc404487dc8cf70a3414382dd05be19ec42b88968cf716142e98871116619ec26988348cf70b6416f88db074a302c33d8f5091b70b6416e82df202a0cfc7fa48b385b20b6c1cb839907563f92438c2d905be05c474483991d211fae0fd828d05ba0b7c48988eb202e231c47f836506f60dc446d87eb063a022474c43db843a084c12f887107b60e9447548af85ee22bc44f425984b207ea457c8a51126355c43c489385be224a447cd6705ee0b7c447888d10f2227c452833f1172224e1cb83a51f0208647ea488d85ba0b7c44988eb04ca07ec14388b31119224e16e82df077e242413281fb050e22cc449488f87d60b7416f88f311de09940fd88af050e223c459c5ef083122be13281fb0cda22bc47680fb1a2522be0a282dd05be17bc44780f91bc122b616c82df115a0eac72b82051d1122b616c82db1d0a081472948a99fce0eac7ef48a585b20b6c16f8fc507563f0a451c51d03e625a2450c1f12249227e16d82df1d020eac741489b99924092389c0890e25221e13281fa90f30b6c16e82df1f9a0eac7e8410f828603ec087487185b60b7c7c783ab1f150bde17b82db05be085c6b388e107b621e41d5887090f3081476343db85b20b6c16f83db1f0921c61028ec885ef087c17b83a5072e0b7c10b8f8e85ef087c10b82d905be0bdc7c243898852109c1c448578bde107a429c64f03f519ee14282bb03f60b2633d82c88fff11dc6b647d18a3a146c3e4c8571ade22d23abc51d0a36236c6b788708e6f41bc17346a188ee141c83387a8892b191431d85d0883b19bc88143ef892a4a121b6c6450c4d07ee1b68019003a0da410083ef114a07ec4598d8d025a228420e88a905b60b7c1df8dd687df107444f88a90232214c1f7831d18d21cdc39a87570ece1ffc3d18631108910761b8836da45a1f446c581fb116610744549017114a046444d87c905ba0b7c1b68e65079e399a1b6c41d11520db408c889b0f9239a21b6c1fb1166405c45284270232226c3e488ad10a61f4404d82af07d61ffc450814101f6030c8d3869f0d420db484f87550d56228c85d81110f7a036c0d38285110e2b9c43c441d913622b43e8811910a610741f58db90e25107644d88ad03f622cc7248edb114a13ec20e83ed1141226e00c801d040222bc44d4d8d85ba0b7c8ae48af8fa20dbc45481491b1a0fac91681fb116619c408c88530a223a6c4528c691dc21cd444387670bd20a7421b86270cca16144574e9b83f622cc2888119003a118416e82df0bde44e26c6d22d03f622cc2888eda83f707ec3ff489b86ce227a20ec11910a6147429a87d10f9205244b4436d81ae3a6a0fdc5f503f602341b785f503f602341b3889a83f707ec20e889b1dea0db4456489b9152051432f889b0822046442982dd05be227c21b87670ed21cd4355879d18d2465c45285ef110e1b441a28d8c883b07ec45481450cbe226c20885f5003a0b6416e82df0fa2024c3dd8437083a1da42f786ab1bce221a77ac89b0232214c72083690fa107ee44d81fb06de22b20fdc11910a639041b887d0823307ec08c91f70ffe22cc77a88ad1f5a3e0c44385dd1136140c67a8fa49f073eb408c81fb23ee22cc77a88ad1ade227c3ff8019003a0b7416f85ef1f0622927d6cef503f604648fb88b30ffe114c1458887228649d437d4f83a27a080208cc1fb23ee046445285e705ba0b7c1f48123202207ec0519129038a3e0a08cd0110232144445641199ade227c44d903b0ffe22a41f981fb0a3619a408c8fad110d40ee1b881faa02307ec1b89010a02f105472450118032007410088a90ffe101c0fd8fad110e03e41b988ad0cd247d4042902e9f5b028c8a14fa586e222a27c1c06316013bd61b981fa9db70b6416e87bb113507ee05381fa9d4702143684e9f89a61c3a74dc2db05be0eda728c58d0ee9096612c85929c93))) (q (q (ReplayFast.packedGroup 6 0x20c43f881430db115b60a491eb086d0dd61178874822b212c3ab837502290a3e2aa856d051d0dd6414828d0fe104563ab83e3105220f43f8866102860452131c263059108de06b823681170214302406180c2057c0b08ce1011509de4618407102908be125816302be43a202bc0e100ad022e030808b06ea1bcc1bb42278bba052c156842501f2479420487671ba61bdc347822704ed08b6138822d045e1de2379c15f02c2421235bc811050e2242358c7cf0f9a0a1c3df458f88124492284c509100a206c3fe850303f7051c0fd4509811205042c7851b013a119c28488b08b1f237465b889c811702c4298808a86eb01847d1815f02c24214909863f03ce049c21e920306ea10540ba437580c23e8c0af8161242618fc0f38127087a480c20f919902c2188c0e442c1863a35ea087c58f00390186053885102c21fd40a1810f00c221cc330828d03920454042886110aa0f8c36c884e80c30184087875c822b05840e581c909f6021408a410f90aa0184160810f06ea219a087c10f054a21ca087c10f050a1fd405388510532213c2ee86f3010a106c35886b68de71fd48cc84fb19e90b0608780a710a21fd40a187c72406022416088730cc20a64427913b0c0b13ec8cc42c180c214448cc410f8fea0184203841110ce21cc1ba810b8a22480c8cc40618fea043c33d884f00c2029c428886d0cd6058c0a180f9050e0a94110824105821c2c357810a821f21cc05388510fea0a340a186050f5a1c2c35786f30f7a213c1f1886107fa043a3dec0a710a20a340a180f90217042c04292868de721cc3fa86050532213c053885102861eb438586af0de643ca302c7f510e60184053885110da19ac0b1824104420a644278241014e214414681430036057c42d840f0c0a207c27d919920ea066a030c0a710a2018443987bd051a1fd23dec7f510da0184439856b014e214433581430f82218407d83fd0bb61ef23e0c0a710a2050c436806110e615ac33583e3109e03e42ee86f30f7b473c042817480c30a9403047b3810a4662030c061103d1ec6203912480c321b43d887c702be018491d47b18fea058c0b0871d109e03e4053885102861ec433581f7204a1c2c35788550112042a3d8c0a710a2058c0b082850e3a213c14387f48ebb058451b475782c202ec90181c88e1f057c78840bb82c247c485880bb03951bce20888548d6f0514204877122ed0f8e08283e28cf7058c0b0829b0e39135e00c84d68c6315042a4855886ff2a2c1bf44df88fe11c47604461874a0e647f7439587460e841ca8ff488b705140a1814112fd0f8e0b181610be60a0a1f0c14302821f3a1edd203250d0f461f483e30bce10821d6ce651e9e0d2c7b4437b950a306c49b42f78902145216fc26306110b7633b910485b719dc65442d98de61afa14bc6470c51096633c905a8233009492f409585260b1a046c5e9053a439200ec2ab0cc6146c85540199ace0064046815b04b20464486801d012a241a00ec259003202340ad8119121a204c35b83db003a13341b98297043e230404987ea8233096400c808d02b6239440983db05b20b7c72488f906f60fdc7f783a50b0a407204ac019011a056c12c867b11ca204c1ed82dd05be35d435b865d04be025447c83e1092a087c45283971fa5025612c8019011a056c08c881307b60b6c16f837b183e0eb4803408d87b6006400e82dd05be02540a8843d21c20dc41b783650c76024c04683e10f6235741e088c6812b096404a83da84b30f6c1df83c311d60f6c1df863083f7146c26f401988c200646b382f70eba025642b890880331ecc6b382f7077e23a400c809504b21fca04acd6707a20bda00ccd6705ee0f0c3d98095010a0fac00e8145012642cc03187690e1e1aac06484ab0eae2e8c1e880630032116c12c903f0c9e063c0fd882103ce106c0d788248eaf018c1b4801908b6145c28d851d0eae216412c903f031e07b23d9c01d012a0dcc049475d84b22102318c25910710bde17b8461812a00741b8809285ef0bdc477445398160e941cb8fb887a30efc1e188ea84b3019c74f40bf874a3d4204ac80b04b218c41e8809511ca0f0421086230fd622344094095901609643fd863110160f442298461012a145431187eb07860964446409590160f0c1df863107d61d741b987b311d60b6c16c831900961ef44298089028a19b405f809510b91ef603387c48f670b6416d875d0632019c3f9475d901618c42a383d08d6f0a14146888682330aa4157811910d51ace33581f30a7919ee28d851d11aa35bc435463184b22024405429785b20b6c6b4831884b30a5c405836f011a0f44465825903fe0dc43ea88c50fa2197420f863108520b7416f85ef111622e440182ab01f217741e08141118e43d48e9887c8c63027404d87c887a30b6416d82df07a21fbc4038345102e3a221e8c2db05be1fa433d833f1d420eac74b429790160dc41b7825903fe0fac80b8365052e0f4431887dd0fc61f6418e880710320d2c30e867a87a3202c16c82df101e0f4446887df119918c604482a50f810f46405880f063a238c1e088710b0a23fa14bc429118a1f5445e8803117222d43e8814101f60dec1e0809d118e43d443e82ad01b61adc35990370f261d743de83d1111618c43d981fb052e09923d9c2d905b61ecc0fb91d10a79206640382dd05be) (ReplayFast.packedGroup 6 0x1f5c3e687e30fda19743f5811101f2018404f842b00ca0a140b1815f07c21f3c161870b0e06321484f921b01ae07842c68231047e1f2a045c065054a1fa403080c503ea01941428017003614241008065018a0a1403081f50136147481a808b2431031603282e5018a04840d48299112106a603281a9044e0a7c03282991109089e032828500c207c48928409080e0fcc44483e30cf624020d4c065050a01843fc84b107c60a5440d87fd0c0a2282090c0c50f9a042e14c8064818b0b940328285044e03143df87e50fd61f3c89284030fb50316032829f02420524030809b044e09a40328285021608dc89381a90e161a94062804b0cea1f7211bc2370ff9042e08582768353018403282850cda1ecc656412185ca019409082a5121504861728277044e234c40887e9114e03e4030851f0856019414281a907fa198438181212435089e172806100ca089c0f887c30d1e0a7c45347c380ca0a7c3fe468f80ca0a7c030822703e209dc0858237a2fe22c2113c27705ca018400d87d70fca10ac04f87eb0f86089c3ef87ec844f1f3c3df80f9028a01941428061055e058c0af91e5044e1d9c3e58249046e1a3a3f5c2b909190ff6032828500c2229c33090250e161a943ad815f10fe012c41f84d10492068213bc81505ca2414032828507fa1fac48887ef115609dc89247ef854601923f5c065050a102489287ea87fb0ff403242e580ca0dbc46b87e305ca0ff614f811085cb244440a806505ca23ec1f188950bba03e41fe87eb853e22aa1fec7e7102a0504030851f0856019414282af02c6057c33081a90e161c0c642877501ae1634090823f11050b963f388150282019414285db07fa1fa445582e5011645ba3f4c29f00c91f8e15280648fbf144404991988ceb118c0af8675033d1f76030809b1046212c3f8882915f2022441847d9899212fc23447d5811242323e8c1050be648041c7827e8f93101485940af815e007a14dc29b0f5a06dc3cf84688f8f00ac83b85fc8f8b117424e849b0b8f012400f44b9893a057c24185c71d5e156427a8468896f12e421f84b68f8302f402a449f893e41ca3dec0672241006600c8c7a8afb00642be47ad803244aa25dc01909751e3e00c91da892f006424b44af803212ba3acc0190eb117ae00c85ea8b3f00642cf400f8032003a081c01902051e0e00c90c88ebb00648974757803240ca13cc01904f10cde00c83368e3b0064933452580321492387c01924d114a600c85288de700643c146e18032331a36ec01923f905f600c817c8db300648624039803200e235bc01922ad1ace00c90ea837700640dd46b1803242a2303c019212515a600c9030803f006400f4469803211a2258c67b0ff1128e2a9915a891b019414f87ce82b3065c0ac813c83bb19740ee4461874611821edc51d0d650dd614e918485cb0a342464271867e0b92137c431244d09b625184b080b3037402c4265828e43c201ac42d006908b62cb86e084570a6c57340a98032075403080a883bb07d48b941db880a181a08ac40d16790446030811103e207d44554111a42e0182032c3db06e2019205dc673231101963ab875d02c2018403288a711561f0428e81cb09f620a43d68aa704b612ac643406582c6058408a871d00ca1adc05d82870de502ee0b18161022a1c7403286b70cda1f04212875d017615a403082af02be1fe440a826b04da14740f981cb1e1a13ec3c7822b0f3102ee05d806502c6058408a871d0eae21dc08886b11052057c36e4111816a0f6a05dc0bb045e1fda05dc16302c2045438e8065050e0dd2032c161022a08bc3de80650fee1d5c51b887700c2220c0f987b110f501963de816302c2045438e80650ff202ec3ab88848177058c0b081150e3a01843ae889503e61ec444440658ad201840af81db00ca0764788406582c6057c0ed8f130ad209bc3de816100ca072c3e081150a220f6c94380bb010a1ff43d688ab0222426c859406582c6057c0ed8f130ad209c413787bd0e1e19b40af8cb9032e1f04212811500c20abc0b081f307b64a1c0e5875d010a210c40a88c300ca101c0888f1b0d5239446a441db8ad21ef43e086d900c2076c0ee8425022a0abc0b0826f045a28dc13247c1829605240a287fd01761efa132c66d0cca19a44558265121d1ef60b0806110220f6c0e580bb0eba13ec4538cb112091eb63fe840711311d763ae81148ad304542b490b707b515a63e08829022a05840e585110f821eb42b487bd050e1fc22b4c7c10f5a01840ea8161102215a41438f208f831eb408a806102c21f044538811050e072c790851103e624123e0c7ad07b60454030815f02c24a1c0e584fb0a221f043fe88ab1132051428e8407154e12ac065819e8f8313ec030815f02961ef414388150a3a07cc3cc80cb228d1ef608a806108aa058479081f3102a230c2038f2b0c3a3cb447382eb074a3ca23d6c16302c2045438e87f91122058c0b081150e3a2214379c14502c6058408a871d00c2072c27d85111112225420388a28c0b1bcc20486048de720341f888108c0b0ff447b41218e06427c38582af0136051c3da8231024106a6330902517c61efa08ac11502c2072c0d4825d0c091b66030816302be05847918f3703ae3c4a302c45508c6321c26785148353058c12d81a8822b1d5c41481151096208c94380850cc2)) (q (ReplayFast.packedGroup 6 0x203e4078df3067a37e2407c34b067e38ea200c43523e61002291c6770a4510060ab84010806284a406c66d1981148e291854c9017166c6314809867a3e9a2bbc577051d12ee33b84ba866719142bb407f80fe0cca3e7c14305891e9632287ce8a47148429187a48a0f11dc5fd8506900f05bc0c58329832e0ca22d1c4050b452016105905287ef013c5c68b7d07ee2832027ca1b009d200e3fe87f914e51ff63fd89c107fe27123fdc40322f51fe654983fb138d1fde1f8858a8b4710444e343bd877a457c23444a98b4612a23fac52716c11fce4e589bb048626fa3f8c04501c20c0a3f7c16101d604f4024807d003d1fb65288a6b04862a8a3f5c6710c4d1fa626881a48acb159411047e7a41231da3f2c5a122951f8e1d7828e8fc30fb40cd47df8be217b43ec47dd88f611fc4b98f0a87db12741f647db8c9a18fc2e847d78936457a3e9c651026a0eea3e7c4f90b3d0dfe32284f90b410b6e3ae82da82730ff486940cf825204e4067412b86fe04aa3e6c04303111f2e19483ec866b0cd43dd47c38b420a3a020c2b703d2412c02087848f7f01040c747b3a3ae0dda3d2c08b1a451e762ec83188f2327042d88a548f0b0ca40c7471389d217b423445778aee168c23444a985fe12a2378c9791346090c4ae46b186320d9c87b468f81720152342ce7d1cea0d0473c45a18b4a168423444f389e60a3a0dec1bd08d119fe27684688ceb39ec2db8e7e816701e4059437d86fa17042dd8fdc8b731d742e7437d9f3e16dc7ce40138b72004a11ac16f032e0df411a846308d10cee7ca8f9706763e6a32bc5850cde189a329d11306ed192633f91008c0b123c30242a78eba0a9a320c61307e118c61b183768c4b493c119460588e2314a2ebc249197d172e63b85d3090e1d72041c083003d041e083813c8b8b1d441e345bd8bce041a080c101003d165e07480ed0a31161e24092428abf0ad406f813c8ab332644c240a5829a029409e452f8b3e408228cc417012514261d083c889ef19cc8b244b9843a03ca021c043008204f2009c46f002512ce03e813c87cb09742e94335866a0ccc27983e4896311e40b34001800212e224fc001093d1236000863088c700046694433800234a2218c0011a9110be0008518885b000429743bd80020ef220bc00123010ff6000855e87e300042ac43ed8002409a1f1c0011fd90f860009158879f000482f43ab80022ea21cfc0010bad0df600091928073000401c436b80024652194c00121b90b9600085c4854f000435842a380023aba147c0010cad04f6000813c825704ac543427781f217748e7426b82860a1c8d990f284d31d742e84051944e014211fc5bb214d006e288854c801f154400d4001801e3274000422788a21352100c0230d0906a61a58928826f0e5c102412b951e2a6a088c26b051d01460288a1307e2282a028c3f308122e3a007c00f085e0444027c04f08061e92027ca0b07da281a007c42d0866003c0d48051026e04ac6ad837706160c5c05a8d7f180200c401283a1009e1a6438d90cf191504de028831706760144007842d086604ac5fa8377061602d46aa8031237631fa095c31100a306a4007842d086604ac1a1833b0402089c2de837700a202d45fa83291a0a0714675813718fd089e87d8201835204ac19d834107d619243208d73060a365c822862504d234fc6e241a999ba06a2095c00f085a10cc09582011ab636c41a48c4506ee014405a8c011a1a089c0e28cf2844f0ca409b8c8a82570ca4007842d08660ddc18283131afe300405a8dbb1915003e11f8227086610bc00783310a6a0a8c6ad831318020ca40958433085e0cc413b8c8a8547089c007823f065211c4219842f066204ac29a8e3d191508fe1138433085e003c19883110402151c6d8413780461d946dd86bd047e04da113c22706760d0432986411ae60c442a6427788e613da113c547065204ac19d8535044e0c4c1be8c7e844f151c19d8417065204ac29a822709661e1436390fb17ea48d463f400f88ae117c2318337001d09a62168431085e0f3c1d58bc7080a2f0211fd0410b95089e2378473194d003e32081a9001e08046d8833b1ae508061a383411ab5003e227846308be0c4400741a9885e10cc8518d43035235cc1a68c3883530d1c1a48c5c822310b42178111143a28341fa8a24822310b42178c19022a2df2085c5990b2e193419b92108117161c2bf8468803711fc015839f0de1005e032801700360a943f6401b802e0194152808b1036042c00d8910821706a4464408b80ca0a7c15288b0802f005c032829f0222006e1b3808a802f17d4045836706ca09a400b801b0216241200dc0610cbe052420284370ed61e4c113823e802f019400b801b118622fc14f880122ce0802134c065050a01843e982690fce147432e8503217214ec3f0879107c61e743e682a708221efa134c7d301160194142836b0fca1014892848c847f0194142829f102a163c4554237869a3d52118c4052249089e32e850323c106a63358065050a01840448cac82eb052406141218cd214f2085c0611216390440840c5828210446f3409f880e1c4a045c08b018a14d4901817481170194151808b100a018404f809b018a07d4045851d00ca0a143fe866b206a4864812870b0e76448c1a28800813f1efc045c061018a14d428e810b0116) (ReplayFast.packedGroup 6 0xdcc00b8b430346142c28781c5210a014443c87ed0fe6280c930833b13de054433e843c8677104444181410cbe479489d91491b42108c40c80fb0576225a028c791038a42140e3833303462d0c44883730a6a137c655862f24c2024c19d8815226621bc86f80508f230ccc3c84897a266298a211c7710e1a1dac81b8be3084522565aa8b0d04862eda448c333034606dc288836f0841108e5198423126112be1b584af101921fe7a28f3d1d6606a472f487b89f224fa43cc5a1226d0cce0cd85c70a161514240853f06e6005c1b784bd066e005c18f83fd066604aa430c00710a324a463644b380f212ca406c36b10f520262b7893690070dcc65545658aca08423fdc34b1c5d1c4e7108ed70e2639ec05c81732045137e79e8f0f1e863acc26f8e468c5f18bc78b81d71e4d1f5e40e8dee8f23068c0db47139c4200bc78c42ff85fe1c4c2bb462f9f4e3eec70f8f1708e218ba169c2d30f220d241a58fbc8f2339f41a38e788c0f151c2e3c1b709e313440d141b789e206dc18c90f919de149c370457b83e2090c51744f1910a1ccc0db9209226e2d0c63b836f06320d9c176857b06e627bc441882902920f143fe84f08af706dc1b7920918ee04ac0db86d3110a0c64180836f0e662d0c36d8373002e007c58182a5043e10845d78cab106a171c2bd926122aa200c4048fb28b8f372c91b81cc8a872c8440a44f194d228fc4068a7c889327145308a830ff61baa197ca7314ba270453883f30dd50b4e7d58fa7069a39ca13cc373002e181c58d41b786de06da092c49b09321f5c77783b510ce04941eb843c836f221418f832f093a06dc43f818b0a86445427882d2836f48fc0db41b9933622444d383c1135d06de262832f093a0c7c2248b43110a1b4c1b980170b8e21846c381b908d2434c4288279031a0d9c00a80930842073419a81a7036e1e42430c49d06e645340c58367002a149c88a854b02721b2450180930b3e0cd22e3c32f093a0c7c2248b43110a0dcc2e38d8721a606e45d7885108a620d2428c373002e214488a41b98432087c8a581b903a5171e197849d063e221436983730a6a45340c58367002a149c88a854b02721b24049859f07a2372c430432f899a0cba140c1b7050106e6326864506e6005c26285a10372024a16cc7eb0e020f1416c44af836e11a2197c543095e0c7c44286d306e6005c09582790a960384197830b1ac50cbe25e84c506e6005c1fe8433061611a42f59155065e171a257c373043e0f8692a81d28423084411042d38cee0dcc00b84950ba20f8425782d3031513e653481f1147d06e603b81b909f111261b9801710ea129429388790c7a0ebc224487990ea21e42ec852710a51d5e0238756889311245d6887505a706cc1694879975a21e2449c9d9156a0a1c5614891878a0efc4d54861863e10cc1fb8fbd1f4e387c7d98fb7004a0e5c5eb459f883204e41e8444988d2167c1fe83b485b311244304247848e0b640b443bd81c215dc1de864d24da3032447d02d025522364e58a690f6229da0c2c5a1030a44da445c403184522263f88318910f0c2c1b144f182c213c4045487f8cee21fa318c30b0c61221609390ee91072c1449f40498602012243fd0f50b3a08642e8487d9bf60814705487ba31611a2169c49d05a513d6071905c89e313c427a82a2883b195c322841c8b8b1c5c2db85c490f336441dd457b9f820e947d545758af6110c2ba4877a23e425437342d58a3a0b52252d04d0bb20ed41db84a51b2121d6026818919de062c072915e90e710bc941821090e337445e7486190c22c7c1458b6a90b32cac5a5828714251fae3f5885916b60a2c58b47eb90b20a341438b3484f309e415287ea822b045450e4507888a141a436cfcb074a0e647e24231951229841188a8290c3112450047858a6247521bfc64d06fd082633c82088b9f194432185ce8c1b117c19842378c1a398411b8f528c1b18341a383491cd918367b9834b1cd10eb643083ac89e73ad41028f4889df13bc279403d807a3a2c3c241df8c1a077a3c2c3e10f090ef689883bc90d719bc31448678fa615da3e1c2b50f85218e337826890c321848ce8e6c845b08b43d64861867a2182372c6630dc921861a28e6090a306cc428483b8b3a20ea42fc7470769089e22c822690bb212c671485b9eea0e941d18f5290b327b4511828913ed215e5b48f430b6e3d1a42acc572252028c28a4853a3ce1b82428c18508d1138e22f84e28a470dcc00b8522909f3d5c7b5833f1cdd0066425801889af19ec26b478f86e2005a3acd2130f1d125e42584968bdb113c3ac417d909605f2136c5ed1021029615b80a4808b0114136484b9f46005a420c3d508a20e42194c16f065120fe0a0889a802311bc008483d83ee40d216ac407174500ee16a803a89cf0a2c8a943e389ce0f8a41dd0b5003d20e65a48b4b0ade2cfa409c4011026287241aca61126e07c451c47918f2229ca3abd0b50ead042e0858c769063204c514840b143920a65438a4914c12096153857d24511e463c88a789047345c1a58c288ff32de45c083c316f9014602887f8904319dc2e7481f8a16172a40ece1b0696388a40dc3451f65205e07091ab0ca20ef240ac817102920665298a430486296240bcea7051a0a1c52d4815939a26f44df4813881a10445dc4811841e09f2199c3332059))))) (q (q (q (ReplayFast.packedGroup 6 0x43820cac85b072210c46878397000d05c633984f70bce04a41d5412584be0a9404080a104b6431c1b282270902423c150850d0482072487086c9034e12643c78673090213ec30e860f082a10c4092842d000e442426b81710fed054e2f590d70b22054c58b8b5716a600745a6415383ee287c1438b308103020428080a104b62b5a057c67d074a3462051c2b705ed020605180af038e01940ca808101420dd42e4878310d5028e0578081032a028417280a30c2e183c0e380650a1a12043e1905d038e019430b84810a1a02441b4830b18ca14bc0a943758192071c0328091218e15a43e242e5838a120442a4195814202bc0ca808106160b9406e91c485cb071c03286b684db001c10280d082a7007c8e2812d026a167a057c2a500ca194c040c0af0142020400b850d0fb2054c2f4829d038a20420a9c0af0bd20acc050808105ca0ddc298830b002e14340a987d8810309b405780a10902423c14e82b30bd2431c1d5886f093210c424d837701260a740e483750fc60d8c87187d1010109b60508195015e0a7400b8377061613043d683bb038a09b21ddc7ad23ae054e14e83790472083c2f0812d02a619341dd838c8bc30a740e487e30472178233ec007040a31b2057c25b014219f412f830b06ee1204847801724c202ba33ec25b01420ddc185825f054a072424090a5211e18bc8eb87e306c518be61a8cd88c5726a44d983c51341178604083628b8f1c3413244ed95462a6c20489ca8143095c050448580fa07221b0c9b9011228d21afca77013e28fa199c67d14e5034e09a84b88143034c050815106320d940ac85010fe212e20acc61d21c1034e10d80d2820f272c044893e81a702841b880a1020e0ccc1af819f20f225840a880eb0482084c049807300e2105c0ac800701a608045f4435f820e0284120825b09f607240d384ed063248dc1af831920f21fdc42d843909ae0d8424284f387fa18ba26bd0790b8e29d428e8a34890b05c442783991ea10cce08380a102a2096c125818b0a0219cc1994107890a041c0e281158152079a083c48523ae467c05081c9035e06c43648319056e01940548107003e138c40a830121a608b4646811506f5041e0a880eb09ee041a242d19f04961e721fac5e1013a0b02197cbd116d607dc4db422d9e923d341d284f2822b05c443640a589ae0dd2050c241022a070c0e284ed045a0fd48a780790f22453c66b8d27014a12148f784e3014210848998391065e0e543154791822a0714116914f19ae349c05281c30f210fd608a822d0f66067c1fa83188f67071451646e595fe25740fb8b0e845b045412d87b320f208b427682410dc91fde51c8a61150a31cc49b46e5a3de1b923d9c31904b61ecc12585d88fc704bc3c8c079090a084c640422d86ee04540b0831905f60be4116879104b60ddc17e824b20e11e460cf812a8edf05842ebc17b0362007a08ac1150ede3384633819f0bae071c120821d0dca108431585a3072a09f440a476f98ce04540e3806521f21ada08ac21d0ede067c2eb8241022a41e4372476f86320ddc88983f48baf319c3b785d7038e0c640cf806504be1adc3c5c30102551dbe63385d7033e071c032831905f60ddc11682f90255175e28985d68c8b182430985810c89175e18c83f5222621541bb43f58bae33ba08ad11319c20dda027c04f07ea0452399cec512523d5a398cb9b133a2d4c0fd8bb0865f324c197471395122a0c542893714c2459c4e246e58842216c22446dd8152412a351cebf12523d4a329c6dd229d130e88984c31602194a190c365064102be1b180ab815602ba14bc63f052d19f64e3893b153228ec3728a9a8ceb1e2c661464586521eb20b8c171072e0e9419f90148c5f0e441eb87e3027117ae4bc8921050e25aa1f1ca0716fe2cfc5c08b250cc609aa1b0c197000e0a441f183a504023052041c37705fa0d841ac80828b8f270452e8b1514e90f8e1d283e31cb916f61d590c68b47168c2de446196b62ef45cf81fb13490fde3f581570b8d0e6e1fb839b0bd5102e205840f081a29e2205c9cd081627021cac39508c1181e30388150b45181e40a85bc8bd73b9477643f79e0e3bf4773439d8ede38b41ce8e34822b013c08a83f68b470e841d18fca877303841dc863d0b45171e76f82051f8d09f664c898504f911862308ffb072e40722decfd9074a3f1a13ec27d04f6158c6df43f587ee0fd42068a2482af204c0ab42fb85f60c622d1c6450c9a15da17dc2fb06ed0e6e1d3839b1e01030604480c08ab3326420f43e3867e3bea17bc3e305ed137e322864d0ca215da21ec5592489108e24f8468869f0cfc1a5901a8677082c402864504f90cce0c583290bd205bc0cb818b03121f3419480150b790bfe3518e33069a37c2028c60700a20dcc00b881f0b8d06de2f583e880a30ccc0d180510a2206da0b9c9bf011224c2028c36f0666068c5a18373002e01443c884fb0a16143c2a4854110f2280c44187ed13de1fcc2d191e501121da4398834f06362d0c19981a306e6005c285850f10f21fb44f7865f1106280c3f98089131613ec2d1913b10320acc369888506321ccc17f859f067501463c885410a92143c19981a3168601441b98535063e221439984df10f61fdc33a871317aa16dc0b98c4b1c490f4e20083d3172501463c8851106661e4427d8891010a) (q (ReplayFast.packedGroup 6 0x82e2d5831f102a0a8c7a48f4b1d6a26c478841b585ca02be00780af09a213342a2853f245609bc0b1c36f025502be05780830a16003c2438017033a05bc0cb85cb091a162a057c0830a16003c24380170b96162c924855706de223a055c4bd094e0c62041c21d001f02ac0418511001d020e0da8067036a08b4055836f00ba082c110816301061944923888e8107165c04180ae841703c40dac22d06de08b40da87e9036a0884116850f002e0afc159820b041e0cdc359829b038a221465990fb03d6014214dc4bd039206bc14d90fb0d62014215fd0fb07260afa0dac2c9056606d4077c0ef01d614620dac25b059208b40558017039206d487d801f0a8e1e2c18c42c984b608b432490fb057f108430383f6853721d425441398272158c8718336845b003c055c0170156143c28582da81570b9400b80ab0a1a144c43140ab845a056c05540e38b3a1b7407140ab8ba61f6c00b82bd097e120400b829b06ee02ac318422d802e08b415ec50f0a1613343ae8820845b108424a82970ba647fc2ce82c921f6005c240801920f2138c2808161039208b42a18092853713ac4129242852f134c2e9428182be1912126c24d107508e62f88280846b117425d422787d61eea0b1c163003d05860b0867e8423005c1b98842841b03c43f741fb8c9a1e920f7c67b053507a654b83f3153506fe24084c108d106ee6dd8e288343005c379863083332d9452e8a6d14ea07ec4994187876604f20c2c0a902a71b64825412583ea2592084c05d003d029631e84de810701e40e4407b8da6020a007c0a7001d013e2058156801f003c1728221014a082c10682b500f6005c87d81250a1a144c3d681090b4221e48718187094241e421890e7071e007c42d885721da435c5db8b59009e4492092c4210c0e1c4a084c50d0a2606143d640a5824a01ec17290fb014a41e45d740a5a1f6049403d800f05ca02942718109084208440d78b8504fa013c7db8ed51f4e46c47dd40a5a1f6049400782e500f602941bd8bae824b003c172807b002e43ec414812520f2216c21084190c2e183c0a982b304722c842de87ad003e017417d4153844208449228561111d049603d882921f6003c17280a509c610841088395035e09f2052c5130a1a02a415b90fb0442005c05280af04224914113856107720e5418c843106ee0bf43c2410f82923be206fc9e51442090c4fb40b3873615740b286c50d2e014c1ce86cc80f7003c03d86830165020e00b8083063102ce17284e31806088400b84e30a02019c8cf80b30336132c379823510e502ce033919f0da6132c37984ae80f7003c17280670da6019c289850d0442005c8cf819b09821eb4834820d041e01ec0e485d7184206fa03dccb324c209d41e88419052d007618c83650605003e00782e50b25003e00b800f0a02138c00e810905ca02cc32180df00ba18ec27d90fb003e21bc0878103079e01ec21c83e6821f0e4420f839506ca1fac1be873108c22e745c08b5907f22cca06fd0fb02a20d9405f40b3a1be0d94007801d0212054417284e30a02005c60190fb083e02fc02e859702060f3c05480b3039102fe44480f2803b003c271801705ca054403380f301ba1c94108801f10de06d42ac90de801f19cc85e85130a1a19cc2fa84fb05ca43841b283eb0c1e105419882eb001e02fc1728baf0332007483c40bf89f617d433982e521c20fac30784150a1a0d94198851305d6003c1b282e5002e08840cc801d20f202fc02e831701d2007c42b8b2101be07bc3e140df940629f440c8a3f1dc22a5a05fc15101e60c7c3dc871d01be03742de8b2119be10ba00ec151002e0adc05483b90b7a02bc38e8321003a06c40f440af802e01742cb83cf090a007a00ec0f301ba337a007c15106ca005c0338725034a066c11080f3063e1ee436987cb033212ac185804303fe06ec57d876f0dc214942a78517010a007422983e3175e1b940a98f9f1f2a3b340078f98803b02bc08780bf0dca16441218b57169a2d4c58b801d167d043e092810f1692263c0fb8b94824b280415d8374821f2cdc08782bd05760afc08683b50d521ab437b8793210614e45e6410f963e2d9c5af8b5107ea260a05fc0bf024a043c4f941258576090c4f3883d1231043e4f489fb13ea27e408789fe817f068405f898106a204944ba435184860f044af412592b225dc4be89650b2225b205fc141021a1ab438f8793017e0d440928b0904862d1a092c6630a7102fe2dd8397017e0aec7ea40bf878216fc29c8b5c815f08b405790d70b760492057c961220e02fc01181670d8a1a5c35c8f630b7602ba05fc0bf1d89068648d80fb01f2090c58c4181898206040d0449b878a0f045c3449993222d2c0fb8b96815b07dc91c40198a2a140427185ed015a00621ddc68d15410ed65978b1f167607ec4b84375924e280451581fb14310bde82a8e6a85cb43ec04042a182f61b8213ac6e1032106562b183b482e306c408a41259eae081476240bf873202fa057d24d02cd0206078808081470e9400340a184ea26d2040c0a106e20202050c0a1024a028c2e4879481470494050817109a6028c17b82b1000e41e405740a38142134c09280a282e30284092825b0211049604083710102056412f8125038a096c04082a10142120486390a5211e089c24c817103d241e40ca867d0862) (ReplayFast.packedGroup 6 0x5340eb81c51e49053606e8f15029a3b2c0e38f890bfa1af48208c250665053676580dd1e2a071c7c48f91029a12442fe86bf0efe1af4820847f064e333426e41c781ba3c54765831106263e4470c830508e61244011802f1f1613745ed81f506a1064e06e8f151d9639c40e38f890626386405c8192838f39c4765847f040e312c70c4193805e0c442968f90829b081c70c40dd9e7605947c8814d0a6e03720a6c14d01bb3e4c1b680dc829b053476581651f22064c7c583510e71064e182814d81ba02d476581651f2211cc7c485fd0d821e249328f8d0352498473840dd9d963cec0b28f91038e3e242fe86c10dc6064c1188e191b7614b47c5802d094e33bc2ec81d503fa053429a8f9301c60374040906284633b2c79d81651f22071c7c485fd0d7e1dfc239830d00c63e2c07182330a6e3e4a0c9c1c71f1208c470c81931efa3b2c0b28f910bfa1afc3bf830d199e3e2a118cecb038e3e242fe86c50d2e01520e3c7391d9605947c88dbb060a3e2a0b2cecb038e39c401382310d8a0592118cf3b038e39c418b8e1901721a5c19980312305071e0e383171c31071e118830b1f1600c476581c71f2611e46f4436d816a038a118cd33046208821a8c4730c490d3e2399258866f0164071433386163e2a103c06301c5023e035903d0d361e24861808f0516081a198c35906310ca62f29160864318f41b6430381c6074a007c00f08390c0630a860b0b0a0eac26a42fd80ca1e0c32b42fb9da60cf476c42e9969e0ba2172cbd50b8234ea16dcce71a6a1d7216cc31d22450b462cd82d085ab038c2a642c98b3a096215fc7990e161a9439d8d6101850af615e86691bb90af654c8663153506b626d81ac852307cc3bd83da8497340c3748c40846b0dcc1258235127d092e1b9893706e60dbc64b423586e6092c49c80170cee08d42a6852101161732125c37306de24ec1df893684630164077420f86e6038a106d10710f904360a08089021906fe6cc86df178506ee4948f548317004475e414d8a6e07f206ec3692055032631f86470c4d01660318373029a016409a80dd01e60c4406484b9010219441b8830b2356053409a80f3000e13fc1098197016a09bc09585ab03160e943c0820e8317065c60a84dd194503260a680c881bb018c0a68059026a03cc06e8197016a033c042818b060a001c14880d104da13741d28c06831719448d58371063204ac822921e81bb053402c80c9826a464202cc06300b102fe2f480918ce6189a02cc09100b22214064837306e202fc25590190a661adc032884b10ba20dc14281be817f0da404888850da6037402c814d017e117435b86528193454488b86b68123024418880910626095c064809105d6113487d830506e2086c0a6812f0496097c12d80b5039608340c581af025612948d583d90f3e0b6402781ba8193024410d80dd019243ec0e940dd829a04f48a780dd0d6e115417540eba41a0f646b1409186e6020412d814d016a018c1b8825f04ae0af40648091043603ac10e80650d6e04f4137802d057e0c0487191ab1ac6119418c83d909aa1e7c6df823105b2168a15fc25f057d08c63f58230857f0dc409542bd86e6020410d81d2832b203c0ca41e983d2272a151c7e103490a6e5ad8b1104862efa140cb071702090c59f426f8fba40020ddcfcf1fae06ec76f4231846212241028dfe8463389c8dd8edc837f06fc89289bf1466299c16a8a5c80ff0f7403f422d869e0d147f5420f97da30542518bde8417082c7468ea9068e3a92105c20b1ffa0d2480f420b869a0d2c7fb41eb86fe414a0e1c46f0b5906fe4e38a3b14ca2a6428e8880836b081476141a1953229cc2818a9c833324cc49e8503128106567198e2b068a37c20c2c2f9076d0586231842281a704a406940e3801e0a9403dc00f00f6038c172827302de065c0e1801709c6019c36981610e4a05440d283ed090206120b0c4e300f6019c44281a50b0e06820acc6c702c904e607c8e5481c701ec26881591e0902ce052819510cd020e212842908562e8203dc00f054a01ec18b807b0a8e12040ac800f038e070c00b92430106149487e408380f6151c240815909c6490c44281a080f7003c152815900f6174c10f800e80f7038c03d800f00ba020c0ac81c309f60a64059836503321e5409c82b70152412c0f3864d196a07aa09cd07910ae2a8c49f8a9f1396390451f40b3801e038c041815903860a1427d83772226087c059407b8106056400781c703860a1427d801701c601ec30f850d0c46144c30c90e10b72130c059d0790666215c446407b8106056403d815106ca140487d80be80f70564041800f038e070c87d807a8107003c10f836f02b2142c2878017057a15242a08083061a205c0954083801e070c2a086dd0a920dbc288842121f60564285850f002e085c3f2829f038e0a14028808302de06244038197005a04e405941598436003a071c29f001d02be29389e08107055c41a82310d4500662be875d0859003e00c850d001e121c00b808301c6005c0078019010602bc00c8017001e16043d690e302b204aa071c57d0eba12fc631405f834a067402f8329032102be28682810b0206fc0ce4019815e003c3ca87bd001e121c05784e30a02058487d81c90a2a086434487950c9e13a493a81b5002e038c00c90790316082c2cb88151a01))) (q (q (ReplayFast.packedGroup 6 0x28e0fa809b02e900b62938d2480270dc41b79078800f00b412d80a300b2004c15b82b120f2001c18384cd02c5028e02c80130caa190c15b82b1063e065c0b78067033d00b602c8007026a04a407983150026065c0b786550c860adc158819d063d004e009802d1a31004e00981fc805b31b405180cf1a2a00b461440cf8622001a009c0131a2a09041184013802633f405182170103016418140138026065c0ff84ab048205bc0ce821f04e5004e0cb80131a31001e06880cf010233fc0988007005203440cb80cf010233fc63687650d7e1dfc626402d832e16dc016408183f20dcc04080a302ed07e606884ab0caa190c051817705aa02020bbc0cf000e208c42840cf8146033c03182b7056607e466c800701c6092c07180d109560adc32a86430562153406940cf81a212ac0cb816f056e0ac40678177033e41e20fcc05901c607320bbc0d109561954321820281a3028c0fc830302ee028c0688c29044a345c10782b5000e0d2419f8d111a16188c2c342b582ee03444304225800e05dc0688c6d014606a461440d1814607e410b8007056a0adc158821b072603444a182250696038c1a840d18726086c10b80a3000e0344112834b041e0d42112c1970dfe30aa068c19702de086c0288007042e028c0fc839301a217f435e904107de08941878c3a844b001c1a5820f061e364a068c007032e0ad415b82b101a231bc63a834b044a327c2a389428727086c10f8217032e190c15a86510726328c6378c75044a17442dd8b0a872724a400341f980c6033a0bbc21f1bc6085c6958d15032e05bc15a82b70562086c0ce8d410b9e089452782a5148a294402c857b101104c60cb8491000e07e409880d100561d9405186bd18be30ac820822502ed0d460cb85ff1a5d04c60518130864b127427a423587561752116c66b0f9d080611a893c806f008401b41e18a3a07820d5ce091e7a3cfc7a18bc90062123c69c41778d9600340bb418f82220c141898e371de211e46258f5e8223044472c418990820baa073c4790e91002e005833d068a039c746818f022311e418983051bee496474a40e7848a063c005833d045a38c401182011ffe0e4c23c84d902d21af436086cf0d0e3bcc3c4821f043201647e48f87012601d40738f3102223fc2073c189000e1364049806900e601d48d49221064a3cc41d483d7087606ac28c81d501ce0ec43e58fe120fe3c72192c4d9084210642fa83cd0a0a0cac29a83508403002c19e822d0402063a122c0cb03ad080626c8479000e01640eb80ef012638c47d4806900ea008c0a685bb1e621af436286c30d9e1a5c37a81ab0d7209140ea8fe1044632fc1008f1c845b41140c78479045a0c4c725830524b24032116c4fb031e11e41c9904501460c4c827830500b203bc2e9822d21a60e548048e371f5e15441cc802306490e5692c8e210b76434c2d98e3e8727002c1a0833d1fee0c4c721800b06820cf47fb818f08f20c1492c900a831f002c1a08f0300160cf4774818f0626380a0c7c00b068a396482284fb0096028c82783051e123bc402c80ef0ba60b940c7822d8f7246ac21082a50641063e86985b31dfd002e27d800b1d3a08b477b84791dee0c4c71c8c4b1ecd062621c86150841002e0c48feb08ee01640eb80931c723bdc03a80231e66080426d8f1f1bd200c48018169094e1af4367919f0015062677b8189062638e20c4c479060a49648014153804a463a0a5c18f08b2057c22681530311043e0a58059021d0e46032880c871f0194257403da43a00f21bfc37100f50df672789291ce50dee2dd860286eb47946ed85b10ed213ec0d386ab1d4607321aac2a501750c7604e80fb063a043435487350eaa0d5431a87a286db0db43358661172d0db65a3865d16950d4e2b983d508be0e421a8c35306ed0cce37c90d1231d0ca61ac8c64864f0f5426383910866114430b8549248508ee099823b0f7d08ce295832883af028c2cb40dd93fe02b448e40d3a47a2af44c640a3810a08cc06880a3010a08cc0fc800703ae034c0cb82b5056e0ac419383a51a32037402c821b128608946a2426d80b218aa051c0a3010a08cc0fc81d701a60adc15880590442096c83c40a381a63464136823301450c9e119832684db0214119826c864f0814003423381a608cc15882b703ae016483c8327026a04a4189821b01e50c9e32582b30c860ac4680881521f6189a119c313062245ac0cb41d78caa190c0eb8203841e15320ebc20f06e6034c0428311000e034413785fd0d7a1b04367878924c20dcc29a819703ae499468b809300ea13f467b41d7832e36b4685809300d201d467881d7178907f610e8cfe81a7034c1198059040607f407886550c860adc1588cff063f0b5483c423380b2080c0fe8219056e0904119922f043e09cc186816284e7065c15982b5056233f46808225105a2912119c241063d08c618b831e84070c5c06941fd843a065c0b7827281fb177c10180fc8073016400b80390e39061e0c3828e8207040c1c8402d804e26b2005c00b005a06ac0ea818c838f46bc3d7416385621f4c0b19078806700cc42c828500b2038c92a91f48327096c4e04033806627ac4f94033851a00ca0b2c34b0d25053623e90ac81bb3cec0a68f9302ca3e4429b80dd1e2a1244765847924a63b2c0a684b11f25053606e8f150326) (ReplayFast.packedGroup 6 0x1a2c3a891c9078e16dc6de438787320e1c6c18c051b7a16dc9288c8e870f10ac1d1838707220e5457e872d0e9d0e1e2158bf9181e302465781890e420e1c5ff4395874611d42158429084a0e443c3856f07950e46215842905ea1af4343907d06a335f40c48d8885eb0bd48f68dce85eb06246d49235191109c609b8475085610a41c88317061609c45f98d5300620bcc39386c7004205a463e427187220c2c09b8475084e1094014835106960bd413887170ec60e546be83a506da104c1b28d8907aa2e321cac02905ea1c543c487110d0e04dc23a827106960d441c88317085610a41788315088a2ffc65d8ff9074a17d4604836d06ca2fda1c8c13708ea10ac2138429084a0e446b5802906a20dac1a582f504e2363c38887151b521a1c3c482f1088a3fe46e7920707aa0db41b28b8c872304dc1c8802906510e4609b8429084a0e445f9830d1aa632bc2db87230ea20f2a1c8c13709ca10ac21484250d7a1b143438ef30ea632bc57e8d531ab216dc1e383990746357c1c88d6487270c141858d6a87230d64912860d24b50df618a8c1286db10ac5b6436b86a204dc23d827100520cdc215842706160df45d9836d0e2e377c6d487630696104c1ac836b1b9d0df61d2813686db04dc014815c86d70f545b84351826e00a48e683371b860bd4388868706a2360c18583291b790d4665783151b7a0c5c6024329874a0572180c2f30062303a0e2cce900de35620aec429084a05720b5c3991abd05762e28bb2826f05ac6f58137040e305a09bc15d1b6632940b58deb038a366c194830518c235dc4948137069237241808dd8838b07146f2836b19490716652831706220c2c60b8d771b3611fc92c415d994a0df46bb847f038a379418b830b182e05746cd41c586a231840b58deb06da305c18681c51b3633ec657872b00dd0db6652839106da33ea1c8c35118c205ac0e28dea86fb0d446308ca502d637ac18981c50622305c67d8de506db008c3b2906100dd0d4665283511aee0c4c1828311182e366c6f2836ba2d232ba1a8c47f04e105ae0b58ca485eb11dc4f1416b85ea31840b581a91aed0bd617a8d1a862b10ac214907c85eb05ac6bb82f50d7a3bcc19d8db3062a11e40ae8d9b06b2032485183471bb20f5409b8dc886770cf48d042f5862a008c4bd416b862a008c23c816b06223794215868705ea0c146cd4315982e0d4463083151aee0d2c19d431586a2318418a8de5060a366c5da86bd0d0e32ba1a8c351062635da1a8c0cb064649846d9433b8192346a191c42b084e136419e83231de61c445e5415d805610ac214803102d20574179432786d2038a169c3110616059643f81651b960b4c1938e731c9e081409b83a51cee1d1c73f4327903a0c7c05c832708fe06a48e18fb0863f3b3c1a58ed882cb0df418f80b906763b3c7688ed90062059219dc929064f3eac7d0847923850c7e70d89291bf909ae0a38704830303846c09098818b03143de8a38818b03140b18a38818b28e456e80a700b206044d08adf0cc6096c55f805912962754062826b15c232dc565426b80ce0164071829d04d62b6c09486d304324352135c05912960994385876d221a101c56540c5957e27545598b39018a2b841358adb0f622b2a135c26b21c1031602c894b04ca1c2c35780c5159509ae1f5826a8303275402c80e3014e2afc56e8adf129609041218a391552019c392818115b6459c57082a5061e2ce461183c307d62b64925862c861f0a946c3833b03de2012183c5890b0205f2181c7bb019108d632e91f8845b07cc0f090a10459080e2d48202800f001c11a4301800e0c9a0c3c007030d00e6003803885af001c25942d5800e0c02077c00701dd0a8e00382a282c3001c0b042c1800e146215fc00709e50ade00383bc856b001c27742b3800e15da158c0070f990a9e00386408543001c1534043800e010a147c007093d09ee003841684e7001c1fe424b800e0fc2118c0070e8908a600383ce844b001c1d54203800e0a3a09ec0070279000600381e5000107f602c809283f3016490241c7881205148f2909b0da106f60a381f70a36027415f826482f7390465b8a3282ef0b5c50141318a4e0dac26284bd037a0e42064c13104b60322069c5810b1211a2064c13101a61fa406440d380ce04c2064c0d302620164053819702ee2ca40bd8b09168e067c5078b7f0a2e14c45ba842b01920db40e784988193034c1528497019105de069813100b2029c0cb817b02ee25d44b3895b0cd6067c019891f1312145c2988143130e10ac0e381cf13220a9406441cf82860aa42ee9089081e09ac879822909c1071e07c80d30ad6125c24c85dd1ca9065e02c80e30df505de05381f702ee2d243de813082ef034c098805902ee0a940cb819f0193038c064419f85421d620cbc0d3026216042c480a902f905ee69081790c9a1d620bbc0a703ee2c4c5a585dd0cc616ac01989f3028203e45a58b3f10723952098c13100b2029c646413186de04c453983c514dd04c653b8131099a05da098ca7700b204c406986770a4e0b5200dc671003505de53b80590263193c64640d3814e04c402c80d28263058c0984175888e007a0b1c4d11ec904d61b984d101c64822085c4cf021504c640181ce80f7187403d4129853a02fa08ac3fb058103460d7827b025e071a067c17b0229)) (q (ReplayFast.packedGroup 6 0x10945b9815d02364474096811f0ab6434c32690ca823f04bc215842516e60be41b1411b814a1094041807f02ba44cc5938b7d00c615ac31b811f023618cc09b415d814a1084031861d0c42074a09dc083014a01fc031842505ea2df409d815d0c160fa40968425085606145b9415d80fe0294041842516fa108409dc5ef084a2c9c031856b0c6e047c08d8633185a04de5c981371419020e2138425014a10ac5d3807f06d2020c5c640f1a0a20352052c0790856109c02c8365014a26549358a16814b0d940a8805900fe018c2b586370856047c08d8633010613dc5028b6d16ee3954145828516460864920408380ca01e419f834b01c636ba03fc0a506ca029404181fb00c6087410f813b01764904078908b00fd03c6031856b0c6e10ac08f811b0c6610a45cc8a15174a04dc596407f80fe020c0b080a5085610a49068b6e814b01fc0418161085610945b9835906ba01fc041816100ca0b8403180f124420f7c1968425117e0bd403191ab04520294241833081e30d6403f808302c2358c17a408380c60c9c364821f039101fe03f836500fe018c3a3806500f2109c214842501062e1c5e08bab06960cb41b389570389020e03f835900c61d1c6b1407f83f6018c3a3807f01061b2442f926f0aae2f9c10f81d080ff020c1c2807f01e210ec21c82050896131c0c340f180c6019403c842b084a2dcc185834b02ba03c2102c06300fe1b241c2828300ca01e42b586370856047c08d8633082a0dfc18580f106962db45028b2316ee04de1458e5481e301e403280291b8634c46ef80d5072e43fc09b408380f203c404141fb8432018a0e2c3971b850586032807906960d246ea40f1885610a41b88365142a2dbc044899280cb01e40328305061a0e4c0788bf282bb121c10789f081e3018c2148425043a34dc63e806d8b82057491a406580c601948228d5280cb018c07380f1090605b439386c702c235c403685471ab213ac92189570c12187c3098065044a2f4c8c6867506b60a9a0b6c31506f90586073910b18f903c60738d6b195e1c9c36380f080db1c8439687270d8e10ac213806d065611048368c7c81e335ac5da8c7c81cf4114031407980c601e48228c3680f301e462783a10852109428487510e2e1bb460e407980f230f402c8017084e10a40738c5508e203c43a587511de61cfc38b816118920e5c17380050705058603191a90ab648841d7925b07ae310c19d806f18b6309c243861d02c2152490540f181ce31540318429084a0f2c2e0816c81cf01e41858c3c80f3039c5ee80790e961a1c657835080f3039c5ee80f1185e03b4176806300b2005c214842507920f2c1cb85ab0b82312462a91a90ab60f6424191ab0462496c5f3803900f207ea073c02501ce0c520b6c21d185d03562aa80d5071104de23882e681cf18e435c406380c60c4c18880e70d0e0c1409b91b7181d04de03180e70d0e0bac2358305062204dc18a8d8f085210946578c830b6e42b40aec6c50ea60f2a073c77d0e961af40318313062204dc175846b01ce42b403182eb08d60c1418881371936304464140e78852109460785b70795018e09b80e700c60db48fd406381ce018c0ae8025040a0cdc09b8c9505d23282031c271186e04dc19b8d7101ce35940e28d5900c649820aec06301ce09c419b813702ba30dc6b88d6502da07149308d58838b0d043af416d82ba039c1c8415d826e0e940e2806301ce0cdc0ae8dd5192a00ac1b592611b45057619b813702da304c650802b02ba0c5c6ef416d826e11ec1a3816c838b04dc23d80e704e20cdc62d8c4f068e0e9c0b6c4130ec61c5c171406381ce0e1c0b68063066e0712031c27100c62f721c3c0e7070e0e5419b8d71026e039c6b285fb08ea0e6c3d086c7066e35c409b90af18f90e6e2bc85750aa616ec8ee439581ce0e1c1c8d1fb026d0e1e1c8838685d311ec1744391826e0e9401281371922057438887170d0e1d8c18a83911b120c2c6e74391868e104a1c3c337026e324438d83298d8e17f465041c581962fac0e280c885d30d1c1748412838b30241a38c1282db09c461b80cb17e505ae03b80750389039e073833706da35c40b681370856109c02c81d706a6024c5f98c7d1ab201a426c83290655039e09b833706da35c423a8d5f02d6472439f879b01ce1aec6a540e782da0db409b816b1abe47243a1872d066e35c40e08ce900de356403b907517e631f401180e686fb0c5c5f9436d80b204dc1b6833706fa304c1c3833d01922faa1c3c13706da0df40b6926117fd0df61d28429084a1d34648436d826e0e9418b830d040a320c6198c9a82db09c40b68c3686d70cec394877682db09c460e827100560cdc62d813706d62f740b68c9086d709c409b802b074a05741a8c31718a90ca6830814c86031094180836c82db1c6c363816c86030d945be42f5885210945c34271866e09c417a8d7100520dac6ca8337026e0e941948bb31bbe1c4418b868706f90bd619b8137060a0c441898d951bbe304c2db9251194109c609b842b08521094138830506220c4c1c3830105ea16dc1e3874b0e9e1a1c7798761195e2bf41c8835085eb10ac2148d8f181e00c417987270e461c8436387630e5a2bf417a8391869a104a180c42b08520e4439183950602363a1cac429084a16dc65783c7238e360a1c8c429084a) (ReplayFast.packedGroup 6 0xfec18e400f854a003a05dc05901dd02d67548111041502360468a9b223629dc05a81e7011a2a6c1b8808d1536041c14280b5153e24fc07180bb152e03ec354873505b207ba07dc08d1536272c083828514d2038c05d8a9701f60a1c52c91a307d6043449f410794d2023454d80b5153e07a449f810708ce07be1b28a7c83d302341b88a9a816b02341b78a9a811b272c0468aa3016a29640f48a9f0bba0a2c0a281fa83d3272c05a8a5901f20234551828b0cbe0dcc102893e816b29dc05a8a3f011a2a8c4e58059127e027c04d8a9f22f234b427c40b5811a2a8c21a84ed13960b3453481e7051a0dcc49f80b5224902364e58435011a0af40f7829d00b224fc10782ef170a03d454b81e9108a1da4355810d14ed083e0468059153e24fc1af89ca83df29dc4e58a87080629640468a9f028a42cc3b486ab00b2041c20d8bd914d102366968a69041e29640468671086a211c2f1870f073e162415285e90256438c15b81ef04560854344420f939619b41b9820f127d08ae080838e841f0a1c107410182021b4a112c5a5061d083e07c8205891629da0fdca77026310148e5412f80b240e205ac0b52072211c07181af222a04bc14c8afb22ea04c436d41e79546272c0fd837103cd07ee54f8a69127e32dc53b41e7953e272c5348aa31536459c02c893e83bb0a948f19163045616940f741d7866e47d2094c0930251074618881cf86260724064904510ae069453b41c9862241142e941b788ae0ad40db415787a6055a0e2c5030469064e255819c830f036488641858a3a1a7c352909f0f2e078429e816f2381060e28e809b03ba030c352879707b614f43318b6a82db0b0c896887082d7382c90a8dfa82c3103c273415f925e294c0fb8a5682bb05e40cd40198b0600620acc14b03cd054e0648e08829f17644298cee82770b5c0e8410180ba040209bc10f08b627f2099c7a721f9049e0fc821f0395048e07182d2823f0184825411b844a0a3c18c410b80ce1b4a049c37101c501b604980e3154900162a58317041e03542938373002e0c2c26284bd06220d9c1b7810b036206cc234800504e601b4369809304f2108419a80ac82170dcc88a81cd024e04cc16040f1855a0aa41558af481cf0a342c740d586e6038c26682dc804b46f401240cd81ce033450483c1140d033606680d5029e095c84c40e79422039c32789f281cf28440858a0f01e210d40738a09077e281a085c9c1142220040858267142103c65088a0d138203ae1b2804584ce019c12c84d3052e43f48228045063103364f980eb1422166c066911904ce2702075c0eb141a0f1450340eb83261ee406ac0671381033602c891f141e166c02b82ed01ce054406689d306ca147404d8a0501aa0d5a073c0e100b2247c02b82ed141a039c84e8a0481cf051c33580c9013a146c3738877212e22dc39e84ab0e1a099481282410c02202c50940cd80ae0bb42cd8059123e283c0a880cd140a1b9c06ac1810e7a09042e340cd82b619e48c380570a620afa065c08904d502ce68e893a815b1fe424d8b8b077e2e42052cc5103c5020e00a875680ff1334107852280f7060c12640758b3a201a037c2fb1d9d01b622f80b280cb05442af4063815a498a030c1d500c21b62001c003039d010e0018778807f000c8d3402580061ad2006c0030ee90016241824b08d1000e0018065000a003407680e702d631f45f9872f00460562006c1fd00c90016001805900ca024c032806300e201cc1188219235241140b58d5f01e2347a001c06500c6000c2ad90d3000a0544006806302a2156c8698059002e007c10e9099007200fc075400d80e201cc118400580ca018c02c80172442003410c80050246053c10f9241004a007c03b807500861cbc36b86c70bfa31c463c8c89171231aa021c06500ea01dc031842500861c0488e861d0395010e6a7806f19c900966598064801b019403881fc800b019402c800500e6024a002c0630ab608c48694003800600ac0328063000a00341d08db700b2498403d8d9f0646370a006c429084a1d343764005885210941cb800d0791000e00280031935003621384290e961d4439f871715ee0e02001c0030616320a002c005001a000c1868c82801b0014001830d2362360a002c063000a30141cb8be10dda1c4439f80d504322fba002c4710852109401280050e9a0b9a002c063085210941cb821d191e01b469e40038006039c176831900ca032c0eb80648007000c0738317066e304c6b8831506521c9a001c31701ce01940018bf3062a1c84396816b03f9000e0028003008600341d083470601010e0018477000a019418a86870e221ea41a380431b3e01e603b81fc808701e4018806500860d4c3e38c888087018c0af80651b4601dc9108093003e0f7c066804280f30c54393869900ca01fc041835300f1020e18a87270d32054c662407f862a1c9c34c800502a6332a03cc15319a100360328c0518120d4c5ff4003885610a423b833d0676000c77982f30e223672002c00500c601e406a800c80f31d0482b800500c64114657816d1ad5003610c90451a3d0016215842708520e5c03c8383070200140064079885610a43a0868b20ae1c5c17882f3087e0ce2006c00d08861cdc179406580ca01e403f8083067e0d2c19b8dae8107018c09d855b21a6020c052807f0856)))) (q (q (q (ReplayFast.packedGroup 6 0x1b8203dc5d300030004030c21700d9000603d84830afe0004030875880f703cc03d822103821f6c36e40f38b0a0a94110407b866e0c5c0e9821f00f61f6c3ac407b839a06c40d384b50c9e01fc24e807b1b2203cc09f8151056a00940af804f09ce0b0611981f7137d060e1058a5c823f051c0c14109860a3ae200bc0170211016602c811e857f016492a40d580b2035215ec0590c61017600b805c8203005c0804083802e020a107c059041d034e00b80d2836f005c0db415f80b2057a115c017045504de02c813684d3005c13440b380b202ca15bc05907c1080602c820080c7016403142b580b20eea159c01705b5066602c81988033005c00c42ad80b20b02050c05901410aae02c832e82e701640b942a780b2220a150c01705650a6e00b82a08117005c045428f802e1f62145c05908b50a0e02c868c8503005c3c1427b80b241e213cc0170e3909ce02c927c84e301644d0425980b226a2128c0591365093600b85288497005c2b4423f80b2251200fc017003d08ee02c892a846b0164496423380b22452118c0591261084602c892e840f005c234420580b2245a0f3c05912a9078602c8948839f01644a341c980b2253a0e2c059126906e602c8936835701640dc41a380b224ea0cbc0591299064e02c8952830b01644a0418380b2248a0bcc05912a105d602c898282df01641bb401780b2005a0abc685069a206a049c337242101b6040805900d90006049849d0001024e049832480eb19dc19b8c772182441403a4155866e482209dc46d00420cca03ec33703a601647a580c900fa4984005407d866e3f6a039c07300fa073209ac3370fcd049619b837324a903fe53280ff14c5048e25582410b8231dc046411f9262449449d411388120dea081c059002e05d2014ce5f1e7a00a479f8f430c0a3cf2077c25f0391033e02d819f0cb6033a071c131019903860058da681bf069404640018b8615fc000823b023d03561188aaf024a08c458e40d1863e393a061d1350163016465940938b3a4172043c29d2345020e3ef90c0806709ec16b81cc805b038484e400f801e096c537400f8192003c184815502ae10840e886a2801f29bc00780c5006600b45bf813501aa45b4140402d8066020c537800f018a01640338535110a0ddc016904b0ede475a019ca6f001e031402c898900ce2cfc19b80c900662dfc0438d071e862db429880b1110e4984091408781922cfc02c8989028e29bc19b803316fe258c385873b0e0e1bbc00780c51e8a019c70484ab08da068c0e7816f02f23cf458381190b2a00c45bc81ab0dce0be45b6400f81922cfc00780591312051c537833700662dfc4b187090f261474335853d019201644c48a6f066e003c0198b7f0a3a2cfc0a389630e06427c3da816f032500ce064853509a207447a18f451e7a141c0f3400f94de019c59f80c9001e00cc38587030e121a9484f8793010e13c41b3816f22222db2043cb3f01062df433680591312026c0648b7f0a3a028c0f0875b23c214f4066808708da0cca041ca6f0e4a03ac140403380b226240a380c9224e44b45be836f16fd003e02c8b3f019a00cc1468b83001e039414040578ad60f92026c05904be003a012c9c9150a0134546802507820232012c04d151a2a1401283bf1531009602b82412236056c0268a8d00b224f41b2825314f6293404e80db004a003c550402580b224f453a808914ce0aa41f581410bea1984146841f197a020c0124057a236299c0ad8151009a016449e8141150a097c1b28a7b14ea027404480571542107c330828d040a32f4041c0f920f2031c52b405789ee161411e838d0622114a026c05702a201342cd825f0301013602b911b02a203841088093048226645d68d870b4e013482680830152040a049c059127a015c88d8a6701262a84542840f051a353438586af0226022453a409380ae054402c893d09ee29d454a836501de29ea02bc05715422a6454283c505a2023202bca990cbe2a1420180e100b224f40a083c5011a42748c3805714f60bb404e88b722fe147c52b8a3d053235440d7843d01a1024604980590de204ec44a80df028220a412082810112060c5dd80c3032e2c5c0e2829b054a02a4183856501c60242061c18317760a0441480670185060e09d836f1129024e41480670276225441481831776024c06f80590de20a0465b81d7053504ee4148185030604ec5dd418580ce20a20c1c4d1233d030e02c86f101be02240a080c5013620a41208cf901860614331866b16b1024e02c86f103ee19ac4148241010a024c062809b030a30fa049c0590482037c378882901520a040cb8cb705360a9418385650126024209dc0df00b21bc421a88290502027c062802d033d03760a0808903050176103805d01da03a400f827b0275018e06e8063124908c68148ab703e225ba09ec21b0176074a021c0f90bba010a081c103027908be7df85d3011904460888ea8844b09441644157880220c40ab4215828202240e2420f805a078a105c20b081627142088a888417082c3fe820f081a2a0a107c7fd138e082e1f590e080cb1b4c4428064840b10446a6828d236907ee17f8df50ff639120f7c5c1011907ae1338296803319bc00c40e5844a2012024c0e50091001e2cc800683d3143411941e788e23162083c3a5047d03ee11781ea81df) (ReplayFast.packedGroup 6 0xa14896870b0faa29ca001c003022626fa001c0250cba000400180e7081208c403581730165000e0018a650227000c0008113036e29ca089c001004a0cdc01ec5030031000e0128365000629b44e181c5196e297a001c6790006117c228857f04d1000e06a85f502b6107c33c815121a6003c00185d523fe044c18b812d0971003e14782b2800716643268001007a009428d85f502b60fac1298679089e003c001403d804a146c32e8231137e01ac04e814101121a9a007c28504562052001c0250cba17d409285030212003c0668a47107e000c07a803d14a90496012883d227e08ca06ac1510b360602002c00501a9048e00282bc804b0014012411d800a05b2031c00500c50466002811c822300140d04109800a0662050c00501410386002826c8187001415540b9800a04ba05ac00504e102be0028258815b001412840ab800a2cea03dc005158901d60028ae280a700145b34051800a2bba025c00502f1011e0028ab6808300145744035800a276a018c005155900ae0028a2a804f00145684011800a2bc2005c00b066e0062005d045062200c4008800b1c9a00c417b8027062637b2013c023060a37347314011a08a00d4188803100160d140158027002248d436286c30d7e1a5c3c6877f0d7201040c483051eb63d8c2db8551073212dc28181c280830c147ac4011868a00d4008804706260624707401180220c4c1828e0c802341141888031001613ec0088040808f0c4c708402b868a0c4482280350062002c0158ec503160422015c1891d75002e82283111cd63b0488586bd0e7e00d40c7800b03123db40158f7907320e2c1098f38806b0c4401a8031a08a00c201ac4fb006a393405a83051cc60c4c1a78dec806b0d3475f8f71060a3d74189834f1c2500c605d802b8626174c014c85701bd006e002816e8033006c7aa80190626385200dcec300323854015801b1e8a0c5c7bb85c11b9a0c347b0401b803608747bd401b874a06d200cc0191d863ddc014801b03763b0a00dc01b208a3dec00c8ec31eee16dc18292511ec1006600c831100350066188830b00323d82014c34f060a3d8200dc0291ef6049c7aa8ec308fe39b41d6823700361bb438d86c720d900a67aa8ec319221c6c363814c80370e941cb8f7b0e8e3dba00ccf550062046423f8ec28027023404883c513dd001603d833703a6086c5a1801b06de00140e880c90026006401a8047005213345d680ac808f004c002805302c6280c2668074806b0cdc29a808f1e823cf47a284d90d4100a600281d100260c6400dc013000a014c0e8830b008e02bc02840058032001400d807b066e372c188816302aa04fc0d6800d02ba00d4210401b866e01ec0a981571f79001600284ab026a058c0f780058036006403d8163066e14d40028311001604447bb80b90401001603d8163066e038400283ac8037006419b807b00260654188815500f600640098337032a0c446e381630245004e00c807b02c60cdc0258313062e055400d8dcb0246004a00dc163062e055488c8d2d061a0c4c1b7807b0a6a03240358a730156006c3fa8177005102ae06680c901ce29e200cc36700f60062028c05102c602ac87c86e1031901ee122807b00ff0cdc09e407b80fe01ea057c163015d01ee0ef816300f60c44061805080f7049410f81e302c601ea0f1c163001a077e2938a8103f906de07380cc835b3d1472f83451e81054e1f581570d0a0d0c7da40fd8b0a06da002c0050019023e04780fd1c41023e04783111c3503f6255808f1c3606947048001011a16dc8228e24811f023c19b8e22811f023c03c8e1d067a054a047c2e109f61f5c0a9406b94ba01160228b49011e2d041e0800e808b00b4035804481270cdc1aa408f94ba4204016406b86ca00b2029c1d100a100b652e8bf1169200b48328092805b05bc5a28053005a2d041df800e80a72fc45a4402189b601ac010805319aa1a4434a86cf0ee6023c07e81ac83b3161414b41b7866e05ac848828103bd045604e8114836700540a8827882d705ac2c28997066e0c820d4c40d0fa900f614c803c812b095c04a416b866e0bf20afc337188d057619b87b6825f0004097413f866e1b6a09bc1e30019000e3308002823f09240ae411783e6045a08ec48305a9044e22781b681e70a2c087811f026d02ce817811d0ad9022e883816a80f7215c04640419d8a39bc7bd910b004e06a43628f570d2e0c141898f630d72385a01ec3790472081a006c337001a0ada009cdc706260382006c001050a023401e807b001a08ec0a0829f054a28cc020866701920d8410582770ade0312006c29f007a01ec009800d03e20a94535407b853e01ea01ec29f053200f2009c00d03ea0094696801322fe02ca009c00d03ea0dbc012400d80020234142829f05320a9403d8231007a010433385dd0026068c00681430cce1c0c3d5811323bd004e14f8012801b000404686f7001a2f942c6859103fe414c11a400d8bba0abc37b800d03b245c203dc9b9137e07c4119404194d629040f88184807b294c51881f10421000603f80010c9e09ea00cc3370ae1000612f807b0002361486080190cf2082400380410366022a00cc0a900fe00048608d850c9e01ec2b581ed2282412c0d381b3003203cc077803d0cb2205415a802502be013c4cf82c081df03bc18c40f3808e)) (q (ReplayFast.packedGroup 6 0x2401c8001018a004456383c121022b02008c051000300240088027050a00d40e7807b0cd200c4023829d13a2021c0004031801200d401c8267006207645644031802200c40134035807a0a4c013c0110072010401382630082004401380810bea00d40fc8009018a09f48c383bf1581010600880090082012c56440418072098c008809f00e9004601c80091586014c01e40098082019c02f805700ea01144ec82b9015e219443481c9002219ac062808911260394555824304ca1c2c35786a5159e103400480f702190226020806700ea01140e482b9015e27640628147023a1c2c0d48ace80bf019c0208075008a072402f801080cf02240628011007202541e0825b02a2019c84c89d7032e32dc5664095802a054401c825b00ce42641e08ae4811300540208011032627745798cb715a501d65758089008d015e0238aec808301040b58057006a00e4269826703d6042c860821904fd015e0088057008205ac01c80eb15da017e4ec8cb7159d015e02b804102d6079c02881c9040a0a3400881db03c1015e01c84d300ad014601c82250cf2134c12e90c100bd010601c84d3043e0f92018c5f5053200d2008c03100220054020804b854a011404c40318072012c01885f500a2011c392804080a300e40258031049e17d4129859d008205fc0818034809700e41118067009600e403385f5008e0144020825b018a1ee41e080748097134c13380ef197e067201ac035000200f40508ac913be0a1c3d88ad4806b000404a80350095025601e810f0002025404e917d13a102762ee828922ce038a04ac03d021e00042ee82730262078201ec64f013a00f4023c045014500f601c80010d02027457681c90082276410a8ace806b45fc01a4001939e08fc023803d157600040568aae8003000455c8045156a1a0401c403d80022ae400a804515690006000803d1575000655880b3156a08fc0008095139d0006002829f000100f64e7803905be00f2059d145002a2aec4e78aaf008e08fc056ccb7156100f65578047047e005401e8ab48147009c579409982d6022604c8051013a02b406289dd15a6100c33480890165027e013809d13be00e40298abb01f202643328261058e0a142d7409d859600e204cc0450325009e013809d0132078204ec14504090266013804b0f921dc43868205014e009c0e7809d17c5009e01389dd008b0f1406240278132009c05380990072459c022409d886a038204cc089038e025404e81f7066e029c04c8aae813b011c19b809985320ada04ac65f01121024059403d82d60a1444580c4807300e451d8015007a290201cc00d012a01ac01c808d007a29044dc8099224a1bac1438241048628c40ee8a2e8133082c51a403d801a009419b803c812b02545ec8a40812b26e411d814922fa025451840398c9e01ac4dc80c5001a039c2018a410072449201ec03d1469016e19b805b066e025c188806b03f2020410f8299062e0c2c046816504de18bc04c800b19b606540498c30813303242dd8732812f134c3278002812707dc012406b80d6299400a8a6b004a08c44df8a5d042a05ec52980c714c6176c08a836514bd01ae0c189bf00d60094118809314a6443407c87690d560432049c093050a0cdc04c81ca8127025c19b81cb01260266413882b046200940d78a330306061a04bc2990127294c01282310cd226fc043c0f9091601aa041c6690a3a026c051826b0d4a17043cb812080bb14743b3876b0ee2427c81b87930e1a1ed43ad83db0a7604ec1624053852a1bf2000c263000100e6142816a8017002c1d64015802a02ec0eb4015a1c210ec33980150072182c82287250216019c08d909900a60a8a01cc129002a0cdc3398725054a1594313401d887600fc00f4015854a438419b843b0106021c3058119012600e400a805d21320072049c12d055a47d2043c3370ce6189c05f856500ba0192041c3370ce6411418980bf0c4e01942b2406f9d56396c5bd8e8e803b19cc08d801c80a7161406985810a56080a016ca0100a601bc5b1802d16b20ffc33481750112027c56380c7163e03e4817406f94022d240378b1f00a605d410a809316d501be029806f16d62d240ba80c7158e3904500406f820a17cc1678673082a36d40438c81219a0a7428685130ace1b24314824d054246a202dc15f053e0afa02cc2e101a201e4037404d843e0172024d04b02b219348a5403f802a016c13c40098112030413580970132002466a40218e061bdc38586a50eb630fc0108cb0800f090401f86d3110a05440d9801f000e0ac201fc241014e000c009400f8482221405380030fe6003c125801f21fa0124095400f84820cdc00780a716060a14152802500061fb404882a7011a206432e85dd0ade050409c400f85322c0a003c1710362052a001c0250002000c00780f3022619a401f858501fa05ac308861b047a1f6c1f58285000e12ac264829b00b2308c2da8ced14be18d428e8a3303d20a7418d832d01fe294a01fc003007e082c53c403f800629ac0078113004a0614424884d0cd203cc0008437224a0a1440a80d90202020c8f48a40801f000c12980d506ca01340c28a9114fe294453c809d01b627340128a6b0cd60aa40c280010286022465e803f050a205407a91bf06f2003a089c001004a03cc0d18a65138e2a7407e816b07d6) (ReplayFast.packedGroup 5 0x2025c1d5026d01260ea80b4808f002c6a3404580163422020c17d000100fe0058ec0807b002c756403980163b3a01bc00b1dad00d60058eea8067002c75b403180163802017c00b1db100a60058eb0804f002c6fd402580163aca011c00b1d8900760058f0a8037002c77d401580163b8a009c00b1dd900460f7807c80170cdc15b800b027a005404b80090022221400981c10162006a009c00b027a004400a81cd014e0c4404b805b001212740f28133029e214c0098164802b005410f82b68037002c0308048802b04f400580610442005406482a5053e009411785030505005609e85d30035002e19b8015057e005405881c104b600440d2809703361274188807903fa087c0348071004e007400580650321002e12d8011034a0c4413781670d7a1b3c00584cb03aa05f42a78023178a3702011c25b0022002c0478dab1c0a041c703401d841e048a00ac337003a3d940058311002200540fd819500460d942b84027801600441064023a3ea108200ac0c9002900660328151007e09d200ac00b0022022a006c41f002a1062005c33700160c2c7b2400b8032049c0058fe9004609bc0b486c50d2e1c6400686b91922403a00cc019003b087c0e9401980163fa4011826f00de05a436286970d1e0062006c6b91fc5002e00582bf03a6002e7f4802312f61b1438c86970d7a1b3c12d8011043e002c0e081a5001a07540fe807900d22f1400e87ff19223cd200ec6b906163cba006c25b0022002c0cd81a5093a070403080790162132c07d81908017096c008819b039a1dbc0e681a7054a0a6414f8fe9004625ec362869719b2003400582270f82028403184e7000900360e6829919b200040d382a5053e087c1428fe9004625ec362869d0d2e1af4779825b125200a400e800d0605007635c8026801b0fac1528299053e00dc00680690039009e0138f4e80530004011897b0d821e2423c825b1d2239cc7308e870b760284002906b048e17dc08b4027837e2bf2010c5370049006e014801181da03a419b8033002d002e0e68cd90015003607980af0142018c1ba8004801300240068337014e0064046806b0002006c0848011139a0234035802506ca29fc53c81bd0b820372008c147004a140c066882f10660a34008401b8012003419b80a700320234000801b021203cc012806b0cd6020c02e804f2219006e004800d066e044400c4009814e003400080150012026c00d802500d619ac046812b24ae00841e289c714e6292c065402181221122008c09b0cd60a4481285c108da12b4639822d221e00bc0104009802a02340d183c50371000601c8001001200f414982548013))) (q (q (ReplayFast.packedGroup 3 0x1c14c8337039a02940d380510032012402d800500ae03cc0b0400780d604cc003809320c606aa005c07f0012000c18883370072002c0644009843e000c03f8311066e09bc01280270066008c2dd8c91074a1c5c3c69223042e00a2001c0a7001200442e9804d034a000a008c25f001300447b280088023005c01082411eca01ac05c82bb00ba087c00840178042090419b804f007e170406f822900e6005a010c3371eca01fc012802f004200da004c1d50011002e00580588003033c000400583aa0012030c11f0001017e0cf800080bb002c172405b83aa018a02bc1d50141014e0ea80e080a31dbc000404f8152) (ReplayFast.packedGroup 2 0x17c02080f10122007c28b854f00d201dc06480450616083c00690fd01ae004400e83a5006900460238017002600f401880150b762f1401d80c3005a1b5424985f90d2e015401880b7017a48640084017867a0e9400d4011802600c42dd80b7018600ac02180aa800b01fc001809700120a9410b849d0016)) (q (ReplayFast.packedGroup 1 0xc24e8217001201fc04b800b000e0014000804b0032014a000c1c1010a000c265800b00fe00244428311066e087c13782a505320a1404b80610002) (ReplayFast.packedGroup 0 0x29c001831700da01fc10b800b0002066c874800e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25681 : (runProg 6 (evenMask 217) (s25681,get4 s25681 0) p25681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h74 h76 h82 h86 h88 h90 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u76 (R u74 Z488 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z497 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z499 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z501 74) 76) 90)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4154 u78 78) u102 102),Z7768,(R u1 Z3 1)⟩,⟨Z1247,(R Z5146 u78 78),Z1247,Z1247⟩,⟨Z2360,Z6000,Z2360,Z2360⟩,⟨Z3197,(R Z6754 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z239 65),Z4456,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1497,(R (R Z5292 u20 20) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2568 113),(R Z6198 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),Z6983,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4706,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1800 100),Z5604,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2761,(R Z6358 u88 88),Z2761,Z2761⟩,⟨Z3613,(R Z7282 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z952,Z4856,Z952,Z952⟩,⟨Z2104,(R (R Z5800 u102 102) u106 106),Z2104,Z2104⟩,⟨(R u90 Z2998 90),Z6578,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3795,Z7582,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4196 u20 20),Z7852,(R u1 Z36 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z5176 u78 78) u106 106),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6038,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3222,Z6826,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z328 79),(R Z4528 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1539 90),(R Z5311 u20 20),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2633 113),(R Z6227 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,Z7025,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4761 u78 78) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,Z5662,Z1885,Z1885⟩,⟨(R u127 Z2834 127),Z6412,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3645,(R Z7400 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R Z1020 u82 82),(R Z4886 u106 106),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u44 Z2147 44),Z5824,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3849,Z7643,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4240 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1394,(R Z5221 u20 20),Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z6070,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z6873,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4608 u102 102),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1629,Z5458,Z1629,Z1629⟩,⟨(R u100 Z2683 100),Z6260,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3491,(R (R Z7212 u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),(R Z4783 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1932,(R Z5719 u102 102),Z1932,Z1932⟩,⟨(R u104 Z2888 104),Z6482,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3699,(R Z7504 u88 88),Z3699,Z3699⟩⟩,⟨⟨(R u86 Z1110 86),(R (R (R Z5064 u20 20) u78 78) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2245 44),Z5853,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3091 44),Z6666,(R u44 Z3091 44),(R u44 Z3091 44)⟩,⟨(R Z3980 u78 78),Z7687,(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4350,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u76 Z1437 76),(R (R Z5261 u20 20) u106 106),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2535 113),Z6099,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),(R Z6949 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4652 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1712,(R Z5493 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2717 49),(R Z6294 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3543,(R Z7248 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4835,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2010 104),Z5747,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2953 113),Z6548,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3745,(R Z7537 u88 88),Z3745,Z3745⟩⟩,⟨⟨Z1154,(R Z5116 u78 78),Z1154,Z1154⟩,⟨Z2342,(R Z5963 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3140 63),Z6704,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4030,Z7738,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4164 u78 78) u106 106),Z7784,(R u1 Z7 1)⟩,⟨(R Z1260 u26 26),(R (R Z5159 u78 78) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2364,Z6015,Z2364,Z2364⟩,⟨Z3208,(R Z6794 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z262,(R Z4478 u102 102),Z262,Z262⟩,⟨Z1504,(R (R Z5297 u20 20) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2573 113),(R Z6203 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,Z6995,Z3320,Z3320⟩⟩,⟨⟨Z691,Z4716,Z691,Z691⟩,⟨(R u100 Z1848 100),(R Z5622 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2778 u22 22),(R Z6368 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3617,(R Z7291 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z964,(R (R Z4869 u102 102) u106 106),Z964,Z964⟩,⟨Z2109,(R Z5804 u102 102),Z2109,Z2109⟩,⟨(R u90 Z3009 90),Z6587,(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3813,Z7596,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4210 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1345,(R Z5189 u78 78),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3226,Z6835,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z340 79),Z4540,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5436 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6234,Z2645,Z2645⟩,⟨Z3451,Z7034,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z745 79),(R Z4767 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,(R Z5677 u102 102),Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,Z7434,Z3661,Z3661⟩⟩,⟨⟨(R Z1044 u22 22),Z4891,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2189,(R Z5838 u106 106),Z2189,Z2189⟩,⟨Z3068,Z6619,Z3068,Z3068⟩,⟨Z3868,Z7649,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z139,(R Z4249 u20 20),Z139,Z139⟩,⟨(R u90 Z1422 90),(R (R Z5240 u20 20) u106 106),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2518 49),Z6079,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z6881,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4618 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1654 u88 88),Z5463,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2687 100),Z6270,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3498,(R Z7221 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z767 15),(R Z4804 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R Z5723 u102 102),Z1942,Z1942⟩,⟨(R u104 Z2899 104),Z6494,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3706,(R Z7512 u88 88),Z3706,Z3706⟩⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5070 u20 20) u78 78),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z5858,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨Z3112,Z6671,Z3112,Z3112⟩,⟨Z3992,Z7694,Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z194,Z4355,Z194,Z194⟩,⟨Z1447,(R Z5266 u20 20),Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z6174 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z6955 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4664 u106 106),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1737,Z5503,Z1737,Z1737⟩,⟨(R u113 Z2731 113),Z6311,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,(R Z7254 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z4841,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5751,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2961,Z6558,Z2961,Z2961⟩,⟨Z3759,(R Z7544 u88 88),Z3759,Z3759⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5127 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2347,(R Z5974 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6710,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4040,Z7744,Z4040,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4174 u78 78),Z7804,(R u1 Z15 1)⟩,⟨(R Z1287 u73 73),(R (R Z5163 u78 78) u102 102),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨Z2368,Z6022,Z2368,Z2368⟩,⟨Z3213,(R Z6800 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u86 Z276 86),Z4498,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5302 u20 20),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),(R Z6212 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,Z7000,Z3351,Z3351⟩⟩,⟨⟨Z695,Z4726,Z695,Z695⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5637 u106 106),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u86 Z2794 86),(R Z6386 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3632,(R Z7309 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z969,(R Z4875 u102 102),Z969,Z969⟩,⟨(R (R Z2134 u73 73) u106 106),(R Z5812 u102 102),(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨(R u63 Z3025 63),Z6592,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3827,Z7631,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4218 u20 20) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1361,(R Z5210 u20 20),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6056,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),Z6845,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4550,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5445 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2669 u20 20),Z6244,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3458,(R (R Z7202 u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),(R Z4773 u20 20),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1918 u102 102),(R Z5690 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6443,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3672,Z7450,Z3672,Z3672⟩⟩,⟨⟨(R u86 Z1052 86),Z4900,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2230,(R Z5844 u106 106),Z2230,Z2230⟩,⟨Z3075,Z6624,Z3075,Z3075⟩,⟨Z3878,Z7658,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4326,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1429,(R Z5246 u20 20),Z1429,Z1429⟩,⟨(R u113 Z2527 113),Z6088,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z6907 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4632,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5478 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2692 100),Z6279,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3519,(R Z7229 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4810,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1950 u40 40),Z5730,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2920 49),Z6534,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,(R Z7525 u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z5091 u78 78),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2318,Z5872,Z2318,Z2318⟩,⟨(R Z3120 u108 108),Z6692,(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨Z4008,Z7706,Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4364,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1465,(R (R Z5280 u20 20) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2544 49),(R Z6183 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),Z6970,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4684,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R Z1786 u36 36),Z5507,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6318,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,(R Z7262 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R Z938 u20 20),Z4847,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5791 u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2986,Z6563,Z2986,Z2986⟩,⟨Z3764,(R Z7561 u88 88),Z3764,Z3764⟩⟩,⟨⟨Z1190,(R Z5136 u78 78),Z1190,Z1190⟩,⟨Z2351,Z5990,Z2351,Z2351⟩,⟨(R u127 Z3165 127),Z6721,(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R (R Z4122 u20 20) u78 78),Z7756,(R (R Z4122 u20 20) u78 78),(R (R Z4122 u20 20) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4184 u78 78),Z7813,(R u65 Z27 65)⟩,⟨(R u90 (R u74 Z1324 74) 90),(R Z5170 u78 78),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6028,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3218,Z6817,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z305 15),(R Z4518 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5307 u20 20),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2622 113),(R Z6222 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z7010,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R Z4755 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5658,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2808 63),(R Z6398 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,Z7340,Z3639,Z3639⟩⟩,⟨⟨Z1016,Z4882,Z1016,Z1016⟩,⟨(R u44 Z2139 44),(R Z5817 u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3049 127),Z6598,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3832,Z7637,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4228 u20 20) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1389,(R (R Z5215 u20 20) u106 106),Z1389,Z1389⟩,⟨(R u104 Z2494 104),Z6064,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3247 63),Z6860,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z365,(R (R Z4596 u102 102) u106 106),Z365,Z365⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨(R (R Z2673 u20 20) u36 36),Z6252,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3465,(R (R Z7206 u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R Z4778 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z5704,Z1923,Z1923⟩,⟨(R Z2880 u40 40),Z6456,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3684,(R Z7498 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u86 Z1059 86),(R (R Z5058 u20 20) u78 78),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2238 u108 108),(R Z5849 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,Z6660,Z3086,Z3086⟩,⟨Z3882,Z7677,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4340,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u90 Z1433 90),(R Z5256 u20 20),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2531 113),Z6094,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z6914 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z524 15),Z4640,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5488 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6286,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7236 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4827,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5736 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2943 113),Z6539,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3738,(R Z7531 u88 88),Z3738,Z3738⟩⟩,⟨⟨Z1133,(R Z5098 u78 78),Z1133,Z1133⟩,⟨Z2328,Z5950,Z2328,Z2328⟩,⟨Z3124,Z6699,Z3124,Z3124⟩,⟨Z4020,Z7729,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4428,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1471,(R (R Z5284 u20 20) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2548 49),(R Z6191 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),Z6978,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4696,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1796 100),(R Z5591 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2750,Z6346,Z2750,Z2750⟩,⟨Z3591,(R Z7270 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z948,(R Z4852 u106 106),Z948,Z948⟩,⟨Z2083,(R (R Z5796 u102 102) u106 106),Z2083,Z2083⟩,⟨(R Z2990 u26 26),Z6568,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3773,(R Z7565 u88 88),Z3773,Z3773⟩⟩,⟨⟨(R (R Z1203 u20 20) u22 22),(R Z5142 u78 78),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2356,Z5995,Z2356,Z2356⟩,⟨Z3188,Z6729,Z3188,Z3188⟩,⟨(R Z4142 u78 78),Z7764,(R Z4142 u78 78),(R Z4142 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4156 u78 78) u102 102),Z7773,(R u1 Z4 1)⟩,⟨Z1254,(R Z5147 u78 78),Z1254,Z1254⟩,⟨Z2361,Z6006,Z2361,Z2361⟩,⟨Z3200,(R Z6761 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z244,Z4458,Z244,Z244⟩,⟨Z1499,(R (R Z5294 u20 20) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2569 113),(R Z6199 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3316,Z6986,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z659 79),Z4708,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z5605,Z1817,Z1817⟩,⟨Z2767,(R Z6362 u88 88),Z2767,Z2767⟩,⟨Z3614,(R Z7287 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z960,Z4857,Z960,Z960⟩,⟨Z2105,(R (R Z5801 u102 102) u106 106),Z2105,Z2105⟩,⟨Z3002,Z6579,Z3002,Z3002⟩,⟨Z3799,Z7588,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4206 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,(R (R Z5177 u78 78) u106 106),Z1341,Z1341⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨Z3223,Z6827,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z331 79),Z4532,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u86 Z1541 86),(R Z5312 u20 20),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2634 113),(R Z6230 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7026,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),(R Z4764 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,(R Z5672 u102 102),Z1892,Z1892⟩,⟨(R u127 Z2837 127),Z6414,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3647,Z7412,Z3647,Z3647⟩⟩,⟨⟨(R Z1021 u88 88),(R Z4887 u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u44 Z2148 44),Z5825,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3061 127),Z6615,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3854,Z7644,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4242 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,(R Z5235 u20 20),Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z6071,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z6878,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4610 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1630,Z5460,Z1630,Z1630⟩,⟨Z2684,Z6262,Z2684,Z2684⟩,⟨Z3493,(R (R Z7213 u82 82) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),Z4800,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1933,(R Z5720 u102 102),Z1933,Z1933⟩,⟨(R u104 Z2891 104),Z6486,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3701,(R Z7509 u88 88),Z3701,Z3701⟩⟩,⟨⟨(R u86 Z1111 86),(R (R Z5065 u20 20) u78 78),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 Z2248 44),Z5854,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3099,Z6667,Z3099,Z3099⟩,⟨(R Z3982 u20 20),Z7688,(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4352,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1438,(R Z5263 u20 20),Z1438,Z1438⟩,⟨(R u113 Z2536 113),Z6100,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R Z6950 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4656 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1733 u36 36),Z5496,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2718 49),Z6298,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3547,(R Z7249 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4837,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,Z5748,Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6554,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3746,(R Z7538 u88 88),Z3746,Z3746⟩⟩,⟨⟨Z1155,(R (R Z5118 u78 78) u102 102),Z1155,Z1155⟩,⟨Z2343,Z5966,Z2343,Z2343⟩,⟨(R u127 Z3151 127),Z6706,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4032,Z7739,Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4168 u78 78),Z7791,(R u1 Z8 1)⟩,⟨(R u90 Z1262 90),(R (R Z5160 u78 78) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2365,Z6016,Z2365,Z2365⟩,⟨Z3209,(R Z6796 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z268 u22 22),(R Z4480 u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1510,(R Z5299 u20 20),Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z6204 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,Z6997,Z3324,Z3324⟩⟩,⟨⟨(R Z692 u10 10),Z4718,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5623 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u86 Z2783 86),(R Z6370 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3618,(R Z7292 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z965,(R Z4872 u102 102),Z965,Z965⟩,⟨(R Z2130 u106 106),(R Z5805 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),Z6588,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3814,Z7604,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4211 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1350,(R Z5190 u78 78),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6050,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3227,Z6840,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z341 79),Z4542,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5439,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6238 u88 88),Z2647,Z2647⟩,⟨Z3452,Z7036,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),(R Z4769 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,(R Z5679 u102 102),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z6438,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3663,Z7440,Z3663,Z3663⟩⟩,⟨⟨(R Z1046 u22 22),Z4892,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2191 44),(R Z5839 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3071,Z6620,Z3071,Z3071⟩,⟨Z3873,Z7650,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R Z4250 u20 20),Z141,Z141⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5243 u20 20),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),Z6882,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4620 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1655,(R (R Z5474 u102 102) u106 106),Z1655,Z1655⟩,⟨(R u100 Z2689 100),Z6271,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3500,(R Z7226 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z768 15),(R Z4806 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1943,(R Z5724 u102 102),Z1943,Z1943⟩,⟨(R u104 Z2902 104),Z6495,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3725,(R Z7519 u88 88),Z3725,Z3725⟩⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z5071 u20 20) u78 78),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z5864,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3115,Z6672,Z3115,Z3115⟩,⟨Z3998,Z7696,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4356,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1452,(R Z5267 u20 20),Z1452,Z1452⟩,⟨Z2541,(R Z6175 u82 82),Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R Z6956 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4668 u106 106),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),Z5504,(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨(R u113 Z2732 113),Z6312,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,(R Z7255 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4842 u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z2064 104),Z5752,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2965,Z6559,Z2965,Z2965⟩,⟨Z3761,(R Z7545 u88 88),Z3761,Z3761⟩⟩,⟨⟨(R Z1179 u88 88),(R (R Z5129 u78 78) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,(R Z5975 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z6711,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4044,Z7745,Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4176 u78 78),Z7806,(R u1 Z18 1)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5164 u78 78) u102 102),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2369,Z6023,Z2369,Z2369⟩,⟨Z3214,(R Z6802 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z4500,(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨(R u90 Z1527 90),(R Z5303 u20 20),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2608 49),(R Z6218 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3352,Z7001,Z3352,Z3352⟩⟩,⟨⟨(R Z696 u10 10),Z4732,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5654 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u86 Z2797 86),(R Z6388 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3633,Z7321,Z3633,Z3633⟩⟩,⟨⟨Z1004,Z4877,Z1004,Z1004⟩,⟨(R Z2135 u73 73),(R Z5813 u102 102),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u63 Z3031 63),Z6594,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3829,Z7632,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4219 u20 20) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1366,(R Z5211 u20 20),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6058,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),Z6846,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z349,Z4552,Z349,Z349⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5447 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6246,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3460,(R (R Z7203 u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4775 u20 20) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R Z5691 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,Z6446,Z2855,Z2855⟩,⟨Z3675,Z7465,Z3675,Z3675⟩⟩,⟨⟨(R u86 Z1053 86),Z4901,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2235,(R Z5845 u106 106),Z2235,Z2235⟩,⟨(R u44 Z3079 44),Z6627,(R u44 Z3079 44),(R u44 Z3079 44)⟩,⟨Z3879,Z7663,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4328,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u76 Z1430 76),(R Z5247 u20 20),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2528 113),Z6090,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z6908 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4634,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5479 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2693 100),Z6280,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3521,(R Z7230 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z792 79),Z4811,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,(R Z5733 u106 106),Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6535,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3730,(R Z7527 u88 88),Z3730,Z3730⟩⟩,⟨⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5093 u78 78) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2319,(R Z5887 u82 82),Z2319,Z2319⟩,⟨(R Z3121 u108 108),Z6694,(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨(R Z4014 u102 102),Z7719,(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4366,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1468,(R (R Z5281 u20 20) u102 102),Z1468,Z1468⟩,⟨(R u49 Z2545 49),(R Z6184 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),Z6972,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4688,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1787 u36 36),Z5508,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),Z6320,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3582,(R Z7264 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R Z939 u20 20),Z4848,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5792 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2987 u26 26),Z6564,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3765,(R Z7562 u88 88),Z3765,Z3765⟩⟩,⟨⟨Z1191,(R (R Z5139 u78 78) u102 102),Z1191,Z1191⟩,⟨Z2352,Z5991,Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z6723,(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R (R Z4124 u20 20) u78 78),Z7757,(R (R Z4124 u20 20) u78 78),(R (R Z4124 u20 20) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4186 u78 78),Z7815,(R u65 Z29 65)⟩,⟨(R u90 (R u74 Z1326 74) 90),(R (R Z5173 u78 78) u106 106),(R u90 (R u74 Z1326 74) 90),(R u90 (R u74 Z1326 74) 90)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6034 u82 82),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3219,Z6819,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z308 15),(R Z4520 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1533 90),(R Z5308 u20 20),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2623 113),(R Z6223 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,Z7012,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),(R Z4756 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,Z5659,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6399 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,Z7349,Z3641,Z3641⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z4883 u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2141,(R Z5818 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z6599,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3842,Z7639,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4232 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1390,(R Z5218 u20 20),Z1390,Z1390⟩,⟨(R u104 Z2495 104),Z6066,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3248 127),Z6861,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z367,(R Z4600 u102 102),Z367,Z367⟩,⟨Z1617,Z5453,Z1617,Z1617⟩,⟨Z2678,Z6254,Z2678,Z2678⟩,⟨Z3467,(R (R Z7207 u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R Z4780 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1929,Z5705,Z1929,Z1929⟩,⟨(R Z2883 u40 40),Z6460,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3686,(R Z7500 u88 88),Z3686,Z3686⟩⟩,⟨⟨Z1063,(R (R Z5060 u20 20) u78 78),Z1063,Z1063⟩,⟨(R Z2240 u108 108),(R Z5850 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3087 44),Z6662,(R u44 Z3087 44),(R u44 Z3087 44)⟩,⟨Z3885,Z7682,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4342 u106 106),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5257 u20 20),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u113 Z2532 113),Z6095,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z6915 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4644,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6288,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z7237 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4829 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2006 104),(R Z5737 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2946 113),Z6540,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3739,(R Z7533 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z1141,(R Z5099 u78 78),Z1141,Z1141⟩,⟨Z2329,Z5954,Z2329,Z2329⟩,⟨(R u63 Z3127 63),Z6700,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4022 u106 106),Z7730,(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4434 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1494,(R Z5289 u20 20),Z1494,Z1494⟩,⟨(R u49 Z2549 49),(R Z6194 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),Z6979,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4698,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1797 100),Z5593,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2753,Z6347,Z2753,Z2753⟩,⟨Z3594,(R Z7271 u82 82),Z3594,Z3594⟩⟩,⟨⟨Z949,Z4853,Z949,Z949⟩,⟨Z2084,(R (R Z5797 u102 102) u106 106),Z2084,Z2084⟩,⟨(R Z2991 u26 26),Z6570,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3774,(R Z7566 u88 88),Z3774,Z3774⟩⟩,⟨⟨(R (R Z1204 u20 20) u22 22),(R Z5143 u78 78),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2357,Z5996,Z2357,Z2357⟩,⟨Z3194,(R (R Z6750 u82 82) u88 88),Z3194,Z3194⟩,⟨(R Z4144 u78 78),Z7765,(R Z4144 u78 78),(R Z4144 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4158 u78 78),Z7774,(R u1 Z5 1)⟩,⟨(R Z1257 u26 26),(R (R Z5157 u78 78) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2362,Z6007,Z2362,Z2362⟩,⟨Z3201,Z6783,Z3201,Z3201⟩⟩,⟨⟨Z247,Z4470,Z247,Z247⟩,⟨Z1500,(R (R Z5295 u20 20) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2570 113),(R Z6200 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,Z6992,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),Z4710,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5607,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2775 u22 22),(R Z6364 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3615,(R Z7288 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z961,Z4858,Z961,Z961⟩,⟨Z2107,(R Z5802 u102 102),Z2107,Z2107⟩,⟨(R u90 Z3004 90),Z6580,(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3800,Z7591,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4208 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,(R Z5183 u78 78),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6042,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3224,Z6828,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z334 79),Z4536,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5431,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2635 113),(R Z6231 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z7031,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),(R Z4765 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,(R (R Z5673 u102 102) u106 106),Z1893,Z1893⟩,⟨(R u127 Z2840 127),Z6416,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3649,Z7422,Z3649,Z3649⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z4888 u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u44 Z2150 44),Z5827,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3062 127),Z6616,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3861,Z7646,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4244 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R Z5236 u20 20),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u49 Z2514 49),Z6072,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z6879,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4612 u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1631,Z5461,Z1631,Z1631⟩,⟨(R u100 Z2685 100),Z6263,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3495,(R (R Z7214 u82 82) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),Z4801,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1934,(R Z5721 u102 102),Z1934,Z1934⟩,⟨Z2896,Z6490,Z2896,Z2896⟩,⟨Z3703,(R Z7510 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u86 Z1112 86),(R (R (R Z5066 u20 20) u78 78) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2254 44),Z5855,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3106,Z6668,Z3106,Z3106⟩,⟨(R Z3984 u20 20),Z7691,(R Z3984 u20 20),(R Z3984 u20 20)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4353,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u76 Z1439 76),(R Z5264 u20 20),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2537 113),(R Z6170 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3270 63),(R Z6951 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4660 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1735 u36 36),Z5498,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2719 49),Z6307,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7251 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4838,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5749,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2956 113),Z6555,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3756,(R Z7542 u88 88),Z3756,Z3756⟩⟩,⟨⟨Z1168,(R (R Z5120 u78 78) u106 106),Z1168,Z1168⟩,⟨Z2344,Z5968,Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z6707,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4034,Z7740,Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4170 u78 78),Z7795,(R u1 Z9 1)⟩,⟨(R u90 Z1265 90),(R (R Z5161 u78 78) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2366,Z6018,Z2366,Z2366⟩,⟨Z3210,(R Z6797 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R Z270 u22 22),(R Z4488 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1516,(R Z5300 u20 20),Z1516,Z1516⟩,⟨Z2594,(R Z6210 u82 82),Z2594,Z2594⟩,⟨Z3325,Z6998,Z3325,Z3325⟩⟩,⟨⟨(R Z693 u10 10),Z4720,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5634 u106 106),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u86 Z2788 86),(R Z6372 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3619,(R Z7307 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z966,(R Z4873 u102 102),Z966,Z966⟩,⟨(R (R Z2131 u73 73) u106 106),(R Z5807 u102 102),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨Z3018,Z6590,Z3018,Z3018⟩,⟨Z3823,Z7611,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R Z4212 u20 20),Z88,Z88⟩,⟨Z1355,(R Z5192 u78 78),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6054,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3228,Z6842,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z343 79),Z4544,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5440,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,(R Z6240 u88 88),Z2652,Z2652⟩,⟨Z3455,(R Z7192 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z747 79),(R Z4771 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z5681,Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6440,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3665,Z7443,Z3665,Z3665⟩⟩,⟨⟨(R Z1048 u22 22),Z4898,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2197 44),(R Z5841 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3073,Z6622,Z3073,Z3073⟩,⟨Z3874,Z7651,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4251 u20 20),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u90 Z1424 90),(R Z5244 u20 20),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2525 113),Z6086,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4624 u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1656 u88 88),(R Z5475 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2690 100),Z6272,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3501,(R Z7227 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4807,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1944,(R Z5725 u106 106),Z1944,Z1944⟩,⟨(R Z2907 u88 88),Z6498,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3726,(R Z7521 u88 88),Z3726,Z3726⟩⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5072 u20 20) u78 78),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨(R Z3118 u108 108),Z6690,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨Z4002,Z7697,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4358,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1456,(R (R Z5277 u20 20) u102 102),Z1456,Z1456⟩,⟨(R u49 Z2542 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R Z6957 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4676,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6314,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,(R Z7256 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4845,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2066 104),(R (R Z5789 u102 102) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2968,Z6560,Z2968,Z2968⟩,⟨Z3762,(R Z7554 u88 88),Z3762,Z3762⟩⟩,⟨⟨(R Z1180 u88 88),(R (R Z5131 u78 78) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2349,Z5978,Z2349,Z2349⟩,⟨(R u127 Z3163 127),(R Z6717 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4046,Z7746,Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4178 u78 78),Z7807,(R u65 Z24 65)⟩,⟨(R u90 Z1318 90),(R Z5166 u78 78),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2377,Z6026,Z2377,Z2377⟩,⟨Z3215,(R Z6804 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z300,Z4502,Z300,Z300⟩,⟨(R u86 Z1528 86),(R Z5304 u20 20),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2610 49),(R Z6219 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3353,Z7006,Z3353,Z3353⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4751 u20 20) u78 78),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1860 100),Z5655,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2800 u102 102),(R Z6390 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3635,Z7331,Z3635,Z3635⟩⟩,⟨⟨Z1005,Z4878,Z1005,Z1005⟩,⟨(R u44 Z2137 44),(R Z5814 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3037 63),Z6595,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3830,Z7633,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4220 u20 20) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1382,(R (R Z5213 u20 20) u102 102),Z1382,Z1382⟩,⟨Z2454,Z6062,Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z6847,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z353,(R Z4592 u102 102),Z353,Z353⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5450,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6248,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3462,(R (R Z7204 u82 82) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z752 79),(R Z4776 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R Z5692 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6454,Z2859,Z2859⟩,⟨Z3680,Z7467,Z3680,Z3680⟩⟩,⟨⟨(R u86 Z1057 86),Z4902,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2236 u108 108),(R Z5846 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3082,Z6628,Z3082,Z3082⟩,⟨Z3880,Z7665,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4334 u102 102),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u90 Z1431 90),(R (R Z5249 u20 20) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2529 113),Z6091,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z6909 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4636,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2695,Z6282,Z2695,Z2695⟩,⟨Z3524,(R Z7234 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z794 79),Z4812,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2001 u40 40),(R Z5734 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),Z6536,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,(R Z7529 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z1129,(R (R Z5095 u78 78) u106 106),Z1129,Z1129⟩,⟨Z2326,Z5915,Z2326,Z2326⟩,⟨(R Z3122 u108 108),Z6695,(R Z3122 u108 108),(R Z3122 u108 108)⟩,⟨(R Z4016 u102 102),Z7722,(R Z4016 u102 102),(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4422,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1469,(R (R Z5282 u20 20) u102 102),Z1469,Z1469⟩,⟨(R u49 Z2546 49),(R Z6186 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),Z6974,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z618,Z4692,Z618,Z618⟩,⟨(R Z1788 u36 36),Z5587,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6336,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3585,(R Z7268 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R Z940 u20 20),(R Z4850 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2076 104),(R Z5793 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2988 u26 26),Z6566,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3767,(R Z7563 u88 88),Z3767,Z3767⟩⟩,⟨⟨Z1192,(R Z5140 u78 78),Z1192,Z1192⟩,⟨Z2353,Z5992,Z2353,Z2353⟩,⟨Z3177,Z6727,Z3177,Z3177⟩,⟨(R Z4130 u78 78),Z7758,(R Z4130 u78 78),(R Z4130 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4188 u78 78),Z7839,(R u65 Z30 65)⟩,⟨(R u90 (R u74 Z1330 74) 90),(R (R Z5174 u78 78) u106 106),(R u90 (R u74 Z1330 74) 90),(R u90 (R u74 Z1330 74) 90)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6035 u82 82),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3220,Z6821,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z309 15),Z4522,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u86 Z1535 86),(R Z5309 u20 20),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2624 113),(R Z6224 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z7013,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z732 15),(R Z4757 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1873,Z5660,Z1873,Z1873⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,Z7359,Z3642,Z3642⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z4884 u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2142,(R Z5821 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z6600,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3847,Z7640,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4234 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,(R Z5219 u20 20),Z1392,Z1392⟩,⟨(R Z2503 u108 108),Z6067,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3249 127),Z6870,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z370,(R Z4604 u102 102),Z370,Z370⟩,⟨Z1623,(R Z5455 u102 102),Z1623,Z1623⟩,⟨(R u100 Z2679 100),Z6256,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3488,(R (R Z7209 u82 82) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),(R Z4781 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1930,Z5707,Z1930,Z1930⟩,⟨(R Z2884 u40 40),Z6471,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3688,(R Z7502 u88 88),Z3688,Z3688⟩⟩,⟨⟨Z1064,(R (R Z5061 u20 20) u78 78),Z1064,Z1064⟩,⟨Z2241,(R Z5851 u106 106),Z2241,Z2241⟩,⟨(R u44 Z3088 44),Z6663,(R u44 Z3088 44),(R u44 Z3088 44)⟩,⟨Z3886,Z7683,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4344 u106 106),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u90 Z1435 90),(R (R Z5259 u20 20) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2533 113),Z6096,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R Z6916 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4646,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6290,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3540,(R Z7238 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4831 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2007 104),Z5740,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2947 113),Z6546,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3741,(R Z7535 u88 88),Z3741,Z3741⟩⟩,⟨⟨Z1142,(R Z5100 u78 78),Z1142,Z1142⟩,⟨Z2330,Z5955,Z2330,Z2330⟩,⟨(R u63 Z3128 63),Z6702,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4024 u106 106),Z7731,(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4436 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1495,(R Z5290 u20 20),Z1495,Z1495⟩,⟨(R u49 Z2550 49),(R Z6195 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z6980,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4700,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1798 100),(R Z5599 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2755,(R Z6350 u88 88),Z2755,Z2755⟩,⟨Z3595,(R Z7279 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z950,Z4854,Z950,Z950⟩,⟨Z2095,(R (R Z5798 u102 102) u106 106),Z2095,Z2095⟩,⟨Z2992,Z6571,Z2992,Z2992⟩,⟨Z3793,Z7577,Z3793,Z3793⟩⟩,⟨⟨(R (R Z1205 u20 20) u22 22),(R Z5144 u78 78),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2358,Z5998,Z2358,Z2358⟩,⟨Z3195,(R Z6752 u82 82),Z3195,Z3195⟩,⟨(R Z4146 u78 78),Z7766,(R Z4146 u78 78),(R Z4146 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4160 u78 78),Z7783,(R u1 Z6 1)⟩,⟨(R Z1259 u26 26),(R (R (R Z5158 u78 78) u102 102) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2363,Z6014,Z2363,Z2363⟩,⟨Z3203,Z6792,Z3203,Z3203⟩⟩,⟨⟨Z258,Z4472,Z258,Z258⟩,⟨Z1503,(R (R Z5296 u20 20) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2572 113),(R Z6202 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z6993,Z3318,Z3318⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4712,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u100 Z1847 100),(R (R Z5618 u102 102) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2776 u22 22),(R Z6366 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3616,(R Z7289 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z963,(R Z4868 u102 102),Z963,Z963⟩,⟨Z2108,(R Z5803 u102 102),Z2108,Z2108⟩,⟨(R u90 Z3006 90),Z6586,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3810,Z7594,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4209 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1344,(R Z5186 u78 78),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6043,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3225,Z6829,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z335 79),Z4538,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u113 Z2636 113),(R Z6232 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z7032,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z744 79),(R Z4766 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,(R Z5676 u102 102),Z1894,Z1894⟩,⟨(R u127 Z2841 127),Z6426,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3651,Z7430,Z3651,Z3651⟩⟩,⟨⟨Z1023,Z4890,Z1023,Z1023⟩,⟨Z2153,Z5828,Z2153,Z2153⟩,⟨(R u127 Z3063 127),Z6618,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3866,Z7648,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4246 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R Z5238 u20 20) u102 102),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u49 Z2515 49),Z6078,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6880,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4616 u102 102),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1653 u88 88),Z5462,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2686,Z6264,Z2686,Z2686⟩,⟨Z3496,(R Z7218 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z766 15),Z4802,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1941,(R Z5722 u102 102),Z1941,Z1941⟩,⟨(R u104 Z2897 104),Z6492,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3704,(R Z7511 u88 88),Z3704,Z3704⟩⟩,⟨⟨(R u86 Z1122 86),(R (R Z5069 u20 20) u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5856,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3108,Z6670,Z3108,Z3108⟩,⟨Z3990,Z7693,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4354,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u76 Z1440 76),(R Z5265 u20 20),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2538 113),(R Z6172 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),(R Z6953 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4662 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u36 36),Z5499,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2727 113),Z6310,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3555,(R Z7253 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4840 u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5750,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2958 113),Z6556,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3758,(R Z7543 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R Z1176 u88 88),(R Z5124 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2345,Z5970,Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z6708,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4038,Z7742,Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4172 u78 78),Z7796,(R u1 Z12 1)⟩,⟨(R u90 Z1268 90),(R (R Z5162 u78 78) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2367,Z6019,Z2367,Z2367⟩,⟨Z3211,(R Z6798 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z272 u22 22),Z4492,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5301 u20 20),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),(R Z6211 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,Z6999,Z3327,Z3327⟩⟩,⟨⟨(R Z694 u10 10),Z4722,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u100 Z1854 100),(R Z5635 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u86 Z2792 86),(R Z6378 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3620,(R Z7308 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z967,(R Z4874 u102 102),Z967,Z967⟩,⟨(R (R Z2133 u73 73) u106 106),(R Z5810 u102 102),(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨(R u63 Z3024 63),Z6591,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3826,Z7622,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4217 u20 20) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,(R Z5209 u20 20),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6055,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3229,Z6844,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z344 79),Z4548,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5443,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),Z6242,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3456,(R Z7201 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R Z4772 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1917,Z5685,Z1917,Z1917⟩,⟨(R u127 Z2850 127),Z6442,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3670,Z7444,Z3670,Z3670⟩⟩,⟨⟨(R u86 Z1051 86),Z4899,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2229,(R Z5843 u106 106),Z2229,Z2229⟩,⟨(R u44 Z3074 44),Z6623,(R u44 Z3074 44),(R u44 Z3074 44)⟩,⟨Z3875,Z7657,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4322,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u76 Z1428 76),(R Z5245 u20 20),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2526 113),Z6087,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R Z6905 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4628,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1657 u88 88),(R Z5477 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2691,Z6278,Z2691,Z2691⟩,⟨Z3517,(R Z7228 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4809,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1948 u40 40),Z5728,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2912,Z6503,Z2912,Z2912⟩,⟨Z3727,(R Z7523 u88 88),Z3727,Z3727⟩⟩,⟨⟨(R (R u86 Z1126 86) u88 88),(R Z5090 u78 78),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2300,Z5869,Z2300,Z2300⟩,⟨Z3119,Z6691,Z3119,Z3119⟩,⟨Z4006,Z7701,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4360,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1464,(R (R (R Z5278 u20 20) u102 102) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R Z6182 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R Z6958 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4680,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1783,Z5506,Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6316,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R Z7257 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z917,Z4846,Z917,Z917⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5790 u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2977,Z6562,Z2977,Z2977⟩,⟨Z3763,(R Z7555 u88 88),Z3763,Z3763⟩⟩,⟨⟨Z1181,(R Z5134 u78 78),Z1181,Z1181⟩,⟨Z2350,Z5979,Z2350,Z2350⟩,⟨(R u127 Z3164 127),Z6719,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4048,Z7755,Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4180 u78 78),Z7812,(R u65 Z26 65)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R Z5167 u78 78),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6027,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3217,(R Z6805 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z302 15),Z4512,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1530,(R Z5305 u20 20),Z1530,Z1530⟩,⟨(R u113 Z2621 113),(R Z6220 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z7007,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),(R Z4753 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5656 u106 106),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2806,(R Z6394 u88 88),Z2806,Z2806⟩,⟨Z3637,Z7339,Z3637,Z3637⟩⟩,⟨⟨Z1006,Z4879,Z1006,Z1006⟩,⟨(R u44 Z2138 44),(R Z5815 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3045 127),Z6596,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3831,Z7635,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4226 u20 20) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1388,(R Z5214 u20 20),Z1388,Z1388⟩,⟨(R Z2478 u40 40),Z6063,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3239 63),Z6853,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z359,(R (R Z4593 u102 102) u106 106),Z359,Z359⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5451,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6250,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3464,(R (R Z7205 u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4777 u20 20) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),Z5700,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2872,Z6455,Z2872,Z2872⟩,⟨Z3682,(R Z7490 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u86 Z1058 86),Z4903,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2237 u108 108),(R Z5848 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3085 44),Z6659,(R u44 Z3085 44),(R u44 Z3085 44)⟩,⟨Z3881,Z7674,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z4336 u102 102),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5255 u20 20),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u113 Z2530 113),Z6092,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R Z6911 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z512,Z4638,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5484,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6284,Z2700,Z2700⟩,⟨Z3525,(R Z7235 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4826,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5735 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),Z6538,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,(R Z7530 u88 88),Z3735,Z3735⟩⟩,⟨⟨Z1130,(R Z5096 u78 78),Z1130,Z1130⟩,⟨Z2327,Z5919,Z2327,Z2327⟩,⟨(R Z3123 u108 108),Z6696,(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨Z4018,Z7727,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4426,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1470,(R (R Z5283 u20 20) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z6190 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),Z6976,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4694,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1789 u36 36),(R Z5589 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z6342,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,(R Z7269 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R Z941 u20 20),Z4851,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5795 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2989 u26 26),Z6567,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3769,(R Z7564 u88 88),Z3769,Z3769⟩⟩,⟨⟨Z1202,(R (R Z5141 u78 78) u106 106),Z1202,Z1202⟩,⟨Z2355,Z5994,Z2355,Z2355⟩,⟨Z3182,Z6728,Z3182,Z3182⟩,⟨(R Z4138 u78 78),Z7763,(R Z4138 u78 78),(R Z4138 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4194 u20 20),Z7849,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 (R u74 Z1333 74) 90),(R (R Z5175 u78 78) u106 106),(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z6036 u82 82),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨Z3221,Z6825,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z320 15),Z4524,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5310 u20 20),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2632 113),(R Z6226 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z7014,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4759 u78 78) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1874,Z5661,Z1874,Z1874⟩,⟨(R u63 Z2826 63),Z6411,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3644,Z7374,Z3644,Z3644⟩⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z4885 u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2144,(R Z5822 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3056 127),Z6607,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3848,Z7642,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4238 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,(R Z5220 u20 20),Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z6068,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6871,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4606 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1624,(R Z5457 u106 106),Z1624,Z1624⟩,⟨(R u100 Z2681 100),Z6258,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3489,(R (R Z7211 u82 82) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z758,(R Z4782 u20 20),Z758,Z758⟩,⟨Z1931,(R (R Z5718 u102 102) u106 106),Z1931,Z1931⟩,⟨Z2886,Z6478,Z2886,Z2886⟩,⟨Z3697,(R Z7503 u88 88),Z3697,Z3697⟩⟩,⟨⟨Z1075,(R (R Z5062 u20 20) u78 78),Z1075,Z1075⟩,⟨(R u44 Z2243 44),(R Z5852 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3090 44),Z6664,(R u44 Z3090 44),(R u44 Z3090 44)⟩,⟨(R Z3978 u78 78),Z7685,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4348,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5260 u20 20),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u113 Z2534 113),Z6098,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z6947 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4648,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5492 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2713 49),Z6292,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3542,(R Z7244 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4832,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2009 104),Z5745,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2952 113),Z6547,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3742,(R Z7536 u88 88),Z3742,Z3742⟩⟩,⟨⟨Z1153,(R Z5101 u78 78),Z1153,Z1153⟩,⟨Z2339,(R Z5962 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3137 63),Z6703,(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z4028,Z7733,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4454,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1496,(R Z5291 u20 20),Z1496,Z1496⟩,⟨(R u49 Z2551 49),(R Z6196 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),Z6981,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4704,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1799 100),(R Z5601 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2756,(R Z6354 u88 88),Z2756,Z2756⟩,⟨Z3602,(R Z7280 u82 82),Z3602,Z3602⟩⟩,⟨⟨Z951,Z4855,Z951,Z951⟩,⟨Z2096,(R (R Z5799 u102 102) u106 106),Z2096,Z2096⟩,⟨(R u90 Z2995 90),Z6572,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3794,Z7578,Z3794,Z3794⟩⟩,⟨⟨Z1235,(R Z5145 u78 78),Z1235,Z1235⟩,⟨Z2359,Z5999,Z2359,Z2359⟩,⟨Z3196,(R Z6753 u82 82),Z3196,Z3196⟩,⟨(R Z4148 u78 78),Z7767,(R Z4148 u78 78),(R Z4148 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25681 ok25681)
