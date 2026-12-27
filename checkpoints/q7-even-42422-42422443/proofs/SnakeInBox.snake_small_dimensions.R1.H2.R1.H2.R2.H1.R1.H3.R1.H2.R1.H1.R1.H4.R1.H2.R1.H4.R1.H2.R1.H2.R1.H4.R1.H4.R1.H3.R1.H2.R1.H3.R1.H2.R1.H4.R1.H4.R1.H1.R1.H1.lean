import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s33543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 7305649324896429572116) (lf 57349)) (node (lf 10805813389) (lf 5100822572) (lf 1098997070428012626) (lf 10805813389)) (node (lf 1908933) (lf 123159127523406) (lf 1908933) (lf 1908933)) (node (lf 16712081641) (lf 1004423675128807474) (lf 16712081641) (lf 16712081641))) (node (node (lf 1188959098322862084) (lf 3227973) (lf 8707610890496253411364) (lf 1188959098322862084)) (node (lf 1315106069256880132) (lf 119859854393420) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63227757748243) (lf 963883575726948428) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194349) (lf 990902975072010314) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143082815497) (lf 3482023) (lf 972875387455815722) (lf 18143082815497)) (node (lf 16308953267) (lf 1134986279256424464) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855771) (lf 738667311078342668) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 7305649318299359805448) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 963859940656201752) (lf 972888582535069752) (lf 14429642887)) (node (lf 1581243) (lf 1008892084880769052) (lf 1581243) (lf 1581243)) (node (lf 1892581) (lf 891817740586237988) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 9002749775282748817420) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204363) (lf 3408159) (lf 8560054943508725055508) (lf 1204363)) (node (lf 86441664369572614215221262) (lf 927848737299611694) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 864791188308672556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 1004423675531460664) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3457357) (lf 972878685588095012) (lf 5033517067)) (node (lf 58827831894059) (lf 1135020368882270286) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852498965) (lf 9150593980134220103758) (lf 7852498965) (lf 7852498965)) (node (lf 7718199347) (lf 1062972121699680338) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187981) (lf 3441021) (lf 9002956957358282653738) (lf 1187981)) (node (lf 2007189) (lf 8265105194513416765456) (lf 2007189) (lf 2007189)) (node (lf 51133398229021) (lf 990868890211549196) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056315) (lf 9002812823478508863496) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 878307490923020316) (lf 972886384317087812) (lf 119307280507017)) (node (lf 1581247) (lf 9150666010240467468316) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 1062954526426628132) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 972875385442549772) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 7305793440084505690132) (lf 4630814725)) (node (lf 2214830105) (lf 1135014320695902262) (lf 2214830105) (lf 2214830105)) (node (lf 51132458639373) (lf 1117005965339246636) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 990899676537126980) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42334217707533) (lf 3539287) (lf 972892979239469092) (lf 42334217707533)) (node (lf 11068532857727317475340) (lf 1135030264486920288) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804250415255) (lf 134153237332063) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028069) (lf 1062970465587028060) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 878297594512916496) (lf 8117450195821876772914) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 113259898847256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499295962) (lf 801722103908155412) (lf 138553499295962) (lf 138553499295962)) (node (lf 2072701) (lf 9002893888271801679880) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161560200) (lf 1597484) (lf 1044953873959944260) (lf 7969822190145161560200)) (node (lf 565315) (lf 113261375242286) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 945860936248999974) (lf 15906676901) (lf 15906676901)) (node (lf 17249018049) (lf 8560172032700990390284) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764852231) (lf 3277113) (lf 972892978165727252) (lf 4764852231)) (node (lf 15100813465) (lf 107215269232704) (lf 15100813465) (lf 15100813465)) (node (lf 1974479) (lf 9150449853951027707962) (lf 1974479) (lf 1974479)) (node (lf 16175194319) (lf 118760544919622) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973575) (lf 3195235) (lf 7231925408891845099558) (lf 1140973575)) (node (lf 16174669969) (lf 9150287701274697891856) (lf 16174669969) (lf 16174669969)) (node (lf 16711950553) (lf 945860934235734024) (lf 16711950553) (lf 16711950553)) (node (lf 16577880247) (lf 6789032397843495747592) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 1080971122617221136) (lf 1098997068280528946) (lf 10537312389)) (node (lf 12953526425) (lf 8265069170114444247064) (lf 12953526425) (lf 12953526425)) (node (lf 1585337444088922204) (lf 1044957719029415956) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050845) (lf 7453151215494289850380) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237020685) (lf 14631329882) (lf 9003002008747719229510) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 136351925076026) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 1004411579963850794) (lf 16577781959) (lf 16577781959)) (node (lf 3449251) (lf 8117513225325939146764) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 90119) (lf 3326229) (lf 8117306064141126238228) (lf 90119)) (node (lf 121506572181645) (lf 119859854393388) (lf 9003074072938827055186) (lf 121506572181645)) (node (lf 1908953) (lf 138552827412566) (lf 1908953) (lf 1908953)) (node (lf 7315742795) (lf 1098976173398417458) (lf 7315742795) (lf 7315742795))) (node (node (lf 84122371432583) (lf 3162439) (lf 7748398213060121411620) (lf 84122371432583)) (node (lf 10846928735012479320070) (lf 131954482479180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981902380672499858) (lf 1008926169741606988) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177961) (lf 1062960569982378058) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 3342709) (lf 8117396148228301717546) (lf 1224996691971784716)) (node (lf 1466517) (lf 8855274904083629555728) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029675162) (lf 828739303625916428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 8117306057544056471560) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13745439023113) (lf 1080953530968047640) (lf 8117513249515194957880) (lf 13745439023113)) (node (lf 2072763) (lf 8265006121918684200988) (lf 2072763) (lf 2072763)) (node (lf 1876131) (lf 909817291058266148) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 7305658327697637818380) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3522847) (lf 7748434233061047418900) (lf 1597587)) (node (lf 1564833) (lf 1080971124630487086) (lf 1564833) (lf 1564833)) (node (lf 1053962173398212802) (lf 927847081589604396) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722712141) (lf 891820491177246788) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624254603) (lf 3457359) (lf 7453367401470543560740) (lf 13624254603)) (node (lf 129205167055019) (lf 1117010368419266646) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531287651155066900) (lf 9298167937122211463254) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16577880275) (lf 122610312216668) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 3383707) (lf 8707854088174666743850) (lf 1812111379)) (node (lf 31339772796967) (lf 9150666003643397701648) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 1044957718492545036) (lf 6510321693) (lf 6510321693)) (node (lf 8255332411) (lf 7748461248061741924360) (lf 8255332411) (lf 8255332411))) (node (node (lf 119307817394325) (lf 963877533110681628) (lf 9002902928456405270596) (lf 119307817394325)) (node (lf 1581121) (lf 12482723884) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1098968476817285156) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 7453313345080875483148) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 8117450179329202356244) (lf 13221568645)) (node (lf 2214797329) (lf 107214866579514) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285601153036) (lf 1117015860944044076) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 138554371817700) (lf 1044957722250641476) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 990910676283916324) (lf 81000834017446539126980612)) (node (lf 11142328850567594852366) (lf 1135043458626453624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116066455) (lf 738665112055087112) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 1099000919389798492) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944596496403) (lf 864780748316999696) (lf 7453376416366379712562) (lf 15944596496403)) (node (lf 66524816023607) (lf 138548666662936) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 882786897200971796) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227619436) (lf 9002956938666584981512) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959644179) (lf 13087719478) (lf 8707854102468317904964) (lf 3959644179)) (node (lf 1614019) (lf 102266795671606) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 990896932522786854) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9482761497348356702400) (lf 972886380558991372) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 990910675210174484) (lf 11208302727)) (node (lf 303139) (lf 981890282822516800) (lf 303139) (lf 303139)) (node (lf 16174932113) (lf 1008911876090331200) (lf 16174932113) (lf 16174932113)) (node (lf 16040911023) (lf 990900776048754758) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3342691) (lf 7748515307749944885286) (lf 9731956875)) (node (lf 16107552912) (lf 105562780467216) (lf 16107552912) (lf 16107552912)) (node (lf 1794139) (lf 122610043125768) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 8117197971152999383048) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 878287699444989976) (lf 9003074055346641010738) (lf 1677910023)) (node (lf 1116998273120780440) (lf 100066027552796) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1585337444088922144) (lf 1098959680724000788) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980484317) (lf 8707529812508821061644) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164982626875817996) (lf 16107724912) (lf 9002956974950468698186) (lf 10478164982626875817996)) (node (lf 15503909063) (lf 117660629778496) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 1062972119015325738) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 1044953870201847820) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 6789149498030877360148) (lf 1138821)) (node (lf 270363) (lf 131954482479148) (lf 1062977069904658536) (lf 270363)) (node (lf 1044953874094915720) (lf 136354475212896) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7181262891) (lf 882806688410271800) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268844169) (lf 3342663) (lf 8707628904894762926116) (lf 10268844169)) (node (lf 127005875364007) (lf 138551552344140) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241804357) (lf 1135030259721961548) (lf 6241804357) (lf 6241804357)) (node (lf 2105585) (lf 1099000918181838922) (lf 2105585) (lf 2105585))) (node (node (lf 9731956877) (lf 3449251) (lf 972885283060613162) (lf 9731956877)) (node (lf 16443138197) (lf 8043645186436697161744) (lf 16443138197) (lf 16443138197)) (node (lf 6510321755) (lf 891817738975625228) (lf 6510321755) (lf 6510321755)) (node (lf 141303956185273) (lf 6789149491433807593480) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31338296188937) (lf 13087506460) (lf 1062968271664152632) (lf 31338296188937)) (node (lf 16980123805) (lf 1008892084881031196) (lf 16980123805) (lf 16980123805)) (node (lf 1892515) (lf 118760074936356) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 6789167508031340363788) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 7305739396888977145876) (lf 1409359877)) (node (lf 1564827) (lf 878307492667850806) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 1135012667535654956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722466349) (lf 909834883244310596) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624369291) (lf 3293523) (lf 8560172045895129923620) (lf 13624369291)) (node (lf 1053937981793255562) (lf 1080983768276009050) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12617996332616565440534) (lf 9298276025712291807322) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16309182643) (lf 129756868477023) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 107214597963811) (lf 9003074050948594499626) (lf 5570453523)) (node (lf 101717107859607) (lf 7084252369413516525592) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1098983321835044876) (lf 8389369933) (lf 8389369933)) (node (lf 16980599003) (lf 9002839845076273135624) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349897) (lf 1080953531236483100) (lf 8560199085085080240196) (lf 101715631349897)) (node (lf 1441222253865320480) (lf 14362001452) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564517) (lf 860288695038050342) (lf 7852564517) (lf 7852564517)) (node (lf 8657969249) (lf 8560117989505461846028) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 7748524305053594992660) (lf 11074183301)) (node (lf 6509830161) (lf 1008908582051905594) (lf 6509830161) (lf 6509830161)) (node (lf 43435743043599) (lf 9150449847353957941294) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 1098986074036666436) (lf 7584211047) (lf 7584211047))) (node (node (lf 702640716170477700) (lf 3375457) (lf 8707854084876131860516) (lf 702640716170477700)) (node (lf 16040452267) (lf 7084234350616960499728) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061472918) (lf 860285394489851912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 1099005860212703327) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893637) (lf 927831143100301328) (lf 972888582132416562) (lf 1677893637)) (node (lf 1405189058262908952) (lf 927825091356885016) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778331) (lf 909808494965243924) (lf 778331) (lf 778331)) (node (lf 14020102025498824900700) (lf 8707854069482969071624) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14698127515) (lf 13087801408) (lf 9003074065242245660740) (lf 14698127515)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1062972118746890278) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 9002902897670079692812) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 8707854076080038838292) (lf 11208417415)) (node (lf 1351843) (lf 1080971125838446656) (lf 1351843) (lf 1351843)) (node (lf 131956429406352) (lf 9150512907644345892928) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946281) (lf 1062958370959122502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 3342697) (lf 972886382303821862) (lf 11745222795)) (node (lf 1466419) (lf 136349106503696) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1044940126038065160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 6789068426640514777096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 89620398571544) (lf 972885284000137272) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 113260167282716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248821465) (lf 860278799299035172) (lf 17248821465) (lf 17248821465)) (node (lf 1056863) (lf 7231862344203410636812) (lf 1056863) (lf 1056863))) (node (node (lf 10537361557) (lf 107214061027372) (lf 1098997069891141706) (lf 10537361557)) (node (lf 15637995717) (lf 138551351017536) (lf 15637995717) (lf 15637995717)) (node (lf 1621357445551800420) (lf 882803388063408178) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326217) (lf 8707854071681992327180) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 9002758786880050085908) (lf 1138823)) (node (lf 221207) (lf 878301994572759086) (lf 9003074078436385194076) (lf 221207)) (node (lf 58829979623499) (lf 138555109113976) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726059) (lf 118760075100216) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3293515) (lf 972875387053162532) (lf 2885787659)) (node (lf 1035927981061849222) (lf 1008919579315667022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5570600981) (lf 8265105228598277226574) (lf 5570600981) (lf 5570600981)) (node (lf 7986896979) (lf 1044950569250971730) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940489) (lf 3219847) (lf 9002893906963499352106) (lf 9731940489)) (node (lf 12416491669) (lf 1008885487811264528) (lf 12416491669) (lf 12416491669)) (node (lf 6241869901) (lf 1004413776973873164) (lf 6241869901) (lf 6241869901)) (node (lf 9445854497302812229816) (lf 7231925392399170682888) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84122774184073) (lf 878301993364799516) (lf 8707908139066776682552) (lf 84122774184073)) (node (lf 532543) (lf 8265069172313467502620) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 990882084351082532) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 8117333081340843999244) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 8117396136133673811988) (lf 2483134469)) (node (lf 1826967) (lf 963877534855512118) (lf 1826967) (lf 1826967)) (node (lf 59929625469003) (lf 138546787221548) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016382146554406048989228) (lf 1004418178778546244) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 15944059559947) (lf 3408215) (lf 9002902910864219226148) (lf 15944059559947)) (node (lf 59926403964965) (lf 1135026965952036954) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441748167) (lf 122605479125012) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250681444) (lf 134155385634932) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 10939924496) (lf 7305793456577180106802) (lf 14161191059)) (node (lf 135801968320663) (lf 10200907800) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218715) (lf 1004392886789505044) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250203) (lf 972885280778911752) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969714099905612644488) (lf 1135014318951071772) (lf 8117513256112264724548) (lf 7969714099905612644488)) (node (lf 2105537) (lf 16643981356) (lf 2105537) (lf 2105537)) (node (lf 15638241477) (lf 891817740720455718) (lf 15638241477) (lf 15638241477)) (node (lf 17249050865) (lf 7453367388276404027404) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3277107) (lf 972888580119150612) (lf 1105927)) (node (lf 12953329821) (lf 1116999922454822970) (lf 12953329821) (lf 12953329821)) (node (lf 13893197967) (lf 963870381587398710) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 909835982755938374) (lf 7449927727) (lf 7449927727))) (node (node (lf 85771370446980) (lf 3490145) (lf 9003074047650059616292) (lf 85771370446980)) (node (lf 131403384971431) (lf 7084252365015470014480) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622509721) (lf 891817738707189768) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130803) (lf 1099008066416705644) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312403) (lf 981891930814890000) (lf 9002956961756329164850) (lf 10537312403)) (node (lf 16711622839) (lf 8265006119719660945432) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 122610043224084) (lf 1827035) (lf 1827035)) (node (lf 16980599021) (lf 6051198665889813790732) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698373275) (lf 13825761358) (lf 9002956972751445442630) (lf 14698373275)) (node (lf 15369543813) (lf 105565599039546) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 882810541734133802) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 8560199054298754662412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3522881) (lf 9003074038853966594068) (lf 1122313)) (node (lf 1351717) (lf 113262784528460) (lf 1351717) (lf 1351717)) (node (lf 7718264915) (lf 9150593972437638709312) (lf 7718264915) (lf 7718264915)) (node (lf 1657395039200723052) (lf 1099000917913403462) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892968591) (lf 3375473) (lf 1044953871946678310) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 79169937834000) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 1098953083654496264) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 9002677715489687502856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429659287) (lf 878307490654584856) (lf 9002893914660080746552) (lf 14429659287)) (node (lf 12550758555) (lf 131951865233436) (lf 12550758555) (lf 12550758555)) (node (lf 876645) (lf 860285396368900132) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 972867688861040652) (lf 1007711) (lf 1007711))) (node (node (lf 14832345243) (lf 105557613084716) (lf 8707908148962381332554) (lf 14832345243)) (node (lf 1630345) (lf 15033172044) (lf 1630345) (lf 1630345)) (node (lf 16175145191) (lf 891817741525762098) (lf 16175145191) (lf 16175145191)) (node (lf 3326221) (lf 9003074034455920082956) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 7453223277486374420500) (lf 90117)) (node (lf 121506840682637) (lf 13086851116) (lf 8707854110164899299410) (lf 121506840682637)) (node (lf 1613961) (lf 131955220676686) (lf 1613961) (lf 1613961)) (node (lf 1117024664621465828) (lf 1044940128856637490) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1188963496369373188) (lf 3260741) (lf 6789167521225479897124) (lf 1188963496369373188)) (node (lf 10773348923200854310916) (lf 123156241842252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 63228026183699) (lf 981897974504865868) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194345) (lf 1004423676739420234) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 3506545) (lf 9002812842170206535722) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 7084369458605781860368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 1004392886252634124) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775325369) (lf 7453223270889304653832) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429905047) (lf 963877532842246168) (lf 8117477220718175928376) (lf 14429905047)) (node (lf 12953542813) (lf 7600896313666168111132) (lf 12953542813) (lf 12953542813)) (node (lf 1925349) (lf 891802892548751396) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 6272640659568023879692) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3440927) (lf 8707628896098669903892) (lf 1335435)) (node (lf 1319067) (lf 963877534318641198) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 864793387331960876) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 1044936275599810616) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3359055) (lf 8117396144929766834212) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 981902379597906006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852302357) (lf 9298167932724164952142) (lf 7852302357) (lf 7852302357)) (node (lf 16577896691) (lf 1098993765584724050) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187977) (lf 3506557) (lf 1044953872215113770) (lf 1187977)) (node (lf 16443023509) (lf 8265123208911926280208) (lf 16443023509) (lf 16443023509)) (node (lf 68725718605853) (lf 1004423672578670604) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615731) (lf 7231952413996934955016) (lf 8389615731) (lf 8389615731))) (node (node (lf 119309428007063) (lf 89620667269148) (lf 8117459212916736180292) (lf 119309428007063)) (node (lf 1564859) (lf 9298239962830412316700) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1062939679261450276) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 8707664920497642422284) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3195179) (lf 7453367392674450538516) (lf 9463472261)) (node (lf 2214830097) (lf 864793393975787578) (lf 2214830097) (lf 2214830097)) (node (lf 59928551661581) (lf 1135020364117164076) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 1004423676336767044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42334217805837) (lf 3359067) (lf 8117513238520078680100) (lf 42334217805837)) (node (lf 1433647) (lf 1117024662070427760) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 630578720997998600) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980582645) (lf 1062972122370768988) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 8560172053591711318066) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 123155503644696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155868) (lf 1004400583371014164) (lf 123160135155868) (lf 123160135155868)) (node (lf 68727732084845) (lf 972888579313844232) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 11678277678) (lf 1062968272469459012) (lf 1269787)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1004418176765280294) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 8707745985290935238668) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3326265) (lf 8117513229723985657876) (lf 4765048839)) (node (lf 15100813457) (lf 927847087293972544) (lf 15100813457) (lf 15100813457)) (node (lf 1695889) (lf 1116994970222952506) (lf 1695889) (lf 1695889)) (node (lf 16175194287) (lf 118760544133190) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 3228003) (lf 9002812839971183280166) (lf 3154255887)) (node (lf 16174817425) (lf 9664036880) (lf 16174817425) (lf 16174817425)) (node (lf 15101272217) (lf 945830694914506760) (lf 15101272217) (lf 15101272217)) (node (lf 16577781943) (lf 7231754255613330292744) (lf 16577781943) (lf 16577781943))) (node (node (lf 702645114753925252) (lf 1116999919636250640) (lf 8560280139982768406578) (lf 702645114753925252)) (node (lf 16711688377) (lf 9298122867041077215256) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457348640) (lf 1062954525352886292) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139104664527069) (lf 7748299120674179547148) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10477894764999764770828) (lf 15033720928) (lf 972892981789605962) (lf 10477894764999764770828)) (node (lf 12027736546106338197510) (lf 138550948364346) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 1004418177033715754) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 8707809035685718540300) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3375385) (lf 8560027921910960783380) (lf 155655)) (node (lf 14832345237) (lf 123156241842220) (lf 1044956074325377116) (lf 14832345237)) (node (lf 1777801) (lf 123159932829786) (lf 1777801) (lf 1777801)) (node (lf 7315742763) (lf 1098983324385181746) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907719) (lf 3211591) (lf 972870989006585892) (lf 9731907719)) (node (lf 10847144907794593103878) (lf 136350381572172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089988771729391762) (lf 1135026961187029068) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952557) (lf 1062972121162809418) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 3252619) (lf 8707691958588081111082) (lf 1224996691971784712)) (node (lf 2007219) (lf 9150422809263519252496) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029609626) (lf 1004403881369075724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238745) (lf 8560027915313891016712) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 31337759301653) (lf 1080971123154092056) (lf 9002956965054864048184) (lf 31337759301653)) (node (lf 16980074653) (lf 8855301932278463594524) (lf 16980074653) (lf 16980074653)) (node (lf 1925351) (lf 945860936114782244) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 972868788372684812) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 972875385979420692) (lf 7158066364012550996100)) (node (lf 1826977) (lf 1116999921649516590) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 1008911876090232876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722712109) (lf 891820484734795844) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476787339) (lf 3490127) (lf 7748515306650433257508) (lf 11476787339)) (node (lf 129204361715851) (lf 1135024766928781398) (lf 129204361715851) (lf 129204361715851)) (node (lf 1531287651154952212) (lf 8855446081551400173658) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 16577880243) (lf 127557845188703) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 3408255) (lf 9003001993354556440618) (lf 3422724115)) (node (lf 65424767508531) (lf 9298239956233342550032) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057741) (lf 1062926485121654796) (lf 68725987057741) (lf 68725987057741)) (node (lf 8255135803) (lf 972878683709046792) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094446217) (lf 981874339434151964) (lf 7748542345840383574084) (lf 101715094446217)) (node (lf 1441187619047669792) (lf 12885426220) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693637) (lf 860280998456541222) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 7748461250260765179916) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 8560172037099036901396) (lf 10000375941)) (node (lf 4362346521) (lf 927848738104918074) (lf 4362346521) (lf 4362346521)) (node (lf 12249124504285601103884) (lf 1135030259721961516) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 138554573168868) (lf 1062957277017636932) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 81000834017453136196747268) (lf 3490139) (lf 1044953871812460580) (lf 81000834017453136196747268)) (node (lf 11142328850567594819598) (lf 5756068777307456864272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571270) (lf 860278797419986952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 1062977068226936936) (lf 2023543) (lf 2023543))) (node (node (lf 1677893651) (lf 878307490117713936) (lf 972886383109128242) (lf 1677893651)) (node (lf 66524279136281) (lf 783709901133545496) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499295900) (lf 1004410478975811604) (lf 138553499295900) (lf 138553499295900)) (node (lf 14020102025499227619420) (lf 1044953869933412360) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107389979) (lf 12483584058) (lf 9003002007648207601732) (lf 6107389979)) (node (lf 1630403) (lf 105565330604086) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1004423674323501094) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 8117459182130410602508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 1044953870738718740) (lf 13355786375)) (node (lf 319523) (lf 981891934036115520) (lf 319523) (lf 319523)) (node (lf 1974497) (lf 1080969471202000960) (lf 1974497) (lf 1974497)) (node (lf 16040714415) (lf 1004423676470984774) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3178857) (lf 972885282792177702) (lf 9731956871)) (node (lf 131954281660560) (lf 9664299024) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626072694859) (lf 990896930509520904) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440295481) (lf 8707493781512778776584) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691192343) (lf 10939990040) (lf 7305793459875714990136) (lf 3691192343)) (node (lf 1531963) (lf 102265050841116) (lf 1531963) (lf 1531963)) (node (lf 15101305049) (lf 1098983322371915796) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513900345131228) (lf 9002677717688710758412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164980977407000588) (lf 16644595832) (lf 990910678834053194) (lf 10478164980977407000588)) (node (lf 8486466157489704943750) (lf 123158187999296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 1098983323848310826) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 1062968268711362572) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 7231871355800711905300) (lf 1204357)) (node (lf 270359) (lf 136350381572140) (lf 1099005866923688040) (lf 270359)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1004410481391730744) (lf 16040960235) (lf 16040960235))) (node (node (lf 684626317392527492) (lf 3162443) (lf 9002776810074652622884) (lf 684626317392527492)) (node (lf 819750800901554310) (lf 963883583041880142) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7852499027) (lf 1117024657037197388) (lf 7852499027) (lf 7852499027)) (node (lf 1990771) (lf 118761349439570) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 3506553) (lf 8117450191423830261802) (lf 9731956873)) (node (lf 1515685) (lf 8265006115321614434320) (lf 1515685) (lf 1515685)) (node (lf 53332555817037) (lf 891789698409218060) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956054201) (lf 6789167505832317108232) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330320810210796666888) (lf 89620667007004) (lf 1098997068683182136) (lf 10330320810210796666888)) (node (lf 2072733) (lf 1116978477548535836) (lf 2072733) (lf 2072733)) (node (lf 1990891) (lf 118758262431780) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 7231889365801174908940) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 7453313349478921994260) (lf 2483101701)) (node (lf 1826971) (lf 100066497495094) (lf 1826971) (lf 1826971)) (node (lf 51132458688581) (lf 113254932774956) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 1004413780731969604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 3391829) (lf 8707745998485074772004) (lf 13624500363)) (node (lf 1053944578863022218) (lf 1080983770423492698) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248672278) (lf 9298240000213807661152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 129757339123820) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 878285499884830736) (lf 7231952437086679138354) (lf 10134659219)) (node (lf 135802102669479) (lf 7895909108658213191704) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 1098955282677751820) (lf 6241755165) (lf 6241755165)) (node (lf 16980598971) (lf 7305793433487435923464) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307817394313) (lf 1080971123422527516) (lf 8707773037675025088580) (lf 119307817394313)) (node (lf 1581241) (lf 14630469676) (lf 1581241) (lf 1581241)) (node (lf 6778560549) (lf 882810541465698342) (lf 6778560549) (lf 6778560549)) (node (lf 8657969217) (lf 8707691942095406694412) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 8117459186528457113620) (lf 13221666949)) (node (lf 6510092321) (lf 1008913531397734458) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 837769591349788726) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 1098986069003329604) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3408225) (lf 9003001990056021557284) (lf 702640716170477700)) (node (lf 11745419407) (lf 8264825971336519286800) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 882810539452432392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 1099005867393450088) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 927848735286345744) (lf 8560199075189475590194) (lf 10182728842672787832836)) (node (lf 1405189058732695576) (lf 963853888912719896) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 9003001974662858768392) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 622627) (lf 8707773038774536716358) (lf 12550627475)) (node (lf 6778626117) (lf 131953610063926) (lf 6778626117) (lf 6778626117)) (node (lf 7047274535) (lf 1098983323579875366) (lf 7047274535) (lf 7047274535)) (node (lf 3252619) (lf 7748542315054057996300) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 9003001981259928535060) (lf 13355901063)) (node (lf 1368227) (lf 1135012670153392192) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 9298086860234290741312) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 1062972120894373958) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706443) (lf 3178861) (lf 8707755006783841157158) (lf 13892706443)) (node (lf 63225610002451) (lf 138548129792016) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510733439179) (lf 1044909887320743944) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 7231790284410349322248) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893331) (lf 107212584615960) (lf 8117450199120411656248) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 117658213859356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272225) (lf 1004393987374891044) (lf 15101272225) (lf 15101272225)) (node (lf 1056831) (lf 7305649320498383061004) (lf 1056831) (lf 1056831))) (node (node (lf 121506572230805) (lf 102265520603180) (lf 8560280153176907939914) (lf 121506572230805)) (node (lf 13356277897) (lf 13825065036) (lf 13356277897) (lf 13356277897)) (node (lf 1621361843598311524) (lf 882810542271004722) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178765) (lf 9003001976861882023948) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 6789167512429386874900) (lf 1204359)) (node (lf 221199) (lf 878304193596047406) (lf 9003074085033454960744) (lf 221199)) (node (lf 58829174300683) (lf 864786790262095916) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943819) (lf 118759604609080) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3342667) (lf 8117369123332002562084) (lf 5033271307)) (node (lf 8486322024707295297670) (lf 1080977171206242382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852417045) (lf 8265123242996786741326) (lf 7852417045) (lf 7852417045)) (node (lf 7986896947) (lf 1044957723190165586) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940489) (lf 3375485) (lf 8707755008982864412714) (lf 9731940489)) (node (lf 16443187365) (lf 1116971880478769168) (lf 16443187365) (lf 16443187365)) (node (lf 8389369947) (lf 945832893937762316) (lf 8389369947) (lf 8389369947)) (node (lf 9187586568371679461560) (lf 7748434226463977652232) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101715094462613) (lf 837759151358033948) (lf 9003074058645175894072) (lf 101715094462613)) (node (lf 516155) (lf 8265105201110486532124) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1004423674189283364) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 8560054939110678544396) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 8560117993903508357140) (lf 4630618117)) (node (lf 1564815) (lf 981891933365026870) (lf 1564815) (lf 1564815)) (node (lf 51132458688525) (lf 963883575726948396) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824868412175078228012) (lf 118760410701892) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42332338626571) (lf 3424599) (lf 972888581192892452) (lf 42332338626571)) (node (lf 59926403964941) (lf 1080987068958376032) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415315) (lf 105014367084580) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028083) (lf 1044956066809110620) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 13087408144) (lf 7453367409167124955186) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 100065759117336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977949) (lf 860278798225293332) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 8117450172732132589576) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576596) (lf 360483) (lf 8560235113882099269700) (lf 7969822190145161576596)) (node (lf 12953526433) (lf 16912449580) (lf 12953526433) (lf 12953526433)) (node (lf 15638241445) (lf 1004411579695415334) (lf 15638241445) (lf 15638241445)) (node (lf 17249050849) (lf 7748515293456293724172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 8117477200926966628372) (lf 1006706695)) (node (lf 15100813469) (lf 1135009371618508858) (lf 15100813469) (lf 15100813469)) (node (lf 16040714439) (lf 8265069186607118663734) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 1004413780866187334) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771571798148) (lf 3514795) (lf 6789167522324991524902) (lf 85771571798148)) (node (lf 8781505959233624260750) (lf 7600761199080276983824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711885015) (lf 891787499385962504) (lf 16711885015) (lf 16711885015)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657349) (lf 1008895936393117712) (lf 990910677223440434) (lf 86321931657349)) (node (lf 106115288719513) (lf 8855301930079440338968) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 990873288258060308) (lf 1827031) (lf 1827031)) (node (lf 16980599005) (lf 6272559594774731063308) (lf 16980599005) (lf 16980599005))) (node (node (lf 8043618171440365453450) (lf 13826023502) (lf 1044953874094161990) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 12482871354) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 882798991828877354) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 8707773006888699510796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 6272640672762163413028) (lf 13745036271623)) (node (lf 1315075282931302404) (lf 117658683621452) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 6107586579) (lf 9298167925027583557696) (lf 6107586579) (lf 6107586579)) (node (lf 1657395039200723048) (lf 945866978798223434) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 1062968270456193062) (lf 7600842263877932630150)) (node (lf 11289920815357025861650) (lf 927820693310373904) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 666609717040283660) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554777) (lf 6272631650169745866760) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282159251) (lf 89620398833688) (lf 972886383511781432) (lf 12282159251)) (node (lf 16845856939) (lf 136349911810076) (lf 16845856939) (lf 16845856939)) (node (lf 876647) (lf 882810541331480612) (lf 876647) (lf 876647)) (node (lf 974959) (lf 8117306059743079727116) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 107215269134380) (lf 9003074068540780544074) (lf 88521223348365)) (node (lf 14564253833) (lf 16107044940) (lf 14564253833) (lf 14564253833)) (node (lf 16712016103) (lf 1004411580500721714) (lf 16712016103) (lf 16712016103)) (node (lf 3375377) (lf 6272631656766815633428) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 7748371182666264117268) (lf 286725)) (node (lf 14832378013) (lf 113262784528428) (lf 9003002015344788996178) (lf 14832378013)) (node (lf 15638143173) (lf 136353267253326) (lf 15638143173) (lf 15638143173)) (node (lf 1925227) (lf 1062954527366152242) (lf 1925227) (lf 1925227))) (node (node (lf 1188963496839159814) (lf 3293509) (lf 7231889378995314442276) (lf 1188963496839159814)) (node (lf 125355399856260) (lf 123158389325900) (lf 125355399856260) (lf 125355399856260)) (node (lf 102158438020456222074355730) (lf 1008919572671742028) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974511) (lf 1044946171204460618) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 7231952432688632627242) (lf 10035172900632860393480)) (node (lf 1515699) (lf 7600896307069098344464) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675210) (lf 860278797688422412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 7748371176069194350600) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7896026202252887867526) (lf 981891931351760920) (lf 8707773031077955321912) (lf 7896026202252887867526)) (node (lf 16980123835) (lf 8855274910680699322396) (lf 16980123835) (lf 16980123835)) (node (lf 1990885) (lf 1004411579561197604) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 6789149493632830849036) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3473695) (lf 9002776801278559600660) (lf 1597579)) (node (lf 1319063) (lf 981891932828155950) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 102259682132012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 1062950674377728056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3408207) (lf 8707691955289546227748) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 1008923977362178134) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1531287651155066948) (lf 8265123247394833252438) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 16846332147) (lf 1099000918718709842) (lf 16846332147) (lf 16846332147))) (node (node (lf 1319057) (lf 3539325) (lf 1062968270724628522) (lf 1319057)) (node (lf 1098979476094877844) (lf 9150593946049359642640) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 6510321741) (lf 1044940126306500620) (lf 6510321741) (lf 6510321741)) (node (lf 8389615707) (lf 7305739390291907379208) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520954912905) (lf 107212853313564) (lf 8560181070686570725444) (lf 88520954912905)) (node (lf 1564855) (lf 11677319212) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1062972118612672548) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 9002812825677532119052) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 7748515297854340235284) (lf 10000343173)) (node (lf 4362346525) (lf 878307492936286266) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468941) (lf 1008926169741606956) (lf 59929625468941) (lf 59929625468941)) (node (lf 131957302051044) (lf 1044942878508122180) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 8707809048879858073636) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 1135039058432458864) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 666607518017028104) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 1098999263142838335) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 837759150552727568) (lf 8707746006181656166450) (lf 7748434236364146507923)) (node (lf 1515577) (lf 131951596797976) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 828743699524943892) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 8707773004689676255240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 13087653934) (lf 1098997069488488516) (lf 3959660571)) (node (lf 614467) (lf 136351119769646) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 118760074952742) (lf 16443547813) (lf 16443547813)) (node (lf 17248952513) (lf 9002893890470824935436) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 8560235087493820203028) (lf 9597689991)) (node (lf 15101075617) (lf 927848738507571264) (lf 15101075617) (lf 15101075617)) (node (lf 16175079631) (lf 9298239979323086733370) (lf 16175079631) (lf 16175079631)) (node (lf 16040943823) (lf 122610043633734) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 3260771) (lf 972878685722312742) (lf 5301739535)) (node (lf 12886327440) (lf 100065222246416) (lf 12886327440) (lf 12886327440)) (node (lf 16711884953) (lf 1004418174752014344) (lf 16711884953) (lf 16711884953)) (node (lf 16577650871) (lf 7453115184498247565320) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 9003001997752602951730) (lf 1237015)) (node (lf 16711622809) (lf 8265123213309972791320) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 1062930883168428052) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980549869) (lf 972858892767887372) (lf 16980549869) (lf 16980549869))) (node (node (lf 85837127537679366701088780) (lf 15033983072) (lf 8117513259410799607882) (lf 85837127537679366701088780)) (node (lf 12027736550504384708614) (lf 12885524544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 118758665084970) (lf 15503777959) (lf 15503777959)) (node (lf 3383707) (lf 9002956940865608237068) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 8707601874500905631764) (lf 77978150488493595035746308)) (node (lf 14832345229) (lf 123158389325868) (lf 1062970472834891868) (lf 14832345229)) (node (lf 1908873) (lf 136354072559706) (lf 1908873) (lf 1908873)) (node (lf 7449960491) (lf 1098976173398679602) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268778631) (lf 3227975) (lf 8117333094534983532580) (lf 10268778631)) (node (lf 10847144912192639614982) (lf 136352529055820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970752647314) (lf 1080987063388209228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974509) (lf 1098989372571549770) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971768328) (lf 3408249) (lf 9002839863767970807850) (lf 1224996691971768328)) (node (lf 12013838485) (lf 9297996761853464100880) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956382669815962) (lf 882782499154460684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641107641) (lf 8707601867903835865096) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31337759301641) (lf 1135014318682636312) (lf 990910677626093624) (lf 31337759301641)) (node (lf 1581213) (lf 927827290380402716) (lf 1581213) (lf 1581213)) (node (lf 1990887) (lf 945846088077295652) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 8707610877302113878028) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3195173) (lf 9002812830075578630164) (lf 1089541)) (node (lf 1269911) (lf 1135014320159031342) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 1080969471201902636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930637) (lf 1004411581708681284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3539279) (lf 972885282657959972) (lf 13624270987)) (node (lf 837765199679471754) (lf 1008926174237950042) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 127558315868264) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 3473791) (lf 8707908131370195288106) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 85772107743256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 1062926485121916940) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599027) (lf 8117396129536604045320) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307280490633) (lf 1008895937198424092) (lf 972888583340376132) (lf 119307280490633)) (node (lf 1441222253865320504) (lf 622636) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315693605) (lf 860285396503117862) (lf 7315693605) (lf 7315693605)) (node (lf 8658034785) (lf 972878683977482252) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 8707745989688981749780) (lf 11074117765)) (node (lf 6509830169) (lf 963877535123947578) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 1117024657037197356) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1062957271447494724) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3539291) (lf 1062968270321975332) (lf 86321394720907)) (node (lf 11745452199) (lf 83572547584016) (lf 11745452199) (lf 11745452199)) (node (lf 8191327264458147414166) (lf 1004393985495842824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147507) (lf 1062977062656868447) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496389) (lf 89619861962768) (lf 8117459203021131530290) (lf 15944596496389)) (node (lf 66524816023577) (lf 864774695634173976) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 891794096455729172) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227553884) (lf 1062968268442927112) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361555) (lf 13087752250) (lf 8707908145663846449220) (lf 10537361555)) (node (lf 1663171) (lf 12214435894) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1044940128051331110) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 8560181039900245147660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 1062968269248233492) (lf 11208351879)) (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 1843345) (lf 1116998268757835840) (lf 1843345) (lf 1843345)) (node (lf 8855513644349823500462) (lf 1044943972181205062) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3211625) (lf 8707745999584586399782) (lf 11745239183)) (node (lf 131954281660560) (lf 123154966773776) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033349713947) (lf 990866691188293640) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926621122665) (lf 9002641686692668473352) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 13087473688) (lf 7453367412465659838520) (lf 5838675991)) (node (lf 32439015923739) (lf 105563585773596) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821469) (lf 1098959680724262932) (lf 17248821469) (lf 17248821469)) (node (lf 1056891) (lf 6125057699778824273932) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875768844) (lf 16912769148) (lf 1044953874362597450) (lf 10478164982626875768844)) (node (lf 1630405) (lf 131954281152576) (lf 1630405) (lf 1630405)) (node (lf 66528037642341) (lf 1098971775352168490) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260681) (lf 1098997065730392076) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 7748380189865518874644) (lf 1335429)) (node (lf 270351) (lf 136352529055788) (lf 1099008065946943596) (lf 270351)) (node (lf 50033081294923) (lf 136355548954736) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 1004418177973239864) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3195211) (lf 7231925407792333471780) (lf 1138699)) (node (lf 1035927981531652258) (lf 981897981551394894) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241804309) (lf 1135043453861691468) (lf 6241804309) (lf 6241804309)) (node (lf 7852679251) (lf 122610043732050) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187983) (lf 3539321) (lf 8560172049193664806954) (lf 1187983)) (node (lf 1515669) (lf 9150449830861283524624) (lf 1515669) (lf 1515669)) (node (lf 68725987057755) (lf 1004411577950584844) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 972870987127537672) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330428900450345598996) (lf 107212853051420) (lf 8707854095871248138296) (lf 10330428900450345598996)) (node (lf 138551351525532) (lf 7896134290838605381660) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925315) (lf 122610043355172) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 7305676342096147333132) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 7748461254658811691028) (lf 4630585349)) (node (lf 1237135) (lf 107214598144054) (lf 1237135) (lf 1237135)) (node (lf 59928551710789) (lf 123151745384492) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 945863686705791044) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 9002893903664964468772) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 1117012567442522202) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248573974) (lf 9298276029010826690656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131123) (lf 134154915053631) (lf 8121131123) (lf 8121131123))) (node (node (lf 10403094675) (lf 734172510832263184) (lf 972878686527619122) (lf 10403094675)) (node (lf 135802102669463) (lf 8264843990133075312664) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369885) (lf 1099000914021089292) (lf 8389369885) (lf 8389369885)) (node (lf 16846315739) (lf 7453367386077380771848) (lf 16846315739) (lf 16846315739))) (node (node (lf 119309428072601) (lf 1116999920441557020) (lf 9002920942854914785348) (lf 119309428072601)) (node (lf 17248559289) (lf 15033172012) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 882796792805621798) (lf 15906709733) (lf 15906709733)) (node (lf 8657838145) (lf 9002839847275296391180) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 9002902902068126203924) (lf 13221798021)) (node (lf 10805813401) (lf 1080966176089964602) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339913230) (lf 8265006136212335362102) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 1099000917779185732) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174300680324) (lf 3440993) (lf 8707908128071660404772) (lf 79174300680324)) (node (lf 16040452263) (lf 85771570872336) (lf 16040452263) (lf 16040452263)) (node (lf 15101272279) (lf 882780300131205128) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 1099008064269221996) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657363) (lf 963877532305375248) (lf 9002920932959310135346) (lf 86321931657363)) (node (lf 12953526455) (lf 1008889885857513496) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 1004418175557320724) (lf 778319) (lf 778319)) (node (lf 139105067245789) (lf 8707908112678497615880) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 1335372) (lf 972892981521170502) (lf 14698111123)) (node (lf 5167947781) (lf 136351656640566) (lf 5167947781) (lf 5167947781)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 972888579582279692) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 8707908119275567382548) (lf 13356032135)) (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 6107619411) (lf 8265105220901695832128) (lf 6107619411) (lf 6107619411)) (node (lf 13577380161132323242088) (lf 1098987173548294214) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3244397) (lf 9002956955159259398182) (lf 11745222791)) (node (lf 63225878437907) (lf 819734300642869264) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139091) (lf 1062954524547579912) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 7748299118475156291592) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893319) (lf 878297595049787416) (lf 8560172056890246201400) (lf 10268893319)) (node (lf 12550824107) (lf 119857237147676) (lf 12550824107) (lf 12550824107)) (node (lf 9445746397716005191840) (lf 860280998322323492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1007735) (lf 7453223273088327909388) (lf 1007735) (lf 1007735))) (node (node (lf 10537361549) (lf 107214866432044) (lf 8707854105766852788298) (lf 10537361549)) (node (lf 1777863) (lf 14362001484) (lf 1777863) (lf 1777863)) (node (lf 1621361844068098150) (lf 882803389875388466) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244301) (lf 8707908114877520871436) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 7231889370199221420052) (lf 1335431)) (node (lf 188431) (lf 878307492130979886) (lf 188431) (lf 188431)) (node (lf 99740291233317385855918146) (lf 927837185984806956) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 122610043519032) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3375437) (lf 9002812838871671652388) (lf 2885804043)) (node (lf 1400875) (lf 1080977173353726030) (lf 1400875) (lf 1400875)) (node (lf 7852499013) (lf 8855419053356566134862) (lf 7852499013) (lf 7852499013)) (node (lf 8255332435) (lf 1062964973599031378) (lf 8255332435) (lf 8255332435))) (node (node (lf 10805715085) (lf 3391869) (lf 8117513241818613563434) (lf 10805715085)) (node (lf 1351829) (lf 7896134284241535614992) (lf 1351829) (lf 1351829)) (node (lf 6241869853) (lf 118756651819020) (lf 6241869853) (lf 6241869853)) (node (lf 9445854497302006923448) (lf 972875385174114312) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119307280507029) (lf 878304192388087836) (lf 7453376426261984362564) (lf 119307280507029)) (node (lf 516151) (lf 8265123215508996046876) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1044940127917113380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 8707628891700623392780) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 8707691946493453205524) (lf 2483200005)) (node (lf 8191210140627507527822) (lf 1008913531129298998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 981897974504865836) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091627) (lf 118760409915460) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 3473751) (lf 8117477209723059650596) (lf 24740957921293)) (node (lf 59926403915789) (lf 1117015865977405536) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441748119) (lf 105014501302310) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114419) (lf 1044957723861254236) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 89619861700624) (lf 7748515314347014651954) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 105563317338136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 1004393986301149204) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 8560172030501967134728) (lf 16846119099) (lf 16846119099))) (node (node (lf 7969822186296669536392) (lf 1335340) (lf 9002956971651933814852) (lf 7969822186296669536392)) (node (lf 17248559265) (lf 105564793733166) (lf 17248559265) (lf 17248559265)) (node (lf 16443613413) (lf 909832139229970470) (lf 16443613413) (lf 16443613413)) (node (lf 17249018097) (lf 972885281047347212) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 8707773011286746021908) (lf 2617319431)) (node (lf 10805780625) (lf 1135014320964337722) (lf 10805780625) (lf 10805780625)) (node (lf 8781650092016033906830) (lf 8265105215404137693238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 945864779774967878) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3539297) (lf 7305676356389798494246) (lf 1171471)) (node (lf 12953444497) (lf 8264843985735028801552) (lf 12953444497) (lf 12953444497)) (node (lf 14564384921) (lf 1004411577682149384) (lf 14564384921) (lf 14564384921)) (node (lf 16712130775) (lf 6051162634893771505672) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537345173) (lf 1008913528579162128) (lf 1044953872751984690) (lf 10537345173)) (node (lf 136902151184567) (lf 927825091357147160) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 1004423673115541524) (lf 1827023) (lf 1827023)) (node (lf 141304224719069) (lf 6789068428839538032652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 14362894422) (lf 1062968272603676742) (lf 1286173)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1004410480452206634) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 9002920912068589207564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 7305658340891777351716) (lf 13745036271621)) (node (lf 1315106069726666786) (lf 117660831105100) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 7718199315) (lf 9298239982621621616704) (lf 7718199315) (lf 7718199315)) (node (lf 1657395039200706664) (lf 118760812568650) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187857) (lf 3441009) (lf 9003001991155533185062) (lf 1187857)) (node (lf 12550856883) (lf 1008885487811002384) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855819) (lf 1004384090159480844) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 6789140484234552836104) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 107212584878104) (lf 8560181064089500958776) (lf 14429642899)) (node (lf 16845856923) (lf 138548935098396) (lf 16845856923) (lf 16845856923)) (node (lf 942183) (lf 882795693293994020) (lf 942183) (lf 942183)) (node (lf 974943) (lf 8560027917512914272268) (lf 974943) (lf 974943))) (node (node (lf 10805813397) (lf 5100634147) (lf 990910679370924114) (lf 10805813397)) (node (lf 15637995657) (lf 16643981388) (lf 15637995657) (lf 15637995657)) (node (lf 16175145189) (lf 118759201955890) (lf 16175145189) (lf 16175145189)) (node (lf 3408145) (lf 6789140490831622602772) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 548869) (lf 3293461) (lf 972867689397911572) (lf 548869)) (node (lf 10537312397) (lf 119857706909740) (lf 9003056058540317540434) (lf 10537312397)) (node (lf 14564237449) (lf 138552290541646) (lf 14564237449) (lf 14564237449)) (node (lf 8255283307) (lf 1062972119552196658) (lf 8255283307) (lf 8255283307))) (node (node (lf 1188963496839159812) (lf 3342661) (lf 7305676355290286866468) (lf 1188963496839159812)) (node (lf 1368103) (lf 131952334995532) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 1008923970718318668) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175177961) (lf 1062960575552520266) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 3277173) (lf 972878685990748202) (lf 1224988445433233416)) (node (lf 1466533) (lf 8264979093723850162192) (lf 1466533) (lf 1466533)) (node (lf 8191345281055680184474) (lf 1004393985764278284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283609) (lf 972867688592605192) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1253401) (lf 1008913529116033048) (lf 972892980581646392) (lf 1253401)) (node (lf 1532061) (lf 7600923335263932383260) (lf 1532061) (lf 1532061)) (node (lf 1876163) (lf 909832139095752740) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 7231871351402665394188) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3490079) (lf 7231925398996240449556) (lf 1335443)) (node (lf 1319055) (lf 1008913530592428078) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 105558217064492) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 1098979471933562936) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3440975) (lf 9002839860469435924516) (lf 11476770955)) (node (lf 102816082649227) (lf 1080981571400237142) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531274456344330260) (lf 8855446079352376918102) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 16443662547) (lf 120960775348316) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 3359103) (lf 1098997067743658026) (lf 1204243)) (node (lf 1499191) (lf 9298167898639304491024) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1044912086343999500) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 7453313342881852227592) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 927848736091652124) (lf 8707755023276515573828) (lf 101715631349909)) (node (lf 1564847) (lf 12214255660) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1098983323445657636) (lf 7047258149) (lf 7047258149)) (node (lf 8658067553) (lf 7231952416195958210572) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074084997) (lf 3309867) (lf 972885281584218132) (lf 11074084997)) (node (lf 6509830173) (lf 102265520750650) (lf 6509830173) (lf 6509830173)) (node (lf 12249052438445024641036) (lf 1080987063388209196) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554573168874) (lf 1044942872669577284) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 9002956954059747770404) (lf 81000833945388945089052676)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164759) (lf 860277697908342792) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549861) (lf 1098999263142862940) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 878304191582781456) (lf 9002893911361545863218) (lf 1220629)) (node (lf 35737953558553) (lf 136349643374616) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266232520860) (lf 1004403881905946644) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419804) (lf 8117513223126915891208) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 12215148598) (lf 8560280149878373056580) (lf 6107144219)) (node (lf 680003) (lf 138550143057966) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 122610043371558) (lf 15369543845) (lf 15369543845)) (node (lf 17248821441) (lf 7453376395475658784780) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 9002956945263654748180) (lf 10134560903)) (node (lf 8265006124671490523280) (lf 963877535526600768) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15101190289) (lf 927847081589702720) (lf 15101190289) (lf 15101190289)) (node (lf 16040943791) (lf 990900782491205702) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3309923) (lf 8707691956389057855526) (lf 5301985295)) (node (lf 16107700398) (lf 102264245534736) (lf 16107700398) (lf 16107700398)) (node (lf 1117015867454570648) (lf 118756383383560) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9150697582724241866934) (lf 972854494452875272) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677910035) (lf 702645107102547992) (lf 9003056040948131495986) (lf 1677910035)) (node (lf 136902151184537) (lf 10469343260) (lf 136902151184537) (lf 136902151184537)) (node (lf 12987084341976450695200) (lf 1062972117538930708) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980549853) (lf 8559955859918876213260) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875818004) (lf 16107462768) (lf 8707809069770579001418) (lf 10478164982626875818004)) (node (lf 14430101703) (lf 113262583201856) (lf 14430101703) (lf 14430101703)) (node (lf 9076870068535266164902) (lf 1004423674591936554) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 990910674673303564) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 9002749779680795328532) (lf 1106053)) (node (lf 8117288054694580748428) (lf 131952334995500) (lf 1098999269853921372) (lf 8117288054694580748428)) (node (lf 15638143113) (lf 131956428636256) (lf 15638143113) (lf 15638143113)) (node (lf 8255266859) (lf 1099000916571226162) (lf 8255266859) (lf 8255266859))) (node (node (lf 10268778629) (lf 3293511) (lf 8560054952304818077732) (lf 10268778629)) (node (lf 100617059360903) (lf 138549404860492) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 1117015860944044108) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974505) (lf 1098989367538212938) (lf 1974505) (lf 1974505))) (node (node (lf 79724190736521) (lf 3424633) (lf 7453367404769078444074) (lf 79724190736521)) (node (lf 16443138213) (lf 864770298393133072) (lf 16443138213) (lf 16443138213)) (node (lf 1810525) (lf 1004410478438940684) (lf 1810525) (lf 1810525)) (node (lf 141303956185305) (lf 9002749773083725561864) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 31337759285257) (lf 10940022812) (lf 1044953873154637880) (lf 31337759285257)) (node (lf 2072769) (lf 981870486714155036) (lf 2072769) (lf 2072769)) (node (lf 1892547) (lf 1004418176631062564) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 6567806579146423091212) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3227941) (lf 7231952420594004721684) (lf 872488965)) (node (lf 1269903) (lf 878304194132918326) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 1116998268757737516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930605) (lf 909834889686761540) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 3195219) (lf 8117450188125295378468) (lf 11476885643)) (node (lf 1053944579064422562) (lf 1008926176385433690) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834326425623) (lf 9298167939321234718810) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315699) (lf 129756869156972) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 3506559) (lf 9003056036550084984874) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 6420169582758764707864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 1062972117002059788) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 8707691939896383438856) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428007061) (lf 1008913529384468508) (lf 8117477227315245695044) (lf 119309428007061)) (node (lf 11806492703664705568800) (lf 13825065004) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 1004400584578973734) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 8117396131735627300876) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 9002893894868871446548) (lf 13221601413)) (node (lf 4362346513) (lf 981891933633462330) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 1135043453861691436) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211051) (lf 1062972120760156228) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720901) (lf 3318163) (lf 1098997067341004836) (lf 86321394720901)) (node (lf 11745452175) (lf 684626311150501904) (lf 11745452175) (lf 11745452175)) (node (lf 9076798002144061571222) (lf 860280996443275272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 1099005865245966440) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946361877) (lf 107212048007184) (lf 9002902918560800620594) (lf 1946361877)) (node (lf 1405189058732695606) (lf 83567984345112) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 14020088513050675347548) (lf 1098997065461956616) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10537361547) (lf 12886237248) (lf 9003056050843736145988) (lf 10537361547)) (node (lf 1728707) (lf 113261912113206) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1062954526560845862) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 8707754992490189996044) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 1098997066267262996) (lf 13355835527)) (node (lf 417827) (lf 1008913531800387648) (lf 417827) (lf 417827)) (node (lf 1974417) (lf 1135012667535753280) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 1062958376529264710) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3309929) (lf 9002893904764476096550) (lf 13892722831)) (node (lf 16107700368) (lf 131951059927056) (lf 16107700368) (lf 16107700368)) (node (lf 104576584825608357357961242) (lf 1004423672310235144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122617) (lf 6051198663690790535176) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5838659603) (lf 83565836787736) (lf 7748515317645549535288) (lf 5838659603)) (node (lf 67623924949035) (lf 10469605404) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304993) (lf 1099000914557960212) (lf 15101304993) (lf 15101304993)) (node (lf 1056879) (lf 6789140486433576091660) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 16913031292) (lf 1062968272872112202) (lf 86322065875085)) (node (lf 14564253893) (lf 136352327729216) (lf 14564253893) (lf 14564253893)) (node (lf 13282196226605860044900) (lf 1099000916034355242) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293449) (lf 8560280119092047478796) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 972868788909555732) (lf 1597573)) (node (lf 778273) (lf 138551552344108) (lf 8707908158857985982556) (lf 778273)) (node (lf 58829174317131) (lf 138554572243056) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726091) (lf 118759604346936) (lf 15906726091) (lf 15906726091))) (node (node (lf 1812045835) (lf 3244363) (lf 7453286336677250744356) (lf 1812045835)) (node (lf 1035923583015338118) (lf 1008919577168183374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7852417093) (lf 8043744299713359953998) (lf 7852417093) (lf 7852417093)) (node (lf 7852679219) (lf 1004423677276291154) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 3187075) (lf 8707746001783609655338) (lf 88520417976457)) (node (lf 2007225) (lf 9298023783451228373008) (lf 2007225) (lf 2007225)) (node (lf 53332555816989) (lf 909804096918732812) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 8707628889501600137224) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598984) (lf 878297595318222876) (lf 9003002001051137835064) (lf 10330428900450345598984)) (node (lf 1564735) (lf 8043708243428550230044) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 990896932388569124) (lf 1925283) (lf 1925283)) (node (lf 2023647) (lf 972870987395973132) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 972878684514353172) (lf 1409392645)) (node (lf 1564823) (lf 927848737836482614) (lf 1564823) (lf 1564823)) (node (lf 42336231399437) (lf 136347495530540) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630956) (lf 945863680263340100) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3359063) (lf 8707755005684329529380) (lf 1155085)) (node (lf 24741897609229) (lf 1135026963804553306) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038389123694614) (lf 9298276037806919712880) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389599349) (lf 134154915053663) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 878287698908119056) (lf 9002839868166017318962) (lf 12013707411)) (node (lf 100617327796375) (lf 9297861658262689251352) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 738671709124853780) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315707) (lf 7748515291257270468616) (lf 16846315707) (lf 16846315707))) (node (node (lf 6789122479188201341064) (lf 1134996726765027356) (lf 972892981386952772) (lf 6789122479188201341064)) (node (lf 1581217) (lf 16107044908) (lf 1581217) (lf 1581217)) (node (lf 16443580645) (lf 1004410480183771174) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 7305793435686459179020) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7231862348606289805445) (lf 3162419) (lf 7748542319452104507412) (lf 7231862348606289805445)) (node (lf 10805813393) (lf 1080971125435793466) (lf 10805813393) (lf 10805813393)) (node (lf 13893198023) (lf 9298023804341949300790) (lf 13893198023) (lf 13893198023)) (node (lf 7449960527) (lf 909835989198389318) (lf 7449960527) (lf 7449960527))) (node (node (lf 85771571798154) (lf 3473761) (lf 9003056033251550101540) (lf 85771571798154)) (node (lf 16040452239) (lf 6862891436130552741904) (lf 16040452239) (lf 16040452239)) (node (lf 136904298930391) (lf 1004410478170505224) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 1099008059235991647) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876947) (lf 981874338628845584) (lf 972892980178993202) (lf 10268876947)) (node (lf 12416639129) (lf 1134990677302935576) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 118757188689940) (lf 1843423) (lf 1843423)) (node (lf 16980599029) (lf 9003074032256896827400) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698111115) (lf 1597516) (lf 8117513257211776352326) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 138550679928886) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 860285396771553322) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 8117477196528920117260) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 9003056024455457079316) (lf 7305658333200028598407)) (node (lf 1466531) (lf 113260637044812) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 9298122889031309770816) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662171752) (lf 1098987168514957382) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706439) (lf 3285391) (lf 990910676418134054) (lf 13892706439)) (node (lf 11289920815357227327522) (lf 864770297587662864) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510733439131) (lf 1062924286098661384) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259417144) (lf 972858892499451912) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282175639) (lf 878301993096364056) (lf 8707746009480191049784) (lf 12282175639)) (node (lf 12550824091) (lf 123155772080156) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 1004396186398179364) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 7748371178268217606156) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230797) (lf 105564055535660) (lf 9003002010946742485066) (lf 121506572230797)) (node (lf 1908935) (lf 14630469708) (lf 1908935) (lf 1908935)) (node (lf 1621361844068098148) (lf 1004410480989077554) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293453) (lf 9003056020057410568204) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 972870987932844052) (lf 1597575)) (node (lf 778255) (lf 107214061273134) (lf 778255) (lf 778255)) (node (lf 99739700883462732043010058) (lf 1135002771930857516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 990893079467360312) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3391821) (lf 7231952429390097743908) (lf 2885902347)) (node (lf 32438747504683) (lf 1117005970372755534) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241689621) (lf 9298140911126400680014) (lf 6241689621) (lf 6241689621)) (node (lf 8255332403) (lf 1062964968028889170) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 3416479) (lf 8707809052178392956970) (lf 10805715085)) (node (lf 2007205) (lf 8265069165716397735952) (lf 2007205) (lf 2007205)) (node (lf 68725718605901) (lf 122610043158540) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854496202495295672) (lf 8117369107938839773192) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101715094462601) (lf 864780749122306076) (lf 7748524331441874059332) (lf 101715094462601)) (node (lf 516143) (lf 9150593952646429409308) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1044925280483532836) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 9002776796880513089548) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 9002839851673342902292) (lf 4630683653)) (node (lf 1318945) (lf 1080971125167358006) (lf 1318945) (lf 1318945)) (node (lf 59929625468997) (lf 1008919572671741996) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091621) (lf 122610043617348) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42333143965709) (lf 3490135) (lf 8707773020082839044132) (lf 42333143965709)) (node (lf 1351104630041640972) (lf 1135030262339436640) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804250415303) (lf 107764958093380) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549875) (lf 1062970471157170268) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 107212047745040) (lf 972885283597484082) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 10201169944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 1004396185324437524) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298289549712696230074) (lf 8707745983091911983112) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7969822190145161576584) (lf 548908) (lf 990910678431400004) (lf 7969822190145161576584)) (node (lf 1597507) (lf 11677564974) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1004413778718703654) (lf 15906676933) (lf 15906676933)) (node (lf 17249018081) (lf 8117450174931155845132) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 9002920916466635718676) (lf 4764803079)) (node (lf 12953329817) (lf 105564055633984) (lf 12953329817) (lf 12953329817)) (node (lf 1843407) (lf 8265123229802647207990) (lf 1843407) (lf 1843407)) (node (lf 16175194343) (lf 1004418178912763974) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973579) (lf 3162467) (lf 8707628905994274553894) (lf 1140973579)) (node (lf 16174817455) (lf 8855139796094808195088) (lf 16174817455) (lf 16174817455)) (node (lf 136903762043033) (lf 909832137216704520) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130743) (lf 6272523563778688778248) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876933) (lf 1080953530431176720) (lf 1062968271261499442) (lf 10268876933)) (node (lf 136901614297241) (lf 1008889885857775640) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 1044916484390510612) (lf 1843297) (lf 1843297)) (node (lf 17249050861) (lf 7231790286609372577804) (lf 17249050861) (lf 17249050861))) (node (node (lf 51129505521677) (lf 14631067738) (lf 1098997069622706246) (lf 51129505521677)) (node (lf 12027736550504854511682) (lf 131953878499386) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 891817740988891178) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 972892977628856332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 972868789983297572) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 119857706909772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 63228026216531) (lf 9298276011418640646208) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194349) (lf 122610043666506) (lf 16175194349) (lf 16175194349))) (node (node (lf 9346855575561) (lf 3457393) (lf 7231925411090868355114) (lf 9346855575561)) (node (lf 12282388627) (lf 1116971880478507024) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 860277698176778252) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456473) (lf 7231862342004387381256) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282159239) (lf 927848735823216664) (lf 8707755016679445807160) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 864776894657429532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1004410480049553444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 909407) (lf 8707601870102859120652) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 10939367468) (lf 1062968273408983122) (lf 121506840682645)) (node (lf 1777861) (lf 16912449612) (lf 1777861) (lf 1777861)) (node (lf 16712016101) (lf 990889780932476978) (lf 16712016101) (lf 16712016101)) (node (lf 3457297) (lf 7231862348601457147924) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p33543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c09c918711be0f1c2c0860b0afe174c14c90e4821f386470e927d021e3eb293ec269007249f2946d283251a464a94ac04325294a46941919325220114953529180d64a0c8c985890b0e4a4401552a7894640da94cc06b0b12161c023802b0b8e45c494191932523128c81b928d892e04e48c3411784aa06ea087c117040e001c08780d080d701ac94685c722e200fc18e9036a51b01ac850803925323eb2945c5c10b7e42840209170908303440f781fb047901ae2c485831c323874420910700d63eb4159806700ca003c08b8379047901ae948806921ca4a4c8b8928d214217048c8806b22f617441e180590b3e110c1eb887d0f9a22241f1844d0b824644221826b2506464c2c38583254e18248c08431063a4a2a953c59f07ae21f43e688df0afe1a5c952c30722694a8e1eb863b2543220494dc90b11e92106948806921ca4a4c8b8928d214217048c8860b00d645ec13583c30b3e4a6c94c8fad088602641eb887d11021f343e988410fea23d415180c90c724a7e16180fd253b19bc174529980ce01940078e191c3a4a6208bc201022e034294dc06700ca003c70c8e1d05763eb494cc11901a208040fa823ca51b01a4872826b25194a4e135859f0b8e0a04850529180d645ec02c801b252645c494892978b8e4282948c01b00b201ac8bd929322e216fc8c8882b0f9a237c420883700d2439413585d10786003c94191930b3e16242c2828d064e4a44883860b057215fc34b913506060dac15280991f5a4a5608c80d4a52720ac3e688890ba20f0c94191930b0e16141f284ad092e122c8c352918b061624035917b0ba201a4872882b0f9a20dc02c826b05160b0c158528ba50240da941c5bd23224a2c94185c52142170c8b8928f808209a4946c59f05014a2e2e290a10b8645c402083c10b7a46442cf928907ae171485085bd232249842e191710082167c44287db106609fa944c43508864a1e8c080a91f594a0e41987db110a20ac3e688890b8a42842e1917100820f042db918f0b3e161c2c19283206e0f5c21a843f088646048c68fad0412012c069811b1e5610b4942c44d08ae45ec2e8805f07c54a0e41987db110a171485085c322e201041e0859f2506460421a83d6a507170c8b885870b0610bc24c849f24fd4a06250849b24ff463427991868507428415e8039232609a42cf828308860f042c3858510561f3444984a3093a125c81b918d230e04e424684e909e6460404d8609084549f615e8282a4f70bc4137859f0b12161c2c08e190d2e15fc2e885d322f6439403a83eb053249e63728183067d49de15d82b7232217048505275a30e49ae279848ca4cb224c48b887ca4c70b3414b526185720af488380a71f5949761e084a3206e00840088e191c3a0f5c24e803b006a46347d68f2b0412028c0b19259834a066411e52538b3216141ed44cf8dca060c267524f848e08842b2881f12522342926c831100b23dc40252438df21c143cf510f9022236c489500b8e621422801c0a701a1400637f870f0f3d210e1e68842912b176c19880710531222e30484390c75210e31180b3085920fe18f8313207d04d618f8307205904ce2ce866d0d4a1e7a03ec0a7005b0b341584007826a04cc11e400581fa001403e883f000e0f2401680db07b600cc01885bf040e403241fc07d107e001e0168271249e00b401a827100624994003904c850b49ac41b407d806a00cc017926324b209c401a802f005a3f0c003c5c105090016071807d01ca03f49298005201620fc93285a1006600c401680d5014e02a47fd900307da40042e8925d1112222c3e687cf11d6210c44a85f124c218c4003501d8aba19ac22e500b800a00cc018901d24ca1004805501d800a20fe01a8033006249947ff4005a48649640024007800e000c9264005a4ca09c401a803100f200b406d80d50032029c054901d2086443c0029013107e0a142c08298907f08348248439167e095441cc17706ae06da002c5a1000e000c2e98005106e20e43e687cf11d6210c44a85f124c218c421047df8fbe20fa939c83d111f233c4475265805a081c06d5253a4a64992938c917112549be3e68888800b001400085d3051549b6444926b922e23aa450c901114149a648b8840a4cf494444a5265805e00cc01a92639ee20ffc7bc5261800a000c30582a2a4bf05e411e48638fbe218a887c60b0c12443a92ec0070002496e2e883e2a4a7494c92cc02d24af171c92052558f9e23b2929c031005e00d418e8f5e90b31f5c42c52518f9e222a927c5c7050949363048420a49716ec920524987920f6a923c919107149161e485c307b5490e01a8031005a490a44cc7db1131490e92085bb0b8e0c74825524184e20a1291fc917106d21164858844a47b174c2f9523b821a48e646b87ff92021ffa91bc257019e083a325c17d030200aa323c64b0b06191a91ac17f02f600aa919c17502e600aa918c73103a21422917c63301821122916c075053148ae4328929123548a61cc83b08fc719543d8855101c609442b388d111ae1f943f188c30ffe23fc2788109087a19e2913d227230a110c8b65227887a10dc8bb5225893a12448c5427f84d209fa911c47514f948869109223005e00cc7ac5223a4423bbc01c8edaa44300c401b803d1db9487e90f8feb0882483290fc443087e3f9a90ec253075d) (ReplayFast.packedGroup 6 0x312a3f0c7e10b6216b48e847e1a16616a485a41c18a9e22dc45d87e50fc223444538567042a11520dec1bd044a070294bc143091d0cb61ce832ca52700d41eb807f00d701ac43f521d87324872947c03507ad4a361e5806f01f20faa944c27300ea0b5414b5287815210aa942c1d1039e10aa427c929109d4a0e2a7856703ca49fe4698815923e205293dc25f24c705e40df52618e5e1cb42ce40db8c3619b206bc0d70022036a916c273052d3876054842c9c3309cc91649d38c3e10b421480230e6a167248cc21b021123d60e384f091db02a421748d98b6a185c322489390ee222e46d88d8911316ec441c04d248120de025800700551fa60bb825f06b606fa3edc65d0f3d1f4e2ac83a30e7a1e7a087c57f021e18ea140c5a705011f3e2ea806307c91f3613f85cd81020a0e416806b92321fa2016c06b005a463c2dc91710b6a4644141802d231e20cc3ed88850b7245c42dd83c1214201042cf83d6850710d48c09289005a463c2dc91710b6e38748c9406b805a463c2dc91710b764a3c850402d8b3e01ac79588890b9a4284134802d21ca385c3e68837050220b43e787e911da220a09bc05f030e020a016c06b1e56173485088890b3e274c2df9191005a09fc41787d311ea1fd441587cd11260a0c8c08609078a4a0c8c98137220e028444587410e8a463470c8fad087a108c06584e903ba152270cc04f041a152c23680da9117182431d888b087a46347d68121009e386270dc12101a904de0358f2b0b9a4284444859f13a616fc8c8802d04fe20bc3e988f50fea20ac3e688930506460430483c52506464c2c4858300fa3eb404d843d026e032c211863b231a077427487410a9100b62c4858305724984016910693a701ac79585cd214209a4444859f0502386c0358f2b22e24a0c444828323020f148c9859f10661f6c44283d7086e10cc251849713a63eb48c69037230e012c104928d098a058c0df825d01b5386e8b892832326161c2c284a3092e40dc8c3928d0915385e134882b0501274e03585e90821220e13585d300ba0a2c040929f0be11f5e16180fd05d11c7e03a84108e371ccc3cf46ed8e3e1e1438d45cd80d63cac2e3917111120a0c8c083c50b3e17048c8843507ae220c3eb890711021f4c47a887f0f9e23b430492832326385c70d85cd0dda274c2be85eb0d71274e03585c71e56222414191810b8246448b884352506464c1e2859f07ae21fc3e788ed13a621f43e688df24c61ad42f946ed8b82464470d8e172506464c0358f2b0b8e45c44448283230210d430483c50b3e0f5c43f87cf11da22043e988f50b9a18bc5d645cd8b3e17c42fb86350b9e173437687450e861e0449387e511a2158493bcbfb24eb11ac5fc4889806a00cc94b917085070a0c2c3858311120f0c8bd8457085944d63dc876a91130a0c0358f2b0b3e161c2c1913522e2171c850842d111249ae1348280911320ac3e688892509497694d882ea26b4a0c8c984a3093a125c81b918d230e04e493a4e1d8b0e160c24e849724fe10ba141d2832326167c010926b22e20a0c70e925d24ea4632141c06b1e5602a47d6802f0166441c93b859f110a1f6c41982832322170413f90a0850721f43e688df111201ac795926b22e20f040548fad0166441c94191930506182c1839135250a49ea935c06b1e5602a47d6802f0166441c93b826d00424a0c8c9859f0b8e16fc85091910c1609fc415882f0f9a1f4c46f88f5026e46349359187078e1a542bf85d107da45ea935c5870b0a49aa09bc745088a18ea035c06b080645c2035d283232601ac24e918c80d74a0c8c9806b004204dc93a9180a50349bc43e413780d6004409b8fad0236386610680da826f0f449419193026e1a5c89a85e9086e386418385c8a4bb11042199286826f497409b91910b7e45c4940806aa4eb161c2c2849724e94a069408fad08824634948c68d25171da43235281802202a408c918101b610cc106918ca4bb04dc8c88e198b3e4a0c8c9806b0b7e45c470e88850fb620cc2e090a104d24a2c140413780d64a0c8c9859f026e42842e3917107824a2470e887d0f9a237c70c91810166441c136860b0afe17441fc917a9c3b0f041eb803b1f5a029492e4e198c1204dc85085c722e20f042cf88df07f245ec2e8857f04de4a9209bc627250617a413c84030b91043e479891711bd01ae94191930b3e16242c3858300d64a648508269252245c42df8049232200ac0879037007a387409b90e50ba64a4c41587cd11be3864931c3c50c1215fa09bd283232601ac2c48587252245c4024802b1c3a04da70cce192301387634a8697230e050c89a4137a53242840879037007a4a0c8c982690b3e0a0441587cd11be4a448b885bf232204dc883860b24c646041e2857f0ba23872931c5870b063866940842e826f01ac2c4858124c5043e03585890b0e4a0c8c9929921424a448b880490056049c2df919104d2167c2c18137226a1a5c087882b0f9a215c17d836b1c32441c15a92a7059a4392953c5832506464c0359299214216242c3929122e201240158137226a049c13486970b3e16fc8c8810f10561f3442b82fb06d6386488382b5058620dc2e9828b00c638761f9917a9c334a6485082692506464c03585890b0e4a448b88049005604dc89a8697024e167c2df9191021e20ac3e6885705f2)) (q (ReplayFast.packedGroup 6 0xa2a144c26b05110b2e1cf82ca88430f14210427d84d209f217dc26f05f50bde13782f6875f0e641d743ad87320eb21d5c39907550f5e1e083d687c30f0c1f043e387860f8a242c3c7090913c62a884f088a71554229482390f6208a43cc87b10f121ae43d886a900721ec401422191b6088240dc8db103522ae46d88aa90db236c465480191b62002408c8db10210036436800c906b21b441a47f990da1fe23f8c86d0fe1216e436885a8fb3233c3ec47f7919e1fda458c8cf116123fe48088fe9153240445448539202214a45ac911116922ee48888ba920f247c48e48c5923e2312459c91f1165227e48f889e90cf247c433484b923e212a472c92911c91f7649487dc918724a446148b7925222da451c92911452196494886491ef23dc483486191ee218244bc90b112d1fd648587f491bf245c46f47cb922e1f2a3c0c92d0f0123a6495878091cf24bc3c048e5924e1e022bfc8e50afd238e471857e91c323842bf48df91be15fa414c8e90afd209e473857e8443209c1104825904a0882411c8290441207e41182208fbb207c110400d8fba00323ecc7d900191f563ea800c8fa31f4400647cb8f9600329a1c05324910dc61cd837086e70e6c1b944ef8aa213ba259c553096512de2a984b68963154c25844b58aa612d222ac55508a9107e1e2841e88470f14211441d878a10729a0c54f0ac915862a785608ac7153c2b1533184ea4cc21edc3c907b5402e2ac900aa36f094c8db52e78aae4b9a96ec27325b94bb61e492eca5e709d497952e5879e4b9299fc2510acd48763da921ca50b0f349425287879a4a1a94bc6b1252d23b61e688eca67b16b493e4e1d879a38723e7c3c30f9d494e0279252a46314f491842db874e0b6a22ec55d08b90ab613a82ac856309d415842af84ea0aba282c5590a0910c61e6843088570f342154429879a10a219ec3a506790d061d2834086870e941a14487879e121a1bfc3a306fd0a661398298852b09cc14a429b84e60a6a159c2750565123e1e7848e89130f3c244429384e60a4a269c55b09a513462ad84d086770e9419d433f874a0cfa181c27706050ad613a82b487d70f2c1f5442d879a10b2217c3cd085d12361e7848c8997156c26544cd8ab613322bac5570ae914362ac850c8a13156428445078ab2141a285c5590a154cae1e5932aa63f0d7c98f533b8b82220a96dc3cf25b54b2613a92c8899f156c2675279874a49e244ac27311294ce60299244a66f065446a880f9222203a99ace190532176c208533385ca11bc17352898bca4a22410c82104410a5e2c085bb0e3e0a5a877c52725e922fe46d88be90bb244442e5013a02643ba998c2cf01560ac2997c5e30bb61c5a1edc5bf07b54cb613084e3037d402e0eb900a8e3f01a438f532b80ea17941f5532981ea03c40155327802e161c92053258b1e007c916531f874a1b7c0bb833ea36f153c3da8564a1d31ed4294814f260a49fc98f5015a02a126c24b9046a02b418425191b689170f3c2455013a026405425190e8a027126c24b9012a64714a497a532184e2176c925800f05314c7e122931d838a079a98dc49b237146ee251849b23754c660eb80e904794c5e3d68553261e11d446188c51252247c46888b90aca084c25953158f5a14a4989d3052623091c46e81e7103b21ec40e52f584a64bd2987c1cb0e5611d4277530d84ba06da804d00921563ffc24a90ae8ad3153c2b4530b8cbe19742ce5309874a05dc19d530791aa243e488890ea60b153c12385290ac94c0e9818b3d06922cea981c34d06962f2a980c96d069a274297fc5db0c054bf6034804501254bee16682aea5f31704920468385aa1a0c1734fdd886a110c7ee40558b8e015297bd0732396126490250f58f0a1e343b5448b8d62122a5eacbd5168d43be80c90f5093243ba5cfcd6f1d4a126472a448b8286122a5c9d2f7173e14945c952f78a5214cc64752f58a9e1ed42b2889324514bce1e686230b394bc60259002a5df155c27182610f7615d2976c04f07b54bae111822d036d4ba6023806901254b9e27182610ae9212630580990afe0a8c474886d10912f565f7834717a908ae1158239036d4b9609c848ca5c7005c00f8092a5c3006c04952df8ab6155c27352dd80d20a6296dc5590ab6121a96cc5e30bbe1e7a17cc26f05f14b5e12a81b6a5ab0f3c09c848aa0134b54802849120114b5624f849921851f6e3dc87daa5a70f3c24552d18ba2017c2f98083259f23bc3f7c8cf0fdd4b3612e81bea59709cc2ed8294a593188c05982b2a58f16942f952c58cd2199c2ce445b8822116c1f552c39f5a063c7b24fd79fae4b0c7df84351fe14b0e7eb92c308663f0a961c4391faf3f6c7eb843f1f714b063c687830e394afe3d2874aa57b10ec21b91c8a577088c11681b8910b233c44252b9844608b40df4807919e201a404c86d1011015602a9240a56f3d1c7a984971e754ad621f84411dd54ace2c185850e7d38662f28e18a56319541cf80e305914abe3d287250c5a147c3a68679255b247448f88fa87631e9c1cc825307614aae32a862f0cf14aa63d483ae8acf153c3d88566a54f16b4305826d013249f4151926910554a9693087b70f3d1c461e5855d0ab60faa380c7010e221e7a94cc2db015a03e421648a781420a8a42bc91710ad1f963f2862f0c6232423f2cc350c5a) (ReplayFast.packedGroup 6 0x36e2a41c0a7055952062e8805f07c951fe2e892c6a8fb0fec96385d11b7151e61d383a128f151ee6e782bd1a0951e6419882d0fde495404385f727df03f49f75477a472514aa3ac3a5074e51ce0348292a8e30e6c39388e4a8df1ecc9d0c24f27414f7e23a84150a324792357c6af27bd51b6393874ca8d7039c9f0546982f206e2a10c25101ca50842b4546781065196141926aa8c7065440788d50ad151860ec873d0a11504e3d39412a8bf1efc38c545d81d203ac015545b8f7e515a9bad375075d0dc60e2872706e151663718342a8af096c2ba545584a24fc2a29c2510ad1514614f93c6a89f14bc0f4544d82da1b442594829906a20a2623d23500560bfc19f49138ca619e241bc0a704ea20da3f2c9130fca311a197c34b02d61b4c19749138fca32cc3198c8c84271b44a208913111622fc2b482130965512e96482750a1a02bc0ea82b30b2a00aaa24c62f2711511e0c184d2a88b1c949c45443849a065aa20c6d10de950fe7eb87db235e110c8fa413d828204f411e51efa3de3fac21b91c2a87b18c43168c4ea43f487c8df543ba74a05dc18481ba98b305ac0b68c58a8731ec431787250a2a1d329ccc29f27315016a0283d6a6e71864158528f84a64dca941c5370c5a1e94123928f25064e22a1bc2430f4a02fc9f548f991ca23e248cc2431002206c48c5433817e50caa1ac0e52867090ca18d28f285f48e408453ed8f6209449f64825904a0422a16c2512766042aa15c04301a150a602e828ca84f18841595425848e4a3aa11c7250e99205e40b81eca81350240f354198a4e5062a10c453283f22a446b541d8a4e0934a09541b83061342a0cd2bf266a4cfaa0bc17909a150562939358a8274d04a08d3350e954e263d39388a81f0f3c1e68506a81b1e94121862f017a200aa05c8231159502640d8868a7370714393939b03d14d663179358a507235c3bb9282a80f1f6442354058be6500e92a887ea8034c3c04953ffa66a4d029fec17703754fee45d88d4a7f3194c07293cfa79e114a9fbd23927954fd646288d2a7e748a40f4881b10ed4fc60728108a7df19bc17653ed8ca6039440153eb8c5a4f423eac8b702d323442b4416782d2059c17c88590fa907360e681cf00554fa63188678a7cf1a9c96a4337847a0cdc16d48258ffe20929edc8c5114923e647c8678a563195407188d111ae213c3ff88ff25624f6c08447e383961cac3f153e59146114a9f1c41527c3196c22953df8d561e7a9eec65b05914f6e15d8678a7b317cc9ebd25510594f5643b93d3911615a29e8c0e30caa200a9e7d35102114f3612186d5251d4f2e0718108a7931e5416d53c7838a1c9c1b953c58c320aba92fc55b24bd4f0e3d492290e9a4f064838870a77f093c06093a0a77b056c0aa802aa7770a7c1b953b989b2498a9aed35d0cf14e7e3d9939ea76f086c9d053b5906a221a9d9d2390ad14ec642787faa75f08d40db53ad8e56105427853ab8a5e4dc29d4c73d0a194dc612380bd267e4dc446b821b274f1ffc084525b8dae05c425a46d58e4e07141cd852f0f4e091c2a788d111a6219440a890706e60dc40f381e90e9a1d2c92d80990c161a5c09580bf0c7223cc934885711be0a8c17c86d50cb223929d2c177067d4e8e02580d2a74348a49ba8108a73f4dfc9cec9050cf1205e40b880f03294e6e3a6881d903a24929ccc1cb0e560dca7cbcf97057a44929cbc1e9272b4d340845393844e08d40dc539182ee0d029c7c06924594e36158837ea7171e9c295863327134d149a053878bb648b2954c7a92451040e400881b2552040a9c2c1d10a154e0e3298452a70316b415e933d26fb497431d5371848e4dc29acc7a526fa4cfa493c727124e195414f88f9109e21949ac82c88cfb076439e850a8cef19f43b78676a6ff09149bc537d91a6235c48388ff26ed4dee23682eea6f31ecc91453778e9a1ddc33c5375900221da9b9c7b524514dc699f927f03d14dbe3d8936d8ca64d7433d536b91fe19ea9b4c1c503d14d9e05480d8a6cb07a49b1d27f26814d86398850a920b21e4482535f8f9621f2406c1e7102a20329aed3530ad14d6e4088876a6b3086c1b95357838e1c9423a84eea6ab4d049a9c88b12054d4645187faa69f176c96e534d8ffe20629a5c72509dd4d2645d84b2a68f08d40df53458e9a4cd648388d2a633222c9a0531791ca234291dc251018248ec9a0530f80ca019c11e53038fb2209a980c5b50c05246648c81e8a5f748ec99f52bd8442239a955c0e50ca602fc31687a50486200e084867910062412954c21b03d14a9e00c8092a5470f9c26852998e4a233a949c0e502154a3e3d3852f26814a0e47f867890d721ac46e525b8e9616a43a6524f8b5e385a420c04b10812126136884897ab153c92749eb87824a8a3f1c5130fc5274e1399334852f09cc14b492f8da24c5a496c247250524ae1e0929292530f3494c45658f5a1592493c7a52555247e2ac9318923b154498747db887a4af2397c72f0fb5245e98089ea922309cc97d490ba6062f52480c399255123d615e92a691b70f0494748a78c22229a467c55111e9232e1e1925a850309a4140487b879a274a09ac31d026901f613a807c84f709a413d42c9873e0b22152c26d05490a8e13682a2884b0f1421243df87860f7a1f2c3c307c90cbe1ce832e851b09ac146428b84d6))) (q (q (ReplayFast.packedGroup 6 0x110c21a8d311d1a02a4a434dbd910e20d41404db98ba2017c137860b057209fc4158833105a49bc46f87ef1b67495446583e50d421a7c34d80830be217cc329944d0f5622fc4734c5185420e941d38c511b63160414a4dad80660a026d5d3d70be135c630588de9a774f4c42f4d058ece1b22628cc510541332e2d393d9050132f6141827e916322c44194c51874a0e9c924800f0525308e3ec8832977b0e941d385e500ea0a6a4fcc3a5074e4b2a484c6010e2915f61d283a7085210ac2c5801905350a86150857c900f0064069436d82420baa150c36d1b920a8469d849d100d0db61b68dcd081237121b6c2a11a760db46e08dc507fe36cc24b88078642374a377c45710850db66e2836d292a35c42d382a11a761bbc9a18db3008209fc4198885105649bc09c856b07ae201c6de84f325ca12242c984ad097210a46dc844d105317441ef4807854234ec21a84371b9e341410487690a951bbe1508d3b292a35c42d3858525aa1bbc6d9836d292a35c4020827f106622141508d3b0b0a4b942798dbd25aa04e41eb84371a0a012c104816309ba3712377c2370f320ffc1f684d08d7313cc47642a18542374c251857c85430a846e4849f0afb36cc1ff8dc4854315f46e286ef054252546b8803d0d7220cc403815303ba1b1ca4c457d9b8a1ae44169255054215f46d984991b821a9c3b38cbd0d923734374947d105123de0508611084520a6a4a8d711b9a16cc01e9479199515f66e286b910661fbc15094951ae200f4203948519950a8618b8db1031e332c6e284071b66127c6e482a1069a1bbca4a8d710d721d9c415882d1212215c92a8dcd1052169c2be85f290530a8418b830b1b6236b41a382f88d730db4a4a8d71007a09fc2d985a71b6610046e6436da92a35c41d183a1105236ac15c82b71b9e34143b4820d07290cae3448646854331441958dd3062e27e41508dc9093e308c6d9432b854237242508c5085430a84a4a8d71065637342d38bbd18a200f413f882b04d21ae46e9836d11ee37146d9804f07b6373c1f7948b1b720f0c2e888de91ef1ae46e984a318a11ae6150820d07460e843b3839485431ae41508db31a0a52546b8832b1b9a169c5de8c51007a09fc41986ef04d251ec1ed8dab009202646658dc507de36e41e1805f0fb11ae61508db318a21ae46e484a1291e374a35cc3a1177a1ae4a4d8c511b9e0a846d98d052922374c613849b1b82371421e8dbd0ad613cc2a046b99b9e0a846d98d05292a35c41958dcd0b4e2ef4628803d04fe20c447b81dd03c23724a488dd306da3714a4b86b90e8252662b5854aa92f0a846d98d0518a252446e9948b292a35c41958dcd0b4e2ef401e827f105e4a6c41987ef0d6e053c31d80bf010e100c665549198a2523e18b89f91847101c6e242a18542341260dc44307ad0a86a488dab292a35c41958dcd0b4e2ef4628803d04fe20bc94d88330fee0e8c1d383a11836308c150948f1b9e525c22084371b9236f43b486170c9216f42518dd2a92f52546b8832b1b9a169c5de8c51007a09fc41987f7105e4a6ca488dab07460e8461183a718360a84a478dcf094652346e981dd0eca0e52a47c3a30742110c31d948f29195246a4a8d71065637342d38bbd18a200f413f882f253620cc3fb83a3074e0e84a4882af055a373c30280950886032c31d948f83ba1d041ca547b87460e9c30c83db00220ad29bec5c325d92046408819498a334ec18a8321065637346d8878b0f320e846e987170de22fba5dec32b1b9a0e8c3c58799074e0e844148dab177a34ec18a83211b62374c38b86f118c20a7c6284bbda92a35c44148dab056e34141d383a129461bbca4a8d71007a20a46d5832b1b9a169c1d383a124d620ac42b89f9062e0c146e98dad06da0bec14f8bbc93f3332c0a3823704520e846d881b729390caea4a8d71074e0e8419588291b560ae4a478dce905352546b89483292251ea195c32b292a35c42d9949886570cac1d088291ba64df44fc949729370e4c5bf5497a92a35c401e827f105e4a6c3b287671b9e3724a4585330c754df63a089f99b8a0cac41489f91ba532f62db84991b8a37043858c218d4e1b22484c5b7121237124fcc5b712131c2c36486a71b821264a4b4829a9360caa1b6c69706da36b2377c12d025637046d683a3074a19660a186b106050dbe30b864086db0e8c1d286930d2a0c0c0a18dc0865734eca548dcf292a35c41908dd30b620db41958d05057a4df21b6c3211ba60e8c1d087410e8a0e541058dc8865734eca548dcf29160c246d683211ba61a5ca4a8d710b620c546d88cbd0f260e8c3c58397074a1e641d383a1016e081ca4183951b561d043b582b90a1e306c4fc8c2318422dfc1b7836d065607ac40986590d7230bc4848719106a101413f80411b6519662d882690dde239413e8659105152a61d383a1291f1a24173537da91652546b8933d291e4df2a45c60b291636aaa53d4890191523e2218db30b72523aa52c5c52481528e08c82e4a9070e8c1d39482a9430abc156949f8b060044920549d831e2cf2a4ac31d1a760c7c6e984a32929526e25194999b8a525e2028db2a92b01546d95493874e0e8409082e4a9230e8c1d393c4a91f110c9a18db2a91b0264065548b87460e9c3028609056a02cc6de54898fea20baa43c62305695216041805f07da) (ReplayFast.packedGroup 6 0x39be73783ae9d0f4d4c33d4e7587660bba737d36b10e9399e9e0874a9c8b32f40434d298246024a681cd031a5134d62ad85591a6938ee35392da9a6b04e42444d15879e4a5a685c04725f1340e71d8e670b4a0f5c443887f106a49547228d151a160c4c6814d158de234d418f8d03a4d6340a683cd152656341a733c041007e340c730c31d19f938ee72b8e3b1c96348a72bc5590aba394630b84289c97155c2ac87690a8139162d2855b0aba51fc68a932b247a341a71dc4330882346271ac7a70ea138be3dd853f28ad381629b8e049c5302441774e05817e090c3d293b727e5380e2a785270d6e159498386f48f731ef438e471b8f721c6a6fcd4030be137ce09e92d29bd70dac1594ddf80c60a2a6ecc2b71e2d374e3b48dd29baf1cc42824dd38c3219226e7c6190c89373616693729b93163414c4dc58c2e10b26e0c58b245936f60c384e69b730b349164097878e04bc04b87ca9b6706d40d1823c9b6315040e8854a9b4f07442864421813618242104da18ba2017c1f14d9d8ba650a26cbc5d10be536462b59218884310f42104d8b8dca511a6c3c03900663b8a6c0d247105935ee27992e49af3008406a4d758b621a5c93582f910ae20aa6b1c24527e534c609080d69a4b16cc020827e9a2310d4304863a99ff16f430b8648922b1ebc37a891510f20eba67ac7df110d33c600c80d499d7004c01080d299c318b44014cdf857a09fa66cd25d0c71334e04092cf0be1333e2e3888293f317442f8469f8d4e4b4a150c69f24d508ee15089f9047532ee10480d284770a8465d823a998f223c4134cbf806a221c43f87f124aa020c1a592c699770e941d38db1074a0e9c1498c51801e490242ec7ef072d08ee628823b10ba169c2d28d7a90bb39142d98d9c847731441508cbb0475207e42e881e99770e9c1d0868d05cd22f645488bc977b16f436485930c81232e0b694410f27443c0ca46b58cde17c234dc6171c3917be2de87630d9115f62798486872f017c041436d807a063ca33423b977a0e9c1d0823b1c5239146bd85d128ea334c02f803324d620cc41687ef1b890bce9eb85ee847708ec5de8cbf0d2e333c1798d811cde0db45de8e6f0d361e4c65d860b1a62377a179cccf05e6368446580410ba21a5c13783c100be369c6e4926f11be0f5c1f1849d092e113420b8ebf1d3a3a1c279857c85e7333c2e8869704de0f041d183a5074e1ad4a3a8cc700be00d414982950032162c15a8d750c160bcc4138d87111e0e5c2164cbf997e33647014cbf997e33661d183a5074e338414946b5808209a42e883c124d6493c419882d110a49541eb947f0be21ad4314c62911bd08ee1d183a5074e08ec66c8cbf19be338600d83030b1a0a5266fc3a5074e0a4a668c05f031e020a65fcbbd074a0e9c6f98df91af238141498cdf0b1601041d183a7003201a415a8cd11bae32fc15c827e99bf0e941d3829499b33b3c1858e02847708ec7228ccf9b3a3b2ca3a8cf12926349422188db1983221c41a933c872f11341f142f58132032211dc23b05ea0e5ca3a8cd2872f0e5c465d47519e90e5e34d8cbb1a62232c305839691971a6c65d87930d42232a65dd47519bd232e02083a5074e0a4c14a9475119600642c58ce124de10bc43e84f307ae10fc67547938d360f043c9826f11c24944465cbbd074a0e9c149829528ea016400c858b19b2337c216844d11951a6e209869b19751e4e5de83a5074e172c2e8829b00d2336234dc79307461e741d283a70d36162c312829b00320ab265dc43518a7010413f869f906622141eb469b87460e9c15c82af072f51d466742f5847651d466342f38c160f0413783a3074a10d405083d710fa237c3e582f505e6314a11dcbbd198208ec7148d811cde0db6020836d1cae10d46de83d686db01045de83a7074234c46ef82b904fe20cc417882d0fde221494d925511b610fc2218e671a220e5c337836c872f2ef46988ddf0c1608dc1d28799074e17c42fb86370b961ba43a0829b00b2020c0c38e610ad6139c2a084f309a508ee1cb823b1af632ec6d0869f0d36361a34fc0350ba2017c1e1826f086a18241eb887d110e21fc93788df0fe236ca34dc0351976174402f83c304de0e5c6988d750c16358c47788270be217cc34986a10d3e1a6c3d586711b16239c45f8cff07ae21f4443926f0fe20f94a26808299ff0e941d3843f0886365c67f84f301521234217801b0b160a6a6b1cd311aea182c01a85d100be0f0c137888f0fde221446583e50106236c22684ad030e10fc2be8d911b2e13cc2b58d8b09ce1a8437488df11d651fa65fc0351066221446d8443086a370211dc5d100be0f0c1378bbd0f261e7411d8397046200cc6b18cbf1c960a046dc882b106620b46ec926f0fde495469883e5010217c422e8e2f095a03f433786091c76237c23886930d4215ac71a850b090d358e6e48d6311b5372601985d100be0e9c1d0888710fe1fc46e2d25501024fbc2f84d638066358c2218435050237062e8805f105620cc416926f0fde49544658083010217c412480e50ce24f3a6b1c0330ba2017c6d3926f07ca12b41408833105a1fbc92a80830be6061c3748eaf09ce15ac75f849f0922358c9f38e9c9b4f00cc41582809a630e8c1d3862301660ad2660c3a3072e0e9c7288e751982369c76a83c1008236e46f58dbd11b6)) (q (ReplayFast.packedGroup 6 0x3372681c57724d620cc4428d031a0f0ffc7324d038aee15642ae83d7086a4a1c6df4cfd8bd21e242ab855b0f2e337e38b84e69973156c2ae8d06996b48fc3f34cb18ab615746c24c3b814e0ac24f5c70d1cb523ce08c80928feb1fc444847f3861a01843f986992672343a3f9c0610d32340a3a2c05d28cd06ae0d5811925f90c360308cfd061a359c34cc5570aba1a3431b430d80c233f434c80c51a7209a43f987451ade0c346b0948f0b4e0f1441388851ab2352c020843507ad1d160628d3900c233f46b087f50e8a169c2ac855d00820a04419888507ae10d49438d528feb169c2c185c30fea352c6a98041086a0a82429c83524d51fd62ac855d015210c23f9c6090c16354c9e08d3e8e8b4bb46a546999c92354a31bc12108e10c362ad85590d2a1a5c6aa8d151a85031618693d9018911fe062830d0412155c2ac8542861b0184730410f84a24bea063c26d0b4235c2062c31d1aba03146b380c71ade1d143c887890ed6043c28883131ade35843c487970ab2351c38b86f11961043e1898d6f1ac21e242ab87971a8e1c5c3788cb4818f018467e804d29490316030831d267633f2030c0c71cae031c6b0847f00c203149e08d3f0b424b946a5803b08861a62062c061018e35740628d6f093a043a062c061018e3574062810fa5ca352a062ce3b09223552030c47f00c2031c6b080c5021e366c18692e51afd0c3669a84911b1d043e9e08d770c160aec2d092e51afe00ec221830c818b358423f80c725ca0314087430d93d61d049b540c59a6a16849e085570ab215741868ddd1cca38fc71c826d01320aec30583c729461fcc479840b0a82150c66b874103ba00bc31b948b01890c369e0830d088600ec2d0869987ae182c15d8099088600eca4b430d8d320c3234ed403258d1a6669a84971bc5043e97293c1021e52a2186c3231bdd043e9728d611a6a1a74a4a8d6125ca34d434e87f50b421a6408783231d4a1a841868e0e8feb35842e985d1064639e2087c44300760f0430582bb04da238c08787f50a6a523234ec69d093a521234ec60b057609b42d08e391cca390c1e384450e8a1a54087469986463b2223fcd6700c20c746d24061818e3584a4d80611ace153423f8d351d4115362ad855d0ba617446e8447f8a9a169c13485590aba11fc30284288a9b4f04a4e882b1d7911fe1e388df0d421a5470383111db101866f480c72782526ca4e8d6119be52ac2ae855b082632e4a478d5508fe34f49958d4f013200e42a683c70c16169c134827f105620b4934926f11be4954151869d0d3217c433886730f02214c45482cb28d601841f1447f878e182c04c80390b4e09a42ad854d0ab2157413f882b105a49a446f925505461a7434c85f1058a0b1c339878111524f8461e847f187552ae9e780c6998333041eb4cdf9bd2031c9e0949b293a00e46b085a70ab215749e7842b085200642c585830e22337c99e860b0aae1574419882f0fee4a6c17a948b0c71337e22193430072169c1348e2d1cca38e41e194a31056337aa51c60b11be1a8434a8df7062239526f4c0c72782526c69f93c11bd235842d382690ab215749e7842b0852378c00c86050b160f1c3888de10ba2528c41588df0d2a0c846f754a99bce37742488d351bc5528e01c85a719bd527615e82b71bd1526e72b80c6a92f155c2ac888711021fe494d80cb0c764ede0ee93b68517174c02e828a9d7f169c13f4dd19ce64cac6e840c7818e525c75f54998da62392a4bc5570ab23abaa4ac3231ca9524630c82b29b0b174c2e88d739ae64cac6c2548784a61ed41d78893236d031e75f80c71aa518d61c682ee818f35646a5803b1ac2169421b83d711024a6c44387f90136155c2ac855d0a86150472581dd0e82359c0638609291618d2241c7cb0906237a75fcebf290e35746b78d59093a352aa47c55b0aba174c2e88d3d2656353aa43cebf290e523c1ff8d351d72124c74a4e5b835e4b7a6dfc55b0aba174c2e88dbf2656396aa47d4871d7e523c69a9491093a3a92a48d4871d7e1244a47540ba816114aa16c0e52859523e69a8e55092638e2732c55b0aba174c2e887eb9b6e4cac71641df83be04043f580c69b8f156c2ae8dc72656399273cc55b0aba37549958e78a90f3afca43548b81fa19bc23843f399de0fcc73554879d923aa469a8e9707fe125c7215485892e3a5aa3fcdcb265639aa75fc3211d7d51f61888e00a8f749c443e83d6a8f3155c2ac851d0a523222a3ac03b01961fe444383d6a88f18643215353a6a619e29f9c2cd05353afe71d8d5d1aaa12446a58d5987fe356275ec5a71d5b00e413f4e498ab2157494347eb8fd602026b0cd611c913a6e2ab85591d1b1d9c2a04d619d5a38ec74d85570ab23a342488d611d7e3af29f7c8dd0ac54f7603185d507c53b4e02783da9d5b3b4c724cead1c914dce98386f69da73b4c251849726e635829ecc5570ab208342a14ead87fe3ab29e9c5bf26854f3e2ad85590aba10ac21480210b26123a9e0c5590aba02cc3118430a76f1d042a253739a6a3a6a9b5c5570ab2150297cc5570ab2150c1c98540a5cb15642ae842b0852497600885832491443e3b793409e2f4f043a44ed58ab6156468a4ecf862e1daa765c0e727b93afe10587670a893abe10585429d3b091c74393409d1b128c24c8ed31c763a6a3f5c7f50fd5) (q (ReplayFast.packedGroup 6 0x388603588da9c2b4c1c2b44e13910a35d2707c2d90cd9381e70390a9087a3dc2703c443086a3dd2701c0a701a937ee8e891fb086e3fe265ac03500ba0a2c65a80809bf32edc5fd8633182d37be6fc83d69bd735d467a828a9bd304ac3c44de380320ac26f0c5a52809377671d8df290930aec42449eb8a2227aa6eac03b183537463d18e029b931454a224dc7848e513a6e1c7a7283936fe1ab943a852f171c14b4929874e24a269fc5d71a7d260e123898299d309446744b9f8a2e2e7a6dec03d24d5340e2de8d028e370e8c38d4d118b5634426ddc0e727c536e60e593ac9b6f14749ab45658a9e15926bbc5b31aed35ce15d8d729b5f00cc75f4da58a6651e26c3c0411b0d365612292a89b1f09849dc48a784da229a6c2c047249535fe2ac92309aef01041eb4d758b4a236a6b9c0990c160a8a6b8c4f3085d35be28891b69acf16946acc04124d53556372941a9aa7175c2ec879e9a9f176c6dc432d8da60cb26a5d341283e11526a3c0210026047c10180d28a1307442844d43845a08941074d3f8c2616d42ce4d3d80de08f269cc24b0329260e28b9340930326044c1859c9a0f11d428e906299d3038ca17933e99cb18bc3d2867899bf0394329845499af09943e3857499a302c427d842e999b029c1594cb98f6e1c52658c36503752e7e0e387f293d724749fa856291e7091c0f347f3848e07a23f5c245017a1f56072939526d11e5e3d694408f131a5c17c47118f5a09343ea944c8aff0c5c710443186b606ea20dc127091d0f6e10392f0861b16f4115c6191a0503162f480c506420c320a5c04300d223ca09bc2cd0559031620d8e3b07b600f42d3814b018a155c2ad8431026e38e466b849524d6390c71f88330e221fbc3868dbd072d04de71d803d0b4e155c2ad84991d2a3394115926b0e1a20cc27387ef026d10c620d8e3b086212642058e948863052c2058e3e88370f6c01e85a704d2052c06283c307f6156c2ac855d0f1236dc72a849b1c720f3c94b848925b637dc0938021003616343498593086238cc20d8cd725ba0c9c91682f910b215fc16686111bb91e261ed85a704d2052c0a380c507860fec2ad85590aba128c24f8b9f1d9237541e7929709124b6c70781270042006c2c686930b2610c4748878905f20c9c14c441b8b4e09a41e1805f24d620ac93787cb11be106c6d0478990b215fc3048e4b1db10f6e0a585e90f121fac0a385570ab615641ed87f309462e7c6ea8eb909121e5c96d47f38aae156c2ac8db71c72122496d8e3f0f2f006c2c68cb087b708e42ad87970ab20f6c6db8e39079e4a5c24492db067e006c6e443db828e08e42ad87970ab2128c5cf8dd51d720f3c94b92db07b60cfc2c692dc8fd71e240a580c51c7638e46c785a5007e171474a831b045611fe0239240845738540a38ce5045611fa3c4c14b0932126c6bf831f1ca91c4638885a11c96393a388ccd70062051c1158e1308ff4b7c0c786e925a1052e06287110b8e161496d85c308fe4f64201814a8e23100c062805525da052e0a583ff19d1052e0a3922125ca052c1ff8d948297017c1e185a7029651941cb414b8b4e09a41fd8187029649ac415882d0f9649542f986e925be39fc04d8d1e88ff11fc764854d89363a5a23fc4a1092a3a92203cda1111e20ca1f7c03119a10f6e3c485570ab61e5c1158cde818b17a41ed83ef018a27ac3f9840687df156c2ae8d7287b70f6c1f744078ab615743f543ef8bd2018465c830d0aae156c2ac855d1a6a101c1f7932b08fe38b4248854d1cd511fe2f4806119720c3469a84070aba156c1f7932b267239e424993d91cd50fbe2f4830d1a6a101c0308cb90aae15641f78db7092215346e543ef9b760fbc6e343db9a723334019855b0aba371c1ed84070936126424a8e7908fe4cac69e447f9d3639aa1edcd070ab615641e792971c76122496d847f1cf2004c00d858d1aea128c38883271c5a36ec929829b07b632e416182cd1ce623d46f04d07825a04ac68384070d6211fa69ec3ef1b6d34e62058dc69a0f156c2ac8127025a123c2034d038eca190a67ec20727451ad62ab855d02361ad42384cdd90ae09bc46f82fb0c0a37aa23fc55b0aba11fa658c29906ae0d6427343fb8ba20fec73285d313d70ffc6e343fb8ba2174c1fd87f3894612643f98e7887f717442e98dc707f617a41868d3513d6101c24b8e788fe738ec20343fb8ba2174c1fd8dc68a9b08242a1447f9bf64cac6d743fb8ba6174423f8ed507f6341c203c55b0aba370c9958e5e87f70fec23f85e906220c321fdc5d30ba20fec666847f1daa15dc2e585e91cf2101c03080c5061a32e465887f30066061c9358d03106615343f78ed319ba399424b8e5e880f1e243cb85e90e2e0fec2ab855b028e08ac27343fb88fe3b542e883fb1cbe33f4a478499080d33f60d687f2880f101c732447f88fe523c67e8d390f121e5c2f492df0e2e174471d8e5f1a0f12646834d398ba6172c2ad85590aba4cac38883ef0036399424c84891b8533f611c8797067e17442e985cb04560fec96e8dba88ff08e43cb833f0ba617442bb85cb0bd2051c23f8cb10fe6061c0d68ccd006649ac41987ef19ba36ec0418059053133763888059010533362ad855d19ba4cac66647f38ba617442f4814708fe32c40308cb919fa1fcc2a68d03008200cc73283ef080e) (ReplayFast.packedGroup 6 0x9ac05093029deb439c15c90da9de73cdc7798ef5092e3be279bcf37094612647a44f379e82126c79b55638932431aab0c04b29fd557e8558fff093642d25e9cbd3182955764f189cf2646263aaadcbb52ab34bd45d55557981e4bd45f6555586d20c14a44555385aa55461c782e69dbf3b7c15c8edcaa9f169c896c2b7225955367bf85a71fe937667758dd91e194246848954921bd552e7bf8f8d2a9301742e64f9785723e5aaa3c5a10b564702aa1c05d2a850b6616c94ecaa8b1e1c3ca9522aa8716b42e65541a00e063c85045cd80661734935553fa46606fa035c8db006a01aaa9ed1c3242a125c8ff4f8980be01747c450f380be0174879550b8d62542aa9dc03d1de554e63b38324aa6f16ac3f054e79e260ae477e4b318692521a3a6c74d16612d7e1a68b5ea83f1e3c3c394e69d9f1e3c3c38ece8fe7091c3f94fe3a83e51aa7edc4dd24c53e760e28d629847030c3188eeb1f3a3dfc7f18fdb1f9e3fd47b4805f04da0a041e3812d0142308a3c9c34b0f2554c63d89530aa6b1ec4126935ca9ef092c1a6950096632cc4a7b5533827a1222a98c63126b941268318497209154be21b94d78b66314a4bbc977069a535aa96c7b30cf154ae3d8935caa53094c449c7b50ad2224c94755278f0e1e54a92c6c30e2d548e3618718a75b0adc9d6552183b608f259ac3cb079210423a6cb310496091459a41e78e4e07140f3874ca44f489c181486ba84a21ac9e3551f8a564d023cbc7ad1c2a1e5aa8ec22d046a02d4919543f8d6e149ca094fd79fda10f48f847db9fae50fc3ed8445088246caa8dc0630519546636892bcaa2f14ec9c255038f5e540a639c0e518e5531628c94c4aa2b13640dd4d919b224852a89c2530ad154462738410aa1f241c3a34105820a4d0271cc7ad0da238e2a86c20104cd542e0a1848caa1314e43b5481b82ba4b5a0f5c81b03d532f665e8082a93b1e3c3ca949caa0f4f5c13e47f3838a1fca4bbd4d7069225daa82d00700723d92a81c7a318f54ffe29793fea44f1e743cd813b244d45d68cc8fb1088645d2a80c7b3075d53fe09c8162a9fb18b490c54fb8bba0faa826c437209953e6316938881d703ac03b47cd80661f3213dc0330b9a09ea598c253048e0934598426384c615d2a7ac58129e943c62e990f0a9ef2d641208b8888b7116c2ee8410a9eb160c33654f38b5638b2a78c61b085953be05280a3047953b630e82b0a9d702bc11e541789ba505aa74c529290d535691994d500554d2628688d508e64d22a73c31f0ed54e561239394a9cb0c1c1bf54e3801e006406c54e180220ac2a6fc02102c5537613a827714d24bec52154db869a14b4a4353638c66500a71fc54f1c7e260a5eac517038e2f526e3c52f26c6371aa6cc61d055d205e0a78533102d4c5605e881684334cdc10c814f2629535e4bc834b146153560ab81b686030d5c18054d38a4e521aa68c58d0b2619b2a62c5551b721caca62479382d61b4c3c9486fa8e221baa67c33f067a05fc91654cd87ea134aa65c6130c8553261ee83d10821531e48d874aa98b231447454c38bae180aa60c371038a5022a5fc6130c8952f601985cd1b5d52ee3d186b70de952e600b802501b128568c8917108863eb24b9c3cf0796132a4b8c97112e61672509ca13142a1672506ca0b141a16720fbc1f701b1518e0bb835f25990c0618093a4a66f09340a79337260951060b687112882126ca3154b787022ea2a5ac1d1091952b63d394aca967074410754b18e4e52be35b874aa95b14ac2b054ab848e52aa3f9c7f30ac552ae2b188d3018620545cf417d89a205f426554a9849a1494251948aa94736e49ed8dbaa93b143411684d291e7071440a88f283cf20740f353ffa7fe51b2732c34d1cc9500e3d186b72805526e0a781eaa92f14f49c247938f261bd2a4ac80110d1523e3d68568a9174cdc2b1548983060d0a71ad3ff1c6952160b884b2a8f314b45fd5311a6224d02a33c35d0e2d49fe126824915d91fce93f87f28feb017ca4087f501013a967528ddea8cb1e9c293934082fb05f4246432d82d60cb2a27c24726d15116285850503aa4b4a197c7ad065d50ee36884b4865f0934197541d8f6215a269dc7b10ac10cbe69d832ea83717446654e4b80be392c4fc5405800e0612a01c5310ea139160198e44a44f04fc11e4fa9a44e3ecc7d384351f511d0e3a188e483a707640e9848ca7c700cc6d7805f0b994f860c18340a7b3135c38e53d5806600e47754105a47204126efc5d51bbd4ee68fc8ff5086e47329d6c03905ea522413f41ed86ea0c920f5c1eb042207b29cac52f284a49fc0f6537387020aca9b5c00107ad2f4e5f6834917a54d5e0388298a62f2d145f6834717a53b660528ed8a17f42cc7bf8437217d4c1e3178c6ea5f707641bf52f180ea48b2035c06b010d3a860388ea0a5bf18bc3188bfea5b7397ca2b80d6a553017471652978ba60a2c14285f0a4a71adc90c52318da6374290ec631018610547ed4f038f5a09342b44807801e201a76cc1f501a13ae621a88da9d4b20f444787ce9d430cc414c4e9b886a3c0a74ac43d08a53a461298e5a9cf300c477f4e7386f20aca732c24b1cb539861a58ba69cbf083406b4e5b8f6a39569ea921c9c974b3c0404e498de2485271fc72b262d205e12088169c734dcc2b446f78da61bda716c0350102))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9a9e3c1c528124f1a354c6ad0d521e7a855c4932155555e24b90c2aaab11046ba522b8bb60a621b9d22b06e51a8e35286a30f3d554e12180bd03d15046a0885609cab1ecc1298e54aaa31b6c36c859ca6eb093c9ba554f86be4e42a1dc6010f714dd69ba810aa6b705b436887af075e21cc40788bb121e34e4a26849b0de949860b6943a8e5b4d6ca8043e98bf6553a0bec7310e5a1e3426d8cb90d8205f41f49260a8a71ec4a29554f8bfe49823b5c7b70ed555363d5945311aa235c48788ff0de61dec33d554b804610ba043c525290d021636e84d08003021c0008084aa8b17843cf5537a576083a0e7c15b02aa0e9c994823d039e4ef2a9ac27305b554b696482daaa4f093c3ce53c9a7920d0a9cfc24f24510b2e32d946b273e0b2aa81c51b08ea4812a7ad3750211530e0bb81b6a49b00f4935924d02a53e267c491cea92f194c3ce539d8ca64e72a3cc5810b16190aa0fc51b0d6e4bdaa0bc61f0851502e30a8642a7c33b2ca35939f91562152062c0c51ac14e763d9939d07594de62da858b0c2a1c043014e9d8f623a729aac12d025644f29a9c7b10f4e31f26eac5ab1ba924be288892e8bbf18742ef50dd8cfe4372978c5b32ad94ade1049560a44f189ca9b52078f5a540a196c34b06590c063708300a3d71cc4a4b512d8dca4f8286ac5e525e1120e1e38482966b1554a054337874e0cda0b3c16b02cd116e59a845aa10b1d941925083857a420a262d1bf1fce10dc8f5448f898a123a7c9cf93057a0aec8424f939f260ae47b8500b954e11d455950098c3610a2802d0d5225a3fd27ddc0b109fe076a04ac12301290a862d9804105413e5e24d8fba9f13481c24c90769e933d24ab1900e9e93125c2519004812b1a1404a4ecf9f2e4022707d4451b8a0084969900a9be71eac4654c5d8f624d4c69d4c2382d605b462e4b938f624d5433c466d88c619b22efc5df1c1d17362d3805f0b9902563ca8ecf071e37ccaa980951f122e4a35fcb3f17ca0d1c5e64095871e025435f941f0a1e37cc23692268d7f37cc767838f012a04843ca846d1f12554c1738f490d7e2e4e5c98c232722442c318918b97562ee41a48ba6a2172ff45f283491799308e77d86c78c6255c235fcf890f1e1e1c913850f0ed60e4c36386bf0642530caae9221258a0f3c1e683cb13ae27044f48c2313213bee5d58b39069a2ee26f9c0951df63b3c1c782e707260b0caa9805501fa11b47c490911be6429679790e722ee32d48cc50918b76530a77dc38f1e923bea7c4d527081255127a4c2d105cd3bee1c7864d1df62eac5db8393273e2d9a77dcecf071e048404a82e70cd20b0caa980fd1bb23bec7bf9081005e017404087e7247e3d246ef83f7216d3bee77d840908020fdcaa28f890d8e180a77dcefb07da4242845d0a51f660adc8854ecf9d9e11b495b4ecf9d9e0b448c54ecf812a0c4c845846d1d9e143c1a28121071e4024abf5091a1e6553caa64efb9df655acaa582b72121422e236908b256f0d1404a8ecf0a1e554416e9227a0fa55fc3189556a1170ffc1fa840908da02547678345211655428c5c38929b1422e16882dd05860254287812101fa554cabf8dd91df655ac8794efba1aa420465a90b29dbf3bec76f4f979f2e422c15d8f78a0fb2f94a438bf89df70aec15e8efaa01344947f582b721993d2686a828b21011e763ce93789c8b1e741d54df38c9a1e545c994170e9a4e4448f8bd397d62f441a48c10923f094c48f4b93982a2fb45e9834d27222d1248fc24716d924165d58e911769025623194bf29ea554c09285bf012a16d420887950d8e32e416e80ed0b0e1614236862707121da41c9890528f23f6c966807308b5241620887952aaa116c6f9801900e655f48c5479d920a54b204ac46308da025427294bf29ea0b74313947883bf402c6e2409588c652fca7a82dd01da0b0c2e086c70b12161c2c2859f07fe0fd4204846d0c4e048407e879d0f3619343ca81252aa60b44804922728f2061c7ed819d02ba057c96a823d01d60d04a6a8095123e02c42a181df256e2e4cab2849d09223d220efd5351c8a41f4aba8bd3282e55e401781deaaf33dc47be8cb51ed9077e0ef8441087642a2a0bd4172a562dda722cf891c8954d6ab78f8920fa42f47bd90af086e38b2a3cc64d072651e2913c64d0f2a0c941c48393244e0d040bb9479aa6a1d34a0b955728f2303aa0bd52b273e2faa804c31508c652fca7a846d07ea0ffc09280ed0d8e16143ca90092af2505c6f98ef2aaff2eaca438bb4a01352fc1ff846308da0fd409294f501da16143ca9579282e37cca5f95530b821b1c07e8769201155f63ce878f0a0a247c6e24df38f3a1e6c6f95579a97e53d4aa982dd0f2a0da4abc957b860a0d0aabcc3690306139aa9acb2d16ee54d45bc5577831e0ca459d4f899f1216cc2d89119056e3f12abad0a3244a427a804d4bf0b3e404caa49008a1bb16fca5f4f898b9a55247c4805f056e4372ab9d23326195596ab28f3ca1af16bc86b5571967e2ff41a68be4a0fb017402f907ca06b40bc81f84972069555618a94692aa955be5d58b6726462ed2ab6c5ab0b4a4352ab5c5a70b5a16cc8e655698bbe48b2ab3c5df05aa48b2ab2cf410de23c8aa90c5d31995462e3ce879b003601cca9050f3a1e6173286dd0db094612648c550dba2f2126c8b74f3780c6) (ReplayFast.packedGroup 6 0xec22185ab19812326357830291531e946704215882a1cac0e58db909e2232410a88a908a5132626483ea821b0ddc181407d859a370403e4107820e085408651a1873a05ac4115187a192128486748b3845208dc0dc44aba68212ac45988d2a2b31ea40e385231ac54476289841509e34d049fa84f0a1af14b49b850c387ea117281ad4792601378e14a82930b16378a7c9c2bb22193b5634686469d931ec498c4ec3855a02aca754ea986aa44b274bc6c30dd93a0e1ae8e6b8dbe1c72721c6550f623a1ca294e3b8f624ac4a294e1789ea121a700d0db2069379e5ff86b717f9372ea858d8a92fb298452f802a92f725f44bd802a9b373f8488e82b72185358623a944c9abb0f242bf83fa9a6b04c4abf4d238de23f4267fc24b26b533bea02823c99bb16ac2d285af2435314e2d290d6989b45c48c38499206d21fea1e8c4d0c6632da35ac58b0b06180a320d159234116462c885890c0518ee2cb85890c8115fe2ca85870c81156e13a95348a9b355486a912c89131b7c19f42ff85fe0cea207cf93222e42cc15b8fc287f715ac3ed43a1874e0e8499943f18ba617c21bad06d238612648ff42fb8496093c56942f98c1618ea09bc0a9252903162e983290be623ac91f8857051a002c17c406380a2492a030c26d01321f2a02cc2fb1c8601646cd80c51d920c8c71d8d5d09323a5a02cc37500c201642d9813700c6314c2ac855d250e3a0c34384351d85018e09b866f00c633bc2d980591ac20fec6d58dae826f01842ab855d0c6d018e2d9804100c201642068d6107f609fc41692550d6901860318cef00c2100c721406180c633bc69180c51d9238ec74b849900c2103c75440c58946125c69a8d5c80c7348c01c805904d2156c2ac813700c63b242d891df018a3a0c9e08de7013209fc41583f11c860f043e58497024e122474b43f180b200e413f882b04d215642ae8429279e181474b83c711be10041fd8d60818b018c76485b11a46026c1e2813700720164134827f07e220ac72187cb23aa0312031c13700c50fc602c952e826f156c2ae805d00be51fa031cd2300c604dc741843706eb390c17dc3ff1d5104de72b8ec308864b9472140639a4604dc74193c11bce02640318e431c763a5c1e382fb23aa04c4a3e8d5c826f348c1e2809b00c6390c17d91d5026d0bee01c805904d21f644198daf05f504de69180c588020182031d4d700b309a403183751c860f0402085b30a9a33bc2bf8e83026e031469183f100c2026c21b91d511b601649af40c58afe3a0c1ba8e430d323b0c21a82a080b3016402e80c51a9e372a2bfc0632782379c15c927719fe3b0a2a6c54d07f239aa2a6c13700c610340628d6107f60dd472185b30a9a35dc43e887f247e49546ef85f1058619bc09182e88a9b4f0474184371a460fce053929487e3018c2db82bd056e3b0c6f387650d0e511a1bac0630802358420193390b4e0fb46ae8e6b19de017c1b6857e80c7018c09bcde705720adcadf40639d924f0474195c1026e348c15e809b1d86570c30c803d23aa477c2d8826900c6385a17dc4011ac1018e9e08e83078a215c3e582fb1222372c031805d07e50bee1b5837505f6380209bcec92b8247549e08e83078a477c2d880a72b8a15347008ed510ae337417d83f106d604dc6e54ed5807a16c470b454d9daa15321f8c3fb0baa35841f88e6aab8b3b24ae095c38946390aae0d5c31ac257042da86190d12191269acd351d2d57066ae8ec3057a5702ae1cd5d0bd20184ae0cd23014e081c09093a2ab7f348c34c8ec2ab7b16d43448642a4ef0ae43b28ec2a3ab04b409591d4a3bf1a5c34a91d59c023b5474b4e358f4e38d28acd1df092e4752814d159205a125c8145159894612648ac4d6f8b4e36bc9eb8d96915b14446b793f512391dce28d891c89971dcc2658be48ee71ecc3da927689971dcc5fd87b10f4a1eac5fc8bff17fa1384265477388d62fe43d3838f17fd132e3d0822502ca15d4717850f0a722dbc5fb81c70ee61dc43b6846b08da117c5fd8aeb17e6090c0728823119a22b42778cdf08e611d41ee8bf50dba132a45cc8c5117156ee190831703754d96123936483af15542a78c0083ab075c0ea55b982f256de12a81b8ab6b16f432055b3924256c648794ba8d4b1a943538508ab5f21e491455ad9d3e126472652a38dba136c95155ab8b12166c36455a98b6e1b220eac1d50055569e1b281bcaa97552c2ce44d3846a134aad2c22f0a19568e398850ca75307649d455a18e6a1ce42ce559f871e0b92acec015004e058aa6fc01129bd566e3168e4cab330b3486a40038aaa15440015597893a3a9aacac2c31d4951ee01d947b2b111a06340879eab2715542a880a10c221092ac8c58b0c89563e3de86dd0e29560e00d8162883f012cac14003911a49bc44b887d083e000c1eb55898aaa1544ac4558da4de0f82ac5c5550aa2182420e48298aaa154c41455898136107aac3d26f2901561602f83e0ab07081c9b35581a4d2027c15281c90f9555fe35082f881130224966557d8c12108aabcc02f010150a64159428aaeb22449378835285323ac6d7863113f132fe2e9805d10fa32fc91f9428aadb194c2948e9caacb137c04253fba83a4fec25a42cb81ce0b2aab1c3a50dbe1e7aab0c6dd0e2d35e60098d78aabb005401180d4a84f0deca1354098b0a)) (q (ReplayFast.packedGroup 6 0x24eaa1ac4e119ad3a1e7438560a79f27441c693cea85350a455e87b1158550a63d587ad15754f3e4e88025002e03449e754179332362c4d453cf85be4f3aa02c0bd28694f3e1c7857f279d375e1e683cf1bad4f6e329952aa79f458c1e483cd0fb629e44d280e505be2a243298a03281a0e3c54853c181ca194ca0653658a6a149c4d7535fa7064f6c4675343817e4da2887c4db0dba25ca450c63313f5227644e88a11146235c8878452a63309442b1931191ae1ffca2a52f18a76452a958c3cb079e05e426e84cca55b458c23852778c5a19e28b1c66b22c549ce522872523ff4ea4535516387960f3407c845ca2bb45cc8c48497232d455e1e483cf22ad456e1e583cd0cc211728abd1fd237e125c9075153853e12228a6c34d26b5452e0e8940ea03b14c428c8ab8891351549d88eca86bb03e480e423985fa12220bfc35d0dbe0e9419f833d047205fcab3879ea2931c946db87a30d6e230ca6351438d5a121a85fc62d1725381e70390bea2830954a594cb182f2137c658513d8f3e13f46e0513b8d8a1bb289cc4571b8944ce0e2852d01864d92880c52926c943fe12385172621438629782472711430630986150f3d352e073865b1a9542ce2938bfea1371b142e45097a15a430424c9006a12b1a9c24650278f2a1e1c38e4f93aad64bc485985a121613c6635d86c10b39392686586f1219d37de72492109be31f0474148bd84aa073c0dd485fa0da128c90a48499fbe125c7f6481f8bc21b741f540c981360322408c03f07ad03a607780e908591f7e01d87d98b4a174c6f747d195d20d2457247cb8bb60f1a34ec619199919d6128948e8b731b440b6865301ca114c45e84b2891f1d1c240d2ad0ce90f1e0bb9356818b1a5c06243bd8dca52221ddc69d1ae90cb6279950a847f097ca61412fa3363e4c7da412986360c3c93c40bb888616e411f81290176110c2dc83a11bee11148a0843d227601e4097913d09e635ec09e82c50822115c21584290162164c247823c858b04f4279953323aa12f42c9914c825f00bc22185b90252450c21e913b08e60f1c1969147058a44e402f812f21c2454c84a8323204e4d5416390ff04da02643e8800d108a224484d42c7859a3c72097c5b9088604a48a182c5227210f489d812f21fe210c2268f1d05864542097c4430b7204a48a1826b065a451c1629139005e16846f88df5013204bc16387e728520e5c84a83230636409c0c79132858f017c1e3926f0f961204a4042c58b72110c163412f80ba174c305809904da0f1c01785a1018e212447088270fce23ac16292470fb2020404185f31b3a04bc080881e865b110c2dc91570d2a110c2dc8129228610f489d816f21fe210c2268f1d05860b348a890e082df017c2e883c7005e168413680990c16238441392510fb211dca404129888616e48ae40bb888a110c2dc91410ade0e846fb843d2276049405d8019003a425c09490e100d201d478c913902de0f0c238913f0812450c2d085d12296454c423909522023c7417690ff04b20ef4136860b25b2209c8a485428253110c2dc9157050e02ec22185b9044e08941ee812900ed02ee2dc8443017608fe78c8129881644fa05dc5b9088610f489d8125088a45042b7915b08e2115c89c805f07861134017823f1be237d41dd826b0baa4f74448926f0fbe1fc4475915d228616846ce80832af217cc0b580bb01fe0d2c196881f001a217c0948810877716e4221843d2276049422291410ade456c23884572272017c22690e107760a4c14c91010b96211c44783e2877716e42218125088a45042b7915b08e243848b18225245a0bb42f183bb067d458e2dc8443087a44ec22b9139089a4404423888f1b42450c8aec409227d456e22185b902de455e89c82c787ea44fa0b7c5b9088610f489d8461108643fc3058099057609b434791430b4219bc017823f1be20f0c2e8805f22ae4a5c2f882c5058e23ac93787cb2b0252046d0816f1669455e22185b90d1e450c2d085d10cde455c47585f0a2af49a4937909ba13636828a9c5a12aea50a46d09269213545466d0927305154536668823ca297223c2e883c30b42111422185b9228210f489d802f00be3684a40844d0596210c21590ff09e609b404c8849227a12043ec51498d260f342798427227a167434a85c5228d426e21e84430b7244ec22682cb1086426a880c5b908860b0c166909b9ae643fa84bc61f09f210ba78ec0b30c460ac26e0c6a9091935ee05684590855171e27c94168b7310f41ff915107fe16e481583ff088a456c99c83ff08024d0c2cf85830b0a171c6bd915d07fe100c2008dc1078610f42e8915722c2426478e909b0d2a02cca1480c7220137061f683ff229516e684b8013249216e42c180211b82015421e909b87fe49dc8ae5097a562370421e8445212e0ffc6e08055006e42648ab8269057a0f1c09691ff07da36bc8a5805f27c620ac05d87caa12f0154969909b0972425c8a491d5080a454a8a4c40522c5426e8a891d522b5425e2d092d3095a425c8ea914d2135425e2d09097263245228a6d14d263355d4a40485d90ba20ca958cdc100aa164c2c29249002210f48ff92778b420fb41ff914b213245442169575089a36828ffc40107fe45726e0c4031b81477e35391d589e612326e0c3ff1e39338636f954e903f05ac40f832c9983) (q (ReplayFast.packedGroup 6 0x1654158811b8b0e16541e483cd0c9252e41fd811aa72f0f2c1e78a371b162a4a4aac3cb079e25520f2c6d303c94e261e583cf1432362c511532787960f3c36886d3282d046e4e09327095e009408d8ecea7072a8c6c58a3aa6db543c46952a18a2a14ac54052998f7e15d2764cec9120547fe3da87a9158147be11681ba81df03bc22e51ad8ca6195454c9163144d27c607280e313e1443621b91a69fa73f4c221868d23cd43fe97a8170a02b071c87f4eb98052007c012801712f5388620a92989c37429c88682b71f6908ce119879e8237046ca15484990923ef26e3c2bd1f59245e1a2930919b2245a6ddc68d05dd35662d98d5899cb10342574cd98dbe0cf2210d265084112162a98551090932ee006889b084928361e483cd141a4712530c57f146347bc51891ad087a3ef2462c8c513d113162628a61235a10ec7de4a758ece129a537c025002e32ea535c311219d28c621a8a3094cf048c2574a65806616b466c827e94c310cc2208fd4948b1e9c6e34a3188863f5231cc609086a18e250ec5ab1d7128367f6843723e1281632a865313e3287c8b18a78934319543298a9f22c628aa4bec3c9079a0f3c8d6849723c525e62d582bb0c724a8446d494b9c42020a49fc78d0f061c62467c7b72a4522962a587da895f0f2c1e484110bd21a3c25788a4918b275c31689ee914b28442cc8587004a16541e4858f002e0f343228a03114a458c3ea8a050f66194c33d8903111620044559513141a11b406a893f23de093c0728109087a4e0a452ca030b0e16543228a110b320f242c783cd13e21954452846d024228343ed87b10a1e3a1a452c9f11406161c2ca86451422166401283c90b1e005c1e680d5127e1f6c8f78e4319ca283450b845f0a7e4e5c4ca44af87960f24208868f0b0e00942ca8017249612bc32288a50562386c76748a58faa0ea48b185870d1e165432285e907920f34177846d02421f6c53c8a851512094c3da936c90730bbc17483a90fa9151e2ea951a895f12bc1e583c90822005c925868f27363b3c012859505621f54287854708da20e44eb863125ea2aea41cc3c9079a47bc4eb4547804a1654257939b1d9e0ac43ea83a905dd12be01280171c35129e1e483cf08a740548e2906f093248020f2ca411b162aaa0b8c94b0052007c012801708c625f45308a6f0a9e252c2a38a750faa28741cf83cf14ca196c07388a514d635fc6eb89fb1342143c0e18223048e158c46a88d111a622d445187dd102a115422988c514ce05b4257817112f228c40488839028e079421b84a6918b0f2c1e78d8b25624f3a452ca6114ca29bc2a38a750faa287428984151b76528c45288a3148a231446888cf07162682467c8cf0eda260a530c46d12971f54176801f002e00a4012897d1296118453249fb879a0f3cad1494b88d629bc4a582510faa28741e683cf13f603049e584890ff60a7c4518a451b7647fa450c2510211151e2a388a114c14d36491888b0ac149ce1288a71a85e4d022a3d3f514de2984295927327124fd4537854714e20944237894a8a8f4fd453785470a1e1f5450e865518b9151e33793f514de151c4d08741229629ac28a947f0afe04849a6547f8faa287432a921d12954fd623593f514c21d04538857f0c5a15ac2a389a107920f341e78375041247ba9faca610e8211ac538857f0c5a151c4d092f114d6147c1e691f5082a117c53244d982f213629e7ca3102d625e2939c3cd079e1c9c9394db78a5e091c3d38db727ea4d022a3c7410a8e4d0e346857e8a8f4f3c2a3934328fe11a4538534394de091c3d38a610a6e1f5450e83cd079e29949a088d111a6228c40a89071b7651ac53593a9148a4da421e946c8a8f4f3c53782470f4e298429b81dd0e8200941e48017079a0f3c4a580d30fb64d042a388d3275220549a18a44a8ff29843ea8a1d286e118c4a553cf94c24f3c2358a70a79f1f5450e943708da252a4e8c5391bad1f563ea82dd13a14e6e2c385950c894d361e483cd0fb62982672c62f0c5a280a47dc62f2a551f564e8838f13a21f549e7850f22c64d344d389b905be26cc32989950f4a339447d8907070251f44ce534d871a2742956c333053148761288b928fab27449e792ad0fa913661e583cf09b213323ead21d0faa4d3405f8a02a69b458c50280e5142e090c16f8a110ca622a450147d585be487405e82430a1e458c1e683cf0faa2a7407281090ffa2054aa99369038e295c9d48ab28fab487405e82430a1e458c1c0934d15421f5452e534d817a090c3d2862f27364f0452552ad93a24f3c16f947f25592e7e9a68b9e954b28f46c58aa4a913362c51a547f83ba48748b18025002e0b7c06993978a72161c2ca83c9079a19149cb8a051412280c20a80bf28fd4e5e29c83c9079a02f49cb8ab3153a2a2420a947f87f63f529cbc0bd0a72090c28794390c622a0453c81c701ca4e5aa1cc56b1fd548768b18587004a165400b83cd12a650e44ae82df12c224fca3f893701a2522429c894f0c8a48744ac5489927e25842c3859512ca190c317894f079a35740618feaa8ff194c29f853b129e25949578958a87350e416f8960a8730e3449b82470a1e1ec49a088d3102a241c49f947f128e0f3c1e693a912b250e41c28964a8ff143ca2780c3129d51f6317946c92ab250c6c58954a87b1eb42b053cfa79e) (ReplayFast.packedGroup 6 0x1d2c21b849903d6248a0b7c21503ba046c2a4891d0736258c012801703ca2a4455c872b05c62b043d689831c7e234432688c31b722a84077816f01a61a343c042e38b32161c3649157157207740148017079e0b8c0b1898d029e341c26a8aaa85c716642c386c909c6455a08dc21505c61c9c08d8a9085c70b8c10a891d10d9046e1718215123a07741b5886d0eda046c4638f9c923b14cc29a8a9090db08544b1886d15221e8c35b874b1236249443288791b2a1f5450f9451140521b64b181dd042a0dac08d87af10d9046e01285950faa0ad408d48c78186285a436c1c503ba085415881711ac61f8e06189c085c70854282872105c513be4b184ef15090b8e10a81dd0b0e00942ca801705c6034c3248781842a07742a5896307920f343c042e3842a07742a585870b2a1f8c1718649297205c4991942a8fc708540ee854b12c60f241e6857f29721e06a1587db09df091ca1f8a90842b13bc10a89d112c6275c4f287ad22662702277c215079e35fc4c84215842a1e04277846d118e072c39585510736258c1e583cf129e147412189f108d62a243f1886d044224740b28a7d09aa1332463c4ef0f021cac10a839b0f76258c4d2853f1c5e11ac2a88029003e009400b8a890fc64b9c26a88bf12f6358453e472988be29e2277c781042a13bc394893708da117c012801703ba034c29083cf12a6523c05f84af0ad6231c23a8fe0926f1ca43c084ef0a42085420a81dd0052005ca4784af0ad6138c0b1895489df1e0428c8781042a13bc3ea81710722265ca51895c89df1e040e5872b042a24dc29f8e2f12ea21e497789630b32161c2ca858f09dd25d610a8e2f0f0223346dc891d118f117c26a8a9289df117c23584d509de11d480594f7130113be1e683cf09de4794463841511762a4ca26897e926f258c3d78781042a155c1b58029004a076c993897504c213644d48475123a231c46688bb10f21594259899902ca0e9411e84e3095e044c9cf893692eb00a400b816312ea15ac53a497592aa10544aec45f134d25561e483cd079e46bc8f2849920b51f8e3d583cb079e281447386d10da6522453e47818e522acc10a87bb06d600942ca8a810f022824159863112aa0a7c51287d50fc652ca4aac3c9079e445c88f9125092215ac89447e38ad6258c97384d508da26145518959049245323c0d39b0e5311ac10ac963042a1ca45578a0915021eb429287e312b209444978569144a23743c087d48fc70b8c87f47298e521f8c1c78170925f094433a80c127ed1f8e28892f48e53085454285190e521f8c2348a99294635723f1ca8512c61ebc28c846112ba2a1454c8db9119a1e0643c939e8e531f545138a850a32528c2308a988acb11d4a424215a8520e6c4b183cb079e08540b78a8515122814540894f125e153c288872b267e284c53e416f92c60f2c1e785651342458c0b78abb156628a44b0892f0a9e072c0718251154e19d46c588dd147e4684958898a82df15944d0916328520e6c4b1816f0aa21cac3948aa5235a1e0447f86790c622702394c1cb0e5615448b194290736258c1e583cd0a26158446e888b0e52239c326865508ba2504a4780dd125e094425793891446468426e89748e531b4436993890fc625520b7c39b12c60f241e583cd079e2abc5128a5912b214942a7856101c6390c32a825119d2234446b8b93109e23943ff843d08860b24394810b233a05bc8d54565889a11c210ac463134226d42b282150ca6196c5144215a85208545578ab30a4a34ec46b88ff27d2282252cc3cb079e1b443699382936b1554a14839b12c60f2c1e78a8515122814540892f0a221cac53e8a131a75159623189a10aaa50a41cd896307960f3c3ea89b5150a2a245028a81125e094c288872b14fa1594509cd8b11a2526451a49b58faa118c4d09429136a08545578ab304a654c450442159426144c10a4a138736258c55294c4936b1ddc3298abb1566094c0e5911c934350a41cd896315322a7454a854f125e144439593970ac21b4c44588e70caa288459887d492c726844b18a589343284c55483cd079e4ea44d0854127bd26861c589b492c72aa455e8a8d14262b0c2928d3b11a2230c4da8963079a268456491eb156a36e42318a9e93432aa455e8a8d14262b0c2928d3b11ae23fc4d0942924ed284e2378962936b258c23789b514262aa455e8247151a1494561856711ba21e41c7937f02e1284e5548abd136a091c4b18a8d0a4a16642c385950b1e0f341e78ac90a961e9ca3293df11a211a44618a9f1c422ad49d48a592266284a515cfbf1fc2125c7f9496392c636c45548abd151a1494128856311ae1ffc06093cb1456458ca2a8a9e9b6316642c385950b1e284a282c3cd079e14346d88504a4db49b46cb4aa988d62aa29efc5990b0e53aa554c5990b0e117c54f8a8d291e12bc2b584d515524f7c55a8dd729d71b24a7553df879a0f3c9ef54eb951a2b0c1e483cf159215fc298862d298f480c8e48497243152cea3f84aea91f102ca3fc587004a16541e483cd0c8a4a54518542f8716294aa15c3c9079a1f6c54240ef87960f3407749838f5a260aa0bc6550ca625d48b1897ea7eb0904124893683cb0f2c1e786d103c938ee1288e3aa79f0adc7d64d5d85c2289a552c3cb079e1b443698aa494c30f241e68d5d14c10ac61d487d5004a)))) (q (q (ReplayFast.packedGroup 6 0xf341e781e52752294c10983cf079a4ea408d8d7f133a091c4fd81c312c61eb42b088d3102a0f3c1e693a9133a27d406181e88427258c08d83cf079a07949d48a530f5a158446b87ff11a6241c0f5850514ba1c8435b8747087a11842378a4b28aa251a0f2c1eb08c2046c109829b14962a541ea89630f5a16642c383c906e61b2455086b70e4a07948e5437382360e24525429b882a0dcc14d43d5894e150a14dc9630f5a158446b87ff12b20a6c504437388de07aa14dc0c128a9084e5578415153107ae08d896307960f341e781eb14ae4ea455985510a320dcca148abb0426402c6c58a3f073a1b4c2b088d111ba0a6c27584ed082a239454e864d01de1174958896101ba262c12891a08537258c0f5837328522aec1e783cd0236295c9d4821320162acc28c856111aa243c1ea829b0792129c8d7421383d60f3c1098aa706e62aeca14829b079a046c52b93a9156614644b183c90ac2235448783d52372129e1c5854087ab0f2c1e78d8b147e1b4c958898b02d60d2ca5486f4842707ac1b98abb28520a6c1e783cd0236295c9d48ab30a32258c36883d50ac21c4410988d513160d1445d88b504aa12cc2548165028e06ec20592d687ab1adc1c58ac686e707ac1b9845f15390dce14d81eb079e0f3408d8a5727522acc2cc8587082a0dcc80584d51c5e25f436491f086e707ac1e783cd0236295c9d48ab30a3247942b591e28537009400b80d903d626cc3f181eb079e0f3408d8a5727522acc1ea8a9d082a0a6c55d83730ad63f521eac1eb0536117c55d4373956614641e483cd098a13bc26a900a853707ac1e783cd0236295c9d48ab3136614641e783cd27522acca558a1083d7046c1e483cd079e0a6c28781eb06e64e6c51883fb07aa150c9d484a70c6227d21eac1eb02360f54318838b13e90f561e681eb23d64e6c1e4837314620fec14d850f0afe11c407e812308120f5462e865313b50f561e483cb079a0f3c54c8aaf082a46cc8e991e723f23d141ea84750fe915fe1e683c914620fec08d857f18ba50ba2bfd1630caa2712253c3cb079a0f3c9d489fb14a608bc62e864d0ca61174525437383d60a6c08d80b70a1e009400b812101a614fc1c58a5308e2251c6749163143507ae14d89630b32161c1e483cd079e1b242bf81eb0d6e18b415891d12412126483c836b824229ba0f5c5990b0e1b2414d811b079a0f3c52e93a90a8207ac2a4429b92c616642c3829b0d9215fc0b7836b06e618c450b416f923a14c40b789b88537161c2ca864505360f241e687db071652e214dcdd70236293c28c939b05360f241e683cf23ca46e421a92028537046c6eb8a4f0a32258c3d58475094e0e74369829b0c620efa14dc3cd053647d2277c3c9079a0f3c8f291b9086e3f8214dc55109d6105452591630536286a253c3cb079e29346c58a2e88cb046c1df43d38a4a146455743bf871227d21b9c3c9079e531a1b5c6b729f90b8ead99402856b0e140b8429b8caa23e210ad46d266a46da108c3cd268647ea0f2c52b086a4db4a56411b85c607942cc8587042a1b241b589630052007c0128595077e0f242c783cb079a0f3c35b853104220c0c08d83730faa0ad414d83d312c6079417185310422046c1b98171042a0f7e1c6854a86e71e0455287a30f0252c451e8921069256c2158cdfb1fba46d421e8fc48237084417181e50a62258c35b811b0b32161c10a86c905620dcc253915686e7258c10a811b03ca0b8c10882b125e20dac0148599060614c435b85870d92007c0128595077e0f242c783cb079a0f3c1ef83730faa0ad414d856b07a747dc90291cb23c2459489590fd0d4204c41e983d50baa184479b43df8a621adc36886cd0d9e1b4c52c89310ad60f7a1b9c5310d6e1e8c1d494b11242243ca5d834912ee28ec26c837314710ac629887a3264e2664158817106922432108c2e303ca14c44b186b70b32161c10a86c900520f2400b83cf08ca13bc8a592f722ae503c0b1822d035a06bc996821089df119417181e512c61adc2cc8587042a1b24012801709de4bc42b580d9141913be0f28963042a152c1c681710f022792253ca0d0412129a20cc56b23e10f7e1df83c907960f348fb91cb23c2105420c83d3198e0f7a232c2e303ca14c44b186b70b32161c10a86c90b2a0f241e6846523ee472c21a8649243111961e583cf1b1607944b182e30b32161c10a86c90a921504232820d14c1119623289e10a621adc3d18373152636e446184ee86e714c439383c9079a0f3c23a8773237a47a4461843512361d1a171c96303ca16642c382150d920f2c1e7886d06e64bc454086b705c6362c53e950308ea15ac90042e383ca21b41b9896325e22a0451a86d305c629f426c851b0f463ae41a5890da976243448394b0918f09243c9437382362692108c11b12c607944d786b726ca1e8c39388c7287e1d2c1088372918f046c4b181e5135e1e043ea8997053e265245cd029228d21b6542896303ca1e8c39386b70a4e50423c0c72704a650fa277c91b29610b8e2b288b90ee507ae53082090ad6129a0f2c21513dd05be287914b2039046e0ee85990b0e0854364896300520f2400b83cf123a046c2a4816f0e4e079454084ef283e45240b184d914f907960b78727042a077408d8549123a16642c386c912c61e8c1e483cd079e1adc8fb92052396) (ReplayFast.packedGroup 6 0x4f4200bc087056a27a44e48211023600941e48017079a0a6c27280d513ae0b663468a308537021c15a89e913920844971829a84230e7400f846905c2276c4e2855501ce0794108846d13ba25b44f2816d0dae510c126880b101e22dc3ee88d50aca070ca3289e113f627ba15ac11b00f212bc2728079053712bc08d84e1010e007c4b689c913ca05ac12689d70a4a522c0a78991071a396c0b840dd8f7a2422043c11b06b20a6c06e801f023613844f2808713ad0a6e08d81710f821f5436f858f299e27a4347823986161c5a0cbd4e71e5d037608d80dd02e21f046728e8281bb037411c898b07960f3c6c58aa702da12bc03c801f02361b7c1258197101e21cc4678901158d08e608d816f8dbe50ea06ec11b0dbe0d7c670816f01ba50ec10ac4e5023505be3ea932481bb0ea4714816f023500a636f8194803f046c00f84e1095e11aca3f89d6803f085406e811b0052007c012801704720a6c272898712660944230897b12fe14942b188d70ffe16542c785870b32037407289710182042214dc11b0c020d142c380250b2a0f2400b83cd0dda03544eb8a31098a1d8c3244239823608e427284af05d21f541d48e28847303744b6421581ba25b4108c11b012205be27284ae81bb05bc236816f08de27944f480dd042207941268215139a27bc4e087270a4e512210ac24d01ba0f3c1c78171068e28bc51c89eb21d228ec6bf899884230844257840902361b7c1a28195047247fc0b7846f01ba275c46289cd13ca27bc29282148473046c36f858f0faa05c43e087170616533a108c12302df061c971816e83cb443c08d416f82de12ba0cac7b72a4905be08d84e109b603741a2816f032a05c44e689dd13ca43a4456899113c2452c28792f4832b046c36f858f07521f043ea94cf06160ba4300871682df06543ea8171071a05ba0cac347139105be06e811b09c2136c9fa89cd127627744f289c9138a26442a980e3038a14a48d093ee81df3b7c6ec40dd82de0d1c4e4819501ba05bc08d8345047205941c483cf07320f349d489e1127627bc3d4846d01de27920cac11b01ba05bc0c3834501fa08e41c4816525c627bc2578195038313844f241958f520f3c1e693a913c20e64077cbd5070e264206ec16f04960d1c06e916301de03944ed40ef82de0d1c4e4816f068e092c06e91630712276c4f7893b0f520b841e583cf1b1627741e693a913c20e244f789e90ca61c9410e821b08da279428a84f108ea11440e084b081bb0d140ca80dd071203ba06ec0dd023600942ca83cb079a038c0728a2104720bf415a40ef832a0d1410880ef138a03748ad80e713b503be0ca80dd068a046c012859507960f340f280ef128208e417e829b056b08b422e878f271903be077829b08da289a14dc7a904360f3c1e693a901ce2a549cb851b08ea4d2cad788cc81df0f3c1e693a901de119c3268a85155e4abc55d421182360094516896501ce08e417e8aa1045a3364077878f05b20dfa0f2c3cf079a4ea495092f4832b286407180e7128628dc23480ef08ce28fc3268095146a47fc51e935d0c5a29020b7c38102e1046e08d829b1321046e0b7811b1492258c0ca87ad042207941a6821883cb0ad40f2419583ca046c0ca838914a5084e01a894a842306540f2816f023600a400f8025002e0f341e78a49150a084c4bd93a90a224ac4108836b129e0a6c4d2854301a63f8405e846486d70a6c00f801702de00a4012897b012203f44b192b114fa1b441088195150a084c28887ad079e0f3408d8a4927520f241e589a50a86260c8eb91b91e8e235402f892b121e16bc2d286f285370e4c0f241eb870a0baa0cac16f0052007c012801703d613644bd83cb079e07ac6c581e502de046c4b18a49042628d41c5816b06962694120814f0a3a071c406819483d707ac108c16f2446084a0f5c1e502de046c52481eb071626920f5c16f08da253c0128017079e077406981eb0ad6270405e8fde83d705bc109851d03ba0794014801f004a005c1e792ef12f6058c0a7906283cb0dac0f2851b042507960f28725042507962cc85870d92258c35b81eb06e60a6c0f28211089e1e8c2aa874b1236239436586d1077e13544b943bf82de29f21b9ceb50ad63b12108c3c907960f3c320856b23c107ae4f289ef03d643bc3ea41eb83d60dcc10883a902364c944e682fd122d0dce10894d313dd08460b8811b070227320f5c11b139a258c4f78527287a2354487888b0f5a07942aa83cd079e4ea40f5839d0da652ec1a487d50422239c39289e08423196c4e241eb879e0f349d4896313de149ca1e88d3120e08443d681eb14750846108896283cb258c0f282118d6e0daa0f2c1e502de2a14108836b82de2a42108c211042705bc08d83cd079e29249d48a808423258c293943d11a6241c3d681eb8e4a1d2a0f2c72902df084c0b7821303ca046c4b185990b0e0f241e683cf03d61b241e985410a964ea452e86b7042247a48da8fdd0932082482f41eb823607ac0f2837307a60efc1e483cd079e0f548d591b50936410c1b58fb901860e241c9899c87ab0f341e783d523d2128c82b836b1fa50f561e483cd092e126482f836b0d1a0ac21e9c3c9079a0f3c8d791e5092e47da1b9c1e50ece0c844aa429b879a10648fb41e583ca084e23581ea83cb07940b7c50f07a6375c0b741e58236)) (q (ReplayFast.packedGroup 6 0x1ed49df89a283d3094400e81e90faa02f49e587ff11ae21d4a12928f14e6290c39994dc83d3145c3c492f513ed071e00e8a0b14a226b405e817104864f2c55687fd038e205416b81e887930f4c244852303d600743d08a0b14a226b405e8171070a090c9e58aad157e1ff40e383c90fc72054aa947a18a460f4c24482510f42264c4cd8171070a26ac4db8dc90c66268a3d0c251003a1e843ea80bd27961ffc46b94250fc60e3c52d47e382e20e1455b47d593e605c450347a18f120e044f9478984a2007405e8b9f27950f4e244852303d624d44ad894502e2255c28b838107a51226244852303d6007449a895112b624f412381c5053e3b2c42a88511116219c9dd876d0a524d02244c52303d600742448a97141626b414f8243017a3b2c9d893ca8913148c4ec89bd003a0a7c24480bd0182268a291c38d03d6007429187892a522afc54b838b14a2282c14f93e11d96104c42891eb10ce4e645564789803a298c539838b148627dc14f93e11d96104c42891eb10ce4e64534452393c643bc4e741eb8f1211ac0f58ac512be26c4121801d0a462ac40b88a550e4e071450780bd277652549e5452392be26c400e82c3038e1c9429182ed003a0e045078a55017a4eec48c886883d711ac4af87891362090c54d801d0586283c05e93cb0ff6213c765829f03d629523c4c01d05860e3423582ea8f03249c52847738a0e06e23b7c0731a791d462ff85fb09e11d3e05f89188e8f1394a1d472d839a083a395c1090ede4f943fd47298ca618c43ce40f781ee00aa37ac35727f91b3e128943e8d9b0334067850688d302a402780d50b7e185c23486448d5b331c1f145f78f2a1e1c38b45f58a5642fa2bbc5f70aee17d232bc5dd2a89005e00b88bc8c97005c78c4641802e552a31dc0172b41075600b81d4839b005c0e643e9802e0fa20bec01702f9184600b9550839f005c0e7459d802e54fa2ccc0172ae5165600b951c8b1f005ca6a4587802e34fa2bfc01728b9159e00b8c468acb005c9de455b802e20da2a3c017258914fe00b930a8a3b005c9524133802e04ca28ac0172469141e00b92328a0b005c325402b802e00aa278c0170b3913be29d8cd689db118421644eb84ee09cc1ab930889b30ae415e8f8289933db415d907a8963437c15b8f8c895f0ef41b442338c021b7426d87b8846308c4119426f848e09ba254c2471489129e3d293ea82ff1f040bf4481886e51ea23ac5e10991119e3568e16821b04fc086435b8b66314a11fc35b047d0bfe2d38dbc811305d404442fb84a60bea0bdc17b05fd11963da935288a3029ca13444f802e0b0c00e932888330934a20426f8f4e4ffa0b3c26f02cd105e020924e84331eb410c44158f5252c21eac6a71bb90f4e97a8948879f10549f043cd818218c440140258f6200921e5c2470acd0f261e5852f07910f2e4d5851513590f262918aac87331e941cc43af807652321ccc48128450b8600e82c32539007600e89e313860e64076855b0c9a0b7417089e7137a273c129879d0c6227521ccc93904a20e6444989ce873326f44e182df1272279c1d78398877f05e4ab243af8722263c2949370873326f4a0a89ec86ff03949ba437384a62e4a16bc2d7155a14744d642d78a5214444d541c3849e540200ec9c3003a11ac0e141cb846a0b6a0e1c46d0386165c2c486452aba008c2168589002a49241fd8a30803b11b44a689c3003a072c4d182d7151e270c0e18a7701ca27fc05e946f071e297a16bc9c3038629dc32980e5281a27fa00ec1c3003a14fc235863b05ae138413882752aba3b3c4ff42d78a7e11ac31d8a87151e143cad582d68687082c22942d795161adc6c8862f13fd007600e81cb88d62a1a0e1c0f90cd6156a00ec94d04ee009c00e80230b2e09cc13a8015085a29dc2aa865301ca070c1de8a7b05ae156c9e487870f1e0594116817728ae545c1bf897b09c229fc523824915160e6c39581cb0f56546216bc27704e60ef453d8027003a008c13a8015045e08d41a186cb0f0a1e3436f92e72a2e0dfc545897b14fe291c3d5816d04920e6c39581cb2579070e53b86530aaa096c4a6827704e609d451981c305b608bc16b85751c5e516c66b87a10f062a3c5458a5f06fe1b4c1278349075e21bc52342d7929a009c00e8023002a135427084e314f62a2c4bd834b04924d6c1c68a5e838728cc53b80e50aaa165c011842d04b6155c1d38027003a00543c3878f05ae515c973951709aa25ec53f8a7b030a05b412486d708ea08f425981c3234223021b5c41526bd0bde969850884d714b497a41d98f4a51f20b8c1d902e1072633382da83231d443b6874e831b1a5c2ea85af006a0f0402e826b0652151c41e883b248e223c3f7888510b223849ee839701020f5c3c482f70cae105c0728191031a072459a401f84a6194c00f42b5859a0b9a14dc6fb0e0e1e7a10ac20901524e8a108c6db0bcd07963d48e67075905c613b82750e7a0dfa082c2470a5a02fc082411b8a1a141c398854a803f1ecc73740179382005c00f821502361ec40f2821102e227741c6816d266e2642108d52902350706125872d1a71046e10881c102350856108811b053608542708986842b0854108429b8422046c2728017282e54a40b8838d071e25a44c6824711f5084600b866f14ce20e2043d0a123220ae4883402584a2) (q (ReplayFast.packedGroup 6 0x190a4ecc62113b11cf639e92fa93b71f0443740d9901603624b8c01912e1016602c83ea93b30dec15749d78d524b4a0dac1b5035e083a4e8cfe90de23fb2447c7c1111d273e460829284af095c107498d8eb626324e6d445090d272e04a839493931374adc49c7aaf60d024e2c05700552586161801d03ea033c4b049c383f21f6a0cac6df06b206524e0c7b70ff526de4db8acc93732dbc4358bda936f0d1c57249b5868e2f5a4d9cb7d17e22d2460c8c1329b62ffa4d8c791053126be1998780935b127c45649ab915a128c97b49a189463fb2392cb1716222c4c39289a08eeb094436787751ba126a662b83c918ed269e0268e02934b118499549a19342268e1268ad093432c4c587938b162d192e32585f6838f1bc40e3499f85661c262c58708933b253c7a6499ba5863b9a4cccfc50de23f024cbc49909463f924cac6a9132704f496949919ebe3dac24b8f62931b1d843c0498ba09a41724c3cf5f1ed210d47b04985841a400a41fc83f1307260c24f84a122f1260e8b984a3232d20fe41f902f1303127481c497f894612848df46e18dc61b84278497d858600741d382a706f2141c11e497b8c3e1e024bbd2450dd9217e42f91c28e13164c37346fd8dfa1c243c049758dce1e024b9c61909e125c6010818492db427c851849f1ff925ae1bc80af292125a61bc823c92cb1d643af87808e271c0c389878092c730ec2c1888292c30e9c28388fa92bf089c11a8909036d257601a85a51c95256e308871692b306740d4823c818b1bc42d180c492af02c46e24955908628c24a9c5e32559254649e8642929f063c83641f7814a07da2b3c6e50306202c2b3469b8236150a234c4690d3525363f8800092971bc489349498532073428a823c928f1e343c187168fa713042f18339030a1394373471b8e361f4c2a049458cde27e24a1c04f1c0525062e88938927b184428e493b8b7e191249cc5a51bdd24de0d8819f101524d602e85d319a506ce0d081b3047924ce40580d49263073411e492b823a044411e41178a0e045a32dc65b2841249e57b8af506922bfa1d1c3a307120dec3e487a08cfb1d643d046598cfa1962064c0390191249605880ad0fa9247648e89251f9e0adc88d492585720af47ca45018a0208c233ec67d1a2924863e08718923b3dcc85b82bb210d246e8468f7b057643422b2c04b03320694405856501a607bc3cf49199fc6509248bc227275d24361d28177047924260ab815f089d23ee12e80ed0479109e21387392b4a11722b2c0151016012c2b280d291cb1eec29c857491c314d43a248cd8d6e14d40c848c984c205e4a8a48c5889e0b6a461c45726552306038806d0479022e2d1923c80cf019c04580650f3522f6984912d091522b645688bd20ce127482248bd8922124c82748ada09241ca449c0af0479223e36f94669117097c36f84e51b7d21ce2de87650d1256f4a0594cb0f121ad2437c6dd09b61c723b7d5411e0d016602c876e90db0164a00465780b2195a17bc05905ed0a6e02c829a90cf0164860485980b244f2428c0591b81005e02c8016909f0164677484180b2400241dc0591b6520e602c8ec2906f016446442c580b20b12406c0592a65073e02c81ce90170164a7746a980b21aa2351c0590d451ff602c93788ff70164ab147d580b249623d0c0591aa51c6e02c871a8d5f0164357455b80b2156a09ec05902790cde02c83368f3f0164987479b80b22102397c0590e5d1e4602c92d88e030164380451d80b214723c4c059248504ce02c8132800f0164003478180b21e7a11ec05904791d163d194ae8e8309546a181ba8e674264194907e87a7529c75e405987a64be402c46d7905a49544fc46bd8b0a180a34cc03319951a0601987448c6f110ca6b455d8e3e0a622acc34b072d155e1c882ee8a47162c9c7451b906a356228bccbf1ae9122607286530c5e200a1e9c48907260f4a244c4890aae15642888c890a363242288c5270a22322a1e9c4890ab20f4c2948511171d13ae2c985850c89122627584890a2d13ae2198439087613ac72786991a1d13ae27584890a2e10ec1ff86991a3d13ae27584899cae122228bc6bd0a4638cc74584410d323462275c5170aae157431b84ea8a2f15642ae851708521a043468e8b0a461af61ff8e7e8d031a3421c84331c9e0ffc75945178d1a145a33dc00f19e1145e3cd87910912189427585170a463a2c2198e4e8a4710fc21c8e328a2f013c2378e0289d713ac697843b1d1513ae22284391a3112262ac855d250e4b942448e4f088a343a244c43f088234ba1e9c5570ab236945c8851917390f2636b948487071e9c9a692be85ef1a2c34042e7a1b20b967fc82b722610b261c682e683d31b1435e84f0838f49b4a40417185921ddc9dd4023817a50c200ac939002a25ac12482f713da071c00e846108be279c4ea81e90caa17d200ac01d05860b9427589c705ee27b44de8939003a09dc011827304ea00540ee80bd01a205c41c0836113960a7c7c78f8306523e4217bc01d0586567a172c98f071a0b920b8c1dd0e82273c1ca915902e2277a170c52b25e907a60f48a8285af0aec86c4027837a166c01382550416498c17b41eb8f6219ea0f4c01d0caa2afc31694372a4e29b400e8abf135a0e0c3c08a0a838f0b8400e83d301c6122429181eb0792071c0f48993133e) (ReplayFast.packedGroup 6 0x47400342fd8f820bf2674c2ef19d24cca678c381055933be3b28bbc99d3045416d4ce5a51238644b2838f0dca0bbc670c46326550e8e15983810745334e09082ee998f0c84376463d8dda1b0c323430f99b244b4187863c8733194c1cc4cbb81862dda659c38f182531de5a38b430f5a11bc566825108c215a459f8c771681322e16f90d498ff3c0c63bc0c12621315e35a89f098a7463c79590a10aee4f5c6d64c51aa522cf2623c2d129d92f6e764867697af2d9cab68bae979f195454c4bc981da072239bc7370f112e7e70c935701090ec643c83b0973b1954a954b8f8f821ef41774b4fa5be37e23ccc68f0dd90bb6236846b05dd037618b8b4f074a0da40918799074e0bb420580dc969f0c5c091840b07f22d3c1b48d5505de1a44342840315460c545aac9d708a52d3e18b812305de102c206958f01ba1b6418a81230816100c5518aba9663433421f90c896231b6455d4a2d9fd228b49084aaf8b262aba572cf492abd05f636e80950f6e05f43c04ad189b63552564c58b25ba07224a8c5b50bf62542102c66b29f507e610281f904792b1e0ea850c935b081cace467d8d6a16d433e875f0c8526ae10081f5047904fe09d813e8f171e643c5871c915b26ac45684a113592b063df8e6a8e2b1b7c38a498b95822cf24c3c987131610f422190428ea716f443387530c852b1630d842894e735c42c991d48a0314045394ac38c3610ba560ce91168525ee3db87168c37186c4bd4abf8ff626c24f0d09b13c12af63bb93c295774b4c2294ab98c2627c24dac9b517e12ade371938e954f2d145538bec956b07a43c342fd85fa0c92559d1c120d6128c9094ab18f1a1e0c38a46bd8b1a1af21a3cb41179e0d1c5f34aaf8b0a190a556cb67176a2eec1378ba895572de460b8c0f04de2f7a554cb7b182230644358be0954f0d3460a41e78482053c29a81e6954b1604ac84aa380264b82550c09512c900dea8280371ef127b64f68aa1215e10ec7b84aa1886610dc7bd49ed9eea42a422090bc8fa701c43e940678032019a4bcc44312f1073e12a81ce92c303344b043e988de52fa0bec3e902f919963d589ec884f199421348fb874e23ea23ac07308e92a7e2798583085e00842c2848c84770a1c11d4a9d878a32ea247c7a5091d25e63058978953709b4ac044198f5a10621b9c65306e52a662968e9c8ffb0954a9b46138c261ff254bcc351d22309a54ac011254d2a4e8df91c50942411a312c46f002a189253ec10d0649227653e8bf8888f22742234a91a40e1e9c63f46e18dc209cc19d49ad892a26b48de4a8f8b162a3600c922c95172fac608834d16852a263d68c7e950f3f5c90a4a85a5aa1432541cbf91d222f92540c435230504fe09f823c94ff1fcc5ec4919977e2fe45ff8bf312322dba53ec9b917fd29ee3de871694f33c8c2218f2e82af055c0dd4a7797b22f241a48be0936b26d45a449019ef210f485d47a98f523c5c48046258a7e189226fc52b09bd29d653a8ee5086a3baa53ac443086e3d124d5d2f713564c6c4564a73827a214226fc7a7268a52b21fec7a726da4d021dfc3bf02f2137c1fe81be94df2ce45dc8bb5065e2e9a536cb5518920d346154a2388261f6a14ac3c704ba230447d922c85270a54511829294d30c941c483028bfb02c421544f18bfa13c2533c0cd019e00aa531c4f50a8129867488c4882c32d5c2958b4e82b305640b0802a94bf057c0ab802a94bb30d4a948c2687a700e41e94a4b976a2eb4aad852b0a5a2eec1c98b66947b2eac59c8347174d197632e865f03d217da3c8c287052a08ee11d8790938707d4495495ba50a270a345c4f90a81145687b920b219228f48df40b5845a02d428a463f8a56292a31ec48b08a50bde31f863d0d161a24308895b0ea60bda179c0211b890a06179828094b72d0c5f5834717a12966003816294af14a42938b7c94a329545288bf894ab14a42928b6e94a72fac6088bdd16ee1ebc7ce4a51981614845bb4a4f869a33fa526c6a30d91292e29b8b76949314bc71a4a47a20e4f3c8504a45a20a3e9c15b909e94872dec5b4834916d92906039817907d512c62589080947f16042c594e1248128f602087d894770ae415e8f9a947307d41bb839493df16042c686c88b3b27bc2ce4a378b664aa251ac29f17b515162a28a33872a0c1439e4a17a2ee3e9c15d91049337266c50b899c945f2cf45a19323165928b615e90ca94533df415d908e944f0c5c38a4839855a25c441c4a25982654a45f84a238b023142510c0110859287e183873c943710a4a4f842a9433441c8c882bb1f59285e15e876e94273d3490890cd0b9a4772508cbf92a522f92507cbd717e20d2460c4a0da116283415d9082941b3dbc15c8f90941746446e390a094132cfc5fc8bfd1cca2f9206cc81b01b1281e2ec86e6940b09742c7930c8c2b1d6430a86489407092456e49ffa9be33f24fdc34b15c91b86370833e93ef53941ca49f58936467a44ac895037127ce0578e728e774b2428646258c4a13c233ec67d20691cde39d87370ea127c62da86448cfb19f498049ef809606f24a4c5db118225224f6c7ad0f4632ca4f5c5af0b66489c86c49e9815211722c7c15f0b1d08ae30c9447045618443af871885fb0bf41ca47878f2a1e1c38c49e58e620e524b4c96910712786308871493bf1d942de89dd90ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44fa1a7c5ab0e66236c4438863069e0ea435f434f86a60d3c0c79017065240aa340cf391dee128c7a74289868226e41a083e911120a247838f4d1e721ccc1504289851242b48e190eb0b5a0ae402e954322220db407e80a719fa411a144c2890b660a8439990fb2a921a0407e894f040e035a399c631087e2d3c60792f5071e2fb2144d0cd05122cc4363c20d1a610a2683f805d0b5600d446d94f310fa221c07e923f0fe20ba404182c30ede0a24184873287d346448b883e91416018c81b831f0946464a1f4d0e51e56222485082a12a8610fc07e8e5f23190e8e55483a300aa0fa45478a4706821b1c67f8647071e0e4c5538a8b2ae21d3423195312a52194c5f343e987461b1c2df834119fe0fa465a8ce5979233a265ac61912750e8e36383a306820e8465a841119ca191a65acd2f06820e8c3638aa9196a34f494586472ae202541c484c5259233a269ec34117921b1a697c3410d8e33fe5e482ee997f030c0608ad4996b3cac8c78fad21ca45c441e82c326662f261c78646907b0a2c65a883d0182384a554c12106821b1c1778647072234c2363c3a315521c7c5e48a8f0e4a286418f831d1a722d1c3638df6979333fc07e83a30e3e2aa402a8a151a5e48447a691c31fd643ec63b8cbf0b4a2f2416195552666487c1efc38f07bd34be1d18aa900aa1c7c67f80fd0d8e28524a5c94b22451b1e67f83411a5e0b743638aa69a5f0d0463f9332942b3cac8c88a1522e2439402e95471c5933fe1d1871f15520d0417482ef058633fc547872514320c741c6838f1a722d145a18acd165a4eac5a44cff80aa2d041a08cf198ee31fe1c78b4e98ef48447a691c31fd643ec2d28bc9018232d25e4ccbf11b52d06795918f142a45c46f590e4850b48447a690fb1bee4854145828501152aa61d183410e3e3b3c5058a8f17922d0455483a306820e3c07e83ed169e284a5a0c71f1d9e2a3c50583a306822d045e4caa726660b0c3638a3e96832aa438f8ecf053a0b741c7838d07023c74518889c95531c7c7678a8f053a282c1d1834107420ba417782c305a20ee41c6838f070228fc4ce8aa914fa170c5264a7d9c920af44e84a3fa4223d3487d90cd1b5a360414543a386820e8433e834114fa01542dd86032496004403188890d6a0e8c5a08463085a28c4ab882dd147e1c9469c8b3e96830d0435a8a7d1112492c00885bb0c060e8c97f806321220ba417793730e4a0b6c69c838d071e03e45a043a38746286253ec40106820e8433e83410e3e3b3c5e489b9933a03f44dc8a7d1e9a43ec8e185b32a9129f615e85ad1dce55247c549b99e0e42b48668f7920fe16ac22192a8933b3b3c177838f07024b24518899d0542470c15e8fbc933b2d3c866471f82420d0437182ee8acf19ac63f43418d1e26e402a83410f7244ec37686c30dbe1c7c374866f18a6492499c80110d1a3b3c2b38a5b0d7e26d4a948633133a2cf24dcc3410d1e1bb438f831f0dda1b0c3dc86df0db61b6489d86e90cde314c3468ecf053a4bcc51886bf17fe2fe41c6838113711c7e347834122764bb41a087b90dba1b6c237867b14f9159e16f8cf086830d0402a868f1a5e1a342b3868f068201543378cff0e4a0c7438f8c771a734b0c4a7818f0576407a38fca150e3d33fe347834100aa10442b3866f0dde28c438f8d1f2ae11f7e1a58bcc8e3f43948c78fad0fbe45c22b3ccff06820134347805508de00541d08ccd134a1c7c4e9950d0acd33fe67f8340934326847b247259e9a3b9c15d8f1486830d0454787250d1a3b3a392c68d0d1e0d04666933305a6198c547846f002a0e84043890b151654341488d39009e3b6419b823d06721a44a94878101ae55c43908393040e0c942e1863b0e4a09449c58bf09a7311bc4d281831356035a63fc0f905b528265668af1069a2ba21a0c46f1a720d045458461141254a45f78b3d15d231fc5f343419a7a0d0416f868d1d9e0e04157925d055934f61a08d3908de013c66693331216198c0bd844f12860b6a666c46f0dc70e3406b43418d1e34e4208868d06823b3c14e86ef146255c41c68381071e22721a0c685082211bc06b838d2666242c896834105b60e1c6664341a25a08d494686e3068133362378ccd1c06162c69dc00f14f934e63378f2b21424394347918f0b4e36b42e98daa9a5f10444d28e19060e49e268fc2df1a330e04a504cff809a11bc34289a701ae03541c680a319fd2a3e166933307020abc54782ac934b26942084cff85b64cca5a0cb43159a2cb45a4940516812f261668d4f266600646784799863e1e6253ec41108c20faa51cc2cd1bc527763c086570dcd1cde00c81db11810c0e007958282770c9453e83030026008409d892b01a11a0e3e0838d0ff648ac96582dd100d0dde06b94e305ba4e1a17ec6830e6e0e52086c889064a1e1c49f85db021a033417e806d00e2201c495837714721abe67f87c10d5d0b5e7c082d721251c162db86f90e0a1b0c4ee4949a6662f2417746219382191a164d03d20360aec7ae4111a6660bbc08882da819b0e34164820d040207d417782d3246e03344a442fd957e0bf4915410d871e233c4e082ef0db24d5c086892a8c3b18743108788973f09d41154ad195a22e7a68ac3930c8d343e1d0811c9a0f4c1c6354cff8f820edc3fd89ff827e0c0a0b1c207023b012c4ff81630222) (ReplayFast.packedGroup 6 0x7a2094c843011209742ad829d04ea17a43e082dd13b204a438c86d9150a0aac13e839104161f6c5d68bfb17e62fdc2888bff169e0e62155cbc317f230041e78c0a84fb210c2a1876b0fb62ffc5fa8b6f1b6e2fda096c05b0d1e0bbc12f81bf02ea007c17482d1059a1f0413a818b037a17fc190812c84a71a3c02d817924f64b341774229845208dc0df419384ea012c05394830a0e1e6a00fc05b037a018c2f4818b0d1e1af42c8819326660bbc04492cd02ee05e4915801f05b6161c0908ecf176a2ee45d58ba71762094c1a48e38803f016c347819305de4b340bb825d01120e840de85e90316156c231840118ae210c5188bfb22162fe45f2801f17e5064e34786b50326175c13e82dd0cd909f6347819305d209ee33584708327064c02d87e904be06fc0ba922b07421a3c33e81bd0316018c2f482db05d204847678bb5174a2edc5d68655153205745b341938d1e1ad40c985d705a219b4174419380b60e8434786bd0fd249ec503819305ba07ae1dc89d90f01064e347840100b6097c1d081bd037e05d40c5855b0cfa018c2f4899d176a2ee45718bb72a9a0e3c35b8bba8317089c9a341698fa22bc20a8d0891eee0aec862413b80b604ce19081bc825b1c6430880cd0b1d04a637c861d0265033615582da80b7033409d834f025a2ed43768b390d862eec2938bb70f621acc374816917560bbca438a3d00b604a402a8323061e3384208405b849a2eeca3288d11146235445a88bb0a4e2edc3d8805b07a212ac252814702a2063c0c584730ede3d2c2678ccb176217442e784b480b703f45dd8bb70822118c1ee8bad0c8e2ebc316865308aa43347a6805b04f505a6376824d0d862eeca3288d51176149c3598df1071a1f045d38b670e3a21bc0b5814f0d962ec425594c9096904b60668377019a2ee40668bb5167209341a78bb70f62153c1f48e6107022ea4096838f05ba2eec5d2854d0caa2ec4368947102d104b61a780cd176e2ce45da813b15c6514c46a88d11176228c20c841100aa0fa426280cd176a0d3c5db8ae328a6235445d8b391cc2234445184191aaa2ec493087110da205b409d88d70ffe203c1a5824d137e2a3c0f586f10bda11c4226833f1e0e064c083810b1e2a09f401c812d01c20184415433f9b42224442d88351a6a36bc84c8a6b0edd07ae5da8bb728a6235c47f88d5121e1ec44df89bb21963d2c19f86f303d619dc2d6807b089a1a54328864f0d5913160668b39069e0e045da8bb715c6514c46a88bb11a2228c20c82e908e219ac1ae80f92a590fa61a780cd176e04ec795802d231e17b41f480fd071e0b7426290a100aa220c20890d50c8e2852262d54927c6439486a917a87d30d3c0668bb716722ed409d8ae328a6235446888bb11460fa402a841108330f749308cdf17620f9c5d743e9819a2ed41a78bb715c6514c46a890f16723cac03d813b231e17b42f590a104fa20ac93783e907da45ec20c83e487d303345da834f176e2b8ca2988d511762ce409d841107ba498423883e717610d3e09d80cd069e1ba43de9027258244ec3dc87fb0db61b7426283e9147913163378c5300aa34ec92043e988de04ec1a786ed0d8619bc066838d07020e8e4dd8bb5137e2b8c5b38bbb279a2ea21a7c0cd069e0dde5da8b39177239945d5434f871a0b7c23780cd176a2ce4571927f17722e945b380e3068311bc5718f03175a235c05f93a6867f2ed45db8baf049a4dba17ecbb517ae2eda042c5fb0dba0214568823502210a261c78b4c827717a4066813b0c022ed459c8bb70f6209342b488d711fe07ac33b8653175e118c5d682ef0c5a0e3c5dd422da142535c8b8413b827617a4066822d151e1a3c97f859f177226ec5da89bf16722ec45db8f030f5a1c44126816d0da2235446b93fb121e23fc37981eb0d2a194c328864f0caa238c35688450012017c1518f14845b03342f48bb9176a2ce4126868f0d6a2edc7328bab07ee507446b88ff070207ac32686530caa2ebc5d2835d259224a209dc13b0bf608b41fb8ad0845b1b7446780cd137a17ec30085e9176a2ce45db8bbb049a0fdca0e808511ae08d447f81110cee07ac231862d0ca630ca09dc0cd02760a1c1fb8d5514dd05fe280823c827717a4066912d17722ed459c8ba70f5a09347308e150ded04461d082e905de24840f4861d039104363e0831f0e3103361d18341019a043431e40cd819a01541d18341021a1bb4361871f14163b3c547830b064233644cd8b3b168a2d2431790fb0652457a086c401019b0d04066810d0c7a0e8a086c0cd07460d041d08705127e1e1c088810d0c424c82086c0cd0682044413983a307421c143c38951151e043449f8a470c8e185c1c787691382131435f411186820e8c06683a10e0a1e1c2da8b9f19c904361d087050f0e24fc086868319a5043644483a10e0a1e1c49f85b5173e345408887c1071e0e043fd8aaf023a04ea066c3a305122a3c06686ed0e3e0c7c76740cd85122a3c1d18341069e033476787252642018c183831f0dbe0cfc69c893f119e08b40bf89f710be1f9417782570a1e4bd4683863116b50336144827307460d041d0810d0d860c84066837705f90436139816302190d3e50c8889010d0a261d1834105121bb438f831f13710a261d186e906820fa41448063063e0c1c66c885f0d020d3c87590472aee)) (q (ReplayFast.packedGroup 6 0x180423682ef05d202241fb840100b650d41db85fb0bfe005416682d1059e09f4a2f893f0db21b7430882a90d5e0e3c094820b0317264c229412982662d3c7758d2b1f9e3fe47e18f8d031a3e8a044c05b1415018e00f822900c606f418e80891d9e007c176822b00c6062c95c801f04c2243451c81bd063a04a466b820b011211ac1299339071e2d3c0998df71efe3fd47c693d52a41094e031801f08d6062c23682e905a209841d08cd70586117c11592b9121a28e409481bf0822290423a85810b1a26343648b4f050908ae0318089003e06f466b820b08d60e3c5a781331f6504a603181bd003e335c105818b2572098448680891b1e0e8434786bd140e11b422f840105d2210c168898d146204a2031c01f00c608a60c9868d25160bbc13187bb0c8d064e9488cd680c7007c176822903260c7418f80630112007c50c87251a722d1c6fb846b18fd08a60c9831d063e01540318089074208a499982c3059a0b445a0890b060e05ec8968453067a1e144eb4229832601540318089071e347c68c82c3059a2d045a78c7683270224767801f0112018c505846b074211b417782e90f8e335c16182cd05a233c463f82850d46170c682413388da117c65f812997e62dbc5758bff27822fea088cfb322ee4664873883d1e5d018e1d0801f0d1e1ad4236840107ee0bbc17487c719ae044492580630b760c7c848838100224bfc30182b305b617643d0823509a2119c229411181123b3c347801f08da0bbc1c7801f0d1e117c421846d05d20b3c16886b513e60bbc66b87c7076e100435e83a12b5204443c0942706f61cfc27784f529be114a088c23d0f1a044428683430a91044626389928113007c02d812105de1f0c96d405b8d8e335a00fc05b037a007c663805b045204a404492cd02ee04440c987590ebe05e4237801f037a13ac9e9813283270444094812d88de191a094c12d02520bba099c45b032504b60948bc9022104a6346811180b604440ae81bc8223016c00f81290222016c09982ef259a05dc0968bb517722edc5d58ba706923952096c13300b6044417781bd063a04b40908ece825b04cc99982c3003a016c08882ef259a05dc0de831d003e04b415a822a8267044402d81bd028e04cc5da8bb9176e2d9c3d68bad0a5a4a0c9898bbb038a0e145d4413ba63a52da099c38f0266044409d8c1116f6305460c81eba5062ff209dc05b037a0c7400f8321010e39246fb82b9129504ce02d825f037e059493d87e9037a051c95c8133176a2ee45b38ba717621eb412386d302760b7478e89d9202a15a49a48bb282771b4c3d68b67028e2b8c33a901511aa2ecc45d84b308e604ec1c287310e7504ee5b38247053a051c5dd852f278e52da099c05b04ea04b493d87e90222007c11481bd02760b74099838529b20abc38481ea8267016c0de801f022209d4096813b08c6016c0de8111064204cc6088b7b182a301460c82470ca618bc2978b928267016c13a812d037a0c7400f813283272774208413b871e0c74190813318222dec60a8af127563062099ca0b14fa37da096c18b037a064c053825d0b3904462308111003e04ec376412982661bb2088c05b037a057402d81bd063a04a4096956f02223b3a115ca0b17a628fc190952914fa2fba096c05b037a0c74348812926660b3402d81bd06124c24ab786630222016c114822b0f020dec1ca898d0e622944096422b9086044402d81bd0456094c02992490b025022129ca0b1462442a115c78d1086198c161811108de005400f805b0452062c0de92b902f208ac03b8411099a014c99c813900562144153850b0a1e094c97a8bef141629f451f425396ee2fac5768c010fd62f72115c4c3023608ac528910b20f908ae1f684c30d361f6a094c2df0252007c088805b04be06fc0de846f002a08ac20883d100a616542098253176a2b8c5d78b67175a094407280bf0a5a111a129c31d1d9d08ae18e83dd1d9e2ed45dc8ae3175e2e941288a550f5a352a094c2df0d0a016c12f81bf0f8a08a44ec878108ea06f400f8129082104b690690c9057a3f9a094c053070249242c182ae8223016c0de820701b711bc06b4027a8ee515200fc0270b6a1a3c00f805b0452036ca31808924562e7c439878719c9036e2da82290316005417782e904be1fa40df8873045605d43c3922b05b5009e094868f00b6009c231818b05de0ba412f866b037e1f2c16d402780b606f41298111025a4b34094868f003e17a42fd85ff08020bf443d830f01b6165c2cd80270c810c3e5da8bb7175e2eb43d886530a4a3a1a06dc2530222016c00f85ff0bf606f409492cd025a100417e887b02e605e4a31808924561a3c114820b061e1f0416e839101b62d3c4eb87892a790c3e9998ce90f0e151c352900885fb056c2ca89d504161f6a129c11100b604b400f9463011248ac094868f0bd217ec12982fd19d2252455a42fd80b6007c07e81290d1e1ba40de80630bd2061c1d482fd141a03bc00087ed10c20d4a129c01d13ce27544f18bcf131d057e3b3854a825b0484088c1290d1e007c02d818b002a0bbc174825f0fd206fc0ba922b05b61e542eb81108253016c0de815d003e016c11485fb0bfe4ae40de818b0d1e094c096825d0112118c200812926660b44a318a3904ea08a40c581bd02be163c4be80cd127a0e5213ec2750c3a) (ReplayFast.packedGroup 6 0x9e03b802709ca007a03bc155072601da0aac68d00ee009c0ae8155004e11ac03b825529860e1c1c6815b00ee009c1c682550831056e5e98a4b02b6283a20cd4c32215055603b8155004e0e34230846b08de0954975820f15061144266430fa1662fe20aac68d02a9072e4c889971f2e3f120aac30f003e15ac0e5802700ee095499983a102aa530c8c5910b070e283c5e9815b867a29da0aac15502b607cc2278958861f0c3c0e5802700ee082c48b84d108ce111a187c20d00ed072e1c680778d1a01da088c4a502220f3a03bc01f08c211ac1fa8077061e141c0e580db004e1064885930927220c2c87a4419804e1f6c42184cc80ef150c187875b0a1e141c23781cb01b6009c1c48419261205dc45e83070612245c02b84cd00ee512a20cc41914a6247c2b188d3102a29dca278a428397141c06d868f0395142e5b680bf15d1111e5f28e9124e9072e00f81cb0d1a094c2b58461088d141e1c7830e839711bc33781ca8a0314d45bb430f8d1a0c3a20cd18b02d202f452143cf95fa02fc5c0430f88d60f3c18780db26662eb4331802708c2152c20c4455963202f45c843cf861e1184013854b2666198c06d846f079e10663ed884308310c3e16f80db08de152c2308455175a1f6c209830e88ab11bc26183cf08aa30645798bc7125e304a011c2510045072e5d684c3039513be18f883e89a34ccc34282da899b4ccc3428418898f02ac449441992be0b6a1d1c19d069f202c9d142fd8dba4f6217bcbfd0fbe2cfa013c46b004d0b8625d88588473116411e40f5a5a63802013c68f01ea1ef40138cd90dbe08e2013c3a101ea1a3c3de834f05fa0e8cab0846f002a106417b89b50d7e296c170802717d1106607a868f069e0bf41d189470f7a55842378a5b2a522fa45f28027136a1dac1c983890a1e28f45b684c314fd009e52d9529179611bc26082510f4e15a446a88bb24b60f7452d852b098209443d3856911a6227c51e9333004e48bc209835c87471a3c07a846f002a197435986c314b613044da852704a2504c390829b003d0bf63468381071e0e3416f846f0cde036c17e83a287d32efc51a889c85fb11bc1c7838d08c20bf42a58a23079d0bf6237838d09860e3c230854b05fa24621a7c68d08de03d43de868f002a19741a783e92666106423084c704a6111e23384471209131e1a78a828833035c6bc8387040e20dc1a9832487d31a3c07a846f002a197435986c3003e0a6c390898b08de0fa41248a251496370c5f587a90c662a0a1a7c68d069e0edc1c0838f01ea0e3416f868f0f7a131cab0883901b61064237866f141a0e8a263c46f002a1974337831f053627641d180d71419009e51e8a5b09821e9c0608026898b30c47488c4a804f0d1c01384c0898732fc5b780bd15d513064db8ae8896b110c79d44ab814627a2228c8431cbe0a121f4cae91d222bb21d4c983205e260481f437b94f23b820e5c1cb1f6102d611a80b48693114416d434195ee2bfc1a68ace83973b847d380351f0a174c7d889391f4d05ee6098e9117e103d634680f4822354a41d440f582220dec1a0834908de005434283e905b6242c0e580f101ea05ec184830713890fa61a0933282230dec1a083e906921a3c23086910d0a0442129c25309561104221919489573ecc21f8fae82230e847d49333120a0b0c16d8929141a111c088822f044e186c18f831d0c6643d410789b286f70d041f4834908ce1184421837a894b03040618add2a522b62233cfa908b71184421434187d20d2416f83df071a11842378341197e0bf622a838f07020bf222ac6330c7e3fc2187cbb9174a2ed4571830f175d111e7d48a0d063e0c7450d84f31c010d062378bb515c609441a043e987d255c41f48a8288330c742a5883e87d311bc2308bad071a0e3c1e7cbf315d62fe45b7940517fd0ea65bf80bf15ed0d06230846f17722ed459c8ae3175e2d9c072834086f70dec518439998d22d7c647437b921644b4273428586f60a1421f8a8086f745dc8ca843323090d26348801f0692139a1a9c9a7009a23121a4c46f225a0d24371890a8693007c25683a10d1e11bc66693330586198c1fa80d71af2397c103834905b6113c0268f930cde25b452581971dea4a5c752917c869311441678781098226aa0e5c90b03964cca1a1c24315a50cfe128824715950cf6319872709bd072e0e5833a861f1eb432d42fd978e2f8c5798c0722a6304a15ac0a901a90abe2b19239114251540718bc085532fe45f294e916dd0a168b9843922d909f640580d284a745dc8b984451f4d08ae354848680c71a8cad4401f803e0bb400f846b00c6335c236845f045606f4105838f176e2b8c5d68baf16ce4aac5dd422b80c62eb45db8ae316722ebc124865301ca0e341c78b67177602fc454418d976e2eec086c62d17590216279845280c7021400f80630f7e043437681930d1a0bbc13181338ec6191a094c68d19a5043600f80850d12064c9bd40898242082406b408580c6007c04286ed08da0bb4a1a805b063e11ac3b382e9169e0c8437694350ece11ac3df92c10f162b0437492210112491400789b1071a04cc7bf8ff52a423e32044c2c31582104470c8c77022102160318601003e11b400a82ef08020fdc044831f063a492c086808500262c42044c01f00c6180423682ef00b63b3c00f80630742))) (q (q (ReplayFast.packedGroup 6 0xf54421811b0a861f6c50840e78742022c08a825d0652022c78e80eb07420a7408a81af04ba530c0db92eb02ca05e41ff846307aa046c2a182ab0fb62fcc5b78bcd177e132c5fb80e7073a2f52075c3a1011609d408a81af03be0b4416681ed015f06744ac80af07ea03ac50241ed85ba09d412e94c3036e05cc1ff846300ae210c2cc82a7072a284453483250fb61aac4c641df8742022c08a825d0652118c1ff808b1e3a09d40d7825d08de06dc1ad854b03be1f6c0f683e886b70e3c99943518b82373a062d14523a2473487680c522ed0ca60ce89688117138c0454261816210b20e9c1d3036d022e204808b08de0984173ccef07421c1c37d89de84c3022c18f808b09ba13941fa846307fe06bc19086b304ba061c07e94c3036e0594030846f176a2d9c0ef8bb91762091c3cb838f231501869108f9301de103c37b891d04c20ca400083c100d6257402f86d10fce18c49378da10ca617ac47e88bb0966126423b8f6900c2408a045c545063a11bc23181af0a8a0ffc20483f509ca137404580fd030e191c17381df97762eb45d78bb516ce2edc32982470be9022e1d0858f0a060e3c99982d508de0e3c27592d5063a11bc55284eb030e03f4945896503be022c3738a51064e45741ad8a1113da141c6c3926b106620c43f7886100020d443788f528a070c740c380fd05ce0de61c78a4a85cf0b9c0778035081d0b9e1ad8a0d01de103c37b8379123a392c03586f10c620b9a217c503085d15161d081af04ba530c0db92eb02e605e41ff84630a8a0f1c4e782d50b1a178c96987370e7f152c456473784ba06dc0bc81730b1a4b4c4c688ac8a8b09740db817902e64bac1d0811508de163c2a5873705ba151239bc54b08de33a4456848b0f160c922c7c46f071e02546744545915a0ee44c994d113ad0ca637b80ef25a22472045c731288901de8098e011de601dc00087e70fe248fc478858f01160ca445c43798dee03bc48e87430f1e365a130c6f701de247439f948083a7015c2ca41af83a606bc0d1826083a7068c1b0933311f60d5c1b283a103a61514168837913e60e542c58593131a1374373454584ba0d8423781d325160c5c18981a3266623ec2048357074206bc07e8545071202543ad876119d226c470c801b0e6e13dc1ff8a4b01de1bdc48e85cd15c9074e0d18361266623ec1a281d312d60de496483ff0fb60aa20e9c1a306c24ccc47d811506ae0d941d081af0f7e074c16a846f0c8e11bc4b285e309ba13ac37341d3862e11bc0e482db127602544e58aaf03a622b23dfc313062e0d842048a4b01fa03bc37b87bf07ea24723dfc5cd12360b5c1ff87a9893a103a3cac2d5135d16a666e8795239e16a48e647958b42168c8e8478fa59e00023c5c78f012a27da3c3ce9b1e1907b602b81ed0b29111e223843d23611e167e08f670f07128c7fb47538ea63f047fa843f1fdd1d4e3a991cd0882485a3a9c4450886471a370c78d0f061d4a291d3090a461b823b7c3b326651cce1a2846f01fa1ccc50947438b4e168c2d090d88e7f2534448473b98024e7460747338fca2a0c5128e910c5a2fb237bd005145228ec80246798dee532ca3c867885f719c43a1414585f6051238fc2fb0e3e0924589434384820d0a392c2b91f3d1c7e17d814516b10e961d28ac5085610a419980cc8e332c3ca438b18855f094415747118b02162c51092408e1341d42218f668e0b3cfc79a843d1dc51be606b820312650bce17981de8def2a9427594bf0dce25920a2c2511345034600a802b028a03420adc0d70096056a379c46b0c8d1b8e0ae854a8db31a3473a46cb8a9e154c2aa8c988a03295c2808c128d5f02343b946ad834e012c0cd815d04f9179e3c085e70c751aa61138235121206ea352c7ef0016020a2f9c5a72a0e17ca351cbbd2b6a1c1c37d8866839b149428c8531195d05160e6814489131e9424440f78abe03da17ec7bf05f9033607880cc8d37143c3ed468384ea25ca340c01508de262233ec1f512b519e6557940b0f9225d233bc3c7036d19d624b91728cdb2e749ed8c1c85d7159c175466b988e1e02332d22522f1195693c84e68c9b30445e8834b1685190605f8bac80b34aec208946900b118fe1fa835c867f093419f408b8de2022a31ecf311e46125c79440b5816a0cea310cf651fda126c7ef461f848602fc401461da51a4cac16d426184c2138c0dc4571a0d2483c24d91fc81e700541f680f308e114362b887c886b714341ad90b50b4642c20bfc4bd097605fa2ffc14100550ed61da87c88bf71ddc5c945ed983230442978b7a8bd71eac33c45d9806a00fc77745d7a18611c22cec0ad1b8903ce079845c81ef19943d387b1196d03ce07980f6827f04fc41b41df83be3942179c48725a60bcca22459b8caa194c5e0423999a208e20f9c1f3037107fe8aa84371f4907ce0ff81f30479163e77980771b3a404a2c3c2491be5153639891428a1b0d6c2d885a7239d119e28684670a99156e2ad85350a662ffa2adcb7d0a622dba2a6d0ab216914368699557215d141e8e38fef086e47ca266cbe7049a4f6a0e0cbd11686303c5f5816b038112960a08fba88cf127424890c688a302fc083444f86c60d9406e4447886e110c8fc428f851e05dc0e792d68833187c70e415b83f624ca0aad2b51e7e111477140779f1246ec83284972095) (ReplayFast.packedGroup 6 0x4d484e85a71ae602ec423888507ae143204bcdaf105649bc01985a704d20f0c2e8805f27c635bc2838da12902040407f87ab0ca61b440b680971206239c48986070176237c3919380812f22fc1108097096515162d386d71b5d143620191468a0f169c02f80fa87a704d4283876f07a614347908199011651ca283c76f06490f4e2838fa508ee140c8b38135213a1434790938f25fa4ccc2c0858b01fa11bc1c0838f0c8615848b480bb07a514362819167026a42742a280fd0a1915162819167026a42746d6882d24aa1512286c5cd0a19158609a909d057a0adc8b493c5220515162819167026a42742d390d5229e251417445438dbe25ea291c135213a00f42d38dad249a1a9441941639c16058a283c76f226e140c8b38135213a141c79085a71c164354999801f229e0edc02f836d205a081c08e83a380620e8a286d0d5229d141e9c7814b28e61dbc2c081770a4503d610380d7040e382c07a450388124582265c2c3059a132a23bc09b01324554163910288eb10048a3442187ea007a09ac13500aa451a1eac409003d04d61ea916908ea3e9405d85ab08ee3c8446d88870fe210848a78313226e0fbc09a442188ee3c8418991370842438c1ea916908ea3e9405d83ed07ee451c28b9166884311dc79084751f4a0f548b4831300ea38642f2927907d6113446183ed22aa451c2108a1c899735cc88144778816458223ac12101ae18d4189804d07aa45a489b8e0b1cbe035406b867b134e459405480a313560e348aa84391106492c2c093330cc60b6c14c83c7067229ecab844659cbe10be3b4812c87ab04d43468055228e127c1ded28b22c90ed649b8a94873b048c36c435b97b23a445ee41098212228438f43518eba1d5436187a10c050cee02e80fa86530ffc717431980c208f2162c39105d90aa602281ba82fb3b541c7817d1b7508de15b911282fb048c00f868d0c8e0e84550868d0c8e0e8411b80310b120aa40be86e506d10aa63468647024a04541d08463024616fc2da841108ea08f411b9333012a16044b5861c852b30ac63480c317110976091801e846f048c0e7c3b3003d024e02280930332073a118c68713e1081635b954c83e7391443b880111563a5408441f18f5a1e9c62741e98c2e340a0e9d4270cd507061d980dc80c71e2403141bf9eb63da415c8f588373110c21a8fc6835f296c0e041a3827a477a07dc0331979019603280fa80b3016487891da831b1a345de40d99a0e18cc06c418b969e06320bad4cd09cd05962c1842c81eb00c408e40d98c6231f2067ca61185d031643f8c950c5e324a059c6dd197102467db919d087a469a03bc8ad0ad6114a030c4bd132501662e885d521f100c61d0807700620164237809100c202cc10381af037902ce030809100b201dc067825d0d9a0362030c05900c201de0188091081201dc03fc317003d01de01880910812007c2008059022a1dbc03b87fd03e2066c47d40778122007c237803100b2097410581f3139205cc1b286bd157500c6091803080c325843b7403180b2057401884e52b4d00c602c815d08c611b412e807f1fb606f41fa83ff0242016412e81b702ea05940de94c325d6061c23780fd04ae0e341c9928b26661434161801d0062015c2cc8061151e26c42e381d280c33e4c5088a4b144a018431980b31c0e43cc153403188de016412e81b7071a06f41c9850d26664bac12b928b02e6530c0ee818701fa0c1c18f8077052a0b542c6871113ae03d48858ef30562261c018805f02ad01de0c380fd00ee016448b933305860974975825708de4a2c28781bd298611cc162818b23162f4c88584650ac24bd4158898711aa128c45d80c50c6626a20c5c46f01fa42947d487e514ba521c683407f80b201fc0cd825d022a07c411e407f82420164236846f062601fc1ff83ed0ffa0ecc945805907261cca03fc059139211b412e846f06c24ccc03f81b908221ff40b98175040a08c418b8b5480ff01644e4811504ba068c41d81d1101a0c5c03f4157894627d203fc1f9115900c61588987054e00c403f87ed100a054c2519354823705cc0ab40af8586007410880cd03d1022e19d8ab727490166091825d00b208dc04581bf062a22ca02cc12300b2022c00f405980b2100409183b3062a0164045825d06ca0d5ca34846d068a11bc52580af0b7e19e2057c3ed08da015423780fd0552284c31880ae80b3048c02c8115062a11bc1b286bd01160974a348993062e114a02cc46308da0d14045825d08de10441ab83611c32048408a818b062a4ccc161801d082251a40dc92bb00b2015c0b981750b1a2a942ee802b1326046a0c5c31b063251a402c858d03150aae1de945907d5046e67480b30236150c3ed8a82854f29d438242318ec20ed2058c0b1085e08c213ac09b2af907b624583248117048c04541df9b9649e2045c121011506be272859081d727ac3f040af981e2fb49918b7881171024271808b022a0e8405780eb12d62562075c1af04ba06dc0b9808b298602bc23783511b9e191c27585bd14d102be27280af063e02bc18e808b035e09742318843036e05e40b992eb01d60b3416882dd015e01541d08115030e11bc07e830700ee20344eb850d0ec24d82075c0af0116039e68c9332815f0e840458275022a06bc07580e7059a02bc16e825d036e4bac0bc83ff08c6)) (q (ReplayFast.packedGroup 6 0x4a5c3ec82c30886258c7b54353877a1a3483c83a31ed60d4c8128055201e0af41948ef90cde07e42a2959920a90e8e2378353128640921a9c68d20f20ca477c866f0d1e41dc1a98f6b199e403c0fc82b90a8a0cde82a833721a90d4e34690790d1e41dc15d835300aa403a1a9c3291df219bc2a283ed20a90cde1de846f01ae0ca41698d6b135608040fa8ef9059a0cdc03683a2866f09e4331866f0a8a41542f28e191d420cdc19241ab88de35e433181ab07a60d4c80743d383560ca477c81f9077906ae0d583a38d1a41e20d5c1ab0746403a1dec68f20ed06ae166902508de0ca477c80d71af219ec161801d00aa2224026904f20ee00ac6ba80a910fa417c93888f708d613a472f8393035641ca1d1c06d175903ee02f803301f609fc3e68d6f0a8a092441587ab1196561a036cd6b057201b4812433b90821c0400f4329881641ba146c443086a3dac138c2b520bd028699d8f6a8087010c15a4017910616040908271029601a49c783c70816005c06b400da07e0f0403c80351aea145c00f887d110e40649379271151e409413688f7014213a41fa90550ba2017c1f28483001a12b420d906683f3406419481f906760fb482741f98ba601740198ebf105648fc14688330fde49bc03c905503f235bc2a283e527c615642c3439d87fe41ba19dc5d300ba00cc75f882b247e0a34416925510661fbc2d392c701020fc419d87ab118d0ca680c8329073a3dac15e82b720f2409434686191276413c41e87d7146d0e76194839d05d641e21cec121057240944a1838b8542413a194d01906520e2c7b5812105d641e415c90251286397c827843f20e50bae34682ea8717169c01980c112690ca6337863120f20bac7b582b7204a4a2c65a90730882413a175c6470242155c69842a38db240fa141d49d1b4e11743c684d284fb10f482c40618d4e0182110c2210cca465a110c2210cea4622110d225092645ba0ffc4d105dd03fe95b820901fd07e677c850720a9067e12a8031002a023c046819f03f21cb20d8c0310c6903d601880f4835706ac609851f17f106ae2898510835300c4237811d2a522a2c39d411d806211bc08e8b3c833b254c6744189853216344ff411d97da13345f5407d92e2131a038d2c1204e2afa036c2cd00fa4ccc0368071076e25a2065c0ff0239026e99e88330fee20ac93880390c12026c2119381019613a49db4135846a056c4998043272504a61138235037501ee005807b249903ce01881a9033a09f2000c2ff031e0002064c5b1006649aa000c283000102766cb89f91b4252042dc8396812f02748a38135213a025c8b485ad031220cc3fb87ef01e603f409181211e423e9406882bd0176453c06493ad0dde440a079c135213a02748a3809722d203cc6608fa481e702748a380f3009640b424f8e5f22c903ce04e9147026a427404b9169031220cc44282b522aa10d46bb409d87fe458204bc18910661fbc04e90e3026a427409484031e4200cc02e809701fa020204bc4031e4203cc7d281ab026a42747068e0907da10048a79167012e1512079c68d1a62191c02784691af2437419480f282531a3404e81b11f4a048469881290c8d06c68a381891066221434683bd026a42742208d76831306248b38135213a06c46928474836306248b38135213a06c47d2933d22d216d434782b71b9e440a0d8c18922ce027409a909d024210048a385b31a4a06c48b482b92206029c67e8dbd205906c6090868f1a620cac094c129058a0e441758470831304d484e8189035635648a341ab826a42740d58fa5056e0af488191690d1a32d20d5c135213a04844a1910305723b4c8b44189826a42746928daf228e100c7904163808a06b4a7f41298d3a035c1c5864681eb010c70140d180be55e2064cfa5026a42748aa81ff0191027e0908e74813b02742819166813b027489b8135213a034479085a707a60b3488182c3013e0ae43058daf105649a426582a31f4a002407a836d2059027e1e982cd220604d484e80d11e42027400f9137013e0adc7d28129205a063c29181dd1a6104a67058163040e03fe0d483a2813f0f4c1669103026a42740688f21013a44dc2d382c31c1a38246d7882b105a49a492a88a722aa0c9420f8fa508ee143204ec3d3059a440c09a909d01fe3e9404e82b922d20ecc094409d81fe04d484e80d11e420f4c1669103058636bc415926924de229c04e914f0a8a4f8c2838da104924fe204ec135213a034479083d3059a440c1618daf105649a4453915501fe3e9405485a705a6382c7068e090bca3a8408091690c160a8c004809f013a03eca5e80fd04921e6c816818910490406054913881ff04d484e80d11e42169c1e982cd22060b541618e0b1c1a382423b82b71d5a20ac416926924aa132c15191690af617c433780970c8e453c70c833312c903461e982cd22060b4c1618e0b0442040406880ff1f49034603482730086052c08c81ab033e06c41da80d10bfe08f2080c22107a60b3488182d3058604d4705810101fe3e94259832484430f4c166910322d20e7409a909d226e08842d382d30586382c7068e09064a12cc7d28477056e3ab4415882d24d24954286c2a30af6183c30685f10be61eac37588f88967052c08c8ed90fa9088609a8045064903fe09a909d007203fa080c135213a010c47a8fa481ff) (q (ReplayFast.packedGroup 6 0x319c2a7845f18d105be1a2957102de1afa301d115057647322e7c5b70e16180a17dc67329824c7434b881311be173c17d464b880606f2321c00f00321aba320c24f29e906c623581b08c73267c0e942a982f2095424682a924c50cee206833a8c574bb420845618c96158230ec5590b0d15c63178b92892706fc15d82bd1ff50fa61f48571001a124c83043b59b5a00cc42e41b38d862894359952915d2149c1288e35149618cc50840a5a52a028c05281b315290e861d083b483ef0e840fb406d874201b20c4c3a1031101861d080608c370e8452c407d874201f20cfc3a1033d184e1d0892481e70e8407940cb8742032a09ac3a102690d461d0835080e30e8403840638742018a0e9c3a103a5068e1d081a28c1f0e84356460d87421e52303c3a10d45179e1d085e682ff0e840bf413f874204fa151c3a1054508e61d082388c0b0e8449945ff8742275a2f9c3a1158517ae1d086e08bbf0e844c945dd874226aa2eac3a10c3516e61d08abe8b630e844ef459b874225922ccc3a11541164e1d08a4c8b230e844e1458f874226322c6c3a112b106ce1d081b28b0f0e844d8457b87421bf22b2c3a10e2515861d0893c8ab30e844604523874221b2290c3a10cad0a6e1d0829a8a3f0e8442c451d8742213a28bc3a11075144e1d088368a230e84405450d8742497a283c3a10fa904f61d0813c8a070e843cf44d387421cba268c3a10a39001e1d08006899b0e843c0423d874208f2265c3a113290c661d08318898f100c23ac3ff003d0d7e24f847483e7222c98f830b0dbe0d7c01882ef0d1e29ea0e1c24f0ca603940f981c28967199c55a433b87420cea246c3a104aa24c2241c0ed01ad11de03c801e88eb1274006446982fa0eea22ec45518690f4e1d083d285d34ccc13882e8888f2de405e8bb686d714841b544239c92428213dc66304f5107e1d087630d4504ae095815288371d543ae823a87e312e434f43e98ae2128424a920087c72a4c4bf849f241d0f4e1da9294877b0bbc01880dc833b003c0ce43bb8c2e1a3432241f783ee24ac37c43b582460ed21d3cc430596307a138c27108c611b409082dd08de0e341c7864703160e041f48aab0a9614042cd8ff118ba32ea138c38f01fa09c41dd846d08c60b741d3824d17690eee237818a874f0e9c3368bb4874f11bc5db43018b1a0c0414c43a38ad608340af439d953e4924008801314e50dce1b98435087a0e2c7e083ff1fd10e2e3638373086a10e48e383ff24150dce1c58fd90c4e0dcc223438b8242035c1b991b1087e08348f9437387fe47b207fd49301fd0d4e2d58638869f16944fc415ba926056a1a1d4930ac9019ea49806684571eec11541458e3e157c0a24337848e0d0a194c0ed1c050b8630c9330819b199c06640ed88de03b2151c2e113ad0a36a49834e84e32ce40188ae284571cc4a84421389862d9c3208ae281db03b40d7c17d1b9d03b6236821305ba03b43138463035103b6138864704260b7416880ed074e345418686190c4e32d44f884eb051a118c2a187b72ac2210c092846d035e264c9d441af94a208ac0d7428d861a191c138861913e2150c3db956104260e9c0189491024a01f2138c64704260b441d387590e25084e32393c5070a4cca0d7c031023a084c0d78a5b21b5084ea43931706e60d1a0fcc3a1157106aeab881950d7d042612a872c81a309449d9810880db1ae427985931af612346a3813c801b41bc1ce904f00da41e40068443087e3dac3639072818f013409082b480bb017401a85ab1aea174c43e87d91c5a084c1dd923f0ce609243c98d9c8143377c67a88da801b0284807840b1df20e74827806d20f216ac20483f511b641dc82a887d0ba2017c93783e507c601b483c839d209e16ac46d88812536221c3f8887d006a0f046b68d6912720eec04082130ce619c436880fd01ca09240b688cb068a145c80c800d01a2182468880c7151e4092063c0c715361c8c95e40d180da41e41ce904f078235a482f8b35058e40943058a9a801b01b483c839d209e16ac1e0862b151e409415d80c71ed61a4c026800d04e102861ce838a80db06ac050832900da007c18981aa80db07e40d583291df217041ce904f00da13ac32286050c2e102482f90770b4a35d444387f101a203f436c800c81a3034415141f9835617041ce904f00da10dc322861720bd06ae146812300da35ac0d589f10812184c00f41ab80da0a34275864708c604847b581231df2049408a80fd201e35ac83b81f9066e0adc0d5902502fa25ac6e685df12ca08f401087d2866f41dc83793e305470fd482a428d851a0bac7b5428d86520a8c1a283d5201e0ca477c907703f201b4323828d07220cdc15b81ab204a160c1c28910866f0e74827907720de36bca6b8b6707ea20cc05f90550fde0342146c06d05dd06ae03682b71b9e4092036c06d204a0a340d58f6a851b1a3483c83291df20d4c827866f12f106ae19b900f0d1a41e41a9904f06523be401a846f0cde22240269077051a24e43ec85d1203241540d590d4866f1a3483c806d204a182c1a9904f0b560ca477c866f057229946928443105a1a3c7b5925520ee27e419b81f880db0d4c827868d20f20ca477c866f0d1e41dc1d1900f03f23304acc8f6b20aa01b42a243a386a6413c1948ef90d1e41dc34690790b5600d43378a8f2032) (ReplayFast.packedGroup 6 0x32469083ff093e3432064c163019234320b1c4991a3634740fe856b00021a9c1fa8d131052223444b80e91a5a1a7468b91df09e615f4010854109761d742f940e98ad61a9c3b186070bde298c33f829a81930ffc68e4001800200e6200840300aa0ffc1f685551d56339c6c984071cc500060e380e90002058c33a8457007234347268e410942352418e8d7d056a20ac06442b5a4e20ad471884392b150ad602582b48073115c0b18001093a00e4acb831d1b320324415926f0d460fd4734445788ae058c000849d2b2e102c67646938816332233ccd5f063a367a33ac163038e19d40e38001093a04846904675824234322dfcced087e33da2dac40d19a9058e0b1820d1a62058a079c04b041203cc687459d998a35946a886a3086a000a241c06d1cf9058e0e380011a1a058c2518cfa83fb10246934163838e03a4696831d1a0207f468d8d1d0ad6120c68b869d113620d40b1448389e63aba0fec1c7000211cc0fe4163838e000410581630192330a203c4071b59115e66a840b1c7908c61fa8e3c838f03a400085530462115c1ff840907ea102c7268e2b0b52391c66a8829038e22447088835082e0c4c6be445781d23ac41188457090610047554483890615542a98e2b1c8e103466a805f07c2224441a801f062615ce99e8d7c89070fb41fb8e4688af08c471e83ed0806398c6738829112220d402a8d93082f0af46d7423181d200ec20b845704623ac473184690cd908c620b8231000216bc07485530816120c7388cf7038e128c71283151ac9120e2d784810076110c336887d24de20a472c8483093a39a2241c5510a9e13cc2b58c8888af105c01d80e908ae10242058e6d1d9a33cc33692810d45115e11880010b5e120407485550aa2153cacb8eb11cfa13cc2218c8308be322220bc231000216bc24083f501d200042aa85512b2e3ac473e84f30886115c6414231800200ec24b80e91d3e19b443e926f046239741fa8e92846320a43518e99081a338a074c00105d616d424185af01d207f42408667092e39ec30b88d90c8a3a642e0817d1b1a0fd472e882924de105a0fec4971a3503a600082eb0b6a120c074868d0b5e154c27581fd0db2342468e840907ea102c6938d13038e330a0fec5550aa2153c23684631936127409281151a3a348427b831881d300042da84830b5e15542a8854f0b7e185c33384eb0c8a05f424e823108da118c0748c9b190a255c61f84f301860c645cc81fd007108c630b864502fa102c1fa84eb0462154c36c857308be1a942798ebb1cd233b40e38e1e8ae711c42ce84d50ae6177a333c5550a9e11bc33a846108d632140608b1e8b7f1a3400085b5090616bc2408647093a1da474045b587fe16fc2da83bb1cf916d620083ed1cc6100c2aa85530b6a20a41f0805f19e516d644688972b2637942d1c68d035d120e71e80010aaa154c2a7840907ea102c7238e2b19aa168c0e38e110db211b42318c0088d34a044144465816e189c698845d8c8e0db63bf8551042e087c3b8854f058a47ac6558803164500e624e84a31ab500063338ed700023a3c01c8cf9081611a201cc0390cf239da01cc0391da211746d483299052224403dc8351b5900e60008e8f0cce3b5c34388d88003199c76b80011da210341fb85b50d0e33e473b86a3111a225c6e795931bd9000601c8d33000233e41fc83f31cee37b441492672b2500063498e53007234cc22e8da90cce3b5c0008ded2b2649c443e8d7708661194763400188ba36a43498e530b6600e469986671dae03b424183290db207740258e27001a0db403d80008d2700e469986671da63b5a01cc45d1b52154c01c86931ca6100c1f6840119f239dc76888290fea22444468835112e36bc06095888d2716cc24046758aaa153c2358461187d11763338ed70b82153c346933b077634cc349845f08c6191c35291eb08ba199c76b85c107763a3c99d8d33086e19d2352c77f0aa2085c10f87710a9e32246228b23079a32aa349c6671dae4cec69985c107761a342aa85510d261bcc16286a5187a320c0618b968d4b199c76b868d0b820eec99d8d330d261bcc2368e8f1a1633e42aa8539063a39d476392ef001a389c21d818f16b91a4e2aa85510a9e326c61f8c850c8e030c8f58b988ccf199c33cc3f51d6d199e73b869319f219e4937887d0806394c3338dd51a65199e3498cf90cce36a418e800d0d4a21f49378679905219e2352c03f0b560f5c21a843f09323a3c763806d1d451a4e3338da90aaa154c02f83e1111a225c3498d330d4a1a740638e8e8d4b199c6d486931a66013492b8e528d2715542a9805f07c249bc43e86671b5200bc336867580aa394a336c5ab1835199e3338d330d2619d2333c66d0d26394c333882b24de1a8c73b812124e21a747478833110a35dc21f8ec700da08541fa84528d4715542a995848d3b10d4ac546678cda00cc2d6827f024216b4333804b1b7a0032349c66d006616b434e8d33009e1a4c415827f0242199a349c4011da21554349469d8d3a1004768469d857a19b42aa8daf10561a4e9378da107da39da33cc40d1da119b667c866d1a66100c33accc11ca519ce15e94d68cdb19b42018e528cdb19ac09b8e8e8cd715542a88609086a1074938887d1aed199e15c8ded2006250c10389851ca60d7c763466586720cd401346578aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x1024004811f1d090326000859f0b6e171406980c903a349bc43e8d7711b61a4a069c0d3000216dc2de80091d9a0e2c21f811f80da3aea069c0010b7a160c353800903a2078474480a911da387406984ff08b2127c18c8d65023e07ec9d141e18012000421983a31d8107460008009086a10fc06983a31d01034e4148891106a00042e285bd001201b46cc840b1b5a16fa03dc00900024df403d40c988160ad203dc07b1c7a002400080d3019212540d1c3a31c81034e03d8e3d01a604c445792510d46102c66a40d380020c446fa40c9801200049be8d4880f7000424c807b0642355a03dc491093211cc03d8131115e4944031407b80121dfc10b821f0ee201ec01a86a300be224493787f1106a21f447581a31aea03246a08d5b04ee034c0268d371b5e0d3c1e6808081a715ac351926f10fa35d42d2807907ba00242aa854f01a6362c0f081e903a20dbc62d41e980021acc2a882170ee2153c62f84dd09b62d943c98cac83c315ac2d28079001200042a5876326ce16720e8c42704060a0c11c80a90a09034e2b58009000215442a9854f0d9632942308463083e329c6b2859d0c5a02a46548d7f01a503260648008834700242b980c981e600041888dfe80f7102c0048cc501e633b2031c40b08120ad2004c07b03fa0024064856b03a2000403180c9001215bc0d1856b1d25074624c8d56834713cc6bd81a2819301ec00080c9093e3a9c1fa8e6903a23aec41488910fe220d40f08ced07de387c18d8dad1b31078603d80c9093e102c75341d180f6032424f84091d4d03260fe807b0192356c6ab844107ea35340f081d11abd078603d85a5019200ec23483d683a307f42048d5680c7018c0fe807b03a23a0424f8d5083a3018c0e880c900c61214ac4927110fa07f403d81e10812101c6af41e180c601ec24f81e108123aea0f0c063090a07820e8c1fd00f63a9c24f8d5680c700240fe807b0ad607446ab8e7d00c612647494063819201ec21b958924e221f4004856b0a7215b427a81e91d561a3c03141e9801215ac0fe8d5703c301ec2d2881080c7032403d84372b1249c443e803b000216dc03194cb0cda3ac20e8c0090ad6032403d85550aa239f421b845f190500260e8800902be00020e8c0090192074423784610aaa153c5cc8c85017e2c7a0e8c5550a9e0784642854f03a20784064800908c611520f0c001090a07a40f041d183a200c4231800903fa01ec06485550a9e2e646428b610882053c6ad41d1801203242a783cf1869002612b81fd00021acc3be8551042e154c2a780091a860ca40f08c89190e07448a0820f04b2195c9518c8f07322452194c009000215442a785bd0eca192430a8617270a1214644400984ae00040048763099d00260008e8d04ae118428781dd00f6032400086b30efe1de42a9854f0a7a0ca42228c87191a32441f380091d12123c203c5a509010026064807b007615542a985ab0cda18bc240887d28ea002472c43298a7a095c230854f09e61f940fe807b07a2101a12bc1fd00f60f4406485550aa2153c64d853b190a110c12b84f30a7a0ca4203d5ad1ac90ca606483290001095e2aa854f0aa2326c0e881fd0192095c20345738812357a29dc54f0aaa01ec0648001190a10dc22184851d12199c20f8e7c899f1184323420b8416152a242c07b019210dc2208e80888b01ec0648001086e110c2208e8902663a021b7c0010d66155410b87710a9e137426d8b610f263282194c6170cce56d2191c4cf07ea362a0f0c07b0192110c2208ec080130024ac641c78eae15ea03dc001038e01ec6a4832303c20f9c715832900f638f2194c40b0812335415a88910fe20fbc19441e183c203241b784078cce11c21b7c1c700f6153c0f085551a920004018812316c233540c78329862e38420f0c0c9038e01ec19181e10aaa154422f846b058a1bcc726836f193a320c3168c9e83c33524000855503c2117c2368407171a053c1948b5c880f1554203843b15b5101e2aa80c3017e2bea0f0c0010aaa153c20381e11731101e000854f080e2e440f0c1e102be3902203c4630a9e101c56e843b81822d9a203c4630a9e030c1e743238192154c2a78323080e2e6c3658463190e02fc59044078aaa154c236845f172a320405f8b1c864701ec2aa85510aa60c8c203845f0a76325a203c5510aa6153c65286cb0a7a11846438ca90c8e566c653432380f6071c72083230aaa154c235845f058a096c3238c810cfa083a1b7c53b03a2096c1074329862e2322191c50f01921dfc2a885530a9e329464386cb03a211142308463041e329c59082592a4e31d203dc1c708020fb4201805500f633146a68d5f065234da03dc32300aa0ffc6c983ff07da01ec44886a31cc501ee1ff840100f63aaa191c05508020fb42018cf31992336c4148891106a0bfa0e3c0c9038e08c61f68230838f00040e393391c55071e0008407038e16dc2428891106a0c8c726843b0d0e0dbc71844858d4616d2191c40700020c8c2b941c7880e12140e38e4c890b101c72388290876058c718443b800216f444688972b12564c21d8ddb1ba6390222bc1e900010dbe3b2836e838f391c4148891106a16840e3927d1af9101e99c8000856b20a43518cf283fb0c8400041c786460002098c6a102621212064c00101920c8467d4163800216f41dd40c99a3a) (ReplayFast.packedGroup 6 0x3ff47ae8cc1205d018e11c8f5d1ffa018c201903d205e094c3394239846640bc81c82eb207a10fc12b818d846613ba07dc31f0019018e6858403205e3ff4205817d02b60bac1dd901b1eba40cc15b952e80bb102c81b4035863e3ff43598079205e00d480d8a8f2022009c186903d1982017411c8f5c806b0c7c7fe8079006a40f400f80630e0e1bec34685b080c71d940c64035806a03ec9da806284af3ff4150902e847310fc363903884630b0c17440fb8b560f5c118800d01f640bc2218435087e3d74819903900da0e8c62640fb801a01542e192451ffa4bb402485ad1eba3bc415e83ed080240c407d903a84631acc118823387fe40da118d02f1c020ea422184351eba01b48194223807600d40208edc843f31045a8834d1851085e26684f9256508465a4834d17e1080e3da87a7151105c60e2829f02e107f639386ce83df097c1b383bf13b507363d780e50c8106ce11191ee830b361400f415b81da36ec1c0868d0c3224ec0768dbb0b464a2c1c78aaf13e60b841db830d2922004418c838d115a163430d40dda2563fcc15b90d2815f097c0bb8430814b0f741ae406f8bbe114a001c68f01ba056c23780d7071a19ec03787bd002a197499980a5015e01c4237801501ba19740ad80a50536035c1c6933300de02bc1698d790cf611ac11984e5028a000c148818503dd000e39086c5000611bc00a80d7071a18ec52581b3142228945f581cd0c664f0a057c46f002a197401380af25290296237867b0f7a1bb401c80a5004d056e027840107fe25da06ec68f08de35e41ac867b06ca037426d818502b61a3418983ff0e1a1724381846b0f7a0d8c03780150d0a15942ff81fd0422179c2688541115907f699982d303dd03762378d790cf60d8c1b280dd00de1ef4208804f12861a1499988c50b72491455841ef8bba33ac133823d0a220df44f281da83d31c5c4a386df0f21060e3d7864080e711bc06b86910d0a0fb40f4807308c20fd41fb83f900de07bc0fe82df2b720da40c181d705a617720fec46f05be19ec4d283eb0bc214840fe95b7138e0da20fec235069107be3b781e987f21082039c3f507f2007c103846f0c1e343a037c06f0f7a0fdc1fa8461103e289c3dc406f88de01cc03785dd100d078634284cc83af0ecc18284ae83a3401c25190ce838f133431d85f283472404866400995fe2bd40048afc830300cca9d416b864a0e1c289406588b20192079c81501e5058e16782ac8273102c37a4131a472514a025cce900964cca00ec2c3003a151a08fc2d129b1024e04993328003000417d4101800251c2079c001104103a600087dc81a7000441140c9800223a2063d34f112901ee2ac8298809718341b4404395260f8c1af90688073251c2dc40098f5a2b3c126816b069600249188b0107224cdc5b340099cca2bda001c46f002a1aec360853f038e1d5c360846f002a1aec29f829b0f7a11bc00a853f099a1b6c3fd868d000618942378043003d000e36d846f1286029c33d929527e6009a000c00307ee0002001c0031cc61024000c0030072398c00083ff1c55000606480030072360c7368e63001200040258e6901e6353424c82ff1cba20ac074806d24e201ea025c0030072012c24f8d4c8097000c01c8e630002031c00493e7097a012c0ad40c7800600e42488e5c80730324000823100720fd46c98e930932355c1888dfd1ab222c40984039819200e41fa8d928073000435380d3046200d408083f51d563a9c06380391d6216f42f786e91ab2332c41585cb24e21a0cac98de4820308c4000811f07e20a840048433087e39f40808eb0823f08c409c849f07ea355a069c0d319ce000c1fa8cda81a7000c20583f91cc501ee72c869d1ce1018e15c8dae809704e4025803129fe26b40f781fb14ce15fc0c0823c80732874932869c8007018c1ee80030072104403d80d30006018c7558d5710520c744488d93106a359a03dc0d30006018c03d80091d263aac414888d093e225c063959307e63792001c00300c63ac40018009016e1a2422b832b023e0db406b411f88c611b40eb4003881a000c069c03900c638f2001c06319ce000c2d586a324de21f446d843f00c6031c031807b1d25031e00484831d4d000e2aa85530b5610d434e800324e20f8443e936a80c701ec01c80631c6e00040638e7b01a619ac18f8d8c81a7002409080b71d3e34c4346845c818f01ec03180090152031c94a8ce2818f01ec01c80631c6e00240638d8d008216cc35188531121018e01c800900c6102c66a86a3112220d4069811f1c9a058c71880c71afa068c6ed82b91b5e102472341a3807200242a982c70c4636d4aca8c3a82c7002400084390345047e00480010242047a069c00900020484069811f8b7a1a341dd846481a700e4031840b19aa1a8c4468897112220d40048e4d2b1638c40638d7d081236b472340638816018c0008409056a33cc44887f1106a034c6ac8e230636367a069c3ef1ab219e2031c40b019220a4448883500c6359c6644063819220a44468897112220d400080091b5a018c69b849f1b3201b40748d890d3a368a031c829112220d46d680c900c600240798d99087e10cc6d181631b11032618f800080c7032400480630b4a20a444181d080c7018c446926f112e21f46bb80d3081219e2069c5550aa220442bc849f083a)) (q (ReplayFast.packedGroup 6 0xe1c3fe804f13a60b2200ec08f139206f412a8361068a058cad3801101921bd40d880310a1e08341c3805707b20e4c15b82b9049e0eac4388907057e0b8c4a98299060200742c582b305de1a4426687211d9e033c3a284c485c74e4c01882c985de07fc3488638857f06f401886d88573095437a808f139206f40d895a706c2143c15b820d068a0e1c1c98317057230bc615877518610ae615f8c7918aa31a463d86d305710afe08982512682235445d82bf18de26a406084730c410afe3ba8c6118da1c9c17f42b7811e06f41b0834504aa569c37a8031056e2bdc5878b03162a1b4c1c98b17057318cc17142b78a1e023c0de83452b4e06c40189487164a1ebc1c38b07075a0e4c4388b27120e1052064c031002a190a051c91b056e0ae415e8f9880e7241c064404d9bee00b200dc31300aa009c2f480170cde006c3e282df19160c7418f85a903d201cc0b886f1009a042c07d401b8626015400f80172666198c18985e90cde0c7418f85a900e6006c7e2800d007e063c05183f5009a042e1f792cf13f1028e96883f51fa1006e01385e90de205c43de95610072006c2ff81ca80e73b8c76d84a31dd901366918fcc802f036c1c9933b00aa005c189846f01b6013406a838d0152083414282d0802f0c4c237804d01aa028c06d838d1c0607fc00b867b1106160414c933304e61a443428003016e55c477d810b0cca01cc26684ab0e4211ac50481451516044c0689529271631ca089c7b5152101960898064826b00c409a40b18baa02c20c0c0110591058e18982be815702ac0b14041808206020c2c31303090b762dd92fe81f70c7407d428f802a00c4340409b887a026a113d009074904d61138134811705dc045417f82fe132a139c273051d018611a8060858b0c04364424987662832122c21515fe030c57040c5818a30da0f5c4e3037905c65fe8bb902e230440f58245178a0b7c60a82c518320b7457880c1061e2dec0d88b4704920bd2187c2c502e230440f58245178a0b7c16e8af1182a2ee40608c1904860bd62448310858b05c460881eb048a2f1416e82df182a2ee413282c516f62ff406185330c62035c17a87310a7223947f8845f09aa13ac70742f582e230440f58bfd048a2f1416f8c1505ba2bc41628bb90c622dec60683110ca603941b5876d0c3d09160b88c11048a11b4578424582e2304494f846b182907ae5fe8bef02e230440f5824505ea06c45a3824b182a0c3c60c431188be3012122cbef02e230441628b7b048a07ac60a87b3245221dc1888af10a661d3a188c17108da3042187c62d0a620c3655e879c83d705c42358c1082e32ee4186855f02e217b460c8b7b03d630542378af10047008ca12821b0fc6234a0f5c17118320c340f58b7a82e32ee41868b7b0a5205c460a830d16f60c3c9b88af0861f05c460a830d16f60c3c46e83ca861f21e49bf827117dd05c62378af117fa2ee41868b7b0a5a4bd45f7874f10aa21a416f8bc501c605c41c28be0861b0e345f7839318324bd42958bfc85ff09449c542fb8a5653e217cc7a72a3d0bd660c8b7b05f211b417a42f9982a2fbc5788e0517f90bd65f78c110bda4bd2175c2470a5e18bc2b8877721c108a6270822880a7014c30d42e181de28340c781ae803b0074ab442d188d62842167c3b314650b2601080a711890afe023801e856f3fc415b9128844717e4278402f8446361c77f802f1ee100f63098a5e806f541401e8036856b49042c184ec854b198c32f8661151a53c214fc4db07d50a2e38595a882670ad414581330642386a099c2b5098e291409982a5053e0adc24e9108853f0ad414584c7148a0a948518321057d0a2e164829f05150b2600082b5054a04cc52282c9056e127c88442c9856a0a944b642bf893a386a15ac31f05161a3408182a5063a0ea2152d291051504ce145868d25160a2c14f8fa702663ed424e8fae826716f43468133053e3ebc2f58fa70eca532c016829b184212447d5429f8d1a040e1ff810285172834145831f025d0a2e14f828b142d0a7e50684a3063a0b22148c4a300010a2e02a8a0c850730b42378af684ef011c02881bc84b31bc4a0d4257883627ba091c12325d108b62cb85890c89085605f843a810f1cf4215402d805a428423b8f2b045a4644201917119823eb40438214845b11dc7958403252208b2016c4771e5600b423f422da2e2463424f849d00020c848c940878242021c1ed8e5f0002127c8c64215a2e246441168435087e09748c0918d00da08546264239928e1ce439a87508467103400f4231849e039439593a0840301042ec41c7807e00f473c41bf8e1e1bfc0e341af892606fc80682b7204505060a094b4833b0c3c0adc5250a62304a085c59104021812081c1030c8e06bc86e817d0b360e3c0ce92488207100c00f406381c6042c9a8946a80bb13642584035817a0afc081884c80030004119902e8003000481e806325160004346903c8003018c00086c71eb900060c6903b088600ec05b85ab0c4e0f441e080630a1e351402e8d75006a21f44438881001a49a491f87f92536056c547901b059209b4305809912f20a941d782f505f2090c000415b80f2056a02ec05d1de1063620683d482b7404401382310515018e0c68257207a018c7fe82391eba40e400f83ff02b640bc80d8441056e535a12bc2390466) (q (ReplayFast.packedGroup 6 0x14dc5cc40d998f6328c3948c90818709c40c9818f02f211bc0c482eb284a14bc46992f5113e241c06c8c6b0322030c9ca84a308950626018846d0e9a11bc0c48b8b16de17d43298463170d06260c492f4832705e41388b7d17e209ac5ff418f977605e45b3942511ba21e46ca8271184e2d9c2379283176d06262958b6e81b311bc06c4179831209c41c9846d08de05e20c4c1890726063c138846d08de03f45f58c1304960674186418f83120e4c126827108da11bc07e952b2a5228943bb84df17c906260c48271006231420c4c46d00622d0a08ec463071e11b423780fd14962844318811c82fb43447bd8443215d05e6525817901f901f603e81d282f318bc512411d88da00c423780fd023a54a45a18c010496525a0b9c37327710176258805d0991026604c94071ae5001e12980070d1a191c6dd80490722084c7d74007800e094a0adc6230391035600c80111a51013e02780d480ff1034204807e82ab1a3c35a4153838e3ffa068c0e501a104fea6b8efc825714042a586471fe1049e3d3852b14e1049619b833f1405025ea438b7681072a3c767403f943e0e52005c809094600fc0958173012e002c41a831f02b64262005c40b101200fc095817302a6002c24c87f1027e1fc441a803f101204ac24f849902a6002c09381730946025c04186a70d3e0c7c0bc84bb02aa0494145866f09a60a3c11141799ab24262041c03f01063c7a0aacd5902a905ce1858835060e05e4205817282f320d41838173007e126425187f10a363c3c863848b09720e5c85c41738946433c0adc5b31b79055601f80831e163c2478285a523be1a7c1f884ad1e0217441f2926f10fa23ac40885f10f0e19bc20f413f81063c6a07ec0fd027e2bbc0ad838d07022de42238bdf02aa07142548c0e82c714d405e949a81fb04fc57780fd182d008e297802282b704fc1774155871e077460b838117be04fc5778447048614d49b488190ffe04fc577845f27e2300a09fc13f04e22fb209fc46d181e4c8c5bc839321de305a07ec0fd071e0bba096c1c5220104962db835102b5047e00386d8822b1a7c0f640af99ae11ac0c981b104be06ec09481bd00620054092808f022a165408f80af0b1e04b2057c25f037605cc05787c7037a04a423581250062045400a808f0b2a047c28981b30a0603d466b81b10a1a1e342658ac72a721522096c21303163faa092ccd708d6064c12f8129037a02bc20182e908be210c564842911ca13cc0c58374822b00c400a808f05d225f42ca410382061394119410389ca007c0f98b8f011a040c81386a905b5040e9a780708117022ca3940ed85ae0af4392409588164852025c6ed02e1001e003846f00960b9c12e400788de191c025842f09d6055404a87b70bee55844a380070c2e27341388125020611bc32387b701da00c41819333022a16e416d4103885e11bc08188ac824b11bc68a400788de2a940aa8647009608b404a85610b8210bc3db8543128e55842fb84eb0062118c179944507260e2408a8125027e421418194df000e076c28e409588da118c31382710351012e138812d0eb21d7c076803108de0254025846f09d604b42cc8095062a1da43ac83170aca1b740be86450c2e27341f4415582aa11bc0fc415b8e1627bc2e74155881209720a3c38d16cd04ee29b874e822f135c11982fc821304243788f55031e41d2084c00d031e3d5a062c87f018903d618e826501ea015413b94a5119206ec92081730b0a2aea07ac27104ca1f1c2ba846b063a0c7c02a801f008e18d45518a950702148c0ed84f708a5033e05181af093e103a024c0490726012428780cf02b604242988af304b606c42358c17022e2fc40b8821108be03d208bc4e1253104261c6804881eb070c60340cf88da0672024c55b0a6629545bb851916ea012436182290455012628c8b7514aa2ddc28792ef02e22cb402484d516e60e3c5278b6c80934bbc59687bb04c6335c0248b6d069a00b2024c6d9062e08aa015caa3152a0124034802a819b2ed42879559071e2d9c5da8bbb284a234c40a88d110ca235445d827115c6091c4dd89bf019a2ce412f80cf028e0e045d487270daa0dc4a1f941905e205c424d931f19622e9c1e48bb0819f091c287813a819b2d9c5dd942511a62054123850f029e04ea064ca7706b5031e01881a703360a32054c1b117d5029e0ae8255041e1ff43a0822f033d01be0aa8ee9096a3d4200ec38d070e04a412a80310dea4ccc1778663003a1a4409f401d825200c4177801d002a045c9998255019201bc1c9838701520334154811b00f21bd40d883250d3e029c01880150e8e1b1430840a7818e170c0538c4c818f0bbc99986630d22164a054c1290dea4d3c14c81890b02178c19287b9058901be00e8255019200c400a831302520aa402a9241063e161403740578062005412a80c9003a0e340848057002e0bba053d18b02d22f4c8858113247614ac5074057814e00c400a801d04aa56ec0648057021203d411a8393071a1bd417781ff000627bc14c40a780ae00c400a801d04aa032408480d504aa1bd428883a1015205e4192865907d1015e018801504aa032400e81090dea06f402b80c7053238642c0862a80af00c400a801d04aa03240848773014e4e4c1c681fe803b095406486f50062004404789c9272606f4ad38361003a) (ReplayFast.packedGroup 6 0x479181410c4e036418f8efd00c22a3c0cb40619e4603fc06c80611e5a022409f8001086a12641168f2723be3ca2030c49f092200040168f2901961a9c03081fb0a2203a209fd4d71e4503fe7918f310c7a128c24e80011e5a03fc01640d9804e3c8c0ac8efd003e036406582091e5a10fc15040d9800204fc06c8499093e004c7948f2d212a34c429e818a82b30c74000831f0283128c798413f85223cc206cc001005a128c24c849f1e623ca4796806103ed00ee06c8ee11e4600ec2d5862706f6128c24c849f005a3cc47948f2d0d4e0f5c43e926f24e204fc25684b91e4a1f3c5478f10827f121c2be84e904ea3c9a06ccee11e4616ac313837b1e2604fc79880d90576221c41a831f1a4a3bf209fcee11e260aec791862706f60504000831d027d05062518f22822330d461c811313fa4f34612408b82ee022c0db40e9828215640ac40dda21a474a05ccf431dce10f47a6409981da1ea405140578a5e4cfc4698907102a234443288dd0f4e0e6ca368371038a4da4393886b01721d2c34b816700ae026407440b38f6e1b0c376811f06260a34227804f197243d428786db068a1c54059810126661574208846b251a056c518907c8133038404c40d383ea103a03ec38f02020de41c784e50726136c300819507fe034c0ca80a9071e0e4c10f86c30f6e1e343ad87310a9a251c03e8a5106260372069c60109ca136c0a986c30ed6143c06981ab167e2dbc1408c59029e4c52069c50f08c2139426d8111145e067c0698b7103222dda069c1452936205446985631846296c40b40ad817a1ec40694065815a01920cec68d2269025604a8f56824b061c0924061844a018201ac243006905ee33b802680731ef401c40c988d60ba2015c34506ae0d941c98387036205c44828a11019205ec0ce8727067a1adc01541f5835e128c07641e18d22078206ecd9b01ba119c5158497046d075e123824303e504c609888a0834f42bc8e3941b234506063c18fc082a71a34323838f04e104d64e88fac81e30cec37640e3848a2dbc61b80bd034d034e496821b24e500563348014813f0d5c0494057873e038c0694041840201040a9404f9a6207d41068207009e027c28b8056813f013c04f86910ede198c11683d31a620834103813507fe272418b85ff1159013e04f868f00061a440ff876f049e0f4c1d98d3106d20c140c0823501e20b4c07c82ab009e075ca884181813e1dbc33183b30bba0cc419a818083ff11ac04f418183fe06040e9403186e6484200ac01509650026018800881af00c406b419f8062067a068c03101a1013e018804e824b00c4092428f8062155a081c031020500f600a803c848b00c4122428d802a27820dfc015037d08e600a8238851700c45c742138062084a13dc03104f5056600a8158850700c4575428180621c620ffc03103fd09de01885d6828b00c40a24271806236ea05ac0150169099e01884c284c700c4146425d80620cfa12dc0310a1505a6018816884a700c4260411180620442127c0310cf509360188a08849700c4551422f806227ea0eac01503a908b60188d78845700542ca4229806218d2111c0311ce9087e0188266842300c4571420f80622b520fcc03115d107ce0188afc83db00c457b41e580622c220edc031161507460188b0c839300c457341c780622c120d4c0311631069e0188b1a834300c4576418f80622b320c4c03115e505e60188ade82df00c456b414b80622b8209cc0311651048e0188b2a823300c4238411380622be200ac0310029040601882ee81db0b5c07682e481af2fe41578aea815311bc1c980d6812705dc00e881a80533bec5dd8029147901d6345829a80cf01d42f2829e80b3011408c8067068634a201bc10111a100ae0f280a8803b00ac01b838d08d6007402c815d04aa312461587af08de2bf403c840b08c21bd461f8bd306fd01662358c4918561ebc237807914da11840d4401d805600dc1c6846f003a01641a080ce80b311bc0158037003a19bc1c6828302ba09547488139124d00762058461003a00ac01b838d00f200b41c9821f03e250b2015c0cf071a11bc0158059225a00dc00a890b09ba024a067c40b0059024e0ae808d031d016602c840b0039016601b846b09ce00b41c98037071a11ac230816f08de051403c8a8b022615a429288d311ba48ec48388792452069c9b18b16806f00ac1c686e90c021184001840b07f2100c3dc913b0dda1b7c23f801d01260164190803680b31a343378ecf00b228b44aa8de102f242b200ec15d0039024e51e802c80570e34237801500d24ccc169802b01260684047848c812700ac237801500d20e34049801c8057102c0e3846f002a00ac0a58123151e01a41c680930d1a062401680cf1df506260e38393071a143c237846b00f200b477d8a0915160624ab841c780d218043de8070834f2c5463c81a718e1070e8108f67057641d20d4cc2b15fa0dfc61f40c7840e031c68741a7822650b20cfcae925ea2bb20cdc72711c1064e0ae9140832301240609318831f04a41544189822648ea0bcc5a7050104ae1b284e50c9610042728cc681370af404d412183a242b208ec5fb07f900c608e803081b3375446d8ee0818718c45ed403188de03f4061817908da00c4237846304e204843a68bb517f203643f28189052a04aa0c4c30d0e52)))) (q (q (ReplayFast.packedGroup 6 0x131c3ed800f07ea11ac00c86e909ce0f7c48583230dca03640ef4019800e131c001868d0fb611ac0b886c30a960e3400b846b0006001c34684c70fb6002400781710d861504342829b0e721a4437d871b004e17a44888a4b063e034200bc68d000e005c20083ff0061005e001868d0d1e05ca008c0030d1a02e2007c00305b100262058403000e000c3468a3105a20b7c205800700061a340048011019e003c06a82f7175a0e041568ecf008e11fc14b83070169003e00482df071e005c0738a8f001d005e047825f00120e3c2058403003a11ac0038003045606ec18e838116de000c346866f009e56ec37180988023002400882df0f8a1034205871d00720e3c007c40b081a100c00e846b0cde14042a5851480130e3c201801d08d6001c001868d1149001e2308007001e000c235801700120ecc00c80210a1e14b45b39285036a029a00cc365068a07cc61f8c491856039400c818280430d941a29487185207b461780e50f5a49cc00cc02b042900260038009001e11ac1a28904801311ac003800f08260e3c1b1835505be00245da8baf174a07c432d4017868a0ecc54b4007898e003c5d68007002e007c272800f004e0a1c235841300922ed41088baf02e2039416587ad24e62e9410982df0126241200bc00f08d6005c00e840b0006012406682131fcd005e0078bac800f1a3c007800708d600745b381d70112001c235800f003a2d9c0eb80790d1e104c00b82df0041005e235840b003a2d9c03c80b301fe11443ff88751b2a00a400c4007801e2eb400b800f08d6000c003805d00320e341bb4017801e017c5d680170d1e009c23582870826007c77d83f5071e0e3416f83a716ce14dc2a580030d1a19bc3a9817d042603a202fc00f002e1a3c01386e9003e019c02e805f175901760078027054a11ac00f807d0f7a171c02e854a80bf000c017868d0cde1d4c2bb804911e2069c28d817c8073178c9c7402184222ebc0318ba480370124054825b017e025a00cc003175a033400340178626005c2048184802f015400b8027054a286c010801f0072003c001846b0032518402f801b071a142418f819304723bec110401b80aa000c346866f16ce013c3a980070426006a02fc731063e067200cc055002e009c1528021003e00e4348846b001e171c02e854b0ece0c7400c405d804e08ec1c6803f120a024c3fd8a3c807f057412a817a80731a441514021802600840b292408033000c10981ca802f286c02a831f008e49042c1842d0816006406a803d010a010a007c45b00ca017401f868f2666003c00e840b08c2040c74b86ed01aa0e541858086801f019422d868d0006003c34786f7007e1ba402e84130cde007c077857711d623bc93787ef07ea247402f8da107fe00bc2078941010201240c880c1014608c400b400f807e0174007801188161e62007c055007e017400f8027054a027c00780110032529401c400f856a017401f801f00aa009c152809f001e0c7c01c409f8bb6492c2dd8011037d00fe02e803f003e102402e803f08b601940588055063e0c7400181330d1a02dc0858111013e030400d409f849a027c0b44111aae2027c885410b80061a340e187850c06128c06dd12f0576486a05bc31f063a0154001868d04ce006c3c240b1803e000c099868d0d1e1bdc0b8846b0de2284406880ed00920e4c0af80a2807f116c001868d08163b3c22d800300ba019400e826708061184205831f143600fc398819d09e6212202ec45b00061a34189808b016e116c34680030626019417684610d1e03bc99982c30dee1a4433783170e864a5c02e80b106ae089c198860d066613f40ba8ece8163116c34680030626019499982c30d1e1bdc33780ef062e1d0c94b805d05a602dc23086910d0a0da401580db0a2e17f427d80b121ea0b3a06dc68d00063b3a05bc45b0d1a000c18980650d1e03bc99982c30dee19bc3748315062e0d640d780ed0e864a5c02e8e19123a174434c84a30936103c0a883ff073a461a032c2df0ede1a3c1c7845b000604cc2358065016e007c068c68d000603bc37b866f07fe0fd4017840f1f2624744a0810b009206bc10580a2816f116c346800300ca022e2058ece80cb11ac16f838f00aa0e34230808b08fe0c7c032840b0b0610b413080d50a0e152c021408b85be01543e2846b0d1e007c0138293076e0c7418f830703d2022c32a40a983f2521c0d0409180061a34048404f94020442001c003009e007406d4003809e000a00bc56b17d5000e00180db071a007c1ff802708d6118434880db26660b4c00b8273015204fc70e85d506721772054c145015202dc1268a8b040615a406888dd17ce0ec46034017845a093c230801f07fe009c342869101b6005c05482990b0e160420c813f121605742c9816a827f007c2358461016e04fc5f28e91191e06a40e68c84827f0ffc34686c70509024e77d80932315044e346866f1f8e3edc1a98fce820b3d9413e906c8113022459f40ff83e609ac08940b3985207b46158be501ca50cc0828c310f5a02cc61740e98b4e3ba47e586d71b59036627a81e08113118400e8b6f08d601e40898c3518664a4c3ff840b11ae3c0ca128c371d2e30e2030c0cf007700ec79183ff005900ee01d81531e5d00ee01d831d00c200ec10380cb003d01867708cc11df900ee1e880010076) (ReplayFast.packedGroup 6 0x13a005c00700aa138c00280150016012c02c8051009a004c37b86f100be0fec00c405f87fe015602f8055003d0146028805f951e054c025800b01150146025800b00aa2a3c0a9800700a207ac170800480ab002c0258345023e0044166805880a32a3c0a9800b00960c84076400b809a3b54003800f04ca1f1c18e801500be004416982d500aa2a3c026804b00260c7c019806707f60144097838d0016038c0328ff880a30154003804b001e005402f831f063a2a3c0288033000e003c00a8a8f009604cc37881708017002c37880518386128c028400b810203ec034806d001626640bf8996801716a415d8109012a47440058d7480db446424c817f224101a606d8ff680cf020400f4007800e0fe40198420800f004c003835d0021014630181808027003c033801300d20144163840b06420c7c00783b302a6004416a83b9076e0b84002823f036e4bac1e3861d0b021d5c2c94069801e004c0a9831f0766007c09b808280a3003c009807f051601441d9801f00d201c2028c051001e005400986c300220b540a982c700ea019c051838d0a01019e1c68d3080a30c7c009c06700220b4c16a800f00aa00e400992410b02160c1db831d07720e3c1c08051115a334411e807b0672085a028c13d094a147c11e833900f5004e033800f077202041d9801f00220b5400980390546014402a80770102007c028801305460e3c39f40678096003c163806702a60ee407680590dee1bc41a2838d071e05c4447932f02a61bdc70c92dd123a03bc2e88213008e1a647bf4067858e054c02c834503190166124800e809700e46984043818e0e340658059003d001659f8005000500963d285370276240c4919376800b00143168631009a2d5a002c0051686013476a818f007208546988043166e14cc0124043809a3b540c78039042a34c42988025a8723fc2002c18f000a0304128802516ae17d43bb82fa800b00442af8007009618c400283e706ba104c0c780430a4a4cfa021c8d3113e1494224400580960014021802516c5010e0c7852b26b100160c78005116e2344a294005831e012c292863127da09443d8933f018648ec939921d11a6087406f80e1000a1dec328864f1096227c036844b089216940218413014a12da025c18f04a225bc0128b5702c218b417c84a711aa234c5a588bb113e112c2248413009611341ae83dd07ce2d4c093811d0bea087406f80e10b5e1dec328864f096e043c00280428097063c128802516ae0be446b88ff0c5a1ec44898b50804b019c012862d0c622d5ca948288804b157c0c78d31042a001c0a98025010e2d9c5a5852d079609ec07c88d3113e112c22483d10826012a043c18f21ae157c0038525031e00945978967089a09443d8933f018648ec90e927311aa234c3bd86510c9e087406f80e1000a22ec44f844b08921694209804306ba0f741f384b71665021636894ba80af015c0a4931280af4cfc469881504a2015c0a6931c80870f140218425153a226423e882680db09a413682c0808711ec23c9302802b00541d984e1286a1b1c0a98117009a007c05784c7081a010c125869f008e0dd200ac4e1076603241908015127e03c2027c04d1bcd006664a80190f4a0e041c68c6316de01940f3404d871e003a025c04f1461010e040840b0086100c0904043819e102c0a9804b009a100c55986f1238a3304150804308a6268421a806d23e1012e205804a81030c7c0408d850626102c01c8d31042604d2040c40b06263614025406ba1ce45dc050917e8017221c03580bd001501f634a809c8007000c07e406780060a3a032c0030189018e0018bb680bf000c16e405d80060ef2027c00304ed011e001818a807f000c07b4039800608a2019c003044500c60018e28805f000c3f2402d80060792015c003170900a60018178804f000c09c40218006048a00ec0031745006e0018ba08033000c649401780063192008c00305d1003e001810080130af413485d10b42105c2a286291055001e08c800380120c4c00b8003001e1a34003801114620fd420582a70d1e05cc3378e07005e3afc2a2882f01224a6c0dc80dd0225005e004831300120ecc003868d0006004400780091462102c153868f02e619bc7c9933305864a5c34d87db0ad60d1405480c1062a0c5c4c382b101a6128c1668f8680230ffc00c818700120ecc189800f0d1e0d1400380030d1a00c400b82690b4e100c0088357062e0c146d683b5150e00ac415801d08d6006a00ec0030d1a3fac7ea8fa11f920f1430486971c32237c2e98f8a803300241d983130032003c347800700061a341b481c1062a0c5c182832707fe00c400b8011020a2a1c6d6882b10ae37a47d080bb22bd006600e83ff003a002438686e9001e102c189868d0d1e16a4001800702e619bc703802f00310076007868f0d1a001c0188009000628c418980170b4e1ba43378403002200cc00cc57710a623c200bc0030d1a068a007c46b001e00241a28a82801f0ecc004c00f071e1184235800905be0e34280821301ad003e1688009800e000c34680091f520ffc0168009800e002400b84c7001e009c2f4846b08c2000c346869100320ac4378817109ca29ec0f486df05be28f452d83470322094a00cc0070012131c00780030d1a1f6c013846b0032139412b803f02bd006600180070d1a)) (q (ReplayFast.packedGroup 5 0x6f4001401d9342330442f4015880600540018199034a057413181ad008a0234008803102a600f4484838f0a0e07542a48cd70fb6140402382a12391005600a800306c2017200ac4030816000c01881290366054c13c825f071e143408d8047022a0dd2009c325091601da001c01d0006004c01c8b76800700542938013001e000c1c6820e80070054009800f028e4d640014015809a004c01c8b7c802700740268013031200545dd4013803a004c0d0800305d60842009c01d001e00140018015176a26ec4df8013296d007600e800f009a0e3400b81530d8e011c1098fea803b003c00b8cd6802b003c00e80030042013400a8c12804301e405e804d03ba000c280810e803b001c0e7401b9f6a466c8bc8637214d00660018211176a08145dd401789c2001c2b58017009a054c5d68047177605c40249252802f0c842b584e3000e003c002804d02a60e345d68b670a66053c0239070802707143d2852f00ad002e0ab91d9093246a2003c00f07020e3c003838d0016139401f8013003200740108017017a04b200cc00700161394009803f0032062405e81310436440200cc38d16f9004e1c6801300325054293816f02961c9c35b8382803318bc12393ab04de292435b81da8027004ca1288d3120e008c013819b0059004e015801b03fa00a2005c007071a0974008800b0026519429388d3120e000c31781d927b6071c9d58b82802700640098b7c8033007401080170a5202f43f940138f6214a49829371000a234c0e8814f11e5001e00980070032005400140198026001c65940158c5e06840128bf8800f005400c8007000618bc01788cd103a058a017c7a303ce0e040e440078032090402680071812053c0b6804d031202f4008838100162f8c603839b038a078c07280f28033138c0024015802a05c2009c013002a001c1c6817116e60e340268b7d00221b443d186b7000618bc1c08b6b00160e6c3938b710e92194c0394013871a2dda003c38d09aa004c5bb8003071a004c107838d09b6135400984dd000a00641f3844d02a6001ca298e3b11ae1ffc5b78d31081203043188fcf1f1a3fd48a8810680330494008800316e2507446888a3058612b40038171041e337c752832f1d522da2009c4dd000a136c009801902e2053c2948003015a08bc10c4019800e3aa2009c4d509ba136c0a7801300320e340a9800700220b0c1d980010086537c1dc83b7063a0e3c1c08321141a02ac96482b303a6014c7d48155097e16a4017806a80330ecc030401389aa137426d8007068a44b4326400b800e159c964863e800f054c547800f000e015400a804b00a2004c005840507f6) (q (ReplayFast.packedGroup 4 0x2040318211177605c412880010d662eb4023804902390026007825f204e1f040f7812b099600540094005801e0e3c1088bb5003a006c031825128a623544878005001e018c3d88bbb02e2137400c8bb10d6e149c04286eb023a19c400494b6803b006c27280048037061c0014015862a331a000c0010845004635480108027000484b400d80020a7466b845f1086143c7038b6f006a0a0a005d0cd000300041908033002a000c0de800f002e0e041c7838d0015000613c803300020c9400a800302ba003c00f8381071e005c005c007008e2ab2004c0370ad100060008015060a11d2000c3090616012c182815300120074204800729ae09e400683f500160004251801a801b261c25182b080170054a6b801304f201042d9827f10661fbc1af800d07de128c005832d23c100361af800d0e12125c12c9051065a414a009c06f054e0cb4779400982a60054010840904f203ac00a804124d620cc3f78023004e0fd400480130049002613c80eb24d620b492a88330fde20ac937917722f23e9c8b59175087a0f0c004807d0b99009e0038bac80271354009402584f200540208025004e003482582592081009e13c83ef001646948d391a90942050c35886f1034e475404d919c804b3d7c1f78fb68047005401d8f411e7a09641fa8f328043) (ReplayFast.packedGroup 2 0x3c1d9800f00020e340018153000e03d400f805b00f2100c0068ece8007000402680171776003c07a815300c6043400540018002003c003801f071e02040038153008e002a000c00104661024000c00f071e001400f8081176a000c0088009003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33543 : (runProg 6 (evenMask 217) (s33543,get4 s33543 0) p33543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z7044,(R u1 Z3 1)⟩,⟨(R u94 Z711 94),(R (R Z4279 u86 86) u102 102),(R Z7836 u44 44),(R u94 Z711 94)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5288 u20 20) u84 84),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2690 100),Z6436,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3635,Z7186,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4604 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2099,(R Z5790 u102 102),Z2099,Z2099⟩,⟨(R u88 Z2889 88),Z6615,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z364,Z3830,(R Z7418 u44 44),Z364⟩,⟨(R u90 Z1265 90),(R Z4798 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2340,Z6035,Z2340,Z2340⟩,⟨Z3106,Z6755,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),Z4098,(R Z7662 u44 44),(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5084 u86 86),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2525 113),Z6198,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z6916,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,Z7079,(R u65 Z28 65)⟩,⟨(R u15 Z741 15),Z4340,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1894,(R Z5341 u86 86),Z1894,Z1894⟩,⟨(R u113 Z2744 113),Z6480,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3675,(R Z7233 u44 44),(R u1 Z213 1)⟩,⟨Z1038,Z4648,Z1038,Z1038⟩,⟨(R u42 Z2155 42),Z5833,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u49 Z2932 49),Z6668,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3876,Z7478,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4890,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2357,Z6087,Z2357,Z2357⟩,⟨Z3124,Z6817,Z3124,Z3124⟩⟩,⟨⟨Z600,Z4148,(R Z7736 u44 44),Z600⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5190,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6226,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,(R Z6966 u44 44),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,Z7128,(R u1 Z45 1)⟩,⟨(R u15 Z759 15),Z4468,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1942,(R Z5395 u86 86),Z1942,Z1942⟩,⟨(R Z2800 u102 102),Z6555,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z263,Z3724,(R Z7278 u44 44),Z263⟩,⟨(R Z1099 u24 24),Z4720,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2225,Z5951,Z2225,Z2225⟩,⟨Z3002,Z6695,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z3992,Z7593,(R u65 Z450 65)⟩,⟨Z1392,(R (R Z4929 u20 20) u84 84),Z1392,Z1392⟩,⟨(R (R Z2395 u102 102) u106 106),Z6119,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3177,Z6847,Z3177,Z3177⟩⟩,⟨⟨Z617,(R (R (R Z4192 u20 20) u84 84) u86 86),(R Z7760 u44 44),Z617⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5214 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2574 113),Z6270,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3297 127),Z6998,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3585,(R Z7158 u44 44),(R u1 Z101 1)⟩,⟨(R u79 Z791 79),(R Z4520 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5661,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2840 127),(R Z6582 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3767,Z7322,(R u15 Z305 15)⟩,⟨(R u88 Z1218 88),Z4766,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u100 Z2285 100),Z6006,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3057 127),Z6719,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4040,(R Z7626 u44 44),(R u90 Z502 90)⟩,⟨(R u90 Z1432 90),Z5032,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6160,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u94 Z3219 94),Z6893,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z689,(R (R Z4236 u20 20) u84 84),Z7793,Z689⟩,⟨(R Z1787 u36 36),(R (R Z5256 u20 20) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),Z6316,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3333,Z7023,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3420,Z7049,(R u1 Z8 1)⟩,⟨Z715,(R Z4296 u86 86),Z7842,Z715⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5302 u20 20) u84 84),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2706 49),Z6445,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z172,Z3642,Z7196,Z172⟩,⟨(R Z938 u20 20),(R Z4612 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2131 u106 106),(R Z5807 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u88 Z2898 88),Z6623,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3849,Z7430,(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4846,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2344,Z6055,Z2344,Z2344⟩,⟨Z3110,Z6760,Z3110,Z3110⟩⟩,⟨⟨Z567,Z4110,Z7674,Z567⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5144,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2529 113),Z6203,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),Z6923,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z7101,(R u65 Z32 65)⟩,⟨(R u79 Z745 79),Z4360,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1918 u102 102),(R Z5365 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2756,Z6534,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),Z3684,Z7249,(R u65 Z227 65)⟩,⟨Z1064,Z4688,Z1064,Z1064⟩,⟨(R (R u42 Z2159 42) u44 44),Z5859,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u113 Z2952 113),(R Z6676 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,Z7484,(R u1 Z411 1)⟩,⟨Z1343,Z4901,Z1343,Z1343⟩,⟨(R u42 Z2361 42),Z6092,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3137 63),Z6823,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z604,Z4168,Z7740,Z604⟩,⟨Z1606,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6231,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),Z6974,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,Z7133,(R u65 Z65 65)⟩,⟨(R u15 Z763 15),(R Z4480 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1948 u40 40),(R Z5413 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6560,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z270,Z3738,(R Z7283 u44 44),Z270⟩,⟨(R Z1153 u24 24),Z4732,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2235,Z5963,Z2235,Z2235⟩,⟨(R Z3012 u106 106),Z6700,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z460,Z4006,Z7597,Z460⟩,⟨Z1401,(R (R Z4936 u20 20) u84 84),Z1401,Z1401⟩,⟨(R (R Z2399 u102 102) u106 106),Z6131,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3199 u30 30),Z6873,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4204 u20 20) u84 84),Z7764,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5235 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2593,Z6278,Z2593,Z2593⟩,⟨Z3316,(R Z7004 u44 44),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R Z7163 u44 44),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4534,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2066 104),(R Z5721 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2850 127),Z6587,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z7356,(R u79 Z328 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4773 u20 20) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2295,(R Z6012 u44 44),Z2295,Z2295⟩,⟨Z3071,Z6727,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z517 15),Z4052,Z7632,(R u15 Z517 15)⟩,⟨(R Z1445 u84 84),(R (R Z5060 u20 20) u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6165,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u94 Z3223 94),Z6899,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4244 u20 20) u84 84),Z7807,(R Z695 u30 30)⟩,⟨(R u100 Z1799 100),(R (R Z5262 u20 20) u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2647,Z6344,Z2647,Z2647⟩,⟨Z3352,(R Z7028 u44 44),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z7056,(R u65 Z20 65)⟩,⟨(R u15 Z726 15),(R Z4304 u86 86),(R Z7846 u44 44),(R u15 Z726 15)⟩,⟨(R u100 Z1868 100),(R (R Z5308 u20 20) u84 84),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2719 49),Z6455,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3651,Z7200,(R u100 Z185 100)⟩,⟨Z961,(R Z4620 u102 102),Z961,Z961⟩,⟨(R u42 Z2141 42),(R Z5813 u102 102),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6628,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3861,(R Z7448 u44 44),(R u88 Z382 88)⟩,⟨(R u90 Z1324 90),Z4854,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u42 Z2349 42),Z6066,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3115,Z6767,Z3115,Z3115⟩⟩,⟨⟨Z582,(R (R Z4124 u20 20) u84 84),(R Z7680 u44 44),Z582⟩,⟨(R u94 Z1542 94),(R Z5161 u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2533 113),(R Z6214 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z6934,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,Z7109,(R u1 Z37 1)⟩,⟨(R u79 Z749 79),Z4428,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R Z5372 u86 86),Z1923,Z1923⟩,⟨Z2769,Z6539,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z238 65),Z3704,Z7254,(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),Z4698,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2211 u44 44),Z5868,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2958 113),(R Z6683 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3922,Z7488,(R u1 Z426 1)⟩,⟨Z1375,Z4910,Z1375,Z1375⟩,⟨(R u42 Z2365 42),Z6098,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3153 127),Z6828,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z608,Z4178,Z7745,Z608⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5202 u20 20) u84 84) u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2550 49),Z6246,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3272 63),Z6979,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,Z7139,(R u65 Z69 65)⟩,⟨(R u15 Z767 15),Z4498,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1990,Z5462,Z1990,Z1990⟩,⟨(R u63 Z2811 63),Z6566,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3758,Z7288,(R Z294 u86 86)⟩,⟨(R u88 Z1159 88),Z4740,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2240,Z5978,Z2240,Z2240⟩,⟨(R u63 Z3024 63),Z6707,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u42 Z474 42),Z4018,(R Z7607 u44 44),(R u42 Z474 42)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4944 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6139,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3203 u30 30),Z6879,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4212 u20 20) u84 84),Z7768,(R u79 Z648 79)⟩,⟨Z1712,(R (R Z5243 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6288,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3321,Z7008,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7168,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4544,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5730,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2860,Z6595,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3800,(R Z7365 u44 44),(R u79 Z340 79)⟩,⟨Z1235,(R (R Z4782 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2319,Z6018,Z2319,Z2319⟩,⟨Z3086,Z6736,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),(R Z4058 u86 86),(R Z7647 u44 44),(R u15 Z531 15)⟩,⟨(R Z1470 u30 30),(R (R Z5065 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2497 104),Z6170,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3235 63),Z6907,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4256 u86 86),(R Z7811 u44 44),(R u94 Z703 94)⟩,⟨(R u100 Z1847 100),(R (R Z5267 u20 20) u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6409,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3359,Z7032,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z7067,(R u65 Z24 65)⟩,⟨(R u15 Z731 15),Z4320,Z7851,(R u15 Z731 15)⟩,⟨Z1879,(R (R Z5312 u20 20) u84 84),Z1879,Z1879⟩,⟨(R u113 Z2733 113),(R Z6474 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3668,(R Z7222 u44 44),(R u1 Z200 1)⟩,⟨(R Z967 u84 84),Z4636,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2145 42),Z5824,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2926 49),Z6663,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3868,Z7452,(R u88 Z391 88)⟩,⟨(R u90 Z1328 90),(R Z4872 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u42 Z2353 42),Z6072,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3120,Z6808,Z3120,Z3120⟩⟩,⟨⟨Z593,Z4140,Z7685,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6219,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),Z6942,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7114,(R u1 Z41 1)⟩,⟨(R u79 Z753 79),Z4448,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1932,(R (R Z5389 u86 86) u102 102),Z1932,Z1932⟩,⟨Z2776,Z6548,Z2776,Z2776⟩⟩,⟨⟨Z249,Z3718,Z7264,Z249⟩,⟨Z1083,Z4708,Z1083,Z1083⟩,⟨Z2217,Z5882,Z2217,Z2217⟩,⟨(R Z2987 u26 26),(R Z6688 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3982 u20 20) u84 84),Z7588,(R u65 Z441 65)⟩,⟨Z1387,(R (R (R Z4921 u20 20) u84 84) u86 86),Z1387,Z1387⟩,⟨Z2377,Z6104,Z2377,Z2377⟩,⟨(R u127 Z3164 127),(R Z6843 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z613,Z4188,Z7755,Z613⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2570 113),Z6258,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3292 127),Z6993,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3559,(R Z7147 u44 44),Z88⟩,⟨(R u79 Z787 79),Z4508,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2007 104),(R Z5619 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2824 63),Z6571,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3762,Z7292,(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,Z4757,Z1168,Z1168⟩,⟨Z2275,Z5994,Z2275,Z2275⟩,⟨(R u127 Z3045 127),Z6712,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4032,Z7622,(R u90 Z491 90)⟩,⟨(R u90 Z1424 90),Z5008,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6152 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3212 94),Z6884,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4222 u20 20) u84 84),Z7786,(R u79 Z660 79)⟩,⟨(R u100 Z1754 100),(R (R Z5247 u20 20) u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2622 113),Z6310,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,Z7013,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7172,Z141⟩,⟨Z864,(R Z4592 u102 102),Z864,Z864⟩,⟨(R u42 Z2089 42),Z5748,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6600,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,(R Z7389 u44 44),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),(R (R Z4790 u86 86) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,Z6027,Z2329,Z2329⟩,⟨Z3099,Z6747,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z545 79),Z4080,Z7651,(R u79 Z545 79)⟩,⟨(R u94 Z1481 94),(R (R Z5070 u20 20) u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2510 49),Z6182,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),(R Z6912 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4271 u86 86),Z7815,(R u94 Z707 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z5281 u20 20) u84 84) u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2679 100),Z6414,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3380,Z7036,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,Z7045,(R u1 Z4 1)⟩,⟨Z712,(R (R Z4280 u86 86) u102 102),Z7838,Z712⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5289 u20 20) u84 84),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2695 u84 84),Z6438,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3637,Z7190,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z889 u26 26),(R Z4606 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2102,(R Z5791 u102 102),Z2102,Z2102⟩,⟨(R u88 Z2892 88),Z6616,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3831,Z7422,(R Z374 u24 24)⟩,⟨Z1287,Z4827,Z1287,Z1287⟩,⟨Z2341,Z6036,Z2341,Z2341⟩,⟨Z3107,Z6756,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z557 79),Z4100,Z7663,(R u79 Z557 79)⟩,⟨(R u94 Z1529 94),Z5130,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2526 113),Z6199,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),Z6917,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,Z7080,(R u65 Z29 65)⟩,⟨(R u79 Z742 79),Z4348,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,(R Z5352 u86 86),Z1896,Z1896⟩,⟨(R u113 Z2745 113),Z6483,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,Z7234,(R u65 Z221 65)⟩,⟨Z1046,Z4676,Z1046,Z1046⟩,⟨(R u42 Z2156 42),Z5834,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2940 113),Z6671,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3878,(R Z7480 u44 44),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1334 90),Z4894,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2358,Z6088,Z2358,Z2358⟩,⟨(R u63 Z3125 63),Z6819,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z601,(R Z4154 u102 102),Z7737,Z601⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5191,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6227,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),Z6969,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,Z7129,(R u65 Z62 65)⟩,⟨(R u15 Z760 15),Z4470,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1943,(R Z5396 u86 86),Z1943,Z1943⟩,⟨(R Z2801 u86 86),Z6556,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z267,Z3733,Z7279,Z267⟩,⟨Z1129,Z4724,Z1129,Z1129⟩,⟨Z2229,Z5955,Z2229,Z2229⟩,⟨(R u90 Z3004 90),Z6696,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4000,Z7594,(R u65 Z452 65)⟩,⟨Z1393,(R (R Z4933 u20 20) u84 84),Z1393,Z1393⟩,⟨(R (R Z2396 u102 102) u106 106),Z6120,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3182,(R Z6858 u44 44),Z3182,Z3182⟩⟩,⟨⟨Z618,(R (R Z4194 u20 20) u84 84),(R Z7761 u44 44),Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5218 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6272,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3298 127),Z6999,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3587,Z7159,(R u1 Z104 1)⟩,⟨(R u79 Z793 79),Z4522,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5678 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z2841 127),(R Z6583 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,Z7331,(R u15 Z308 15)⟩,⟨(R u88 Z1228 88),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u100 Z2286 100),Z6007,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3062 127),Z6721,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4044,Z7627,(R Z507 u106 106)⟩,⟨(R u90 Z1433 90),Z5046,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6162,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3220,Z6895,Z3220,Z3220⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4238 u20 20) u84 84),(R Z7803 u44 44),(R Z692 u30 30)⟩,⟨(R Z1788 u36 36),(R (R Z5257 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),Z6328,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3335,Z7025,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3432,Z7050,(R u1 Z9 1)⟩,⟨(R u94 Z716 94),(R Z4298 u86 86),(R Z7843 u44 44),(R u94 Z716 94)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5303 u20 20) u84 84),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2707 49),Z6446,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3644,(R Z7197 u44 44),(R u100 Z174 100)⟩,⟨(R Z940 u20 20),(R Z4614 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2133 u106 106),(R Z5810 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2900 88),Z6624,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3854,Z7432,(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4847,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨Z3111,Z6761,Z3111,Z3111⟩⟩,⟨⟨Z568,Z4112,Z7677,Z568⟩,⟨(R u94 Z1536 94),Z5145,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2530 113),Z6210,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R Z6927 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R Z7102 u44 44),(R u65 Z34 65)⟩,⟨(R u79 Z746 79),Z4364,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),(R Z5369 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2757,Z6535,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z3686,Z7251,(R u65 Z232 65)⟩,⟨Z1065,Z4692,Z1065,Z1065⟩,⟨(R (R u42 Z2162 42) u44 44),Z5863,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u113 Z2953 113),(R Z6679 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,Z7485,(R u1 Z414 1)⟩,⟨Z1345,Z4902,Z1345,Z1345⟩,⟨Z2362,Z6093,Z2362,Z2362⟩,⟨(R u63 Z3140 63),(R Z6824 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z605,Z4170,Z7742,Z605⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5197 u20 20) u84 84) u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),Z6234,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z6976,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,Z7134,(R u65 Z66 65)⟩,⟨(R u15 Z764 15),Z4484,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1950 u40 40),(R Z5414 u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6562,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z272,Z3739,(R Z7284 u44 44),Z272⟩,⟨(R Z1154 u24 24),Z4733,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨Z3018,Z6702,Z3018,Z3018⟩⟩,⟨⟨(R u42 Z463 42),Z4008,(R Z7600 u44 44),(R u42 Z463 42)⟩,⟨Z1404,(R Z4937 u86 86),Z1404,Z1404⟩,⟨(R (R Z2400 u102 102) u106 106),Z6132,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R Z3200 u30 30),(R Z6875 u44 44),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4206 u20 20) u84 84),Z7765,(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5236 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6280,Z2594,Z2594⟩,⟨Z3317,Z7005,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R Z7164 u44 44),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4536,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5722 u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2852 127),Z6588,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R Z7357 u44 44),(R u79 Z331 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z4775 u20 20) u84 84) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2312,Z6014,Z2312,Z2312⟩,⟨Z3080,Z6729,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4054 u20 20) u84 84),Z7643,(R u15 Z518 15)⟩,⟨Z1447,(R (R Z5061 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u104 Z2491 104),Z6166,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3224,Z6900,Z3224,Z3224⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4248 u20 20) u84 84),(R Z7808 u44 44),(R Z696 u30 30)⟩,⟨Z1817,(R (R Z5264 u20 20) u84 84),Z1817,Z1817⟩,⟨Z2652,Z6346,Z2652,Z2652⟩,⟨Z3353,(R Z7029 u44 44),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7058,(R u65 Z21 65)⟩,⟨(R u15 Z727 15),(R Z4306 u86 86),(R Z7847 u44 44),(R u15 Z727 15)⟩,⟨Z1871,(R (R Z5309 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z6456,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3661,Z7201,(R Z188 u84 84)⟩,⟨(R Z964 u84 84),Z4628,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2142 42),(R Z5814 u102 102),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2912,(R Z6655 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u104 Z386 104),Z3863,Z7449,(R u104 Z386 104)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4855,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2350,Z6067,Z2350,Z2350⟩,⟨Z3116,Z6781,Z3116,Z3116⟩⟩,⟨⟨(R Z587 u44 44),(R Z4126 u86 86),(R Z7681 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5163 u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2534 113),(R Z6215 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),Z6936,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7110,(R u1 Z38 1)⟩,⟨(R u79 Z750 79),(R Z4434 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1929,(R (R Z5382 u86 86) u102 102),Z1929,Z1929⟩,⟨Z2773,Z6540,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),Z3708,Z7255,(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),Z4700,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2212 u44 44),Z5870,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2965,(R Z6684 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z3976,Z7568,(R u65 Z434 65)⟩,⟨Z1376,Z4915,Z1376,Z1376⟩,⟨(R u42 Z2366 42),Z6099,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3154 127),Z6839,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z609,Z4180,Z7746,Z609⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2551 49),Z6254,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3273 63),Z6980,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7141,(R u65 Z70 65)⟩,⟨(R u15 Z768 15),Z4500,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),(R Z5589 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),Z6567,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3759,Z7289,(R Z295 u102 102)⟩,⟨(R u88 Z1161 88),Z4747,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨(R u63 Z3025 63),Z6708,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4020,Z7609,(R Z480 u26 26)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4946 u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,Z6880,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4217 u20 20) u84 84) u102 102),Z7774,(R u79 Z656 79)⟩,⟨(R u42 Z1729 42),(R (R Z5244 u20 20) u84 84),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2598 49),Z6290,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3322,Z7010,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7169,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4550,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨Z2870,Z6596,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z341 79),Z3810,Z7368,(R u79 Z341 79)⟩,⟨Z1251,(R (R Z4783 u20 20) u84 84),Z1251,Z1251⟩,⟨Z2326,Z6019,Z2326,Z2326⟩,⟨(R Z3092 u44 44),Z6738,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4060 u86 86),Z7648,(R u79 Z539 79)⟩,⟨(R Z1471 u30 30),(R (R Z5067 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u104 Z2498 104),Z6172,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3236 63),Z6908,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z704,(R Z4266 u86 86),Z7812,Z704⟩,⟨(R u100 Z1848 100),(R (R (R Z5277 u20 20) u84 84) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6410,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3372,Z7033,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,Z7070,(R u65 Z25 65)⟩,⟨(R u15 Z732 15),Z4324,Z7852,(R u15 Z732 15)⟩,⟨Z1887,(R Z5316 u86 86),Z1887,Z1887⟩,⟨(R u113 Z2738 113),(R Z6475 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3670,Z7223,(R u1 Z201 1)⟩,⟨Z969,Z4638,Z969,Z969⟩,⟨(R u42 Z2146 42),Z5828,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u49 Z2927 49),Z6664,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3873,Z7459,(R u104 Z392 104)⟩,⟨(R u90 Z1329 90),(R Z4874 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u42 Z2354 42),Z6079,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3121,Z6812,Z3121,Z3121⟩⟩,⟨⟨Z594,Z4142,Z7687,Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5179,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6220,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),Z6943,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,Z7115,(R u1 Z42 1)⟩,⟨(R u79 Z754 79),Z4452,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1933,(R Z5391 u86 86),Z1933,Z1933⟩,⟨Z2778,(R Z6550 u44 44),Z2778,Z2778⟩⟩,⟨⟨Z251,Z3719,(R Z7267 u44 44),Z251⟩,⟨Z1086,Z4712,Z1086,Z1086⟩,⟨Z2218,Z5887,Z2218,Z2218⟩,⟨Z2992,Z6691,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3984 u20 20) u84 84),Z7589,(R u65 Z446 65)⟩,⟨Z1388,(R (R Z4924 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2378,Z6106,Z2378,Z2378⟩,⟨(R u127 Z3165 127),Z6844,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z614,(R (R (R Z4189 u20 20) u84 84) u86 86),Z7756,Z614⟩,⟨(R u88 Z1649 88),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2571 113),Z6260,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3293 127),Z6995,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,Z7148,(R u1 Z89 1)⟩,⟨(R u79 Z788 79),Z4510,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),Z5628,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2826 63),Z6572,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3763,Z7295,(R (R Z299 u86 86) u102 102)⟩,⟨Z1181,Z4760,Z1181,Z1181⟩,⟨(R u100 Z2276 100),Z5995,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3049 127),Z6713,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z496,Z4034,(R Z7623 u44 44),Z496⟩,⟨Z1426,Z5009,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6155,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3213 94),Z6886,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z669,(R (R Z4224 u20 20) u84 84),(R Z7788 u44 44),Z669⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5249 u20 20) u84 84) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2624 113),Z6311,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,Z7014,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z146,Z3620,Z7173,Z146⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4598 u102 102),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u42 Z2090 42),Z5749,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6607,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3827,(R Z7390 u44 44),Z349⟩,⟨(R Z1260 u26 26),(R Z4791 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2330,Z6031,Z2330,Z2330⟩,⟨Z3100,Z6749,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z550 79),(R Z4086 u102 102),(R Z7655 u44 44),(R u79 Z550 79)⟩,⟨(R u94 Z1482 94),(R (R Z5071 u20 20) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2514 49),Z6194,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z6913,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,(R Z4272 u86 86),Z7817,Z708⟩,⟨(R u100 Z1853 100),(R (R (R Z5282 u20 20) u84 84) u102 102),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2681 100),Z6416,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3392,Z7038,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,Z7047,(R u1 Z6 1)⟩,⟨(R u94 Z713 94),(R Z4284 u86 86),Z7839,(R u94 Z713 94)⟩,⟨(R u100 Z1858 100),(R (R Z5290 u20 20) u84 84),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2700,Z6442,Z2700,Z2700⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3639,Z7192,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4608 u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2109,(R Z5792 u102 102),Z2109,Z2109⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6619,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3832,Z7424,(R Z375 u40 40)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4841,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2342,Z6038,Z2342,Z2342⟩,⟨Z3108,Z6758,Z3108,Z3108⟩⟩,⟨⟨Z562,Z4104,Z7665,Z562⟩,⟨(R u94 Z1530 94),Z5135,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2527 113),Z6200,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z6920,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z7081,(R u65 Z30 65)⟩,⟨(R u79 Z743 79),Z4352,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,(R (R Z5354 u86 86) u102 102),Z1897,Z1897⟩,⟨Z2750,Z6487,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3682,Z7236,(R u65 Z225 65)⟩,⟨Z1048,Z4680,Z1048,Z1048⟩,⟨(R (R u42 Z2157 42) u44 44),Z5853,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u113 Z2943 113),Z6672,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3879,(R Z7481 u44 44),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1338 90),Z4899,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u42 Z2359 42),Z6090,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3127 63),Z6820,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z602,(R Z4156 u102 102),Z7738,Z602⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6228,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),Z6970,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,Z7131,(R u65 Z63 65)⟩,⟨(R u15 Z761 15),Z4472,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1944,(R Z5408 u86 86),Z1944,Z1944⟩,⟨(R (R Z2802 u86 86) u102 102),Z6558,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z268,Z3735,Z7281,Z268⟩,⟨Z1141,Z4726,Z1141,Z1141⟩,⟨Z2230,Z5959,Z2230,Z2230⟩,⟨(R u90 Z3006 90),Z6697,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z455,Z4002,Z7595,Z455⟩,⟨Z1394,(R (R Z4934 u20 20) u84 84),Z1394,Z1394⟩,⟨(R Z2397 u106 106),Z6121,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3194,Z6861,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4196 u20 20) u84 84),(R Z7762 u44 44),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5220 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2576 113),(R Z6274 u44 44),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3299 127),Z7000,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7160,(R u65 Z115 65)⟩,⟨(R u79 Z794 79),Z4524,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2064 104),Z5706,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2846 127),(R Z6584 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R Z7338 u44 44),(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z4771 u20 20) u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u100 Z2288 100),Z6008,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3063 127),Z6723,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4048,Z7629,Z512⟩,⟨(R u90 Z1436 90),Z5047,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2477 u44 44),Z6163,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3221 94),(R Z6896 u44 44),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z693,(R (R Z4240 u20 20) u84 84),Z7804,Z693⟩,⟨(R Z1789 u36 36),(R (R (R Z5259 u20 20) u84 84) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6331 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3341,Z7026,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7051,(R u1 Z18 1)⟩,⟨(R u94 Z717 94),(R Z4300 u86 86),(R Z7844 u44 44),(R u94 Z717 94)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5305 u20 20) u84 84),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2713 49),Z6447,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3645,Z7198,(R u100 Z176 100)⟩,⟨(R Z941 u20 20),(R Z4616 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2134 u106 106),(R Z5811 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6626,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3859,Z7433,(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1322 90),Z4848,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2347,Z6063,Z2347,Z2347⟩,⟨Z3113,Z6762,Z3113,Z3113⟩⟩,⟨⟨Z573,Z4120,(R Z7678 u44 44),Z573⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5157 u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2531 113),Z6211,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z6930,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7106,Z35⟩,⟨(R u79 Z747 79),Z4368,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),(R Z5370 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2767,Z6536,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R Z7252 u44 44),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),Z4694,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u113 Z2955 113),(R Z6680 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3884,Z7486,(R u1 Z415 1)⟩,⟨Z1364,(R (R Z4904 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2363,Z6095,Z2363,Z2363⟩,⟨(R u127 Z3151 127),Z6825,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z606,Z4174,(R Z7743 u44 44),Z606⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R (R Z5199 u20 20) u84 84) u86 86) u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),Z6242,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3270 63),(R Z6977 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,Z7135,(R u65 Z67 65)⟩,⟨(R u15 Z765 15),Z4492,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R Z5415 u86 86),Z1977,Z1977⟩,⟨Z2806,Z6563,Z2806,Z2806⟩⟩,⟨⟨Z275,Z3741,(R Z7285 u44 44),Z275⟩,⟨(R u88 Z1156 88),(R (R Z4734 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2237,Z5968,Z2237,Z2237⟩,⟨(R u63 Z3019 63),Z6703,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z470,(R Z4014 u102 102),Z7601,Z470⟩,⟨Z1413,(R Z4941 u86 86),Z1413,Z1413⟩,⟨Z2401,Z6135,Z2401,Z2401⟩,⟨(R Z3201 u30 30),(R Z6876 u44 44),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4208 u20 20) u84 84),Z7766,(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5238 u20 20) u84 84) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6282,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,Z7006,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R Z7165 u44 44),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4538,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5723 u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2855,Z6591,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3794,Z7360,(R u79 Z334 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4780 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2313,Z6015,Z2313,Z2313⟩,⟨Z3082,Z6730,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4056 u20 20) u84 84),Z7644,(R u15 Z519 15)⟩,⟨Z1464,(R (R Z5062 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u104 Z2494 104),Z6167,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3232 63),Z6901,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4250 u20 20) u84 84),(R Z7809 u44 44),(R Z697 u30 30)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5265 u20 20) u84 84),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2658,Z6347,Z2658,Z2658⟩,⟨Z3355,(R Z7030 u44 44),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7062,(R u65 Z22 65)⟩,⟨(R u15 Z728 15),(R Z4308 u86 86),(R Z7848 u44 44),(R u15 Z728 15)⟩,⟨Z1873,(R (R Z5310 u20 20) u84 84),Z1873,Z1873⟩,⟨(R u113 Z2731 113),Z6472,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z194,Z3663,Z7217,Z194⟩,⟨(R Z965 u84 84),Z4632,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2143 42),(R Z5816 u102 102),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2920 49),(R Z6656 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3864,Z7450,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4857,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2351,Z6068,Z2351,Z2351⟩,⟨Z3118,(R Z6788 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R Z588 u44 44),(R Z4128 u86 86),Z7683,(R Z588 u44 44)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5166,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2535 113),(R Z6216 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),Z6937,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7112,(R u1 Z39 1)⟩,⟨(R u79 Z751 79),(R Z4436 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1930,(R (R Z5386 u86 86) u102 102),Z1930,Z1930⟩,⟨Z2774,Z6546,Z2774,Z2774⟩⟩,⟨⟨Z244,Z3710,Z7256,Z244⟩,⟨Z1075,Z4704,Z1075,Z1075⟩,⟨(R Z2214 u44 44),Z5871,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u42 Z2968 42),(R Z6685 u44 44),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3978,(R Z7573 u44 44),(R u65 Z437 65)⟩,⟨Z1377,Z4917,Z1377,Z1377⟩,⟨(R u42 Z2367 42),Z6100,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3162 127),Z6840,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z610,Z4184,Z7747,Z610⟩,⟨(R u94 Z1645 94),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2568 113),Z6255,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3274 63),Z6981,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,Z7144,(R u65 Z71 65)⟩,⟨(R u79 Z785 79),Z4502,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u40 40),Z5604,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),Z6568,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3760,Z7290,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),(R (R Z4751 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u100 Z2273 100),Z5991,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3036 63),Z6710,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z486,Z4028,Z7611,Z486⟩,⟨(R u90 Z1421 90),(R Z4948 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6148,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3209,Z6881,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4218 u20 20) u84 84) u102 102),(R Z7782 u44 44),(R u79 Z657 79)⟩,⟨(R u42 Z1730 42),(R (R Z5245 u20 20) u84 84),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2610 49),Z6292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,(R Z7011 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,Z7170,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4552,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2084 42),Z5739,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z2881 u24 24),Z6598,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,Z7387,(R u79 Z343 79)⟩,⟨Z1254,(R Z4786 u86 86),Z1254,Z1254⟩,⟨Z2327,Z6022,Z2327,Z2327⟩,⟨(R Z3094 u44 44),Z6742,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4064,Z7649,(R u79 Z543 79)⟩,⟨(R u94 Z1478 94),(R (R Z5068 u20 20) u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2503,Z6174,Z2503,Z2503⟩,⟨(R u63 Z3237 63),Z6909,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4268 u86 86),Z7813,(R u94 Z705 94)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R (R Z5279 u20 20) u84 84) u102 102),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6411,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3375,Z7034,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,Z7072,(R u65 Z26 65)⟩,⟨(R u15 Z735 15),Z4328,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1892,(R Z5319 u86 86),Z1892,Z1892⟩,⟨(R u113 Z2739 113),(R Z6476 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3671,Z7226,(R u1 Z206 1)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨(R u42 Z2153 42),Z5829,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u49 Z2929 49),Z6666,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3874,Z7475,(R u88 Z393 88)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4877,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u42 Z2355 42),(R Z6083 u44 44),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3122,(R Z6813 u44 44),Z3122,Z3122⟩⟩,⟨⟨Z595,Z4144,Z7733,Z595⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5183,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6222,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),Z6944,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7116,(R u1 Z43 1)⟩,⟨(R u79 Z757 79),Z4456,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1934,(R Z5392 u86 86),Z1934,Z1934⟩,⟨Z2781,(R Z6551 u44 44),Z2781,Z2781⟩⟩,⟨⟨Z261,Z3721,Z7268,Z261⟩,⟨Z1095,Z4716,Z1095,Z1095⟩,⟨Z2219,Z5891,Z2219,Z2219⟩,⟨(R u90 Z2995 90),Z6692,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3986 u86 86),Z7591,(R u65 Z447 65)⟩,⟨Z1389,(R (R Z4926 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2384,Z6108,Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z6845,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z615,(R (R (R Z4190 u20 20) u84 84) u86 86),Z7758,Z615⟩,⟨(R u88 Z1652 88),(R (R Z5211 u20 20) u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2572 113),Z6262,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3295 127),(R Z6996 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7150,(R u1 Z91 1)⟩,⟨(R u79 Z789 79),Z4512,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2029,Z5639,Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z6579,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3764,Z7298,Z300⟩,⟨(R u88 Z1216 88),Z4764,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u100 Z2277 100),Z5996,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3050 127),Z6714,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4036,(R Z7624 u44 44),(R u90 Z497 90)⟩,⟨Z1427,(R Z5021 u102 102),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6156,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3215,Z6889,Z3215,Z3215⟩⟩,⟨⟨Z671,(R (R Z4232 u20 20) u84 84),(R Z7789 u44 44),Z671⟩,⟨Z1765,(R (R Z5254 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6312,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,Z7015,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z152,Z3632,Z7179,Z152⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4600 u102 102),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u42 Z2093 42),Z5751,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6611 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3828,Z7394,Z353⟩,⟨(R u90 Z1262 90),(R Z4795 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2338,Z6032,Z2338,Z2338⟩,⟨Z3101,Z6752,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),(R Z4088 u102 102),Z7657,(R u79 Z551 79)⟩,⟨(R u94 Z1483 94),(R (R Z5072 u20 20) u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2515 49),Z6195,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z6914,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4277 u86 86) u102 102),(R Z7833 u44 44),(R u94 Z709 94)⟩,⟨(R u100 Z1854 100),(R (R (R Z5283 u20 20) u84 84) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2685 100),(R Z6431 u44 44),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3393,Z7041,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3418,(R Z7048 u44 44),(R u1 Z7 1)⟩,⟨(R u94 Z714 94),(R Z4294 u86 86),Z7841,(R u94 Z714 94)⟩,⟨(R u100 Z1859 100),(R (R Z5291 u20 20) u84 84),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2705 49),Z6444,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3641,Z7193,(R (R Z167 u20 20) u36 36)⟩,⟨Z917,(R Z4610 u102 102),Z917,Z917⟩,⟨(R Z2130 u106 106),(R Z5803 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 Z2897 104),Z6622,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3847,(R Z7429 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4845,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2343,Z6040,Z2343,Z2343⟩,⟨Z3109,(R Z6759 u44 44),Z3109,Z3109⟩⟩,⟨⟨Z565,Z4108,(R Z7673 u44 44),Z565⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5140,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2528 113),Z6202,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),Z6922,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7097,(R u65 Z31 65)⟩,⟨(R u79 Z744 79),Z4356,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R (R Z5364 u86 86) u102 102),Z1911,Z1911⟩,⟨Z2753,Z6491,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3683,Z7237,(R u65 Z226 65)⟩,⟨Z1063,Z4684,Z1063,Z1063⟩,⟨(R (R u42 Z2158 42) u44 44),Z5857,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u113 Z2946 113),(R Z6675 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z3880,(R Z7482 u44 44),Z406⟩,⟨Z1341,Z4900,Z1341,Z1341⟩,⟨(R u42 Z2360 42),Z6091,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3128 63),Z6821,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z603,Z4160,Z7739,Z603⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5195 u20 20) u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6230,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3267 63),Z6972,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R Z7132 u44 44),(R u65 Z64 65)⟩,⟨(R u15 Z762 15),(R Z4478 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1946 u40 40),(R Z5412 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6559,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z269,Z3737,Z7282,Z269⟩,⟨Z1142,Z4728,Z1142,Z1142⟩,⟨Z2231,Z5962,Z2231,Z2231⟩,⟨(R u90 Z3009 90),Z6699,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z459,Z4004,Z7596,Z459⟩,⟨Z1400,(R (R Z4935 u20 20) u84 84),Z1400,Z1400⟩,⟨(R Z2398 u102 102),Z6124,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3198,Z6870,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4202 u20 20) u84 84),Z7763,(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5221 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2577 113),(R Z6276 u44 44),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3300 127),Z7001,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,Z7162,(R u65 Z116 65)⟩,⟨Z810,Z4532,Z810,Z810⟩,⟨(R u104 Z2065 104),(R Z5717 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2847 127),Z6586,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7341,(R u15 Z320 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4772 u20 20) u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2291 u106 106),(R Z6011 u44 44),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3068,(R Z6726 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z513 15),Z4049,Z7631,(R u15 Z513 15)⟩,⟨Z1439,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1439,Z1439⟩,⟨(R Z2478 u40 40),Z6164,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u94 Z3222 94),Z6898,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4242 u20 20) u84 84),Z7806,(R Z694 u30 30)⟩,⟨(R u100 Z1796 100),(R (R Z5260 u20 20) u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2645,Z6336,Z2645,Z2645⟩,⟨Z3351,(R Z7027 u44 44),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7052,(R u65 Z19 65)⟩,⟨Z719,(R Z4302 u86 86),(R Z7845 u44 44),Z719⟩,⟨(R u100 Z1864 100),(R (R Z5307 u20 20) u84 84),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2718 49),Z6448,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3649,Z7199,(R u100 Z182 100)⟩,⟨Z960,(R Z4618 u102 102),Z960,Z960⟩,⟨Z2135,(R Z5812 u102 102),Z2135,Z2135⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6627,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z380,Z3860,Z7445,Z380⟩,⟨(R u90 Z1323 90),(R Z4850 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2348,Z6064,Z2348,Z2348⟩,⟨Z3114,Z6763,Z3114,Z3114⟩⟩,⟨⟨Z579,(R (R Z4122 u20 20) u84 84),(R Z7679 u44 44),Z579⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5160 u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2532 113),Z6212,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z6933,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,Z7108,(R u1 Z36 1)⟩,⟨(R u79 Z748 79),Z4424,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),(R Z5371 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2768,Z6538,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3699,Z7253,(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),Z4696,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2204,Z5865,Z2204,Z2204⟩,⟨(R u113 Z2956 113),(R Z6682 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,Z7487,(R u1 Z424 1)⟩,⟨Z1366,Z4906,Z1366,Z1366⟩,⟨Z2364,Z6096,Z2364,Z2364⟩,⟨(R u127 Z3152 127),Z6827,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z607,Z4176,Z7744,Z607⟩,⟨(R Z1629 u30 30),(R (R (R Z5200 u20 20) u84 84) u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2549 49),Z6244,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z6978,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7136,(R u65 Z68 65)⟩,⟨(R u15 Z766 15),Z4496,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,(R Z5417 u86 86),Z1989,Z1989⟩,⟨(R u63 Z2808 63),Z6564,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z284,Z3756,(R Z7286 u44 44),Z284⟩,⟨(R u88 Z1158 88),(R Z4735 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2238,Z5970,Z2238,Z2238⟩,⟨(R u63 Z3023 63),Z6706,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4016 u102 102),Z7604,(R u42 Z472 42)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4943 u86 86) u102 102),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3202 u30 30),(R Z6877 u44 44),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4210 u20 20) u84 84),Z7767,(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5239 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6286,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3320,Z7007,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R Z7166 u44 44),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4540,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5724 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2859,Z6594,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3799,Z7361,(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4781 u20 20) u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2318,Z6016,Z2318,Z2318⟩,⟨Z3084,Z6731,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z525 15),(R Z4057 u86 86),Z7646,(R u15 Z525 15)⟩,⟨Z1465,(R (R (R Z5064 u20 20) u84 84) u102 102),Z1465,Z1465⟩,⟨(R u104 Z2495 104),Z6168,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3234 63),Z6905,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R (R Z4252 u20 20) u84 84),(R Z7810 u44 44),Z702⟩,⟨(R u100 Z1846 100),(R (R Z5266 u20 20) u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2669 u20 20),Z6348,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3357,Z7031,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z7063 u44 44),(R u65 Z23 65)⟩,⟨(R u15 Z730 15),(R Z4312 u86 86),Z7849,(R u15 Z730 15)⟩,⟨Z1874,(R (R Z5311 u20 20) u84 84),Z1874,Z1874⟩,⟨(R u113 Z2732 113),(R Z6473 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3665,Z7219,(R u1 Z199 1)⟩,⟨(R Z966 u84 84),Z4634,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2144 42),Z5823,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u49 Z2921 49),Z6660,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,Z3866,Z7451,Z390⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4858,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2352,Z6071,Z2352,Z2352⟩,⟨Z3119,Z6791,Z3119,Z3119⟩⟩,⟨⟨(R Z590 u44 44),Z4132,Z7684,(R Z590 u44 44)⟩,⟨Z1553,Z5167,Z1553,Z1553⟩,⟨(R u113 Z2536 113),Z6218,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3258 127),(R Z6941 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R Z7113 u44 44),(R u1 Z40 1)⟩,⟨(R u79 Z752 79),Z4440,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1931,(R (R Z5388 u86 86) u102 102),Z1931,Z1931⟩,⟨Z2775,Z6547,Z2775,Z2775⟩⟩,⟨⟨Z247,Z3716,Z7263,Z247⟩,⟨Z1082,Z4706,Z1082,Z1082⟩,⟨Z2215,Z5872,Z2215,Z2215⟩,⟨(R u42 Z2977 42),(R Z6687 u44 44),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z440 65),Z3980,Z7577,(R u65 Z440 65)⟩,⟨Z1381,Z4920,Z1381,Z1381⟩,⟨Z2368,Z6103,Z2368,Z2368⟩,⟨(R u127 Z3163 127),Z6842,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z612,Z4186,(R Z7754 u44 44),Z612⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2569 113),Z6256,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),Z6992,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z87,Z3553,Z7146,Z87⟩,⟨(R u79 Z786 79),Z4504,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2004 104),Z5607,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2820 63),Z6570,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3761,Z7291,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1165 88),Z4756,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2274,Z5992,Z2274,Z2274⟩,⟨(R u63 Z3037 63),Z6711,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4030,(R Z7618 u44 44),(R u90 Z488 90)⟩,⟨(R u90 Z1423 90),(R Z4951 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6151 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3210 94),Z6883,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4220 u20 20) u84 84) u102 102),Z7783,(R u79 Z659 79)⟩,⟨(R Z1735 u36 36),(R (R Z5246 u20 20) u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2621 113),Z6298,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,Z7012,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z7171,Z139⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4590 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2087 42),Z5742,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6599,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R Z7388 u44 44),(R u79 Z344 79)⟩,⟨(R Z1257 u26 26),(R Z4788 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2328,Z6023,Z2328,Z2328⟩,⟨(R Z3096 u44 44),(R Z6743 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),Z4072,Z7650,(R u79 Z544 79)⟩,⟨(R u94 Z1479 94),(R (R Z5069 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),Z6176,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z6911,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z706,(R Z4270 u86 86),Z7814,Z706⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z5280 u20 20) u84 84) u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6412,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3378,Z7035,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R Z7077 u44 44),(R u65 Z27 65)⟩,⟨(R u15 Z739 15),(R Z4336 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1893,(R Z5326 u86 86),Z1893,Z1893⟩,⟨(R u113 Z2743 113),Z6479,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3672,Z7228,(R u1 Z211 1)⟩,⟨Z1025,Z4644,Z1025,Z1025⟩,⟨(R u42 Z2154 42),Z5831,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u49 Z2930 49),Z6667,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3875,Z7477,(R u104 Z394 104)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4879,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2356,(R Z6084 u44 44),Z2356,Z2356⟩,⟨Z3123,Z6814,Z3123,Z3123⟩⟩,⟨⟨Z599,Z4146,Z7735,Z599⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5188,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6223,Z2541,Z2541⟩,⟨(R u127 Z3263 127),Z6945,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7117,(R u1 Z44 1)⟩,⟨Z758,Z4460,Z758,Z758⟩,⟨Z1941,(R Z5393 u86 86),Z1941,Z1941⟩,⟨Z2790,(R Z6552 u44 44),Z2790,Z2790⟩⟩,⟨⟨Z262,Z3722,Z7270,Z262⟩,⟨(R (R Z1097 u24 24) u30 30),Z4718,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2223,Z5915,Z2223,Z2223⟩,⟨(R u90 Z2998 90),Z6694,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3988 u86 86),(R Z7592 u44 44),(R u65 Z449 65)⟩,⟨Z1390,(R (R (R Z4928 u20 20) u84 84) u102 102),Z1390,Z1390⟩,⟨Z2390,Z6112,Z2390,Z2390⟩,⟨Z3175,Z6846,Z3175,Z3175⟩⟩,⟨⟨Z616,(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z7759 u44 44),Z616⟩,⟨Z1659,(R (R (R Z5213 u20 20) u84 84) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2573 113),Z6264,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3296 127),Z6997,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z7151,(R u1 Z92 1)⟩,⟨(R u79 Z790 79),(R Z4518 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5643,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z2837 127),Z6580,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3765,Z7305,(R u15 Z302 15)⟩,⟨(R u88 Z1217 88),Z4765,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2278,Z5998,Z2278,Z2278⟩,⟨(R u127 Z3051 127),Z6716,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4038,(R Z7625 u44 44),(R u90 Z499 90)⟩,⟨Z1430,(R Z5025 u102 102),Z1430,Z1430⟩,⟨Z2454,Z6159,Z2454,Z2454⟩,⟨(R u94 Z3218 94),Z6891,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z686,(R (R Z4234 u20 20) u84 84),(R Z7790 u44 44),Z686⟩,⟨(R Z1786 u36 36),(R (R Z5255 u20 20) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),Z6314,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,(R Z7022 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3633,(R Z7183 u44 44),(R Z163 u36 36)⟩,⟨(R Z887 u20 20),(R Z4602 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2095,Z5752,Z2095,Z2095⟩,⟨(R u104 Z2888 104),(R Z6612 u44 44),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z354,Z3829,Z7413,Z354⟩,⟨(R u90 Z1264 90),(R Z4797 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2339,Z6034,Z2339,Z2339⟩,⟨Z3105,Z6754,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z555 79),Z4092,Z7658,(R u79 Z555 79)⟩,⟨Z1499,(R Z5077 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6196,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3244 63),Z6915,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,(R (R Z4278 u86 86) u102 102),(R Z7835 u44 44),Z710⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5284 u20 20) u84 84) u102 102),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u100 Z2687 100),Z6435,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3395,Z7043,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33543 ok33543)
