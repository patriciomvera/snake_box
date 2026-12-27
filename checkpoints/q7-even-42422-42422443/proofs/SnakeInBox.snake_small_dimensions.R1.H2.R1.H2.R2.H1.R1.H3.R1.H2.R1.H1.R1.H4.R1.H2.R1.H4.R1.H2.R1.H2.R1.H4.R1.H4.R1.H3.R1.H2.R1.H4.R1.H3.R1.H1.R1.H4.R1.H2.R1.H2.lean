import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s25644 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116982328255512604) (lf 90117) (lf 90117)) (node (lf 1974447) (lf 8043708269816829296716) (lf 1974447) (lf 1974447)) (node (lf 1810643) (lf 91265370996748) (lf 1810643) (lf 1810643)) (node (lf 1153058410180968632) (lf 945864780647383110) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892722831) (lf 95667175669776) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 860278798225293332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 1044916484390076436) (lf 14832738461) (lf 14832738461)) (lf 3187075)) (node (node (lf 10330428900450345598996) (lf 119857237147676) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516151) (lf 122606687289382) (lf 516151) (lf 516151)) (node (lf 108807751488355205353373736) (lf 909828284765110308) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359035)) (node (node (lf 8191210140627507527822) (lf 7527136372163099492404) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 1004423676739420234) (lf 129207314800843) (lf 129207314800843)) (node (lf 16309182643) (lf 1098969576329019430) (lf 16309182643) (lf 16309182643)) (lf 3178861))) (node (node (node (lf 2483134469) (lf 981883685752750132) (lf 2483134469) (lf 2483134469)) (node (lf 102816619602099) (lf 117661569302606) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426780905495) (lf 1044936275599491084) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 115455969394770) (lf 2072701) (lf 2072701))) (node (node (lf 3422773267) (lf 819738698689347608) (lf 3422773267) (lf 3422773267)) (node (lf 35737953542169) (lf 1004423673115541524) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 891794095985967124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 6107389979) (lf 1116992771199516712) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 14965997610) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 115454627168292) (lf 7181262891) (lf 7181262891)) (lf 3342663)) (node (node (lf 352291) (lf 9150449851752004452406) (lf 352291) (lf 352291)) (node (lf 7315496973) (lf 120952655151192) (lf 7315496973) (lf 7315496973)) (node (lf 16980582645) (lf 828760193877082162) (lf 16980582645) (lf 16980582645)) (lf 3252619))) (node (node (node (lf 13490135175) (lf 12886237248) (lf 13490135175) (lf 13490135175)) (node (lf 64324987412501) (lf 138554572243056) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900403601495359512) (lf 7248478220) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 974943)) (node (node (lf 83417800140907063963435012) (lf 105563317338136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136902151184565) (lf 108858027065380) (lf 136902151184565) (lf 136902151184565)) (node (lf 7852630117) (lf 990873289130475540) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 10478164982626875818004) (lf 13690830888) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 113812943986823) (lf 97863783407666) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 1098969576328478758) (lf 7449731119) (lf 7449731119)) (lf 3227987)) (node (node (lf 56628540153895) (lf 131953878499386) (lf 56628540153895) (lf 56628540153895)) (node (lf 7583948877) (lf 1098999263142862940) (lf 7583948877) (lf 7583948877)) (node (lf 16712130775) (lf 8560280139982768406578) (lf 16712130775) (lf 16712130775)) (lf 3539327))) (node (node (node (lf 42333143965709) (lf 1080981569252753494) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098979476296319124) (lf 115455096930316) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 1044916484390027284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1827007)) (node (node (lf 5838675991) (lf 1080949679992406044) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109979) (lf 14966161444) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 97859890659364) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 778263) (lf 100067235512366) (lf 778263) (lf 778263)) (node (lf 15638012103) (lf 945864779774967878) (lf 15638012103) (lf 15638012103)) (node (lf 17248952553) (lf 891803992932794406) (lf 17248952553) (lf 17248952553)) (lf 3277149)) (node (node (lf 32438747488267) (lf 7896125307828606435400) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 990873288056143884) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950812216) (lf 945857082723811384) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819744752580083736)))) (node (node (node (node (lf 155655) (lf 105564055535656) (lf 155655) (lf 155655)) (node (lf 1974417) (lf 8855401037858544992332) (lf 1974417) (lf 1974417)) (node (lf 1728661) (lf 1098969576328445964) (lf 1728661) (lf 1728661)) (node (lf 8389615675) (lf 9003056051943247773766) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706439) (lf 109960827043856) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 1004400583371014164) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 7748434233061047418900) (lf 778331) (lf 778331)) (lf 3260675)) (node (node (lf 101715094462613) (lf 9150666010240467468316) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564855) (lf 1044926379995160614) (lf 1564855) (lf 1564855)) (node (lf 136904835899593) (lf 101162317971492) (lf 136904835899593) (lf 136904835899593)) (lf 3350935)) (node (node (lf 4362346525) (lf 109963242962996) (lf 4362346525) (lf 4362346525)) (node (lf 981897982156300426) (lf 115461539430482) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727329415221) (lf 909828284765110314) (lf 68727329415221) (lf 68727329415221)) (lf 3309933))) (node (node (node (lf 9666409167489918418951) (lf 837769597188259894) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 133603213631667) (lf 131955220676686) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 108857557303308) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619420) (lf 120953527566424) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10403094675) (lf 10200875032) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 81371108990996) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 7748542319452104507412) (lf 1876131) (lf 1876131)) (lf 3195157)) (node (node (lf 14698127515) (lf 900825483422728232) (lf 14698127515) (lf 14698127515)) (node (lf 1876169) (lf 134153237332010) (lf 1876169) (lf 1876169)) (node (lf 68727060930667) (lf 127550328864804) (lf 68727060930667) (lf 68727060930667)) (lf 3260747)) (node (node (lf 29139809902597) (lf 9150503894947532996662) (lf 29139809902597) (lf 29139809902597)) (node (lf 1695823) (lf 127558314950744) (lf 1695823) (lf 1695823)) (node (lf 16712114357) (lf 9002839868166017318962) (lf 16712114357) (lf 16712114357)) (lf 3506553))) (node (node (node (lf 13422952582) (lf 1135012670153392192) (lf 13422952582) (lf 13422952582)) (node (lf 64324987297813) (lf 122605478772748) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 1098999263142838284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105583)) (node (node (lf 10182836931262867980292) (lf 9150485864056349065240) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116998273120780468) (lf 115455096930340) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1908965) (lf 1098959680724369428) (lf 1908965) (lf 1908965)) (lf 3260709)) (node (node (lf 14832345243) (lf 963883575726948392) (lf 14832345243) (lf 14832345243)) (node (lf 118211393151111) (lf 1004411580903374904) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 8117369124431514189862) (lf 16175194287) (lf 16175194287)) (lf 3359063)) (node (node (lf 1035927981531652258) (lf 7600977398250670227520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7583948817) (lf 1099005860212703327) (lf 7583948817) (lf 7583948817)) (node (lf 16577781975) (lf 1098976173398786098) (lf 16577781975) (lf 16577781975)) (lf 1335363))) (node (node (node (lf 9887797112474035109892) (lf 16107462768) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104730989123407855654) (lf 14965997580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398229021) (lf 6567788569145960087572) (lf 51133398229021) (lf 51133398229021)) (lf 8658067569)) (node (node (lf 10268893319) (lf 100066027552796) (lf 10268893319) (lf 10268893319)) (node (lf 1532061) (lf 105014500868134) (lf 1532061) (lf 1532061)) (node (lf 9076870068535266164902) (lf 120952453414948) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522863)) (node (node (lf 1319055) (lf 112161863598126) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 990900776048754758) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 945847187119161382) (lf 7852679219) (lf 7852679219)) (lf 3162467)) (node (node (lf 90068884532267569981440010) (lf 9150503904843137646664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470512451469747699730) (lf 101158828146700) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554793) (lf 990893079266000952) (lf 136905775554793) (lf 136905775554793)) (lf 10939990040)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952334995496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32439284441139) (lf 9150566957436944203852) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007189) (lf 97862440861708) (lf 2007189) (lf 2007189)) (node (lf 16980599019) (lf 990902974870650954) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214731789) (lf 119856431841296) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136309) (lf 1004413777510744084) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 9002812830075578630164) (lf 1827031) (lf 1827031)) (lf 3326211)) (node (node (lf 12416393365) (lf 900818886352863272) (lf 12416393365) (lf 12416393365)) (node (lf 11806492703664705568800) (lf 122606687453222) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080992019110461640) (lf 108857557303332) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506497)) (node (node (lf 10805813401) (lf 117659824472116) (lf 10805813401) (lf 10805813401)) (node (lf 1679437) (lf 1004423677276291154) (lf 1679437) (lf 1679437)) (node (lf 13724936101522781798452) (lf 1044936275599491114) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3539313))) (node (node (node (lf 1630343) (lf 1116992774085738550) (lf 1630343) (lf 1630343)) (node (lf 8929043885775664726162) (lf 9150566962934502342742) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 990902974870536204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050869) (lf 1044956067077619804) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161207443) (lf 7084360455804573614104) (lf 14161207443) (lf 14161207443)) (node (lf 66524279021593) (lf 105014500835364) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 9002920916466635718676) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 14698111115) (lf 1080969471201902632) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 1004418177570586674) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429734148749317144652) (lf 120953527566372) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3178833)) (node (node (lf 10773348921001831055364) (lf 119858981978166) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 134153237332056) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 909824987169898546) (lf 2023543) (lf 2023543)) (lf 3375485))) (node (node (node (lf 1006739467) (lf 13691543628) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025331) (lf 105014500835340) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733373595) (lf 747678904554389524) (lf 121510733373595) (lf 121510733373595)) (lf 2056431)) (node (node (lf 10537312403) (lf 113259898847256) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 14965997604) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 891803990382395428) (lf 7047274567) (lf 7047274567)) (lf 3309863)) (node (node (lf 990879889489084564) (lf 14630469672) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035941177416278150) (lf 990893079467360312) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911023) (lf 7305739406784581795878) (lf 16040911023) (lf 16040911023)) (lf 3277145)) (node (node (lf 31338833174565) (lf 9150503900445091135552) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583899665) (lf 134155384815724) (lf 7583899665) (lf 7583899665)) (node (lf 66528440393817) (lf 8117459206319666413624) (lf 66528440393817) (lf 66528440393817)) (lf 819744752043212816))) (node (node (node (lf 5301739535) (lf 1135039058432458864) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 127550328922124) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567303803656044572) (lf 8117315071340380995604) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 8657969217)) (node (node (lf 14429642899) (lf 109961632350236) (lf 14429642899) (lf 14429642899)) (node (lf 1581213) (lf 1004400584578973734) (lf 1581213) (lf 1581213)) (node (lf 66528037642281) (lf 891810587452260388) (lf 66528037642281) (lf 66528037642281)) (lf 3326259)) (node (node (lf 1269903) (lf 136351119769646) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 108858899685446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 1044926379995103270) (lf 16577896691) (lf 16577896691)) (lf 3309923)) (node (node (lf 61026049810447) (lf 9298086864632337252424) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430134419) (lf 120952453365772) (lf 14430134419) (lf 14430134419)) (node (lf 141303956283577) (lf 8560280143281303289912) (lf 141303956283577) (lf 141303956283577)) (lf 89620666974236)))) (node (node (node (node (lf 1204363) (lf 819754099167117364) (lf 1204363) (lf 1204363)) (node (lf 63225878470707) (lf 9150666036628746534988) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426915254355) (lf 909828284765110284) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846250203) (lf 990902975944425546) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 6715317487938654404632) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 81370236518420) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 8560117993903508357140) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 3959660571) (lf 864791188308672552) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 122607894986794) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 945866977925742628) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 864779649611399312) (lf 138550545711156) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 51132458688525) (lf 122609640243282) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905641320629) (lf 120952453791786) (lf 136905641320629) (lf 136905641320629)) (lf 3228021))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579237) (lf 131956025983066) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882073) (lf 1044950569250865164) (lf 66526426882073) (lf 66526426882073)) (lf 1056887)) (node (node (lf 7748434236364146507923) (lf 7527091320773662916632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719513) (lf 105015306240036) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 1044916484390453268) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 15944730714125) (lf 981894675969933352) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 990889780932476978) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 134148204101668) (lf 1957999) (lf 1957999)) (lf 3293521)) (node (node (lf 30239724216359) (lf 109963645616186) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 1044956066809110620) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 990889780731117618) (lf 8121147447) (lf 8121147447)) (lf 3383707))) (node (node (node (lf 5033517067) (lf 981902377450422358) (lf 5033517067) (lf 5033517067)) (node (lf 12416622741) (lf 105015708942348) (lf 12416622741) (lf 12416622741)) (node (lf 138003407790235) (lf 909808493555646484) (lf 138003407790235) (lf 138003407790235)) (lf 2023647)) (node (node (lf 1237015) (lf 136349643374616) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 127556167467044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577798375) (lf 990883183660941348) (lf 16577798375) (lf 16577798375)) (lf 3244331)) (node (node (lf 221207) (lf 1117024657037197352) (lf 221207) (lf 221207)) (node (lf 5973286983) (lf 122607895412792) (lf 5973286983) (lf 5973286983)) (node (lf 62129856946281) (lf 8560118003799113007142) (lf 62129856946281) (lf 62129856946281)) (lf 3490139)) (node (node (lf 1333096278779019300) (lf 119859653066816) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1513271052682756112) (lf 891794094777597964) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 66528305946681) (lf 909828285704781880) (lf 66528305946681) (lf 66528305946681)) (lf 1134996725959720976))) (node (node (node (lf 5301985295) (lf 7084252365015470014480) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 134153237331980) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 801722100888190996) (lf 14832853149) (lf 14832853149)) (lf 17249018049)) (node (node (lf 7896026202252887867526) (lf 112160655638556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072733) (lf 1004413778718703654) (lf 2072733) (lf 2072733)) (node (lf 108807751488355205487820840) (lf 1044932977064558628) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424567)) (node (node (lf 1564823) (lf 7600878312461798129716) (lf 1564823) (lf 1564823)) (node (lf 113813212455051) (lf 1099000917913403462) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880275) (lf 990883184735125542) (lf 16577880275) (lf 16577880275)) (lf 3228009)) (node (node (lf 16040452263) (lf 131954818023496) (lf 16040452263) (lf 16040452263)) (node (lf 133605361377491) (lf 801731996492808204) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445854497302812360888) (lf 9003056044246666379320) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 864780749122306076))))) (node (node (node (node (node (lf 155653) (lf 1134996726765027356) (lf 155653) (lf 155653)) (node (lf 12953444497) (lf 113263388508236) (lf 12953444497) (lf 12953444497)) (node (lf 16443482323) (lf 990883183660941324) (lf 16443482323) (lf 16443482323)) (node (lf 2056315) (lf 990900775847395398) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 98965710602256) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1004393986301149204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 1098959680723828756) (lf 16980353181) (lf 16980353181)) (lf 3195139)) (node (node (lf 84628054252200188107210772) (lf 131951865233436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516143) (lf 990896932522786854) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 101160975794212) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 1318945) (lf 105565196386356) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 1044957722653294666) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007157) (lf 828760191729549354) (lf 2007157) (lf 2007157)) (lf 3195245))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (node (lf 100617462112403) (lf 8855401038958056620110) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 101162317971468) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 9003056058540317540434) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570453523) (lf 864774695634141208) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023605) (lf 1044940126843371540) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 8560181044298291658772) (lf 1892581) (lf 1892581)) (lf 3490065)) (node (node (lf 10537361555) (lf 12482723880) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 122610311200810) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 115455969345572) (lf 16040943819) (lf 16040943819)) (lf 3162443)) (node (node (lf 417827) (lf 109963377180726) (lf 417827) (lf 417827)) (node (lf 59929625468941) (lf 122610311200856) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104933028021) (lf 8117396152626348228658) (lf 139104933028021) (lf 139104933028021)) (lf 3375481))) (node (node (node (lf 13490135185) (lf 12885450816) (lf 13490135185) (lf 13490135185)) (node (lf 31339638464533) (lf 138555109113976) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 134148203937804) (lf 1794139) (lf 1794139)) (lf 115457138689183988937637950)) (node (node (lf 10182728842672787832836) (lf 8855301930079440338968) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614280857) (lf 122608834625572) (lf 136901614280857) (lf 136901614280857)) (node (lf 7315693605) (lf 9003001981259928535060) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 10478164982626875817996) (lf 1080976068271767592) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127008023060679) (lf 122607492759602) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 6789203551122010554406) (lf 16175194347) (lf 16175194347)) (lf 3277139)) (node (node (lf 88859811084653856798556166) (lf 136351925076026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231057) (lf 1099000919389798492) (lf 5302231057) (lf 5302231057)) (node (lf 16712130743) (lf 990889781804892210) (lf 16712130743) (lf 16712130743)) (lf 89620667195420))) (node (node (node (lf 9887580933094851559428) (lf 1117010366271782998) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 122609640030220) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 81371108507668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445859000902036996286)) (node (node (lf 5838659603) (lf 1116978477548240924) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078618) (lf 134153237332004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577781959) (lf 101158828195876) (lf 16577781959) (lf 16577781959)) (lf 3408175)) (node (node (lf 86441664369572614215221262) (lf 9150404811357684154414) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646791) (lf 1004418178912763974) (lf 1646791) (lf 1646791)) (node (lf 140753663541480) (lf 9002902911963730853926) (lf 140753663541480) (lf 140753663541480)) (lf 3293533)) (node (node (lf 58827831894059) (lf 8043699260418551283784) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757748243) (lf 1044916484389896204) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643491687329514818043960) (lf 8560235107285029503032) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 837759151089598488)))) (node (node (node (node (lf 548871) (lf 109962102112296) (lf 548871) (lf 548871)) (node (lf 16174817425) (lf 9150548943038434689100) (lf 16174817425) (lf 16174817425)) (node (lf 16443400341) (lf 101158828195852) (lf 16443400341) (lf 16443400341)) (node (lf 8255332411) (lf 1098987168515063878) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892968591) (lf 112159850332176) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558581) (lf 1004403881905946644) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 801722103438393364) (lf 778327) (lf 778327)) (lf 3285391)) (node (node (lf 12416393367) (lf 11677319208) (lf 12416393367) (lf 12416393367)) (node (lf 1564847) (lf 1044957720237375526) (lf 1564847) (lf 1564847)) (node (lf 136905372803273) (lf 1098979471933243428) (lf 136905372803273) (lf 136905372803273)) (lf 3375425)) (node (node (lf 2214797329) (lf 8855337974269622157364) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576194228362) (lf 115455096979538) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 68727597867061) (lf 945857082320945194) (lf 68727597867061) (lf 68727597867061)) (lf 3342701))) (node (node (node (lf 1171591) (lf 864791194952532022) (lf 1171591) (lf 1171591)) (node (lf 133602945163411) (lf 136353267253326) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951430) (lf 1044943972181000204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227553884) (lf 127550597431384) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12013707411) (lf 1116976278524985368) (lf 12013707411) (lf 12013707411)) (node (lf 35737953443865) (lf 122605479493652) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 909808494495481876) (lf 1925351) (lf 1925351)) (lf 3227925)) (node (node (lf 12550627475) (lf 918839882200645672) (lf 12550627475) (lf 12550627475)) (node (lf 1876173) (lf 1004403883919212594) (lf 1876173) (lf 1876173)) (node (lf 68727060930637) (lf 7248478244) (lf 68727060930637) (lf 68727060930637)) (lf 3293515)) (node (node (lf 55528894308389) (lf 113261912113206) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214727) (lf 12818677848) (lf 5302214727) (lf 5302214727)) (node (lf 16980549861) (lf 7453376416366379712562) (lf 16980549861) (lf 16980549861)) (lf 3539321))) (node (node (node (lf 13423018118) (lf 13423108168) (lf 13423018118) (lf 13423018118)) (node (lf 11363716797751741530148) (lf 12818087948) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104576584825607806998102042) (lf 127550597431308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2105567)) (node (node (lf 10182836931263069331460) (lf 112160387203096) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1116998273120780440) (lf 122609640030244) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2007269) (lf 91262283989028) (lf 2007269) (lf 2007269)) (lf 3309861)) (node (node (lf 10805813397) (lf 13825065000) (lf 10805813397) (lf 10805813397)) (node (lf 127007486173319) (lf 1004418177973239864) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943823) (lf 8560090982201348735014) (lf 16040943823) (lf 16040943823)) (lf 3178841)) (node (node (lf 1035923583015338118) (lf 7896125303430559924288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7583932489) (lf 1099005867393450088) (lf 7583932489) (lf 7583932489)) (node (lf 16577781943) (lf 7453376419664914595896) (lf 16577781943) (lf 16577781943)) (lf 136350381572163))) (node (node (node (lf 9887797112474236461060) (lf 16644333688) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93696104730989123407855638) (lf 120952655151116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 6789149498030877360148) (lf 68725718605853) (lf 68725718605853)) (lf 8658067521)) (node (node (lf 12282175639) (lf 7527136358968959959068) (lf 12282175639) (lf 12282175639)) (node (lf 2072763) (lf 122606686912550) (lf 2072763) (lf 2072763)) (node (lf 1908841) (lf 7248101412) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 1564833) (lf 113261375242286) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 1004423676470984774) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986896947) (lf 8560235097389424853030) (lf 7986896947) (lf 7986896947)) (lf 3195235)) (node (node (lf 1433647) (lf 7896134315027861192776) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 108856349065228) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775554745) (lf 1044936275599753272) (lf 136905775554745) (lf 136905775554745)) (lf 1080953530968047640)))) (node (node (node (node (lf 1138823) (lf 136350381572136) (lf 1138823) (lf 1138823)) (node (lf 32439150206995) (lf 131955086458956) (lf 32439150206995) (lf 32439150206995)) (node (lf 134155184259220) (lf 990889780730806284) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980599003) (lf 1044946171204403274) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971784716) (lf 131951059927056) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558569) (lf 945837291984273428) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 7305739396888977145876) (lf 1827023) (lf 1827023)) (lf 3457287)) (node (node (lf 12416458905) (lf 918833285130780712) (lf 12416458905) (lf 12416458905)) (node (lf 1441222253865320480) (lf 1098983323579875366) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1117020816129425608) (lf 990900775847247908) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522881)) (node (node (lf 10805813393) (lf 119858847760436) (lf 10805813393) (lf 10805813393)) (node (lf 7315497035) (lf 1044950569250971730) (lf 7315497035) (lf 7315497035)) (node (lf 13724936103172250566708) (lf 101162317971498) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3539315))) (node (node (node (lf 11208351879) (lf 1135007172595253302) (lf 11208351879) (lf 11208351879)) (node (lf 8929061900174174208146) (lf 131955757547606) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 1044946171204288524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050845) (lf 9003056064037875679324) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013756563) (lf 98966247473176) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 122606686879780) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925283) (lf 945837292856688660) (lf 1925283) (lf 1925283)) (lf 3375385)) (node (node (lf 14698373275) (lf 1116998268757737512) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 105015306551346) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408012) (lf 1098999263142838308) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3211601)) (node (node (lf 88255274414891845003001860) (lf 131953610063926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113813078204559) (lf 134148203995224) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147507) (lf 9002920932959310135346) (lf 8121147507) (lf 8121147507)) (lf 3391869))) (node (node (node (lf 2885787659) (lf 13690830915) (lf 2885787659) (lf 2885787659)) (node (lf 12148170901) (lf 122606686879756) (lf 12148170901) (lf 12148170901)) (node (lf 138003407855819) (lf 81366679322644) (lf 138003407855819) (lf 138003407855819)) (lf 2056415)) (node (node (lf 10537345173) (lf 117657945423896) (lf 10537345173) (lf 10537345173)) (node (lf 67623924949035) (lf 120959097602084) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 909818389160312868) (lf 7047274535) (lf 7047274535)) (lf 3424553)) (node (node (lf 270363) (lf 16107044904) (lf 270363) (lf 270363)) (node (lf 1035945575462789254) (lf 1004423675531460664) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040714415) (lf 7748461264554416341030) (lf 16040714415) (lf 16040714415)) (lf 3342681)) (node (node (lf 57727112241189) (lf 9298077853035035983936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513271052682756168) (lf 81366276538380) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 66528440295513) (lf 8560181064089500958776) (lf 66528440295513) (lf 66528440295513)) (lf 864780748316999696))) (node (node (node (lf 5301723147) (lf 1135043456478969976) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669491) (lf 127558314950668) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492372788972978204) (lf 8560036929110215540756) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 17249050873)) (node (node (lf 12282159239) (lf 7600977378459460927516) (lf 12282159239) (lf 12282159239)) (node (lf 2072769) (lf 860288695038050342) (lf 2072769) (lf 2072769)) (node (lf 62129453998121) (lf 945853783786012708) (lf 62129453998121) (lf 62129453998121)) (lf 3375413)) (node (node (lf 1564827) (lf 138550143057966) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 122608834936902) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 91266713583654) (lf 16846332147) (lf 16846332147)) (lf 3342691)) (node (node (lf 11142328850567594852366) (lf 117661166649416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 127550328438796) (lf 16309248211) (lf 16309248211)) (node (lf 136905641238713) (lf 990893080339775544) (lf 136905641238713) (lf 136905641238713)) (lf 810737553593761820)))) (node (node (node (node (lf 1335443) (lf 864790095440904244) (lf 1335443) (lf 1335443)) (node (lf 92487031301390908245950482) (lf 9298239989218691383372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587159) (lf 945857082320945164) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250171) (lf 1044946171472969802) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812111379) (lf 85772107743256) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136297) (lf 122605479329812) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 828743702544842772) (lf 942183) (lf 942183)) (lf 3244301)) (node (node (lf 6107144219) (lf 918834384642424872) (lf 6107144219) (lf 6107144219)) (node (lf 1581217) (lf 122608834625578) (lf 1581217) (lf 1581217)) (node (lf 7449976939) (lf 111056580591652) (lf 7449976939) (lf 7449976939)) (lf 3227975)) (node (node (lf 1335331) (lf 7379562420672666271798) (lf 1335331) (lf 1335331)) (node (lf 59928551710733) (lf 1098993765584724050) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980549875) (lf 127550328864810) (lf 16980549875) (lf 16980549875)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 1116994973108994106) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 136354072559706) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426767385) (lf 115455969345548) (lf 66526426767385) (lf 66526426767385)) (lf 1056863)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 122607492284452) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 81371108933652) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 18143888187405) (lf 13422362664) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 1004423675128807474) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 801731996492840998) (lf 7584211023) (lf 7584211023)) (lf 3342673)) (node (node (lf 25841275035655) (lf 112162668904506) (lf 25841275035655) (lf 25841275035655)) (node (lf 1071978770998050958) (lf 1044957723861254236) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 1044932977064869938) (lf 7986667575) (lf 7986667575)) (lf 3408255))) (node (node (node (lf 13624270987) (lf 14362001443) (lf 13624270987) (lf 13624270987)) (node (lf 16443187381) (lf 122607894986764) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029675210) (lf 945837291111481364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023615)) (node (node (lf 1677910035) (lf 138548666662936) (lf 1677910035) (lf 1677910035)) (node (lf 12550824091) (lf 127550328922148) (lf 12550824091) (lf 12550824091)) (node (lf 15638257863) (lf 1044926379994693668) (lf 15638257863) (lf 15638257863)) (lf 3260715)) (node (node (lf 221199) (lf 1135039055815114792) (lf 221199) (lf 221199)) (node (lf 7047028807) (lf 1098979471933562936) (lf 7047028807) (lf 7047028807)) (node (lf 7584194665) (lf 828753598149492774) (lf 7584194665) (lf 7584194665)) (lf 3539291)) (node (node (lf 10920940896786378440740) (lf 131954281152576) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1513271052548505616) (lf 909808493555515404) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 70926621024345) (lf 8560199078488010473528) (lf 70926621024345) (lf 70926621024345)) (lf 734172511369134104))) (node (node (node (lf 9731956875) (lf 85771570872336) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 134148203995148) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766861) (lf 828743699055067156) (lf 139103053766861) (lf 139103053766861)) (lf 17248952513)) (node (node (lf 1253401) (lf 8855355975473992138780) (lf 1253401) (lf 1253401)) (node (lf 1135012671697354908) (lf 945860936248999974) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 108807456308923179341512744) (lf 97863783039012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473719)) (node (node (lf 1826967) (lf 8855256909476329340980) (lf 1826967) (lf 1826967)) (node (lf 129207314784459) (lf 1004418179181199434) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880243) (lf 9003001991155533185062) (lf 16577880243) (lf 16577880243)) (lf 3260777)) (node (node (lf 1071961176664227982) (lf 136352864600136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 828753594659684364) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315284664) (lf 1098979471933669432) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 963859940924637212))))) (node (node (node (node (node (lf 548869) (lf 98966985670696) (lf 548869) (lf 548869)) (node (lf 1581201) (lf 8855365009061525962828) (lf 1581201) (lf 1581201)) (node (lf 14832787605) (lf 1044926379994693644) (lf 14832787605) (lf 14832787605)) (node (lf 8389615731) (lf 108858899628102) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 100065222246416) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 122605478952980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763637916) (lf 7305712375291212873748) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3219847)) (node (node (lf 10330573028833030774806) (lf 136349911810076) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1581247) (lf 1004423674323501094) (lf 1581247) (lf 1581247)) (node (lf 136904835915977) (lf 990893079265738788) (lf 136904835915977) (lf 136904835915977)) (lf 3440955)) (node (node (lf 2214830105) (lf 9150449850652492824628) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 111057922941002) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727597867123) (lf 1098976173398310954) (lf 68727597867123) (lf 68727597867123)) (lf 3244397))) (node (node (node (lf 1105927) (lf 1080962877555081268) (lf 1105927) (lf 1105927)) (node (lf 133602945179827) (lf 9150548944137946316878) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116164807) (lf 1098979471933243404) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 1098993765584830546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82814444134824463330082835) (lf 918817891967893528) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638497305) (lf 1044916484390510612) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 891794097328144404) (lf 1925349) (lf 1925349)) (lf 3424531)) (node (node (lf 10537361547) (lf 1080966172666970152) (lf 10537361547) (lf 10537361547)) (node (lf 1679561) (lf 127558314950698) (lf 1679561) (lf 1679561)) (node (lf 16846250187) (lf 1098993765584617508) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 1368227) (lf 9150485880549023481910) (lf 1368227) (lf 1368227)) (node (lf 14832738507) (lf 127556167467096) (lf 14832738507) (lf 14832738507)) (node (lf 16712114405) (lf 8560118010396182773810) (lf 16712114405) (lf 16712114405)) (lf 3424633))) (node (node (node (lf 10201727110) (lf 1080969474624847936) (lf 10201727110) (lf 10201727110)) (node (lf 64325255864357) (lf 12818677855) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 1044956066809085964) (lf 51133398278219) (lf 51133398278219)) (lf 2105595)) (node (node (lf 10182836931263069331474) (lf 9150449835259330035736) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 136902151184537) (lf 111057050353700) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852564517) (lf 1044916484659019796) (lf 7852564517) (lf 7852564517)) (lf 3195173)) (node (node (lf 10478164982626875768844) (lf 1117004865827602472) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118210990497927) (lf 1098976173398679602) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194343) (lf 7748434242956652068902) (lf 16175194343) (lf 16175194343)) (lf 3293523)) (node (node (lf 88859811120682653817520134) (lf 109964048269376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583948873) (lf 127550597431391) (lf 7583948873) (lf 7583948873)) (node (lf 16577880279) (lf 1044932977333436466) (lf 16577880279) (lf 16577880279)) (lf 100066497421366))) (node (node (node (lf 81000833945388945089052676) (lf 1135024764781297750) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772796967) (lf 12818513932) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 1098959680723779604) (lf 1810525) (lf 1810525)) (lf 2105473)) (node (node (lf 5838921751) (lf 95667980976156) (lf 5838921751) (lf 5838921751)) (node (lf 1581243) (lf 134148203995172) (lf 1581243) (lf 1581243)) (node (lf 16577781927) (lf 108856349114404) (lf 16577781927) (lf 16577781927)) (lf 3457327)) (node (node (lf 1319067) (lf 7527136368864564609070) (lf 1319067) (lf 1319067)) (node (lf 15638012103) (lf 108858027212870) (lf 15638012103) (lf 15638012103)) (node (lf 1990771) (lf 909818391442309158) (lf 1990771) (lf 1990771)) (lf 3318163)) (node (node (lf 10994736874783047434250) (lf 112163608428616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512453668972421186) (lf 1098959680723648524) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445145505848) (lf 945857084065988664) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 864780748853870616)))) (node (node (node (node (lf 155659) (lf 119857706909736) (lf 155659) (lf 155659)) (node (lf 131954281660560) (lf 119860458373196) (lf 131954281660560) (lf 131954281660560)) (node (lf 2007261) (lf 127550328487948) (lf 2007261) (lf 2007261)) (node (lf 8255135803) (lf 945866979670638666) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 113259361976336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772813353) (lf 891817739512496148) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 8560090972305744085012) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 10805780629) (lf 819754091852234792) (lf 10805780629) (lf 10805780629)) (node (lf 1441187619047669792) (lf 105014501408806) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 9150666052579048063176) (lf 909835981346619428) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408193)) (node (node (lf 4362346521) (lf 112162266251316) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173263995018) (lf 122609640079442) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13724936103172250681444) (lf 101160975794218) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3285391))) (node (node (node (lf 1237127) (lf 12215148598) (lf 1237127) (lf 1237127)) (node (lf 6863008549520194945170) (lf 138552290541646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 108858899480588) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599029) (lf 1099005860212703320) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161191059) (lf 95667712540696) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 1098959680724262932) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 8560199058696801173524) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 14698111123) (lf 927847081589604392) (lf 14698111123) (lf 14698111123)) (node (lf 15302492360) (lf 891817741525762098) (lf 15302492360) (lf 15302492360)) (node (lf 110016824881924623630630988) (lf 134148203937828) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342667)) (node (node (lf 10773132748219717271556) (lf 117659958689846) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7449731143) (lf 7248535640) (lf 7449731143) (lf 7449731143)) (node (lf 16980549813) (lf 9002902918560800620594) (lf 16980549813) (lf 16980549813)) (lf 3187075))) (node (node (node (lf 13423018128) (lf 1080973872671359048) (lf 13423018128) (lf 13423018128)) (node (lf 11363716797751741530132) (lf 6375637004) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439179) (lf 1099005860212703244) (lf 121510733439179) (lf 121510733439179)) (lf 2105535)) (node (node (lf 99516071190675) (lf 8855355973274968883224) (lf 99516071190675) (lf 99516071190675)) (node (lf 1116998273120764056) (lf 12818513956) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1892455) (lf 801731996492808228) (lf 1892455) (lf 1892455)) (lf 3326245)) (node (node (lf 14832378013) (lf 1117005965339246632) (lf 14832378013) (lf 14832378013)) (node (lf 1035945575865450695) (lf 105015709204536) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040943791) (lf 801732000385220646) (lf 16040943791) (lf 16040943791)) (lf 3211609)) (node (node (lf 1035927981061849222) (lf 112163071557696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167980561) (lf 134153237332076) (lf 5167980561) (lf 5167980561)) (node (lf 16577650871) (lf 7748524324844804292664) (lf 16577650871) (lf 16577650871)) (lf 734172510832263184))) (node (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 122610311200780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718491165) (lf 7748380189865518874644) (lf 68725718491165) (lf 68725718491165)) (lf 8658034801)) (node (node (lf 14429659287) (lf 105563585773596) (lf 14429659287) (lf 14429659287)) (node (lf 1581237) (lf 860285396503117862) (lf 1581237) (lf 1581237)) (node (lf 66527500754985) (lf 134148203560996) (lf 66527500754985) (lf 66527500754985)) (lf 3227955)) (node (node (lf 1826977) (lf 117659421818926) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 1044943972181205062) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7718199347) (lf 9002956955159259398182) (lf 7718199347) (lf 7718199347)) (lf 3228003)) (node (node (lf 25841409253391) (lf 8043708267617806041160) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 115454224138252) (lf 14698602707) (lf 14698602707)) (node (lf 136905775456441) (lf 101162318233656) (lf 136905775456441) (lf 136905775456441)) (lf 1116982327987077144)))) (node (node (node (node (lf 1204359) (lf 138549404860456) (lf 1204359) (lf 1204359)) (node (lf 63225878454323) (lf 136353133035596) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 1098976173398310924) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 111057922883658) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187983) (lf 136349106503696) (lf 1187983) (lf 1187983)) (node (lf 35737953558553) (lf 1004418175557320724) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 828743701202665492) (lf 843877) (lf 843877)) (lf 3490055)) (node (node (lf 828750302635278484) (lf 12080021544) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1581241) (lf 1099000915765919782) (lf 1581241) (lf 1581241)) (node (lf 1117024664621465800) (lf 108858899480612) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3547567)) (node (node (lf 10805780625) (lf 131953475846196) (lf 10805780625) (lf 10805780625)) (node (lf 5167996941) (lf 1044957723190165586) (lf 5167996941) (lf 5167996941)) (node (lf 139104933028083) (lf 1098979471933243434) (lf 139104933028083) (lf 139104933028083)) (lf 3178869))) (node (node (node (lf 13355835527) (lf 864793393975787578) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 136353804124246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882121) (lf 1098989367538040844) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549853) (lf 1098999263142969436) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161240211) (lf 9150395792063801491480) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974297) (lf 12818137124) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990819) (lf 9002956945263654748180) (lf 1990819) (lf 1990819)) (lf 3424537)) (node (node (lf 8043618171440365453450) (lf 918844280247222312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 122607492595762) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788191944845590604) (lf 127550597431332) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3244369)) (node (node (lf 10773348927598900822020) (lf 136351656640566) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131405532717199) (lf 134155384815704) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147495) (lf 945853785531105330) (lf 8121147495) (lf 8121147495)) (lf 3416479))) (node (node (node (lf 5033271307) (lf 1080976068271767587) (lf 5033271307) (lf 5033271307)) (node (lf 16443154611) (lf 105015306240012) (lf 16443154611) (lf 16443154611)) (node (lf 120410684874907) (lf 828743699055018004) (lf 120410684874907) (lf 120410684874907)) (lf 2056383)) (node (node (lf 12147957909) (lf 119856968712216) (lf 12147957909) (lf 12147957909)) (node (lf 11585104751532957909034) (lf 120952655151140) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6912794663) (lf 945847186716147748) (lf 6912794663) (lf 6912794663)) (lf 3506473)) (node (node (lf 270359) (lf 16643981352) (lf 270359) (lf 270359)) (node (lf 1035945575865442438) (lf 1044940129259290680) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8855513644349823500462) (lf 828753596807315494) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391835)) (node (node (lf 57728185999399) (lf 113262583201856) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513252360850833424) (lf 747678904554258444) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 66528306077785) (lf 891813888537444408) (lf 66528306077785) (lf 66528306077785)) (lf 10939924496))) (node (node (node (lf 3154239495) (lf 5756068777307456864272) (lf 3154239495) (lf 3154239495)) (node (lf 101717107859607) (lf 7248535564) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 747678909252026388) (lf 14832853197) (lf 14832853197)) (lf 17249050865)) (node (node (lf 14429642887) (lf 7896125283639350624284) (lf 14429642887) (lf 14429642887)) (node (lf 1482909) (lf 1004403883113906214) (lf 1482909) (lf 1482909)) (node (lf 66527500509225) (lf 97862440861732) (lf 66527500509225) (lf 66527500509225)) (lf 3359031)) (node (node (lf 1826971) (lf 6863008549512073887796) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 1098987173548294214) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662547) (lf 1098969576328855590) (lf 16443662547) (lf 16443662547)) (lf 3178857)) (node (node (lf 11142328850567594819598) (lf 9150548940839411433544) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 7248052236) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185273) (lf 9003002001051137835064) (lf 141303956185273) (lf 141303956185273)) (lf 819744752848519196)))) (node (node (node (node (lf 89070240874630) (lf 918833285130903604) (lf 89070240874630) (lf 89070240874630)) (node (lf 92487031319405306755432466) (lf 9298276018015710412876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426915254343) (lf 101160975794188) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846119099) (lf 1098989367538319434) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 9150287705672744402968) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 990896931314827284) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 7453376399873705295892) (lf 942187) (lf 942187)) (lf 3260685)) (node (node (lf 3959644179) (lf 963870381587218472) (lf 3959644179) (lf 3959644179)) (node (lf 2105537) (lf 122609640030250) (lf 2105537) (lf 2105537)) (node (lf 7315742795) (lf 111057922768932) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 303139) (lf 7527136373262611120182) (lf 303139) (lf 303139)) (node (lf 7315628109) (lf 1099000918718709842) (lf 7315628109) (lf 7315628109)) (node (lf 16443662517) (lf 7248478250) (lf 16443662517) (lf 16443662517)) (lf 3309941))) (node (node (node (lf 10268844167) (lf 1135009371618508858) (lf 10268844167) (lf 10268844167)) (node (lf 29140480991253) (lf 138553095848026) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248486510664) (lf 120952453791756) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 1007735)) (node (node (lf 15944596496389) (lf 9150404799263056248856) (lf 15944596496389) (lf 15944596496389)) (node (lf 136901614297241) (lf 105015708942372) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852597349) (lf 1098959680724205588) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 51129505521685) (lf 1117002666804314152) (lf 51129505521685) (lf 51129505521685)) (node (lf 118211393167559) (lf 1044957721042681906) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 828753594659717158) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 56628003282983) (lf 113262180548666) (lf 56628003282983) (lf 56628003282983)) (node (lf 1071978770998018190) (lf 120953527591004) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 97863783350322) (lf 16712130803) (lf 16712130803)) (lf 3441023))) (node (node (node (lf 13624369291) (lf 14362632278) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025301) (lf 108858027065356) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191345281055680184474) (lf 81369766330388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1958111)) (node (node (lf 1677910023) (lf 9150666008041444212760) (lf 1677910023) (lf 1677910023)) (node (lf 16845856947) (lf 12818677796) (lf 16845856947) (lf 16845856947)) (node (lf 15638257831) (lf 91266713174052) (lf 15638257831) (lf 15638257831)) (lf 3309867)) (node (node (lf 778267) (lf 1135043453861691432) (lf 778267) (lf 778267)) (node (lf 57730333745223) (lf 1099000916973879352) (lf 57730333745223) (lf 57730333745223)) (node (lf 13577380161132323242088) (lf 9002839861568947552294) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195229)) (node (node (lf 1333122668064743462) (lf 136352327729216) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1728595) (lf 945837291111350284) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 909828287046959160) (lf 66527500640313) (lf 66527500640313)) (lf 89620398538776))) (node (node (node (lf 9731956871) (lf 8855139796094808195088) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418967) (lf 134155384815628) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733389981) (lf 891794094777778196) (lf 121510733389981) (lf 121510733389981)) (lf 1157563659344281792)) (node (node (lf 48930482233365) (lf 113260167282716) (lf 48930482233365) (lf 48930482233365)) (node (lf 532543) (lf 1004418176765280294) (lf 532543) (lf 532543)) (node (lf 108807751456828358694338600) (lf 1098976173398310948) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506487)) (node (node (lf 1564815) (lf 9150404814656219037748) (lf 1564815) (lf 1564815)) (node (lf 120410282221707) (lf 111057050468426) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315731) (lf 1044926380263669798) (lf 16846315731) (lf 16846315731)) (lf 3309929)) (node (node (lf 1581231) (lf 138551887888456) (lf 1581231) (lf 1581231)) (node (lf 133605361344659) (lf 891803990382395404) (lf 133605361344659) (lf 133605361344659)) (node (lf 1121531563521933496) (lf 909835983628353606) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 10940022812))))) (node (node (node (node (node (lf 90119) (lf 100066497314856) (lf 90119) (lf 90119)) (node (lf 1974465) (lf 117661435084876) (lf 1974465) (lf 1974465)) (node (lf 2007251) (lf 91266713174028) (lf 2007251) (lf 2007251)) (node (lf 8389615707) (lf 1098987168514900038) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222791) (lf 105562780467216) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 860285395295158292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7453286327881157722132) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 10268893333) (lf 138548935098396) (lf 10268893333) (lf 10268893333)) (node (lf 1564859) (lf 1044940128051331110) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 1044936275599491108) (lf 136905372803301) (lf 136905372803301)) (lf 3522875)) (node (node (lf 2214830097) (lf 7600959377255090946100) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398221003) (lf 1099000918181838922) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528306159669) (lf 891813885987192874) (lf 66528306159669) (lf 66528306159669)) (lf 3260781))) (node (node (node (lf 4765048839) (lf 1135006073083625524) (lf 4765048839) (lf 4765048839)) (node (lf 102816619585683) (lf 119860592590926) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 945864778902454284) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227619436) (lf 1044956066809086040) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10134659219) (lf 927825091356852248) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 1044957719029415956) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990885) (lf 9002902902068126203924) (lf 1990885) (lf 1990885)) (lf 3178773)) (node (node (lf 12550643867) (lf 1116994970222805032) (lf 12550643867) (lf 12550643867)) (node (lf 15369609417) (lf 14966161450) (lf 15369609417) (lf 15369609417)) (node (lf 137454927306954) (lf 120952453791780) (lf 137454927306954) (lf 137454927306954)) (lf 3244363)) (node (node (lf 1466531) (lf 112162400469046) (lf 1466531) (lf 1466531)) (node (lf 14765629642) (lf 127550328922200) (lf 14765629642) (lf 14765629642)) (node (lf 136905641205941) (lf 828760195219259442) (lf 136905641205941) (lf 136905641205941)) (lf 3449251))) (node (node (node (lf 109961364504710) (lf 1116998271643877440) (lf 109961364504710) (lf 109961364504710)) (node (lf 64325255864341) (lf 105013292728332) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 120953527566348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105591)) (node (node (lf 10182836929063844724740) (lf 109961363914776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 864792845495992472) (lf 122609103093796) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16443580645) (lf 9003056024455457079316) (lf 16443580645) (lf 16443580645)) (lf 3227941)) (node (node (lf 10537361557) (lf 1135019264605519912) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 1099000916571226162) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 801731999043043366) (lf 16175194319) (lf 16175194319)) (lf 3342675)) (node (node (lf 819750800901554310) (lf 9150485886046581620800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302198289) (lf 127558314983528) (lf 5302198289) (lf 5302198289)) (node (lf 16577880247) (lf 9003056040948131495986) (lf 16577880247) (lf 16577880247)) (lf 105564055560256))) (node (node (node (lf 9887797105876965343236) (lf 14631067738) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424633258007) (lf 6376062988) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605901) (lf 747678904822841364) (lf 68725718605901) (lf 68725718605901)) (lf 8658067577)) (node (node (lf 10268893331) (lf 98966515908636) (lf 10268893331) (lf 10268893331)) (node (lf 1532085) (lf 134155384815652) (lf 1532085) (lf 1532085)) (node (lf 15503777959) (lf 5905924132) (lf 15503777959) (lf 15503777959)) (lf 3506479)) (node (node (lf 1319063) (lf 109962840309806) (lf 1319063) (lf 1319063)) (node (lf 1908937) (lf 122608834773062) (lf 1908937) (lf 1908937)) (node (lf 7852679251) (lf 9002920926362240368678) (lf 7852679251) (lf 7852679251)) (lf 3514795)) (node (node (lf 10994736881380117200906) (lf 8855355999663247949896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470404365078690807826) (lf 91262015537164) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955257345633878072) (lf 9002956965054864048184) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 963859940656201752)))) (node (node (node (node (lf 286739) (lf 1335336) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 8855419052257054507084) (lf 1466419) (lf 1466419)) (node (lf 1810581) (lf 891810587452260364) (lf 1810581) (lf 1810581)) (node (lf 16980599027) (lf 9002956974950468698186) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187857) (lf 117657408552976) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 1004411578487455764) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 801722104780570644) (lf 1827035) (lf 1827035)) (lf 3318163)) (node (node (lf 101715631349909) (lf 864790088797028392) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441222253865320504) (lf 91266713640998) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1117024664621465828) (lf 945864778902454308) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440961)) (node (node (lf 4362346513) (lf 113261777895476) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212746) (lf 990907373118521426) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13724918087124272316468) (lf 990893079265738794) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3482023))) (node (node (node (lf 1368199) (lf 1080963977066709046) (lf 1368199) (lf 1368199)) (node (lf 8929061901273753084066) (lf 119861129461846) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951382) (lf 111056580591628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599005) (lf 134148204101720) (lf 16980599005) (lf 16980599005))) (node (node (lf 12013723795) (lf 6715425574329711493144) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 1099000914557960212) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 909808495837659156) (lf 1892515) (lf 1892515)) (lf 3293461)) (node (node (lf 12550627467) (lf 12885426216) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 1004411580500721714) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408036) (lf 1044956066809085988) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359055)) (node (node (lf 10773348927599102173218) (lf 8855401025763917086774) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 100949364644899552838074382) (lf 14966161496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298276040563618513076) (lf 7748542335944778924082) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3219847))) (node (node (node (lf 1138699) (lf 13690830883) (lf 1138699) (lf 1138699)) (node (lf 12416622771) (lf 14965571596) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139083) (lf 134148204101644) (lf 138003542139083) (lf 138003542139083)) (lf 2056439)) (node (node (lf 10268876947) (lf 9150503878454858579992) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 6376063012) (lf 1531963) (lf 1531963)) (node (lf 7449944167) (lf 828753594659684388) (lf 7449944167) (lf 7449944167)) (lf 3162407)) (node (node (lf 14832345237) (lf 14362001448) (lf 14832345237) (lf 14832345237)) (node (lf 963883583378350214) (lf 122607895248952) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040911055) (lf 9002812839971183280166) (lf 16040911055) (lf 16040911055)) (lf 3227993)) (node (node (lf 8486322024707295297670) (lf 8855355995265201438784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583932433) (lf 134148204101727) (lf 7583932433) (lf 7583932433)) (node (lf 2039929) (lf 891813887195267128) (lf 2039929) (lf 2039929)) (lf 810737552788455440))) (node (node (node (lf 3154255887) (lf 1117024659922944112) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 127556167467020) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846287716428) (lf 747678907909849108) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 8658034753)) (node (node (lf 12282159251) (lf 7896107269240841109532) (lf 12282159251) (lf 12282159251)) (node (lf 12953493661) (lf 801731999512805414) (lf 12953493661) (lf 12953493661)) (node (lf 66528037642313) (lf 828760191729549348) (lf 66528037642313) (lf 66528037642313)) (lf 3277107)) (node (node (lf 1269911) (lf 131953073193006) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 1044957722384859206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395719213236274) (lf 990883183661350950) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3260771)) (node (node (lf 61026049810471) (lf 113263120072776) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 5905874956) (lf 16309215443) (lf 16309215443)) (node (lf 141303956283625) (lf 1098979471933505592) (lf 141303956283625) (lf 141303956283625)) (lf 1134996726496591896)))) (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (node (lf 32439284424723) (lf 138552156323916) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587207) (lf 891813885987192844) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 1098989367538155594) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319057) (lf 138548129792016) (lf 1319057) (lf 1319057)) (node (lf 66524816023607) (lf 105013293285396) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 8117396136133673811988) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 1269787) (lf 1080962874132037672) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 105015708942378) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621449416) (lf 1098987168514752548) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162439)) (node (node (lf 12953329817) (lf 136351522422836) (lf 12953329817) (lf 12953329817)) (node (lf 59929625469003) (lf 115455969452114) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712114419) (lf 111056580591658) (lf 16712114419) (lf 16712114419)) (lf 3195253))) (node (node (node (lf 11208417415) (lf 963872585778118714) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 115454627168268) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153060609606975708) (lf 1099005860212736104) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161436819) (lf 7084369463003828371480) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 14965620772) (lf 136901614297269) (lf 136901614297269)) (node (lf 1089999768121016482) (lf 990873288056700948) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3490073)) (node (node (lf 1286173) (lf 963880277192015912) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 990896933328093234) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314358860) (lf 1099005860212703268) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3260753)) (node (node (lf 1368103) (lf 7527136375461634375738) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 1044956072647655516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 9002956961756329164850) (lf 8121147479) (lf 8121147479)) (lf 3359103))) (node (node (node (lf 2885902347) (lf 13825761358) (lf 2885902347) (lf 2885902347)) (node (lf 134702322573461) (lf 122607492284428) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855771) (lf 891794094777729044) (lf 138003407855771) (lf 138003407855771)) (lf 2023663)) (node (node (lf 810733705035423890) (lf 131951596797976) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11585104751532957909018) (lf 122610311200804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040927463) (lf 91265370996772) (lf 16040927463) (lf 16040927463)) (lf 3162411)) (node (node (lf 778273) (lf 16912449576) (lf 778273) (lf 778273)) (node (lf 1646665) (lf 101162318291000) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 8117396146029278461990) (lf 1974385) (lf 1974385)) (lf 3440987)) (node (node (lf 57728185999397) (lf 117660629778496) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396716463577138528272) (lf 828743699054886924) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 66528306077753) (lf 9002902921859335503928) (lf 66528306077753) (lf 66528306077753)) (lf 1116982327450206224))) (node (node (node (lf 5301723143) (lf 83572547584016) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669479) (lf 14966161420) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 9002758786880050085908) (lf 16980353243) (lf 16980353243)) (lf 17249018097)) (node (node (lf 14429905047) (lf 8043699236229295472668) (lf 14429905047) (lf 14429905047)) (node (lf 2072757) (lf 1004411579695415334) (lf 2072757) (lf 2072757)) (node (lf 108807751488355205487820872) (lf 990889780730806308) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408183)) (node (node (lf 1237135) (lf 7084369478396991160372) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 1098987168514957382) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443662515) (lf 8560280133385698639910) (lf 16443662515) (lf 16443662515)) (lf 3211625)) (node (node (lf 11745419407) (lf 119860189937736) (lf 11745419407) (lf 11745419407)) (node (lf 16309182611) (lf 134148203511820) (lf 16309182611) (lf 16309182611)) (node (lf 1153058410315284712) (lf 1044936275868319800) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 837759151358033948)))) (node (node (node (node (lf 1409392645) (lf 963869287243235380) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319406406267060242) (lf 8043744299713359953998) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48934106488855) (lf 990893079265738764) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298289549712696230074) (lf 1044950569250914386) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 810731499300388888) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542185) (lf 990873288258060308) (lf 35737953542185) (lf 35737953542185)) (node (lf 942115) (lf 7748524305053594992660) (lf 942115) (lf 942115)) (lf 3293453)) (node (node (lf 3959644171) (lf 12214255656) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 12818513962) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1098989367538040868) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 319523) (lf 105565330604086) (lf 319523) (lf 319523)) (node (lf 6241755149) (lf 120959097602136) (lf 6241755149) (lf 6241755149)) (node (lf 139104933028069) (lf 7305739413381651562546) (lf 139104933028069) (lf 139104933028069)) (lf 3342709))) (node (node (node (lf 13490069639) (lf 963875884313002048) (lf 13490069639) (lf 13490069639)) (node (lf 64324987412517) (lf 136355548954736) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549287205854838808) (lf 127550328864780) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 974959)) (node (node (lf 29139004497941) (lf 7527136356769936703512) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703129) (lf 122607894986788) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047258149) (lf 8560280123490093989908) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 51129237020685) (lf 963882476215304232) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 105015306715186) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 1044926379994726438) (lf 7449927727) (lf 7449927727)) (lf 3195219)) (node (node (lf 30239321546759) (lf 117660227125306) (lf 30239321546759) (lf 30239321546759)) (node (lf 5302231113) (lf 122610311331932) (lf 5302231113) (lf 5302231113)) (node (lf 16712130791) (lf 1098976173398622258) (lf 16712130791) (lf 16712130791)) (lf 3473791))) (node (node (node (lf 111061010333835) (lf 14362001475) (lf 111061010333835) (lf 111061010333835)) (node (lf 16443154581) (lf 122608834625548) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029675162) (lf 990873288056274964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1958079)) (node (node (lf 3691192343) (lf 10469310492) (lf 3691192343) (lf 3691192343)) (node (lf 16845856923) (lf 7248535588) (lf 16845856923) (lf 16845856923)) (node (lf 16040911047) (lf 1098969576328445988) (lf 16040911047) (lf 16040911047)) (lf 3326251)) (node (node (lf 188431) (lf 6715425586424339398702) (lf 188431) (lf 188431)) (node (lf 7047159881) (lf 1004413780866187334) (lf 7047159881) (lf 7047159881)) (node (lf 16175194345) (lf 8560181054193896308774) (lf 16175194345) (lf 16175194345)) (lf 3244381)) (node (node (lf 1333122668064743460) (lf 9150666030031676768320) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 63228026216531) (lf 81369766199308) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445950943288) (lf 9002920936257845018680) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 810737553325326360))) (node (node (node (lf 11745239183) (lf 9664004112) (lf 11745239183) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 122605478903828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 81369766379540) (lf 16980353229) (lf 16980353229)) (lf 3162371)) (node (node (lf 48932092846101) (lf 117658213859356) (lf 48932092846101) (lf 48932092846101)) (node (lf 516155) (lf 105014501244966) (lf 516155) (lf 516155)) (node (lf 108807751488355205487591464) (lf 891813885987192868) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522871)) (node (node (lf 1826959) (lf 7379562419573154644020) (lf 1826959) (lf 1826959)) (node (lf 129206375243915) (lf 122609103208522) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846315699) (lf 9003056034351061729318) (lf 16846315699) (lf 16846315699)) (lf 3342697)) (node (node (lf 1433745) (lf 7896134317226884448332) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113170) (lf 945847186716147724) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1153058410315186360) (lf 9002920943954426413126) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 10469531676))))))
set_option maxRecDepth 524288 in
private def p25644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118624784609da30af47684e69892239a2367c1a70d9d39be1848e6e9daf3ad406b46b58f4e1ad276ac4ad0b5d1bae10d86eb0f5a1e542c746d38f4e1b4a75dc0ed1d751be63d386f89da7390410d43558d5e1e72043c03b09ce0d52041c08701060072768c3090b8603ac1414ecf9d8a158a44cc2ab05262262766c0ed1d793b2e0c4811902813b26098807b03011aee0a087150d753b1e26e85129d8b15142a184b69d870c24075827e8f4b1e9c3d24ec19d823b0c451829711413b0e157829d12313b06158829b055a22da75fc02f00893ae6323864f0c6d26864d08eb89d7b12442e4834308613aee2488e471d66172421846df8e121b7a4d0c9a105560a5449049a192660a644d04eb9917a22ac14988c49d6f3ac47594eb5802a0112759c02f03993ac627284e10cc5086e0d1821a903b19d440e4eaf850a03ac079804a9d5b01bc0fa4eab8cce162c3144ea980a6147c031897d92fa3a8a753c5510a9a12da752c41708813a8e0d0805303cd390e21d89f2930b10e421b89fa92fb396c34b48b59c8622d44c28977055e25f24c2c295053a261245ace43116a22bc14b88b09d43193c32285fe9d3f03b42174e9d813e008c1248e6b1d37399406346af8eca1aba74cc5610abe198a358c7090d61187e25584ad0c3d3a5e25284a70c3d391e2738e469d2b19ac1884e938986147c0d080531cfa079472d86c29d2315a404e80c704363a3e74386a69d1b183c33986629d17124c24883549d1317b42fa86629d0f1eb43754e85816e0ffa135c30104d53a0e094812507113a0638586e18f721b82307c6110c1e12da73fc5230aa9072e0d281ca9c8f06947234e778a7a06e40fa43bb8926022c1dd4e738c2a0fcc22f415f860206e429e81f502be09b2738c60d02420b5a40ec5430cc51cae24783070c3a198a36bc5050bed1b3e2c080b704611a2e250872b0a691a0625f81b28c031354013833a8bfb04ac00e400b801613246f5449f8c02191c2fe44438cea18da213c7850d8d06c631283a30a69002e2658def0952129c2518b4d0362004c00c804f0016126c24e849f0ace15a46f08da11a0637b46c68c1d004239c436186810d9e1b5c0f38443059e355411a81d304c607140138dcf06c60d4c21384250509002e6f68d03036212e40ce800b0642147434583631b9e0e4c2ad84d10a621d0e250872b8f021eb43b4468b8a3a0e4c395400b899637bc25c8dd9183a00840058d5508861b5c34086c31ce239f411f8da0888706c46c6851f033a013c00984a9094607940f581ca801706c460e80211b1a147c265819d009e00640098def097212a425384a309a6074c11486c30d021b3c36b876903ce1284167800b063e0c8c0e28dcf1bc2098c1b18351046a0de46d0823f08120e84130881c8363132c6f784b9095212947398d03033a39dc6f6801d0e8632540118e7f1d02355426981b10d861b24340868b0ed21e6c73d8de908860c8428e84a09d03132c6f78e730952340c73b801d1cfe1d0c64a80231bda067425c84a50946072c6c681eb0a3e06d436186c90d021a2c36b879b03ca39ec02c8de9088737641d284429cff159c2b48de1016e368273dc6250b21110e221838c8e87132c6f78e731a0639dc254801d015636842b484b91bda1d0c73d81af833a06ba3a1cd031ce612a42518b4d169e074c6aa81cb03ee1d0a73ec19d004206d273dc6c90d161e6c2c88625081e37a273cc51d0a6139de2548249047e325471f8da09ceb147c2984e739ce6340c0108c1c9ce739cc01781b11aa91e163d087848363067c25c8d0303a606c2739cd03002a00940188dcf1bda1b0c34087690dae1b3c0178d55033e134418f84cb1bde12e425484a703a607141318d8d0a3e12842b48da1046a0b3c0f3805318391d0e254801d014e043404b804488871d0c3cd84430b2218946f44e71899237ac0ce84b90952129c2518b4d169e39ac11481b5192a074c11b80ab1aaa08cc118802f04f2072c16d801d010606040a5810d01ad39be2e680f705051cae6f684c91bd612e4251804f0642156c73785310e560dc2737c01307520eac1a88dce9cdb043408381809cd7131412481b49cd3173407b842e8887110c2268de10646159c04f83ea9ccf0324732c6c90d5b1e343564e6380ce0f2429845e98bd217bc33147a9827e0e8c035453781c216dc08285e50a671adc3b387a8892f184c22f410f8a6e125c29941098212043c06b4109814e060408480d69cc314741cb85349cbf12dc2aa85730cc5394624c84fa814f02a405381809c831bac3d687948777154c1dd4005834e095c7204001800a00047284e5d89260eea38fc7650e3d1c8e3d687228e2f1a0438b4e5b8f5a1b5a72cc7190e49395e18a82cc9cab03b40c04e538d161d0a3bbc4d106711a1634287768ddf1a2c37747198d0a1c62728c51d06e11c9e39387a10e81393e29a872b8e461eb43c0468f8d1e1caa726c7ad0d9d1bb637686d98f421b62725c0f101ea0072724c0f301de0072074c0e901ce0072723c03b03990c4e17e83129c8b3914151828b053e2482722ce4513420a344994e4585220a9c48c4e439c8639141548291116d391672189a1051e2312721c2a305160a8445e4e41815615dc1184229833a06c20e7c1a5095a08a40e74e3f8156007271ec3c5140538ee1e683bf111938e61e583c113dd) (q (ReplayFast.packedGroup 6 0x3dfc1828f8b0526260a7c5cf7f12293e267c48293053222c27c4c89f052a243a7c3cf7f06120c144cb82c915e60a5c14d890e9f0b193432d85f69f0708e411e8af315023e0608882c69eff3dec576830706120c145588239047a08fc5798a8116260b1c16480d31efb168417d4f7b860e0c247bd4b07960e17cc5894f7b845e3cdc2bb8a81162609245584f798586035408a4f7786120c2c7bac02f038d3dce17f86090ed53dc638987709edf27e44f783c911113db644783c7144115fe1fd84328af715fc2bd462b8c1218aa7b5c02303593da62cd85ab1d4d3d9e0b784628943394c2504f658266187422f4f638ce616842fd407d80f601f400e4123824a048c7b0c03d00391a8e35183109ebf046430482d684db16ec072826c8447392400e822305053d7614e80df0b7209b27adcf5b1bee176471b4f5b8baa17746fd4f5989de254a7abce4311b2231c21a88d29c8726147218a349eab088c774495d89de25727a9c5b70bc13d4605a80b103012496492895b1dee23827a7c3ed08553d3677480eb04a60452787c895078628aa785c0890a8e3c3a0e7c1cf1e153d2e2a9808b07793ca60728f2885b30b647a4c7030e193d1e44a8a2b078e27ea28bc895147e0f3c50a45158a2a128c28b46fd81ca16ec0b186fd04d53d16067801c9e870fb42174f3f9e7e04b41164f3f8d9e3cfc1174f41920a11b450a4f3f8afe117a79ec0ef04fd3cee0db820f050d034609180d102a13ce607081629e6303947984f37815608b279ac0f708613cce07684309e63122c17f85bb042209ac797c6ff0ee13c9e7938f2d87da193c22f4f2b890205bc7574f298b7609aa793c3ed08ba10bc1be8e4a9e4b005406b46958d2a0412791c12d03013c8632286491e3f118478ec1711cb91a5635a86949e3705c4230468d8d1a1b7278cc5650d7d3c5e40e801c9e2b20740224f1389c60d4a788c0eb02293c3e1a083bc82870c4c0a186898d721c4206ec5570419036e06e80db04361bbc3444f0d8246049400e4f0b84f208c2784c5351e0f1a843c54f058b8a198a2bdc57b0cc53c0e2a081f29e0313f477fc6850d893bf633f86c303693bee08c81429df3195c0fd4ef78232182416c4e558922395277ac3130c563bce3c6870c9de30fd400e4eef8d0a1e0a776c60d06d61122775c3110d6e0412774c0eb05053b9e2cd86369dcb03ac1424ee3805e072a770c5490ac53b7e26e81ca9dbb1a8c1894edb81c20412764c66b06253b062618ebb9db23ade21385349d5f064406981509d5b04cc30e84609d3b0cf41de865708613a560c4867106251a8e35187108f231c4c3c846b78d6e1c42748c81d009139ee102804c9cd715040fa4e3f89ba3aca4d0c607088d2076015802d03011f06068801c8f7f1a3435247bd8a8e0ef23ddc01300891ee62a385628f6f0cf421847b5816e160411947b3834a3aea3d7c3091d5d1eb60d28eb68f53068c7484537887214da3d3c01f0f511e862608e7a836313040d8479b834e38fa3c9c48f1d911846308881c8f1f0c0c75647779d8226823b3c2fd1d291d960ce8e9c8eb30c7c3bb4715804639aa340c19d0d011b5e2df86d6835b06740d641f3860607ca0f3c1a103cd07a60d081e883cb06840f24335863e0cd219dc31f067509b6180826c838b067c0e241c3833e070a0fac30303e90dc6190837084d30c0413442d585fe0b520d9c19d036506d60ce81b4843f068c10f421d83460872188c2fd06210c3e17e830e861b0bf418643e986460fa219bc31f066d0ce618f833887cb0c8c1f243e786460f9a224c48908911c4e38a87128e0f1c5438346ff8e2a1bfa374c7150dd1058e3b3816280531d9c01446b98ece1ae2384c7670eb11a8e3b386a28d6f1d9c35b40118e120042366c7090d991a8638486a08de31c24378468d8eca1a323b1c7650ec51ce63b287388d3f1d9434f47458eca1d12348c78f0d211b963c786e4814b1e9c052478d8f6a1eca3aac7b50ea91c0e3da87028ed71ee43b546938f721a4a3a4c7b90e911cbe3dc872e8e031ee438046f58f721bd23b9c78d0f351d863c687608ea31e343a8475f8f421d7a39ac7a10e691a6e3d0869a8e9b1ebc3a647338f5e1cca35fc7ad0d7d19fe3d6867e8e7b1eb439e46438f7e190a3b8c7c10c851dbe3dd86428edb1ef4321476b8f6e190a2b7c7930add12863b784a08ed31db425046c18ed6128235fc76909411af63b984a08d4b1dc425041638d82058a34ac6bf02c51a4e35e8162814b1a9405240298d2a00a2348c6930051004634880108d1b1a3400846898d120042343c68700211a0e34180108cff19fc00842d785fe0b5a16cc2ff05b1112e244844a888f122422344238916108a1d7c48d075d38f61e58e3c86df0c841b7437386420dca1b6c32106d90fae19183ea892f123c24b4eb3834a3aca74fc4911d3d3a162c08e849db3130c73e4e7185fe39c2300c31f0c0139ce2478e7283f70c2c0fd445b891e116a1dcc49307710ede24983b6877b124c1de428186120a02142c30905090a1e184828685c70c1c17141cd834a07320e4c1a5039108b60d3822c8463069c11841c7834a071a219c491086510c62488430885f1244217427f861209fa141c309050508d60d38234845f069c1174233834e08ca215c491085510b6248842c88c7123c231445f891e117a22ec48f08b9) (ReplayFast.packedGroup 6 0x105c1d58491092627fc51283251c850e5e02a901916de0c7c00080fb0922123c2228b951d0a102459e8aa70346090404e801f027e032435386ab0cfe1a6c0128065011e0112198c0010c9619642478ba90bee28ec248848f087228ba03bc0311d1500060008b9511a62ea420b901916dd00065e3901b1796130403b8b830a3a0c844698491091e3a142048b3d154e068c2b4809d048210045dd83970f4240643ca879d16de1c8c35f86af0662000406350198922124c80c501b91a612442498407172a2ea420b8b6f203300c41b1834e964b0c9421a89f680ef01dc5ca9017164a102455350178922123c2498389070e006480ac4b107fd2c961c88a73003e2c940298491091e01dc5ca8e85167a02741d28bbb027e01a434e86ad0185404e2bb823280ef234c5d4841716de0d8c807407380e601dc33f4f7b8c9619645d485f71ef53bce7798626a02312442478e84a01f12442478493069a0d3c2558013071d0d5604e8569098a008c06383550b21236e44d88d508d6236a781c0791e05234e469865d0c96158a7b6c49309223db44f948d3a016234a806c69b0d0d402e2488493144228cc1e283c913e6010c44750098ce20c3a469c49111a5401e7798628a00b10d44a74e438b9e124472140ad815a0ffa801c43913214006131821a9fff297c0438a529ffb00c41a74ef58cd6181c77a4ffb848239c27fcc6770bfd3a3e04e85690482031c747821c9cc7398c44a4ff78d5e1d14063843907d13fd601381c29fe713747ed437380aa0e641b94ff18e060b5a376c21d0dda3e1a57dc39b00aa147457d4fef89b60d427f6ce671db13fae33b85f71fd3195c2b14fe78e863f7a7f2c5d508793f8e2c6852b09ed3f8625d8fbb1dff3bfc1144fdf8742156c2984fdd80aa0e6c0334fab8a3a156c7d54fd980aa14747ec4fdb84de07327ecc39b06e13f5e74d8ed89fab004c1c54e4f80aa14741cd8e4f06e13f4e0e081b49f030c241828f809fa3086c0e0ce870d8506fe0cf81bf03821efa0a1c18902850fae051856d07d53f3e38987aa9f9b1dcc3c34fcb843a1bc435e4fc98cde0c427e3c44507d53f1625684a70a253f0e10485109f83175c2c74fbf8a3e06c21b9c44506e5109e21385309f7713442ad8fba9f7b0c2c182820c9f770d6c27d4fb989a213ea7dbc4bb09a20d6c2ad84fb1dde14c272cce5906e107867bb81e09f6b1b7434f8f929f6709140d94fb18e3e1a92081c53302053e267c4890c9f5f12c42d74fad80a6019a7d5c3930a613ea677f84fa9f47147c35f4f9d9ef6281a7bfc52106e13dee50a843911952c0e25e824116053d761f48f019ca61c72749c4bf1e021a02731c439111d2c4e246807902c52c3604e823d1ef52c0e2b48f9c95ff1d143654ae99c7627bc1e18888956319540b984071503103422f4a518a1617da0f0cb0d14a23e8c5588aff16062ba454081e1046e3b6436387850362097c5894aff95d2103c5404afb8d861b2c36387230d3e1e14731837095e7134419a4aed80620d4a574cafb1efe1b0c74386c90ee6078411b8ab100461b2c35780c9018e3ea45748aff16252ba6574818903c208dc74985910b1e19ac157831115e61c3c12786f915da3d7410d4fa995623ea458184c5081a2c4a7bfcab10046078411b8f7f03693ea6558819d15fe2c4c38a8aff16263a4c0f082370d921dcc7d44aff95f62ac401181e1046e2bfc586825b09862bcc07f8f949f531e845864f9d8baa163a574cab11efe3e745898ab103c208dc5748023036a1b2c3578afb018e078412d8af301fe2bfa7cece931562078411b8ae9004606d436487730d961abc7ce8fa89d2715a47498aec9f532ba457d8ab10046078411b8309060a163c0638fa9133a0c9457f843b13352bee04f809d15f63e9c5764fa983c208dc2c78ab10046031c7d4829d15e53ea6558802303c208dc18483050b1e031c2e780fb05953e767ce8a509f4f0c1c1848fa5816e160411a4f9d87422c3275bc36706593a4e18383090aca159c11a80b715f52ba65288a8103c22c347d18ab104be2c4c262825315da08dc76c8f9d1d6e1b1c31287850a622ba476c86cb0d3e1b0c72d80211d263a8c0298f9305a214f403381870f1e050435c86e69d6f3e8c55881e1046e3b647ce8eb69f47147c5744fa18f0a14ba0d6c1ad1f3f3e0c0334f9d8746103c58146e98dd21dc27cdc0c706aa163a7ccc577045d3e4e02980689f0f147c7514f838d361b1a7bdc0c71cca1a02583c023018e39940d94975882217ea4afc64d0cb617fa3d4c56d01460fa229ac0ff018d07861838309060a2c1c55881e115da08bc3678f371ef615dc57d8a8112ee2434589876501f60aac7c941e195622c1c32683090cb60c140f08b13047e25dc486853515e60ab42fd89968a6b0c24583830515620784589823f058e03ec0888a8100461ea20f0cab106120c147c18309160e0c2c4af830712ea2ac47c38a51161a2ba40108ed903c6078436586c70d3e1e1429a83a3081a2c0a29ac307060a14d403486211f2f04dc17d4f93858e2bca7c5cf8505913e1e5588f7f89862c32583cf8715623e2c7bf84bf098a2c1a7bfc309060a3e2c163811115023e4c558802301f63dfc7cac0c70d5a1b240da4f93860e0c2404c809d045a2bb27c8c4c50ad23e3e2c7879f8f3e3e3636681b481bb023c06e4f8b95e6))) (q (q (ReplayFast.packedGroup 6 0x29a2745c3c112952f2e25f8a6316f62f2c5cc49ed8922124c4f64b8184de0b22578ce6520052a9e745901915ee2b0c25f802f09d601ac5b98b1b00a6147c7ef87810f16396c36681e513fe07ac11e8243038e2bc41378fa2940313d42c74535813e14d203bc4eb099a134c2688b8100ee3f9c5248a01154e3f4c5784aa789d6133426984d100ee3f9c52490011f463edc5534fe789a613445c084cd15ee280411e824315e23ffc7d14fd3847e2a9e2088aa695e312442498af09f6f2e041228a00970313442698b811fce134426984cd1fa63edc800d01915ee3ffe0178fda9fa7134c26884eb1ffd3ede26884d31f6e2a9c2ea84950936163c3ca8e87099a406457b8b2f1d6602748004fb789a2134c7e984071f6d3f4e7f384d109a6125424d84cd09d62804593809f0046406457b8eb304c609bc5978fd30435400e01180c69fcf134c26884eb1fce3ffe0358e8a95e32cbc0438af09fcf05ec0b680bb022a13442698b811f4603fc32c84eb0c9617fc2ee88d89f6f12442498afd010e2d8a7d1c49109262d240438af49d1712442498ffe940312442498a00972b074c1144b538922124c7fe48b3a00622ca593c411149301ac5244b1d8eea13da58cc1a109763e8a518c23105c50dae051856d1f9501ae0358a7f06d601ac0008ab7081e2b5c2048acb15a228c42088ae6946312ec2ea85671f7e3f3446945298a5213da469c6250b191cb628f8fb686d701ac57042578ace163a035c36b000201ac3968aab11a6095c2048b9891a7124424984d309a228c212bc48f0926067425f8b1904ae14641c3839111a6008458e82290d961b1434f86851f5a13ec0478557064a3dba58ec1d703a62d648108b109633014c01084bf091e124c34b86c3045227fc0eb81d3046e2d6458881111d7e023c7d68063072204dc1c4801901ad095e1918e5b0d7e3a8c2b68567059e2d0c12b8bd091a70d5c8078b7306ba2eba396c06b00021cb44698a9506462e5428f8021097e06747ef8fe70f021e2c2b2856d0ace396c3668a89155e3e1c1148255059e075c0e9822f151609bc54148d38e5a01ac28f805306d6008400084bf0cba192c80b83911fbe158c3c087890f16396c34f86cd03ca3eb411481eb011e075c469820c8e5b01ac1b58b19091e124c1c384ab0712006400980010742147c25f8b1d0e5a1b1a58ec51f004212fc1148ed903ae074c11b8fdf00a61e043c48e5b0d3e07947c981eb026e072c06b811115e92c661c8806b0a3e008400084bf16323e4c350878b1fbd2c661b5806b074a0e4428f80530042000425f865d0c96158c2ad8fdf0f021e243c58e5b0d3e1b340f28fad045207ac04781d7041a0bcc18a8b53203e2902542c31504191cb63c28fde80d70dac5428b2700021cb425f819d091e124c035901707120e1c58e80130a3212ac7458b1b09a20c8c59380010cba192c248848f0ac6156c7f38a0907be283a035c021164e0004396840f164601ac25f865d0c96158c2ad901f021e1e2c366822903ae074c58c8aeb20430c945b7501f891e11ac51c472d8746103c591406b804212fc24784930e5a008425f82291db2075c11b8b19062a01aa396c6cb0d8e1a7c3c28069009e0e3c28c8fde80d7008425f8491092608a40e98aeb0222021c0178b6f008a0b3458d8357011e173c268806b0d32156c396501d8222035a80dcfa904513dee051821c9cc30eac1984bcb9f562f1e1d587810e463f625d4d01915852a8625f822894632dcc0438b108e530444022436b8e52103c1b54a0189a613444f6cab3010e2b0a1b5c72915222804000864b0cb227b42068aaf153617dc2ea840106d6105c54a49ed86ba2a6a394c72913da2a845188a90972b124424984d309a22a0c0438a8e94630e6455780010c96196454d85f70baa2e541ae8a01a0322a3a4f6c72914622ea44f683990812000432586590bee28042048b25088a2e541ae901916c52c962478a3a9403123c5c68445147527b6518872917520e642048001164a17545c6844513da123c2498bcb140127b6222848f09260c945e389ed17970eac80c8b66978f000480c835b16cd2c96248848f176a2e742228a2f164a28325ddcbbb0bae17545a74bbb976a17745ae4ba980022e1c5dd8ba90baa2dfa5ddc64b0cb217da5d4cba900012d7e80c8b5e97532dfc1cf835f172b27ec5c1c32514290cce1f083330cfd2e0624884931602021c5b34b6f82222cf6017804a954f12442498b15010e2de2056c491091e02b2539c0ab046528c63948b8100022f0c325865908122e442fb8ba30baa29cc1ae8a3094e70dac20b8a31a0322daa1b5c491091e124c51889f5144a0c941b58a0a8e5305b40ba841115422a440a88729155527fe25f8e7c91a70c54545472d8d0a13da394c729080e2a52394c51d088a0dcc39687290e461b7c729878107d62a242658a850aee000425d864b0cb23e1c73082cf0c42095411785af05f60aec2ff42578aee02ac12b82328d3712444f940018002101c5ca8ba908222a9c80c8b6f082e10345dd849102da05d45398151072f04fc47f4331804e135419c4001800229cc1d08bc68003000407d864b0cb22ea42fb83311ef60c944c24331979629cc5d486590c9617dc19883971706194c248869b074a2eec5e386370c4a28da34dc491140d0e5e80c8b6f00020e5c5dd8401172a) (ReplayFast.packedGroup 6 0x1dbe0d281a705011d563aa876ea14b135c28650a3867a42427d1c54f1f4542861f9902aa13f10bc21580f506a142760d38581096d426e73482caa13308947745097848233d284ac4c30451424e72584308bcf0fbc74f45e38bce18e42f1509187de10aa755c63d1d5542263d2878d0b164222847c1850a6d40368068068a11b25a41e1896aa11703dc1434f2f8c92195c2fb4cf1857617e2646cc8d19e23cbc69b50898c4e18f42f05087846a0982797c241049233e22ddc3010b763cbc136508593f210ec51f44238b6e108a678cc8d18c132166428cf0a1070f144ea50818cd63baa83fc0b3030114ce08285330bc141f607b82849f433e843634ff589aa3fd283dcc69047e31da83cccb9047a36ea83bc0b320a141d60c48766a0e71d54386507189023aba837c0211f5a3e0c114506d817e0402835c023045141a62e78514a0cf19bc77548c38562230a832c0370399418e162804c9dd7063477550618482314a81bd0371a5133c668b8c57048233c282fc7b5050d41761f8801ca0b711ec31b505982660b8a82bc03b039541560c6905386223f3c2f249af81c2037c4d7505185b608ca827c6670b161782826c0130095412e017802d050d393e2c58e4e8e3f090466646d18da21c7c3005049865e108a823c0a701ad41162eb8e2ea0873d441ff4fef86ca00c47f75041815e08c281fc03106a108762b4809d043940f604e8398a0771e8c2f0436b86460daa7f6c0211fd93f5e0108fd68dfb122c37e50338b8a40ca7e0c4bd1f8136b60c78daca07300847f048d38982234a7efc4bb1fbd2c360118b0c839f00dc0e74f4d856a3d323d6cf770f593f4e0598fd29f0300841144a1f8046287a1b9c24106e5097612e8f809f7712ec7dd4fab89763eaa589c30316253bb60908eec9cef0c0c73b457f8b8a15fa764c1891d911c560ce87149617080c585503786be0d6c688503580a6147c0f25033896a392c00e834508613cd62e68f34a063135c26c86629d6f132475b502d88f240b2817c5b904d540b61f6902aa05340a44fb4f6fa0463dba815c12908bd40a644883c7144d409e27a84ef10210d3e01c834ea04b05bc0b38150a047408c1e383d11451408e44683c51125407e291838ea00300d40c04e3b9c76222c1e38a029fff3ffc44983cb11153ffe1e883cd14253f9e4ea83c713893a064d583c7134536b61868e810f1d070e26981c2990b321411f823d194d321664282491b5932367f38dc7049232327f3c23f047a331a7edc1e103a607445aa4fd382ea05cc2bdc57b04653f1e249808103013ede3f384b690eb06240c7818d10e91d063af8740849b08441264fa38a9612da791c05d08a20e3258ac6490ca218da502c6730bed23de0ca87931ec2123c79148f38b52127a36ec1891df501ce03880730d2e019a347c39307562812250c40117450e662b4821a866709241208aba83d32a9c18f816d02ea123c24984eb080e07a45348b8d00d6007c05d840d02a22e8c09f84a1162a0e645bf83891642013c5d781a1074601a447b88f306661a5a1ccc445073223da250c4eb00d62e8c09f835b094107a6203868f03d210345c841e9882213ac55384171492027c20684eb14921a3c36e820314da00bc56b81e91f4603ec192804a9f47007c7eb8bbe8dbb10345368491140e0e845df468f954e0d74248816d02ea123c232868f082e1b742088151162a281c2348a2e962b124447f46dd882e124436e468f88ca101c101816d02ea13ac531806b027e02ec0a8802f162a03ec347804a962b13ac2038a6300d604fc00f8203162a1ab43648acb03d227fa769c09f1f8d399e39e83e89797105c3d44b8184a208c25acc09f013a2cc258ac0cb018608dc04c809d15fa2cc456585770462090c1378b4a96230ae408a4afd8922123c2ba83fe95f315dc2d74aeb8046399c0d94a538e921e8a50fc243036527d612d8e5691eb0c545c0420384062c02250c32511e1080e27584a1040601ac52948ef88d623fa250caa7063e01dc2758aeb0342294c03588ef162212ec28f840d08022c5457e809f082e159c25083e891df13ac529806b01762c140b6817514a6054409f868f873e0c9447c4203954e0d7405d816d02ea080c5828a5302a20e5e09f88f084072a9c1ae864b09221964275840d0bee080c4fa8401082e2bf21b9c09d0ad23b4c5814203962a175458041e98c96196427582370492090c11e81e9162a2d745a3826f0bee0c5416441e983d22a9c11e824304062cac8088b4b082e2d6432e864b092213ac2b1855b1465080e553823d046e101c2068397081a101c553835d06e61a3c1018afc8d1f105c10184910d1e1b7619289f2840700bc1378045038e080c163468f89222c14503839d16210e5e05d849102da05d459d8b31082e05441cb8a5686e710342038aa706ba0dcc1378afd082e2c4458280bb092205b40ba815114a604fc1d188ef064a23d21b9c577081a008c2478493046208bc00c8015059e0dcc1c4838f064a12ac0248fdb011e2c145758a53162204fc7544373881a101c5538491091e124c1b98afd160a2be420b84450756287a1b9c5770462005420381c704022f2c20b900a83d308f41218237091e124c5a78b01166a00bc808857704de3f6c0e38b8d046208bc25581eb00320b3c1c78b2116fe148402c81e90dba1a3c2068ba306e6)) (q (ReplayFast.packedGroup 6 0x1224729876122ea2e6c2008bc1027e11c28bac4890916027c1f35173891a2ecc1af83d30ab62f3a1f5c40f07d53af61938ebc87d710241f58f6522e61224506840907d63d945d9848906560c948bd917517920d7c4fb5175881245d28bdc48916ee0d644fb517589b62bb4018851300962d162e08e9e87d710245cd8bb3179e45cc24683eb06560c9453d8b4522ea0d641af8b77179245e68bb83d9011e43ba8bbc557219145d62049173091a122c1ea83d3011e155c2ad8bc90a2244dc02684d922163a7c4f54b458e621cec39e86cd22ea08dc76c8ae487d72ecc8b983eb065a13245e4835f13c90fae2048bcf168a1cfc1f54b4586ae45cc246873307a6156c75b8bc887d72e6c24483eb22ea094c5a251758912122c1f383e507d602642b28233168945ce53d839f081e2f028b8c0fb087e2eca19bc48d09160094018833716ed015e72d805703ce047433f516f8792263a574cae913c9139e18485c30cc500ee01d84e68a0f141c28184b698272fc411f8c1289cf139c1a8516d8b9210c27c7c4ab094a144a2bec4c51f1d15e62be85790cc545ae2b985710cc53d4e0c7866f1ea60c42735c50b0ac52d3e03c8e6a969b2d3c5a681808f1f15040dc878ea2d316fc2de84b6a2cf16dc21c85e4a2cb0b0c28a5163857a3b928b0c5c10bed457e2e087b7867a1edc8aec1770779456e2858ff88847038421c84228c7318e418851598a0a142430750618ce618da670d06119c1455e0f08acd03a62e928aacda11bde08fc68151538b8210c21fec3fd08c53cc61458f30a2a3138c331491789de245a8a7c1a503f53be677c8286a29b063c1894e659f063e4a374c48d0606150437481f48183399406045e3831e178a76ec18f1dba024a885c049005600c41de50ef8062012237bc2ad22150556292838682a705540a986f684d71c3c38586f90e0243bc135514b8c8a193c2fd505f83561a2a07bc0f71e6a39a47e5905ea293168450240cb81d60b32062c1e90001000e06580030189432626d83650a2142a615582931175290651c8a4108d6240a0e7c0af039d21e60c58878a143171485450998cda4322848c5c5212141f62e39098a0af185485045e78b8a179a7fbc5cd20f93f2e27390568aff03c42bf407380a201ca4d2c1a31f95267604f8ff681b7037c06d491b923626944ce89d0934b0a4c15689a8933b0a6c4ce499b934a0a6c156899aa00b401449d51479bd6340c0e98d54934b269414989c6a28b13c427a89f89ae335c40eb81d519ad35c669481d11ae1450e1d08393183106b601081d3035945060ea81d719b144fe6ae81d31a1544f66ab8df103a6341289dc015009544e643587e90872217289bc4d70992144289ac1dd22671b4c38751318a460e1a84ed09d1cd144be00b804a929f25544a78439115138f68688f9d07822884468843914550efe71e83bf142544b61e58952877f38f41df8a28a257041435bc6b7061944a60179112a24f194432b8433224b05bc22f508f80ba38ce22a813480cb13c4847400d827e032400680649a6738cc69981d31af53a2e4a98e8b12814426884893aa2470ab446c499f933e0a4c15689b489c313840e4511ba236434a48dc94512560a5c48d5121813a3f5a88fc3a1072630ba88ec3c11455446e3c8855c933f277414d899ea23324bc48f829712a9445e1e2894a9eff01647bf47bf804e1efa88ac4bf1c6d444e27081caa22313840fc81ca9d27074c749510f8ad21642886c5670b21442e27885e29c7338e44f25005a00a2552884c8a908762552883c4f509e628620d6c05303593c2626181b29137147c0298f0900cd1a2644d8688a20b04640a1510398460e546ee5101898641ba2f1c66f0bc60c4287fc5b7218d38e671c89f8a1fb06343f450fb938a420e84189daa1f310c47ab50f793660a5446b455d8ce215722d1c5a30bf1226e0c68189113522760c68189113943d67a18484a1e728fc51583c513f5433e09690cea15f1eac38990ae8ee305bc0bb805f01d11bde37b902e8e0f0bfc2dc829104221dc437f870721e340bc877c15905ad43b623b86369f9f04a475745e39f9e178a875cfcf209d1c0e3818f5e9fe3009c0e246f79fe21bda315c52b0c553af675e84b6a1d3424c7ab4145817e0512873c3c3145143962c58667031e0a8c3b38f539f9e3d4a755ceab209d21e60c6818510f1421e1739086a1c716e414b90c6a1c3062486350df9d02221286ecfe7110d428e32b90a31f45436e21c896c9ef715a47bd4ee78ca2192477350d998ba00845ef50958042425286bc8c7078a2342828c65f0cba195c143818120a2197c32e80af20fd435665f8d2f047a3702869c6710621434651f88d7087228ca867c3f508c54336631824119f5432e2bb8230a19319bc4ed4c8f847e323a863c66f20a541563379054a0f341e469450c38946430a344c8c1030a23b20a2d0af0d120512862c9db13aa0f044e650c3894a1552860c46d08d6283285fc5ab162942f617182faa177148c1c550b981660b6c11650b7806a0d4223dc47b16293ca61088f28a13b03dc84e8286a16b11d422d50b382422c4a081c1030bc9428623c90a094a3192432b8a50a163135c28850af83120c4284cc2b5213142b625684b10aa942ae150899681e70a0c14080f30395429e8538286a1530fbc217436b83460daa853c16f05c5) (ReplayFast.packedGroup 6 0xcfc2a783bc86931234244848b145e289c3b083490ebe0214244886709164174517475f89121d7c4fb877b141a0f2c1e68a39041222423bdc48d0912289c3bd8e5d091628bc3b0834710ce11cc1bb83ef096d1dee244848b145e219c2468a2708e61dea3b0c4890ebe27dc433848d144e122c51784730ec20ef43bdc3ef1f451d862448867091a289c2458a2f08e605dc040916d0862224432b85c5079a0edc25b837714191d7e2448867091a289c2458a2f08e61d8c1f890a30ebb0edc1de805b13c11d3e1bb84b68e830edc1dc86570e6f05dc2194735876e0ee43288f1a8e4f116c22e86511e391ac657d8ed88937122c42e848d1442122451786510a8e3e8c51983f30796116c238c475140d11be30a8619096d0fae2a38e5c87b30f2c1e68a330412223a081c64102ae058431d810286df02041de436d8cae0ec4219410f866e0dbc2ad836d08e20f64087840107d5043e238810e87d712f45d08b1d16d10f661b68471066e0dbc1ec846f07d511c61ad835f16c90f661ce874117160d7c3b0436d866e0dbc2ad848d09160f641b683eb073a1d045c5835f0baa0f4c39a843c86db0f641b78473066e11bc1ab835f065a2e2c1c883a516fa0f94393836c88df0dbc2ad8337091a11bc5c583e50e7e1ccc1e983a114cd11be19b85d506de156c25e8aad0e961d443a6873d0ef61e5c1f284f70936103c2c78a9304922b221f5cba106be0faa1ecc33706de156c24683d906be1cdc1b783a1073a100453543d986de0f641ce847087b30cdc1b7855b091a00c41b18401174211bc3ae873307b111c62008ba086df2eb4358835f066e2ab43a5874f0e461cf43af83e5172e29d41c8848906de2e141d28bbd081211c409f8aa893c3022400e477d80ba00723b0c77d0e962ab45b2876117151df638b873d15e60f945b047358e6a1d3a1f5cba1171e2ab41f583e48e371cd438d46b1975a1ac423983370916175421e874b0e2e2bcc5b8836306591d8e2468489091628bc19e8a268ec32bcc38e8e5307c91ac62398357065912e61238fc088e70cdc264847309722f141af8bac89730d5c26484b909461d8456d8ba706b22db4576832b174e12243588b9308020fb45dc839d14191ac62b3876307ca2ee43a3873d081e1ac43ca8aa50046092404f858f0876031a3b0c55b06be0d6c1ab877d16ca2e2c018840117420e74237876117811df625c856706be2b3c1f289e10e8e1cf420786cd0f2a1df454c49e186be1d8c5d0477d804628023b1c39d0e8111ce19b847314e11cee3998724821f156c246839d0c4a0f4c3998783021d1cde1e987370ea22ab2398c6770ac51c862a3910a88fb00c41b1804a88e7129c25c877d08e6156c56f8a750e4211f43988aff13c511f639d847d13c91cee53a8137177a1cec24486cb0ec611c239dc02115ca39f45ab8237049208fc5548b41015608c41378b95161d1c86239855b14ea2b7c3be8137097212241b18b7115e61c8438e86cd0ec21cc44f08a4c8e630e7c4f08bbc88e71df425c848d08e62b141e987310e2e2bcc530848d07a61cc438b8af314ba1cec1b18ac0958b2b141d08a5c958b2b7c53a839f177a2784361871715e629861b18b7093c339f4124814f155111ce23989e513c229d44f1839f0e8e2ef4366840f15521c5456f49e1874227824f1ca75073e2ddc5de44738efa04dc25c848d09120e4419383d308fa1cdc3b089e308e629362388bbc88e7122439d847314d5278e2448adf15aa11ce31284728efb12343be8adf149a156c1d083d30e621cdc391876106de2b1419489e5074a11bc56a477d8efa278653a848909160ca41958b9b0e7a0f94530840114d60e744f083ed13c52e6e245874b1fca299a52ec36314ba299c58ec4d115e6175438b8b1c8efb12e439d877d073e2ef45cd8e7d0492103c5544b9b89721cec3be839f177a1b0c39e8b7788020f945cb477d89721cec246877d0d861b2c38b873915e60f545b8808f16b70d8c877477d89721cec010848d15ca2d5c3be873107aa023c38a82291552074c0888ebf161d1df625c802115ca2d5c52284a70946121c38b872315e60dbc5b88b851cfa08dc124823f15522d04055907702120ca41d990b68e7712342ad83a107a61cec39987390d9a1e0c3be8ed90a62043c24c858b09ed29c62648a71065613245e283a10652279223ec48908fa27da572c1d71f652ab62458fe486df1234244836e94030924500868087cb159c244848b07c91d06244848b0ace11bc3a083e488df12242374a7b8d8608a2237c62508dd0fae39e874a866f0cdc5e783a114f50cde19b8b5b07d62f2486481d715c90fae19b8b5b17360fac556848d091613241b38bb301fe10fc3a5874f0e2e1cd41e9855722ee45d45bb51718ea21c72864c33716b62e6c2468bcf0ab612ec1e987390efa14042ee8bb286db1234244851d06d90cde5cd848b21921cc439b87170ea20cdc8b98bc906ce45c28b9cb9b21921cc438b83370e6e1d442458af316ee0d8c8b8d17100952bce246848b15e544de1b38048a1932e6c246848b07a60f542ab808f22e62f242648367009a144489b90c9021645b48858a20a2f3075c50f5175891a122c19a84cd0a210dbe02a836e97372e6c53d4bc1891a1cdc1ecc3d9011e01225cdc3eb155a2e6c39b8bb306ae12341af835917922ddc26491789737)))) (q (q (ReplayFast.packedGroup 6 0x2a021a4c48b066e21740ab8349068e1d847908381096e278c5198675068e1d840ab8645006a0db4203902a86db0cdc1a48035068e122c3b0885d02ae3c841c084b713c628cc33b85af146e1d8c47f415789120d1c1b68157091628bc3238035076223542038e9e87631224158895082af0d1c244848b145e055c08789f682af0db41d887ab0e2612240ab83b51f9227621dac347091219ec51c83d1040a22421d8c0350b06190431d85e106be177a1b6c34706da0d24324848910ce28ec33b915f147227dc19b83cb07a22834448808107f21d3c72e436d8912122c5174349869200d42ba84b5068e19243238489091628bc1b6842f02ee1e5c72e436d869212241a386470c9200d42ba848b145e0db419e84a706590d2601a8575068e1924322834906ea1d847b2845f205605bc01a859b0b3a15dc323848b214228dc50388ff132226fc2368b3904220bec4d6831905050d261db83491cb90db639b83bc868f1d842b880350912121c1b68867076a10cc19e834707620f9419b84b706ee0cb2219c571006a101c3bd43b589120db44338571006a0cdc1da8741076e15d47d143b586da12242b880350b0619040ab81610c760cf44fb83b50b3a165c2f389931476235421d82a90a650ed61b683370912219c7d1836d091215c419e89f7068e0ed44338035090e39740be80810cc622442e083d11472126c25b8f8f0f710ed62b880350c9e194472e8177080e10ba1b6c57106da0fb4393436d8ae20dd41b68171076a3cb4219436d86ea0e042b8803507f20db43288573077a0cf42d589b100690db62b8836d067a0ef41f6912686db121c01a857106da0fe41c087b71363132c25b47b786ea16ae254832c86db15d422f816f02e60db48b54571806a1224243848b145e21743b08571146e166c30985ab1f463c7c1c084b70f6e0ef42718ab10cc51ede24580350ae228dc2448a2f0ec2184c0b8840708bd15c63b0848b091228bc01a89b109161d842448a2f006a1edc24587610ae228045198a070a56278c42e8489145e00d4243838107622914265916b096d28062458a33140e0f3c44780810a5612245178035077a19445de840708da40ac47f49e38912122c517854f13c60dd450383cb079e27cc447833f06dd278e244848b145e1edc01a45718ec2122c2448a2f006a15c447f82f510ba151c24d90570252278c31085af0a061ee24f1c46f096e0e042304571806a18843b081370ae21d8c10382fa8ec7095412f825b091616a451a8237091228bc17689d70ec611b450389b186ea1ede20387268ec72a7c5a88ad516720abc1568f6b0046027474d4571891600d42448a2f0c42151c09b857109361d8442e8ead0e560e048b482e70b5d15c62458489145e121c2ce857122d61cac18282fa8ec3103401a41458542051239ac4db15d9126e2638562886702040be8177090e198c2198347067a126c19b846e886710cc22983b68937214442583cd0fa911ce3c08e7488e321fc1e7895287f3153c1a383bc87cb45ac2ba857102f210ba19bc4cb0069043e32486470f6d040e162820c806b0fe401a810308e6122c0878337067a0d0442e83f507e600747d18383010a397219bc48b07da21741fa83f308023e8c39a83bd07062782087c3f9006a043c19b8357091a122c1b183671e962db45c983e50e7e1c6419a8601099a3b8c5844463825a00721fcc035020611cc2468857091628841b1838587da42447a7842d0c9e17240b78e4b096e0e1423143d988de0f6425b837b08b50f661fc8760806b123401a88570916288424d83d908e21d862e2909e8937040c23985c9065a11d47a1816f1e4d11c6246803510ae122c510810308e611bc25b83d9065a0dec85a43d987da040a01ac10308e20fb401a434b8a8e42c201ac10307b20dd4238803508021cd201ac10307b20dd424589f310ba11c4239834b06a600d424d434b8a9e0d2c72e80851de10f6624583d913e511c6081848b0ec227cc238837507b30f64503447189161d844f9810308e611c423181710937126c72e447182061c9c245876113e6194472e8081111e0f34238476182061dec3b086570ca20ec47b3842e8ec31d8c08181771cba11cc3b047638ef6040c239842f0c9e0d2472e876186ea0cb21a4c1710766118a081c10f08e61234244848b069228bc51381030ef61d8c1a389f713c626c4500842f0102191c2e0889107a21d824f1c4890692122c517848d144e1dec3b18347021e11cc32b86490a8e278c28885f6940312241a4848b145e1234513877b0ec627dc1a3810310ce043c2398e5d136210bc32385c50b8212dc1bb8a0d07961d863b08a3893631224433848b145e123451383470c1e1d8c4fb848702f203b42148e8d11aa198c51d843b0cea14345d3477b885a10ac0bb86570779040e2448867091a289c2458a2f069211cc0818763214645742164103866e11cc1a48489147a122c5178e6913621234513810f13ee1dec51d858b1326040c209832d074a1d044f18e5d010243ba4f1c489147627dc2468a27091628bc32b85471d3e429446a843b174d040e24480bb01aa235414e81028ef70d24244848b145e17042178867091a289c239877b065a1e5e1bc8e4a8ef712242458a2f091a289c1a485c108560d1c217817708e6397432485470a2245823b0c5130ac5040e21d81028ebf) (q (ReplayFast.packedGroup 6 0x19dc7354a4d8cea158a42bca65102e2934434885707921f52532c1ff102d29866ad8df70f23074c684455d8aba1e448044a5d9aaa074c6f54a53a04e13cc4374a4d8116154c8a7447388e640d2314c46b0c5129160d388c381aa0982099c1331185289e2a681fa9403089c17149e385ee010c16649d98cee142c7674423a2ce294c21149d593fa23c423589f689fb134c25f81d309f903061248715004603022dfc5bf09d126c63359007061d246626a815291ab06240c388869187069c30e82e2908706240c387d28fff043c3dc45a38ce6168a3dfc5c305091ede0c690d28f63314c63c823f19051eae377821e8f470a9415889968f2f13c48b347639cce1e523b0c16f022918a6303866b0c511d5e6c3824318f91d3e7a48f5e8e9b05d433147478b860a02239ce5b08e51d060ce802100aa3bf239fc4d51fe11cde13b81cc8e4f304c624471380c23bea216c0ed08591c1e2a383b68e0b404c3da80b3092d1bfe6608dc3048238d237ac2bd1e211bce097805e8dbf138c2e08aec8d830a8414789188d630aa448746a98b9a4272320ccbd18ba08fc645463b894a3eba315c6570c9217fa2cac5950b3e12da313cd290bae34b22f0d0451c550aee33c82ba8b57170c1434573a19e12122b8c259203915be1e189d487f7179c25b43438786252a078c34301e20fea2acd08d110114ce2ea8d5c87f710bc1fd84b68a53341c2ea8d0a89370a6c4bb448981d64192237c5cd2115118e7da8f86889f186c17144498026012219dc44f02a9003e20b84d1063e17542b38449001e002419d871d0e2e1c643b987750d8214a42c644498ace134426084170baa0fa439f873d0d0a1e547f1425f8d5e000a12ec2491fad06be2e1916281bb29945d58b1f00a62b3412e802101ba1b2c34f83a100d103765668bab01ba07840bc817d02d605cc1848305035e42545d881d122ae2d342f982c884bb2eac5328acd0986195412f80dd060a0c1c09b82fb0c9a18dc2248b9f0c4205e40be816b02e60c241d1813f1d762a5c79b8b33047209745a641af835e3b62224c51f163d097e09b8a6501ba0c1418382fb0c6a2ec45d584c10c422b3401081af036a1b243b98401221a2e220d7c0dd060e0c2422440dd81ba2ccc7d381af04aa094c20941af81ba2ccc0bc817d0c9a05ac0b983090cb60c142068253049e118a06ecacd03c205ac0b9817902fa037412c8b4d03a2099412f8bb1098a08dc0d786c31d0e0e640518409171103765328acd152e008c11b830b060a2eac76c84c30d961b1c34f8785163e014c23783911cea0374033446f959a08dc5328ed90d8e1e1428f8eb71fbe2e92231cb4d022a17ec3bb4449849208fc54b8f37166510ee2488f048867159c04f8f9a87f307dc0e543e791ae232c1e088d0844b171c1428287044a0b3216cce9502320b621f2c6690c550aee15d85c30bfd0ec626183b087c716dc7b987a322cd0f8627881dc87b3195c894828480c700840da8f8300c50f2e15688c2876b0e5470d43b180421ac21c2d11f18820e5470a4361895612942874349895e12a428743359e6a3f2c7fb40ef861203bc83f82e18b860a0a16ac4c909b60d84289426b83a62c32126c4c3084e4252125c4d309f5079607583090cc63b9414382b505c23f4a052c0a515ad05867838f9282b30684029867e82a7067c3df40e38922124c1b08156814b29b4010816102b23adc1d38a6d004205840ac8eb707220d9c2498fef16d60c7c0ce848f06d22c8c5df80530986147c0f28ed90496155c73a87810f12396c34f81e700ce01a404781191eda012481480250c1a19fc22481530426038c1f080a50ead092e5918bbf0a3e130c5368053004205840ac8eb7072213241b384931fde2dac18f819d0922123c2888f6f095612b426684dd011e0e3c582806700324134013869707fe402c33f86bf07c62e420f2c05309261b2c363869f0f0a019c73a808f0aae3dba0b0ca6d20322dac5df90950d8a1a140b08eb71f7600020b0ca6d177e425436387851646147c2618493072214c483783c9129505761d58359082e27aa0a9c09f013a054a0acc00103a603145e1815902ba09242be85d5174505760358a6c82b315a42b38153967640445c8411f8cd60a8c3b3870f21121c3208ec12d0171004614882110b721824333858b04d60d240a986f30f461ec43b3824d0496413c2ef86270046067425d81610e0a3d7c73882d705aa056c0ac815d023a047c28f902f0e0e1bec37f8559099e0e1427a81d30022030c35386a90e9a10fc19a86bf0cfe15bc20b8690802310e419a80110e3a1c6472981e50d810cd63ff82f11085004600887470d7a07961f3856e80231b7c00881e50d22150419a4385804608a436586c50d5e1a14061843b09f505862c586090cce084414883490f62189c2dc87a30bbe13ac379824b04d6054c3b386f904d240bc0e981610e0e14e42ac8953125e19ec2b14153852208440a943498dea1c0487843478b8210aa1a2c5a50b2e12da19bc30b0aa2198a0abc4db069900d619b8157091a12245138857091628841a38349068611bc1a2803507da10341c0c45f06db04c4231434982ae123419b8857091628842448a27006a103419683ed07b23c9c2e4816f1e850d1e0ab848d066e215c2458a2109120e145134157868e191c1a481570c8a00d41f68f4302de) (ReplayFast.packedGroup 6 0x396c36580f283e7069466780211a7a07b61d08fac830b02441468293030a081442041858f9e0bb43e940918b9e07b40478051002e06940488be703ae44dc6024091902e01bc0478091051a014400b81a503e6061466e81d700920d9c6be41f3802e069466581d700920d9c69f4185874200d40288817002e069428f81ef00920d8c1b3835719a2336c2ad84bb030907be28f83030042130c76c8ec10d861b2c3638e5b0d3e1e147c38f930a62182408c853d0cd239dc37182670e0507b604785cf00a2005c0d28ccf1a7a2fec6ad851f098601241ab836306ce35446ac855b030b13447ef8eef09ed03ce7c382111db1036e2358d5680a3014417380db0412205c0dc805101e607b40c288170606069c0d282f705ea0bb4419883d10061f6443c884908de0464037830d10ca108438841ed85ee20cc57487ee81e7014440b81b901e6061417681f30fc21f940dd82ad0fd9061606d82ab040e1b92079c0db040e036c168805101e6142c33b85630b522942079c05101b6082440b82f503720c0c0d381a503e603cc41587f90fa61db43f2884708de210c037883f09161a52079c8170372014406d820905ea07cc18181a7034a1f3443a871101e620c43f687d710762004237806f0232108443140f380a2036c104881705ea1f3438581b903e619ac0d381a5084611bc07987db07aa1fea079c66b01e60f5442e40f38e02205c18184b5095212cc2578fb70fc6122c2db860903de3bda06dc2d100a2205c0f582f705ea0bb4173820d01b6010c40b81b901e6096c14481a7034a0b2c237818503da21c43f7886510e613c40c6843921fd07b61a48035034a069c23781850cd60c3c387870b0d6a1e940f685b10c7a0a1c06c83e30b6e1f9c3fd8adf031a174408085d3189a04fc4d843e38e02205c181883b1002227408c8a931ded07b633581ed0fd6218443783d581c210e477541ed902e14f47b9883b106e1e5c3f14185902e211442488350fca211c41f853d0cda13c424583e280af29b44208a81034a069c18680350e16015c14385b1030a21c43f7887309e22b020c2c8170cd620e4434853d1ee5036e40b8051037212a425780db0a1e03ce0dd882c81b7205c0f5805105da083417382f505ee0b4411b804311e600d440b81b90606069c07987c50fc220ac41987f5105220bc41887771d2a19c40c481190a7a13c46d28c211b22341c385805303da00847b986930ad6036a079c81703d6069c0d284af08de09fc07980d90b6229ac29b83d5030a2aa427888448a6f1fb442382ab15c906161ea8ac110921fe4422866903090f563f282ad15e506160c28ac1056214dc41f42d180a2205c0dc912f03e72ba441641bb834e069415b874682a70824024405182a60c54420842302a601443ea80a1862a205c0f580a1041905162a38a6481430a240c7830d0e161c0438886b90e1e1e9400b8823008a06940d380eb035e0a1c43585b10c8e193c32b866f0ac613ac2ef85830b1621b417582f9159218dc3fe883910ce11947fd8eca80af036457287e880a3054c14483150bca2a04186870b0dc21c4438786d30d6a108c16685ab01b2082404788170376005c434853d0ce2012c050911b03be01443f48057073a14ac411814510da0be43fe4057864a2142028c357006a205c1d0802100ae3c0c0f9805100ce1a6439983d480af205c181819b03da147c7d681630d2e1f2402b40a1802e012c1ab8035102e06ec18181a70036066c0e9855b19d62fd467d81ed02c6028416883631a2a1a0c00f810118c61f8c38cc2e901ad1a0e18f80530d0619fc38c86970eb20f047d64b0590962b6656c886a8bcb108c0d281a701d60a1c32b85b1041206bc23781530512005c257804306a60dbc879866f061e1c3c3d2884b09ea179456cc43510b91f1e64c81d318a9054e0a98423902e06e44164153902e06f40f581a7034a12bc2378ec30e8e09fc0798ad901b216c43ef8209040a0d2401a842315e629ac41c8ae510361f1c423883f02a62112579c349102e0c0c0d387e50fda1f8c3f58671201214f4278870b0ed636441698da48fbf06940d38ec3002e0112211c7a30fca0a7c3ef415389e219b46c88da51842341c21181e300a6054a574c1a7034a0ad476149a5813a15a44d24ad9902e07ac0d381a5095e2b62572c18d22552b7e4329081107d2b6e18a82c695b309fc079816f0c9e0b8a56bc0430659087e2b6821e95ab078456c81d515792b3e5fd81d318411d360b9874c8b57069c0d285aa959b063c1884ac98c2643b2562ce3b15d128060958a0087fb12fc8bc412d825a0ff2041c1eb102e020a006c01f0019036e0d180da877f0efc71c4145831a0512560c2af20a92ab615190e08b77122c2dd4aa9855e419a37ec3010df92a9629e855c82a706ac0d482150426054a373c0811cb91b9614481a7034a0a64158882b0e8e211a34ac43901c21a52321cec30fc9099e37386e502c6099c3214a9f8a7e36b23b6c83502321fe20f8c1f10ed92a660108a97847e3e4253aca750ff91f36335914d1d921f320f7c1ef0ed52a4e0f68692950343f4420472f825211e4757442189163ce21d7c48d0e5e3dcc3498421075d29d6235886694e335c48a34a6d834e06942378a6b056a0adc89c4a6b834e06942378ec30e8e44e2533c0ed22a5215e2d0849e902f205c100885694cb))) (q (q (ReplayFast.packedGroup 6 0x15a436186c90d8e396c39e87730f0a3e1c2c88fbf0c12199c638840103b631b203ac091062a015c13182c904b20b9c17b828900a2069403a813b108e21cc41d82190e1e1c2c36987011ebe087c0ec413b80ea015c1318091062a0b2c07d82c9046e0a2402888170606069c0d285b9042e2fe46a68ccd15de0e8469d82690276147c76081ef0df2199c31181f0842f027410b8af10e29085e04e8569102e066c0d28ccb17ce337400f86ed027e147c26080c705a6336435386af0e7a1e742c88667080233540edc3230f521afc29f85ba80eb015c1318091062a0b2c07d82c904b20b9c17a82f7046e0a2402881a50ff220043e187f7100601d4001866f061e161410b86a70e1e03043698ccb19ba076c2768b1881430694050402980ae098c0488051034a173c014813705ea2b6c07d80d3047202860508c768473069403a8569043e332c5f38cdd18a2007c26081f3047210cc66c840119a9087e54b81bb00422f5203ac1a7034a2fe46a68ccd074234ec634801f1cca1c52014c5cf012201440d381a5005201d410f8bf91a9a34ec6348409081e35146a4856703e5087e2e781a50ad206146658be719ba31440f9840f19b107ce7df8fcd11a5061600d81a5152e00842b88bd480eb0244028801b034a15c463b402980ae02441448051102e069c0cd81a50472061417b82e7058600a466f8d4f181236046a080a100463b6404e805301be1b0c7f6873d027e35ec2008d6d1aea0c8c3d4867f04da105c03a86910df500a62e78051034e06940f9802917f2353466683a11a76007c28f8ec10afa18942b38d4908023512014c05701be02441448051102e066c0d2809d0ad206ec6658be719ba014c00f84c10b1e1e543cc873d0f0a3efc66c840119ae335419187a903b219fc20b86d500ea00a20f9c5cf01220c5414480510fca1f8c3f787db1d921c3c38586d30e023d7c0dd81d8830b08e42e78263062a0a240d381a515b6206c3f980fb03120c3438787110df21c24136881f0b8203b45a28f4307ba2084050818517ce2fe40ddc023152d061608d801f027e111c31e860d1d1e09a2050c239034e069466f8d4f181244846c0405780ae024405082bd1059028602b809100a2069c0d280a1030a33746a681bb03e631d20ddc051034a301c66e8021034e35342e78a97082236020c2c1a5034e024402880570142006c0c28be717f206ec5ea80d705f2053c60184111812189411f8826837701440d281a717f22f9c02b8091014207ca0c2c057012201440508adb0b5606940d3846f062a06140dd8267043e0b440d281a708de12d400d85a105f60b3c09983ff069231a46338c6d1f0e028c2b687ab0db50d2601081a7034a08f41d08d3b08c604fc2068d48843f069c0d28ccd18a202741688f7d034a069c6668ccb096a006c16781331f0e0ffc36d8cd50dde087a168c40d2049099e20881bb83761fa211cc1a7034a08e466f823d1a9d08e60d381a504921c7a0ddc09103760c5442041bb80a2024456d85ab037608e405f809105120634186870b0e021ff417482f9204a11e441c886d08ca219c3048ffb136108e60d381a520f631420ddc09105120634186870f0d6a2b6c2d580d9017604020c2c0570122014441180a18b9e069c0d282370376096412d8239030a099c0508ccc80af015c4354219a0120c34437818f04121f5a050cc5119be02742b484c10dd5015e04883150512014402b882b059219bc187823704b2096c3878239030a1b4c13381d880af005c02b8219014106160d381a517ce2fe45ea8185181108e60d381a519ba353463a8d81030b027438a85691fa102863ea8091062a02844204057834a069c237818500ae2ba40488051034e06940888043160a31bc6a381f3847a208a02bc20901220c5414482cd05ee015a0f6c0e108722b920c2c2090692024418a828900a2069466d8a5309e221344f18043059a015e1738056812301440d381a5012206146678cdd03e607b410482050692336c2ad882f10de3b0c1e541ed812201440d28185199e07cc0f6823905620ab416882ed0fbe2062168c1a7034a190c4154239802e265c418821995d201120f6c09100a206940c28ccf03e60a9c3ef8830830b024402881a7034a07b416881f31a86061402881a5012207b416881f31ab6130c69e851f17f6069c6a1881703d63b6436186c71cb61e147c3821904720f8c106834905da3564278882487c7069469e8557074239d211cc8170336265c3eb87cb05da1afc54f884683e70a3414d8293132e0bb442341ed812201440d381a5011e08241a481ed03ae30146a58d3f1afa00841d08239098606d47c18fac83db023c0d28bfb1ab607b40f942d18fbe024402884b5034e12a40d2883105a2081c17682f3105e0d2440c85af09e2352c11f82a71bf10b4640b87d1012220c402881eb096a069c25481a510560834156818f061a19bc6a18bfb1ab636b438782670c7e14e43d28237047e35742ef85af09d62932133c4c30042206476c82f705ea0bb417386cb0d8e20cc3fa882b10521a7c3c28ec90e161c0477b8267011e08247d6852b105d099e40b81eb0fa2083403085571ce902460d281a70e8e024441641ed834a069c6a18ccf0d3e1b2c76c8185847a08fc63584111ab9024602881a7034a02440c28ccf1a8634f45fd8d5b004207b4079c6970d3e) (ReplayFast.packedGroup 6 0x16ec248848f1f1e145429f835916c611145928435145d14fe1ac8487891e124c5af83df871e004c0a940ad8b7602b41af82ff86b6121a0f4c1510b2502b600485bb03d2074c17f901901590bfe2478938815b00242dd85e505fe083c203802303d2074c1ef8b631fc202b220ecb671fc22eba1efc323001216ec2f282ff0aee07d419581a70cba13ac32c84e9096e146401184bf03d2074c03b819d083a0f7c35f8a7a883b124449b42ff880e07a4248841d04d62cd480c82ff13e5107620381f5065640645ac8023097e07a40e9807709d6067432e865909d2107429f8b8d166a188c3408aeb064615b400b86c3026e1afc2c985190ae1107603b8e4309fa10743ba823d0e2e2cc42d58b2e8c472d640bd8175017602e401181d3033a14fc5c68b670d020c8c01386c3109619fc027801c8bcb13ac59380088ba307ec10645bb864a07d22d5c4170c01164e24789d48b2304440264501891e12442958e850a6e2a5204dc49101360eac5bf8b7b0193105c4f9409b892627ba03ac35913110026004850100ea038c5bc40758a02026c03a864b0ca6119431b800903ea131419280e3151e2dcc204862516c62d9c2b380c90b1a1e643c2857d96363efc52f456b898a08fc887450180ea13fe0fa8491064a13fc5558409173214045d744ff83ea0c94325865308ca18dc24884ff155e2ed42048b9d0a03105c1ac89f289ff189424ec491146e07d42198493065e28b20e2ca430193124451b843513f9026e03a8009156629fc5738ae10c4a026c26081f507221274064819f09fd01d600481f5072201d45738ab315c213040cf8625019215940e28ac70a022b0c27fc31f09fd14060fa8325201d07165738565033e2b8428081c48acb159c2b4856b1595140626a849d81c62b0a0e2c32101922b9c26086a50d7e1d143ca8ed30f422b2c80883328193147c55b407580ea130c2628bd080eb02ec03a81c5202214ac8088b47013a008c0da86cb0d5e032409f8a7c838b02ec00640758176119403a83dd082501d60fa83250492008c00481f5072201d431281c50f42164c24e85cf0a2a155c2968f8d0f15071612480230f3d01d601180bb173202b4808856900ea07d42328491091e124c2e78fc51f1e070e1ff8019071e0e9a0c5c3591cc102b6248848f16863a145cc400980122c2a04dc5650ace02b45654009800214040fa846502da05d41928009149e01ac09f80bb02a22ea4000835b11e100260fa83250002074c004864b092219642fb90051769002600081d303ea0c94144864b09221964004806f149217dc53481111ead01be05d8249004606cc3648773001a404452b8b0314d100362328412801300040e9807703ea0e44232849102da05d4035813f004202ec124815115d606cc004809d01361b0c3658e4d0d5e1a7c0e181c500060034037818b0dfa23fa2b5d011157514ee27784f311c513fe26a868a890f2d4c5b3444b9d0a2d2a20ec0231d250eb620b83ab083a0eb43aa844a85ff2cc420b8b2e83eb13fc0fa89bb05d60ba42b541f589fe15f44c68493140607d44458591092213fc503857d131a07d444585bb142a16dc2478a0d0c1a0bfc2498a03090e15042d58207139a063c151866f1ee20c420fac48f141a18342498a030922281c0bd8659041207fc1028a1312d227344a0853b00f219c414f8f312012269c38586e10e0207d479d8e708b7713fc2498a030b7616464b482010b2116ee27f8493140601c42478a0d02420bfc2be898d0922281c24385410b56081c4e68941031e0a7c1868dad0e2206dc0dc8163134e03840d788ca8b5713fc24985a7940616461e48a128b1f08044b4457d85ee0bd42b545718b3612da2b5c4ff091e285c506846b11f114fe59a823d15a114de5ce8249159514ae1998aaf14fe08fc544433386662d1c11e8ae6884310844cc450f92ae162c4aa4501897a12fc57344ff873a0e7c53b44ed88fe168475c44df850a0a1c15a8232892b3f6c56a448ba19a092464744198832112a231c5a70b3212da223cfcb1e6910ce19289fc884702140448f448843239c23589928197032c14343e38c26416a1e5c1911d5e034c3b0421188d608421a4c18708da1c4a19cc029101d0c0e014880485a700e4800426d8a12141425b426983261204133cf0d02a108e60c98150843f06dc75884dd0189086615a8f10842f046c4d082110eb603fc35d421182362684839907483e30f2443f41ef9f620ce20edc2df05f506c632b86490bf1066e368873e830b140424a84fe8277137c8a840f387ee15dc05c40a1854643ac3b340919166265a03ac57d152e092454440578f4e189434e86a10ee61e2c2c8849d036101460118f948053069c0d2805101220a2418a805704c600a42c1825b15b60b2403a85a102761ff40698c7518a231a45ea8c67014203cc010821105a621047c98827074626c209dc137027501d603a80a10b4204dc12d828902770bec09988410b060624186870f0e1a1be43c6826d030a18a409d8864830b216409dc407168902863fe82e9107101d612d807501f6096c0508211104502860d381a517f235341d08d3b003e3e4c34e86ad080e030c04f8d4480eb0b3c09b8f7c8053015c1318091062a00a416580fb0592096417a82370512014440b81a703360694050807518ea31446348bd518ce147c2608ed9030a)) (q (ReplayFast.packedGroup 6 0x1d432c85f70002124c0ab855b17a2175488e8a1482af01dc75b864b00ea19642fb865d0ac6000480c84910926434451f85d516f22f443478b87202e402c20b8b9c80ef3adc00080770cba192c2b1901900ea0014247849309422ed45b38b8d175e0c7c2b3855b0d1e2dfc1c38b2114d214640ab417f96be105c5bd41759f3e27fa0b6c2091589055e58c87811fbd031676c80211f3d02b64d181b912cd01be004806f175d021e36286851f7101be53483b116fd00260378087046e001405280ad00122cd454d80ab029e4072004c0ad00ea01bc24980090a5614045578a7f14920c8c2b3819d098a3fbc0ab8a8f1506009c26a849314923fbc5478005014a3adc1d28aab152214741ac83ab03dd02b60ba816d09263fbc03a80c50a6e0d9c056807516f209245d4416d82ea01d403782370c96124432c84930bee05b418a82cd200a010c192817b90fe0d0c4a0417580ea2ed41248ad082db192c03a86590bee0ccc037823702da23d4585416d8c9601d432c85f7000201bc11b81d315ce2b4418a85d5059a03ec0b6835d175105b603a80c50a6e2b440068ba882af00bc7f940c5800a02941ee8403080a1402037c06f157e01bc03a8b5d04920014052840f1515021e1078005014a0024206852a80eb001420680a480df002400280a5081a01bc573824714fd01be1218245155d01ae72d8f86801b16ac8b88ea48013001420780a4800b00342088009000a00045dd8087000a01ac07d800103ea12441928f5705fe27ea006c06b01f6001400081f5149201bc07f8075001a40445da8325166a091c04e856909721e54743821b04ca2cf41014075800a2924035806f01fe2b440358005149201bc07f80c5000207540119019083901be0fa832500d603ec002800902fe05ec325849102da05d432c85ff00e901ae002800903ea05fc0bd864b092205b40ba865900de01ac05d83250bfe045403acf57169901ae0028b2700d501be002806b164e002432c817b000a01ac06281b7050a00040e281d3097e287c1218b070d9602643578afd16b215dc03a406b838a0014004806b149201bc5ae8a5b02ae1ab4364871480df00140358a490002071425f81d704860ff436586af000604fc0378a7c80d707d419280050cb2002432585f9038a00042488bbb00d6265c06a8f5705fe2322035c005017601ac0f4824514f907a60048a5a82af0024248848f027e007c0618157013e112c59541c5800a00040048abf038a2b9c2b28a4f00d604fc25c824704be1e720e2c1f5064a0014004817b0c9612440b68659082217fc08a8f5715a1055e004809d018e08ec1208b5c810f0014004864b0cb217fa03ad00301322d6412a8230800b07d4192800902fe05ec0b6817502ae01d45a68b4906b21964004849102ea05fc0bd816d00ea2d3400281151eae3d8c23281e8800b00240ab8075169205d40bf817b02da2d340438af50cb20a1432581c5043e17ec205800516962cac20b85ab1e021ea210fc1c5001201d40ba817f02f605b45a684911eae03ec1cb84c6838b00240ab8075169205d40bf817b02da0d645a6407587be01d41ac808707be071410f80090cb205ec14284c71ec61274179899a898f164c06988c680eb07141ef808702ae2bdc56181d100ea12762489004843f002432c864b092203ec4ba8f56838b0f7c0ab800908ca05ec248816d02ea196408a8f571ec612740e28151043d127632c800909220f7c0b6817b022a3d5c7b1846502ea123c0a888da87bf021c0ab8b6716020f7c5688baf1536090c01181d10922123c2618f090d86393439f8265166a3a145c6809f15d604fc5344487841201321efc0bb02ae2d9c20884fe872f1194329864b082218da0e2cb6701fe2a3a043c00902f605b404381151679021e2648ec700eb0024325865912e9002603a81c50922124c00480870b760e5c5bc84c5036e2a9c00083df0b9e123c5b98625090e1e1c3b9858d0ad6159c5978e8516c5121e0e284910926002404385bb072e2de42be8b72838b07d419281c4888b07fc77141c580122dbc0e243df801213247634397836e0f7c06241c5838a00240db81f508ca05b41cb80c5082611141ee8501131111160b681f500120e5c1ad800087bf131c2f98ec6872f38fc1958b3d0dea3b1a0e2c009034a07d40e2862107be16ec1958ec700020e5c017804904d20d6c2c943df8b52002432586590bee0adc71f421f86b2164a0e2c4650ca6192c12d8637093901d610f8ae715c218941ef821f001206dc4f68ad100ea11940fa83250ca605ec325816d0c6e07147bc8b3c80eb07d41928074843f00240db81f50cc2194c325821e87bf00240db81f50cc2194c32583df043f087c06284c90be60c9428943df88ca0e5c20983dd0a010e5e004902103e9038e81e8e410ad5032680a838e813712ac771400981362b4404d85bb16a62b0c0048407159602b620b83590d35026e06480e30b7602b400080090be63e3c28a840702ae2d9c247849307be026a064c0e30b7602b40008157001217cc248848f1eae04447c78515080e03242438b63088a27da064c46502da05d40648a9502a20e5c53140c9892203220abc4910926055a071c009015a00040ce81f50722104420380e30a7e2c0454d8b8d16ce009c0118323013e2c845348053027e403229fc0ad0002038c00484070be6) (ReplayFast.packedGroup 6 0xb41b3804d01b615ac08986110abe1584017802b1d6e13242f9851309b2080410f81e50a55087e26485f31f8a13ac10f85ad065f081c164421f8b060a242d782bf05ea0f1c31488d5120a23fc43d90dd086a178a06dc6110ac20d9c264821f0a26013403d802d01b6104408a816b07be065c0c1802f09b21ebc75b84eb040218b41e340db9fde01ec016856b06ce00bc264821f0a2613643d78fc50c22157c2b0804d002a3adc27688c30bf21024069832f072e0cdc26b874d0c6e117c06e86290c4640a406d9004865f0d9c0268eb700f6004c10f8f8f0056195419783a68bf33adc03d801506ce01343088561043e3f14264851309b200bc3d78fef005a15ac27581150826060c0b5819707fe0f7c309850384020f1a276c235060e0b741ef445388b20e3a197c38f08b2114c2fc421f8c22157c1b3804d00f600bc01680171d6e132427581af0a060cbc08a818302d6065c100821f078f0f1c311421f89da087a1e3c6290aca43741e390df0c8706e432143c792d60f1c44046438cd60a4c31fd135062118a649d8889134627bc4b38fe7037215041498dac865f0d9c026807b005e06bc7f78a670c22157c2b0802b002e3adc264841101aa034c2fd8eb922d20e9c1bd81fb2052188c197893b1312268c4b389d5051a06e46ab432f8aca036e06d888d110a220c4478881065e06e41468d5081b70f1c740896b131e23f40dc828d01b5188e2198a2d078e225a308c3671edd17f602a80c48a5b159c29645f98806104a296c4c10c4a1da435f87850f2a14b4469855720d107be0f785e902ba34aa2f4c15d0b13147404f832119ae2fbc6968055003e159c260891883df0c846928d211a4633541d584c106b214740cf802703de261c2c489f08bcb346c68c8d1f19a634342c6c359082e027c2b38f5d0b5515b662c8c5d18b6057462b44dd931210d44c8437d8ce63d8c1f186370222195416fc1c50825082e03e801d07fe02c61b6837d00bd01ee75b83670092012c2b684af038616340ca807b0a7e103c23a83a501621dc408a40b180960b7c28a820b0a2a012c08580b10591135e182867b07bd0b7e08584d909ae0b142fa82df09ba07d216fc19505be187a2bcc09503010b7e32a809505be060203dceb706ce0124025856d095e070c03d457183ea18dc26ec30705f5070e069826880f701ec26e858d0ada136426b84ad09560d9c024804b032a3fbc75b81111e66104c2bc85f5058a070c17d83070e5615c20e1c3e3038515e61b3804b0216044426b8049032a14542f283090af202c22f2c20b059115f63208249047a36fa058c3090af901ee26e856d09b212bc25683670092012c7f78eb70bca0654533914b0bf619340588f45020e01ec0c085bb80ba0e9a058c413022a02c41ff816f01d20df423044dd8b1a15b426e84d7095e12b41b38049009606540478fef1d6e0e442c18411080e103413482090a2a06bc2f985a1022a05bc0bc80e701d2086c118804f0c06117430f82cf05ca18442dd84ff21f617f42fc85e9035206ac1ac89d5183e363c6f989b1113516ee27f89890c5217a41ac85ba8c23184447386230c5313fc87d8989052625ec1e289788c2318442fe862397d2341409f8c548c2317f45f48d0919c601dc75445fd89fe0a7c87d445d86fa11722fcc5f918de074464a45f9847a090c6d045e98bf217a46ea81d11ac117e65fe81d1182d17a6062802100ce1d5c03586968b1b0d9c024858d0b52179610485148b7730746f680c51a0516361b380490ada012c06a84dd095a06542c6851522ca06bc7bc859381ce421a2c6c36702a515f626c84af032a02541cb818111ee187c2bdc12f0bf915e675b86750a7e0f8c2098571812a07122b6c367009213247e1434b89920d9c1a585008ad745b48a984e68acb21fc1e3894a8a7f11fc75b41858d0a0612214c4291e2514de02e838c8a570c24075818080ff065403f81808a030dbc88544ff92a624ec1e2887f06de252a273c4c906ce144a263c08303f500de01b8033030112e604b8180815b0c2c18480ad03c112862e18cf0893b0624150906c89270e2c1c4852508bd0b4e32b84e30dce0d4214bce45121a265c14b890e80030004169449180023c5209dc0010275123e0009046866f000419b41e580020792077c00101dd112e000857a883b00042bc440b80023a42202c00109cd100e0008e6c87bf0004818439780023a621a1c0011ea10cce0008f1685ff000440e42658002184212fc0011d61091e00087ac84830004744421f80023a3210dc0010bd1042600081088407000472f40a78002029a0fac0010cc50606000818083d306448128114838b00042bc904282ff45a42fd40a580020b4c1a840778042007c62a406f8ab639d2004c02f1dbd00167878a14800300140528077074a00040378ad0800300040bf8077000a02941b381c5074a00241048f6c82ff01dc00280a500020d9c0e283a50922124c004869b00eb28cc1e28a2080130f7480c8009082e05fc5b98a5f07622b0a000c1e900ee01d432e864b0cb2124c00085630bee175419290f283d3071400280a500ee0e9480c80750cba192c248849316f22f445c38359082e0eac4f583670002158c2ad8a22838b00140528401000a029403b83a500122e645bd8a6307622b2a0abc35d0baa12f420b800f141501de03b8eb70c96))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba22bfc17702d20452078d03301e215fa2fdc61b0c2e09b22fcc8ad21b625c2273c2e30c2e139a2f6c24f04b202e22f4c6570c9217ea293c64f0a4e135a2f2c61d20b117862a1834514a103e600980f887670de472e403980720ecc0c045bd987e175c62144a18cf212822d1c8e512d211b44b94591806e071a2c4c64f05ba0a1a26cc62f09b115f614282870adb093c166456b9e5e18ac23182c6885334242148c9a8ac3170c15b85a28aa319cc202454d856a3ba229fc25f0399061e0c3887e8a6b09dc0fa452d99fe0eac680443b8876172425b45038c8215f484b8d2c89db26e44d189fd002227ea273c61b096d13767ad85e089b318cc0fa4351983a1754610413b82760d4226bc5cb0b8e12da230ce6310ed117e0f588170aa2153422cc3451e5d115e29281f488a7103424f4429847a369a1efc5eb0be207d207cc01901f100e601c8428878f13a4307439789ca1cda1bec71b07ad0dae1218b06864703e40c043218226042c0c0423f9e1a060210fc3251edd087610e8bf509762fca10ec4bf0986312a10dc97d1f5907be0c98127824e05420e0c17102ee02e20d7c6730c1e18da0c5c05d0301060e04f8535082e399c353417f8caa11820aecafb2129050626184c51991036e26e8996815b0d140bf407b80ba016c20140579ce60e3a02acfad02b21a5a012c07b005e00b400a8013004a3fbc75b83670992015c206853f0802103c23a8481074a15ac0568135059e3fbc16d814101b6057402a81831c0a06bc6fe418383062f641d88c9c8307130c04f8023036a1b0c3658e870d5e031c07d804d1f8613340c18dff1ef636aa0c1c4c3064614743a0836b181d05766878e010306327a06dc2cf063e036c0ae856d1a4633546928d1919e61354260851d134905760ae81831c1a389461d8db5098a02743a041838046130c0da86c30e2e3a1c0c18e0f043a36ba0c1c3b1030630da0aec18b1965036e02a81c103de057406d83b117bd057602a815d03df32ac6578bdb190e3b6457f8bca8383015404f802303de070420b821b098606d4361873d17960fa42b38db283830b3c6d88e171ef6070438a41ef80aa008c04f831f059e057406d84c3036a1d043618c4318223a1c7bd40558ada087c02a81af1a55050611f8c8503de057406d81410b12190211fc21f047e32c411e82db1b6508fe124823f05b6321a0f7c37d064207bc2b6823f05b632221beccb51a4a08f416d8db683df08dc1248cd509aa07ba190cca90492346210fc5e50ad906be0d7815d1859086e6578d651c3a16346fe41af864605747058ca51a2a131404f874080ab0c84167809f0bd233445f5819f003e015434386d91f0e33920c5cbdd076232a20c1c3b1184e062c5ff414185b615f206dccbb1c5e310470a8e211a56027c19084c504921d02056c07b015a0bfc264836700f600bc04b804d0226036c0cb81831d6e015c29f84eb0a063dba06dcee5035e136428940ad9fde01ec01680570ad63adc240840f0a7e10341b384c909d60c141858309078e0374183864d0612196c182821f002a3fbc275808f007a1a247ab85fb05123f0c10484ad046a3d5c2e7830509fe43ec186870f0da6077c06d83590159036e5468b7503762cb202bc07b002e004c7f7836701b600f404b814105fe196c02b90e901b9015e06d8209043601ec2e780db012e050417f83070612023c2648367002a3adc1c88511095a08d41be8397046e096402b8a47149629540dd8a7880af015c5e68b2915c607ce02980c480af015c55c8ab515ba07cc56940578042131454b8a87167e015c59b43978c9a196c2fd437d81b6025c03d814105fe0c24182821b0c9a196c01e82c70bf5086e03d80db012e050417f8307060a10442d485a102a20bea0a0c07b09920d9c10f801700263adc0b9814106fa086c2cb8397074e149428343978a2212ac22983a686fb05cc2898f8f0a2a13641d38453072d0c4e1e288fc83cb26244c783c513290506264836706fa144426c84cd095a12ac28a85cf01b607947f7807b081202ec0b98117007a023c10f802f002a004c75b8391074e0e3c7b2812908b23c941ef8241046e199433c87af046a050434485150b9e023c27584ff21f60c4c38786d308be077c22b8da71bf62a64611445fa15243ea22bc31f011e13ac0ee81df033e115c6128c1f1836302c28f852c88af3b6406286c300a61cf46c68d8b1796360a0a0c68909fe43ec18987110d72115c22f8dd10282226222fd0a91b0e367c60b8dd703e715a40f94457a15237521bec20901b507962648367043e01ec0168015002e3fbc75b81e509b2139c8a985bd22d20e9c209837b07fd087e2af90b083cb01ec01680151fde0d9c75b84c903ca158428a851122a612b420983ff08aa0e9a0f2c0db012e05cc03d802d00563fbc2b5837d0825036e03d802d00563fbc1b3804d0c2215842af80db0b22044c2b5821f0826135c2f681e502e60df622b81c483cb0d9c02684d70c221584264807b005600bc2af80db0226079410f85ed1d6e3fbc016856b06fa418c275840b0616117a26bc4c906ce01ec015802f009a18442b0855f01b6044c0f28591043e104c7f7802d0ad6005475b84eb0a263f1426c83ff04020f8c22b840b060a117e83883c7878e235486e818f10f5115e22b874c83cb06bc295851309b2079210fcfef00f6) (q (ReplayFast.packedGroup 6 0x192096c3850a421d5c16a837d018a0ec40298d9680cb0e141658095077200fc04b820906ae0a2419281bb07aa19fc35d818106da01941cb84850ed901963328647050e06dc09681dd11d622fc03289d083bb0c3c38786d307c2077444e8a11143a156c77a412d825a272c372913307c1016616580950772082479a8058837700a440881ed0cfd04b650583c1144901661928e3c80370bd404a805902de017c00d83391c95006e02c816f056e096404a809706460d0c192841305ee006c2428573025a191430c83290dae12da02cc2b700b205d60ff8f7480b3025401f809703020c9412c805906720db400e834308260bdc242405988fa082404a8097064a0ee4144879300b20d2c79781fb05ee12148628e8b02ea06ec1cf83a1072a38620ddc485037629042d1839d0fd62a920ddc7ad188d05d6242817517e21fa45204175873e0e846984059809e11f404a83250d12173c12c824f046e0ee41ab828906960bdc2428209218a3a2c18691330412023c20983dd0e6a155402c80c5004205d40dd40598fd601640ee455583b2077c2ad8754883b26541e0898e86fb310461f837d185d018e062806284db14142fa826d0aaa10721becc2906fa3002031c02100c605d43fbc4c51c6d1fd62558eb3144d10ae00e848506da017c215832280b330ac606805918651fce86283e7031a1adc0804271834e09c437447efa14e1fb613882db03011fae0e9855b180d1fa63f48bf28fab00643ea81808fd3156c5fa47e7a18a1f9657283e68fc719642be414d829a05240c0454b87720dbc2a58f2286fb156c1be41ed878207b23f0c1a71e191d6e1f383c10eb628aa3efc3090e363cf2293c6570a4d1e9e2518ed4853b265c3d38997121a0a7444f461f846642b42254397872e3b8c894861f03e91c6e057871a87ab28644e788cd07aa28223edc54509d10a2e2e185f68473228414588a2825304a411c47d999c233b23d7c2db02920bea3d3c2b10f5d1e463c887a6847311e411c47d79932341c11e8da48d830a9436047d5850e04bc809466988ae0e1a059d0cb0aee02cc0578669045d1f4e4cb87d3122213c44c547d389ea245a3cbc797220e250c27789448fa30a3445e45258f460a3c4904523854a0a7c14688b686c3148c292824106c1115e29184568f9f148c2a784588f9b435c46b47cb8a3e086a3e4c99522de220a3e2c4fd097e3bfa373c47d06951ac675383d88d0f3ff4576854f0dcd126e343849b0d620abc85546b18d6224ca29fc4050a7d1f0e82582c68f5f0a6c45747ad87420e4c61847ab88c20f3c86847a9935e058c4e0811912051a4e34989568f2313d43c889de8f4f1e44498444d89de249a215c5c1089a10aa3d0c5cb1dc506ee6628e37037637122d3c5a711151e7e32786450bed1cd639a88fa862723c418989028a7714ec48484f511c11e764a981f112951e667d183bc8f2f24d44f484f113cd1e4627984ef12651e1e30f825e8edf2b944ed43d58cde0f5239aca1b139e084450746158cae0a1a26fd0d9003e2fba037c4bb00dd0f5615783d488bb03ac26f400f86ba003a123c647048d0d2e1a58024861715dc5c041318262117203fc30b00fd0d961b28734825b1854096425f836e097a007c4bd001d03de2e680f684471dbc111476d9b32380c6b780591c211da61e18f0f11a21d6e21c8a208eaf35cc70a8e0500b236723aacd1d1a2a016467545218a42339a3a6d04b0d5d1c7e141876f1c91186e30d871e8c2318440d2827e8e8b1d143a682a30dd625123a6c92b054e27423a2c9130dd626023a0c12f1ec11cee1c3838909561cde00981ca8c37186c15582b113b91c7e4978955055e22a238dc0b303011c4e7ee8f071cf11c0e00c812f14611bf60c490e3218e16dc48e466b923e255c48a89550022248a236c46d11fd01e6472807911f917f63358ef30ecd0e6e1cd85fc887710ec0fa46fb80fa3952244d169229100de2448195006e01fc0e54247834a193c26b82468ddf01741c446ed806e072a02bc057096d1bae14f82ad132d1ba60c98095007e08fa372c66f061d0336066801c8dc704ac7b0456b8a8615142b546db8f22356a36cc52b00ba3d8236ac02102e9118e2a1854508c606c2368d0bf0da1097e0f0825e8da33b9c76242df86120b7c223c44708dd1b1e32286510ac517862a285e082ff05cc0bf46bb82de017c72446af8612392400e818101660a1a29bc36d0a6d1a9633385b70d3b01e4374432385fe0c8a34dc1b9169d1a6649789551246237c33791048d2b254423488de8d2711b446f435986b20d7c6e946878f461a1c14f82a711891a1e34389968d23075c347c1d11afd1a1e15882ad11611a0e5678be883db229c496894d03da252233fc94712562514452893f0cce0f52336c549225119a61838180852f391414b46638bee096c31546618b42418232ec64d0cbe158a32cc6471fd1194e1c98c328c97392407482ca8c83095457c437398c634e41b98cfa871f01741b6838e8c6f0b2c293857c8c670c947ce43d787560f5c39d8f7e8a43335c68880591a350df673083ab06f90166290805907563964730462f852a201a053c0e9003a029c08a4629865a103c1d342d5804a0b541a5461d87563f6439d83d68c37448c4604617a286440a24dc89f11460a8c4554297852e265c156849a8c23135c141460f89ae) (ReplayFast.packedGroup 6 0x1c6a1e6c3cd10fd0f962b2893a853b05dc35d429187ea40aa10bc291042e0a721eac46b14750f1e1008fca875f19dc3158562872f016c046434f8986109c0da429185220a720ddc1bb139909c61a7892912220a8c49e423984e208e47c4437d92aa24bc15189148307159c0c142299f4208a21b9cddb0baa377a1b6c29b11710d3612f86ec807700ec1a6436181da3cd48b681cc869f1bac4e382a712fd0d367fb834d069e138c14243518aa6022c0fd4347853226a20a7c14f1f390c8e26b8280846b1c6c11a42b786a23092149c32512810a4614988ab05222282149c2a90a4908e6360823884e3148c13888b1052622ba138c2ab053225da136c46b1121090633b840481eb0cd40e38fcb039203d48b6422589b6144210ec71b0465085e3d182a70fa1080e1e7888283e73e8c1db419ba1a60c4484c8a3e817b0e9c22a84128037006c18482c7059616a400d830905961b9c7c240838f621f6411e82491b0901966dc8cb7047a349a00dc08313ea020c166825901060b34165801b009a025c04a82092276413489782e703360bd423e801d167a1d3417f86570a020b2c237864b059a08dc28a8f5700ca0cb4252838b070a02f2032c135065611d40328e33082502f63cb80bc833715b4041c01b2276013404a80970106066c2f585a9058e412c02541eda04a0a1a0cdc25106161fb480940838036013404b80952276413489780830336123c0a383328337020c16385c30036013404b913b209a44bc23e834b140a007417f904b05b61ed43d784128107096400d804d010611f41a58f2f06de0134087c209077d020e00d904d2276013404b82b705ea0254897847d003a00b417f915305ce04d423a8413021e0e9a00dc01b010627d410483390be617ac2f884cb008a158c4ec856b0aee412a041c01b010627d20adc417033502f66948e2b187e0ec47094083803611f42f985eb010600fc04b809504b60b1c19c815b0d5e1f5435d80bd0f9e0dba05ec01b0be217ac04180bd04b60b1c19c8095012e056c01f86af0faa1aec22b847d0be6132c10185bf0ca21fbc2d0840d0822409417d41dd9a5632ec11e8dbc82b7096c2f8803f012e0254888853f04ea18b437481db030103f63ea86ae817b07fc041c01b041a02f419c87bb1d6a08341668251059601143258083005e3be205ec5eb0996011405e85990aee1f0a05ec045005e3ad40418339017901e61e790e680370d9c07e80790036056a0ddc56f110d056e16587bb06720114724802f0fc5053e3b4846081fb006c106807905963ad43dd8339008a3924041802f044a0ca405ecea703f501e619c80790cee142c2f0856280f3006c23e820d1d6a0d2c02280831e5e00bc0fd40739a62074c6bc4063a0c22c541e3401b80c60b3416385c300f202f403182c705120b3419c8095012e00fc00d820900e60bec37480d9064a11f41a58f2f077a1f9a05ec063058e0a241668339012a025c01f801b041201cc17d86e904ea0364138832503fe170c131847d06963cbc2fb83bd0cca02f413380bb0fe502f617d814f08ca0d2c23c80fd083a323474590c5061e1c4438480bd0ab628a44e08eed147102f624580bc81fb43141f387f3061e25a407e8711140626ec8598a0c825b074c6c0407986ce2812039c7ed00f20b8c500877c80c711f403982cb1e6a018a07ccbf703a6302205ecd8103a60dca031c32505ea0bdc03982cb04b2006c04b809504120ce409684130412025404b801b04b201cc16582f705ea0c941448339007e0b540968237011e0f741a1801d00ba060406c815b017a03e40dd80630d2613c41cf8c3e80c719fc278806282b718cc4a7815b037607741c18e3c83bb236c21c846d146d06ee7a08a4282b743440ad84f1188a0e84718415b8d1238f41c18905148623644ee8217147504b6144848508a2060406c8e49070638f43f340bd8ede235a031cd9b1a5230fc65c8053027e018a03cc5fb0f3d01ce104847d051201e403985c122a6036419280bd0fcd03e661e8e29074203e2087c343211e0c8a07ccc3d1a4e36640f98e2880f311f403985c100f202f61b7810f01f101e603982f505ee07fc15b8237064a11f48a980d9012e02541a383430b8210543448f750b9e006c01f820906ae0a2474590c507ce1fcc014830d08561c3c38586d30dc2056c096843d0ea61b347a785a3148202f403c8e7711d102f605e813f043a06d43f4412d825a34ca0adc36104d904b620a843d0e961d4c38b86cd0e2a07643008d1280e711f4039836f0cae192407cc3670cc501ce19c82f5056e07fc17b82e700360da401f8097012a08241448325025a060419180d901f202641a1849308ca1a2401a90c507ce0bf418687110e161c3435c878d0fe601cc3d4815b12de2c4c514407380e60f0451683e5137901ce33882fd12d214f44dd88f910a6281c501884f142e1b7408c83af017a01ca096c36d0ddd006e04a847d0772006c16682c70672170c04b8095041207fc35d812d140a00248ac8241215a4142096c03f012e025435d86e903020bec09580598de6007200dc2f500360b2c11b809508fa0ee401f809704120a240ff82e705ee3cd402c8465074e06ec35d818106da04b2032c065059504b61d3809508fa0ee401f8209011e0d5c33e8e3d072e04b2032c6150c6d016623e824f003607fc17382f700b2))) (q (q (ReplayFast.packedGroup 6 0x136c235853a81c7104c02180fb02662c1409880e2826732dc6938e271b722c340e981751add038e104867d008600f40ca809503fe0d0c0c081c507fe3d8402e854f2159000618a800080d7140c3e98e2d197234a41aa8dba8003000403582d5006e104c08582c90ade098c07183ef07e204cc0ff8446826706540d3823305b61bea071c62105aa00dc20980430412089409987d301b638b465c8d2901c636ea099c2250086082428180a383c63232000c31500d60b5401b84130086042c0ca82c90ade0bec09984a30952028c1f880011e6904ce01b841305f604cc1048ad70cfa028c1f78f35084a076c25781a509661aa20edc19503b5028e2098225014504ce0998130844b069c0988e8480d7042c16282bd00d504c60ca83f50f263d82035c0370826010c0ca806b094612a42648f850f3e418417d813107e2454c000c741000101ae01b8043041201943cf9061006e082402180650f3e3e1456b84130d9e0bec035813107de0fb41f889d503ba208c3818f6083bb159428141318d9e028a035c2fb1e5e3e142e78413008600f407d8209014610541f8806b03ca0c0c1d9406b85f60b3c28190d50e4e0d7c22080830dfe01ac3a540a3832a02542f2834303020ffc09784b51ec100de208840d006e07a410280a281fb34bc0e88d76814703f410484cb082200dc0218065081a101c0ee85ad032a04542658ad70086082403281dd046e0954112813101d603ec26e8c1d1a0637846d08c9501463f5c6f6413181da2c1409e813101d108960ca811501d603ec0ba84dd044907760ca811501d603b407380430412432c14b81dd08331f4c06d8dea83bb08243eb84290ab618dc0ee42259a0a368c6f88c97227a2c3207ec2090996104401b804300ca065408a80eb01ce16a42d090cb1d4208140b790bc80cb08941a54037806e10342088195007a0ce413340378842132c021832d021600dc20684070b2e16a42f585f10be60b1407e8411032a0bec7b2845b00ca069c0ed40658216065420c806521aa00a41af880a88b70bec7b281db005229d440a44218216010c01b85a90bd617c416280fd032a0c0c210443b825e1b8a210c4cb065a165c2d4840d080e106617d8f6503b70bec18380950302076c1d3812f1f46407a01bc25b006d0b660f08ad303a62eda095ce9f085a125c21d411d832a1e4c08e8f60806f03f426585af0bce010c20684110412132c3d3850d0b5e12d431d8af9040a0b2426b830901d600dc0b888f70256036c09e81e321a904f64ea8341086a28dc4778a2e825704f44ea8341084241e48a28f5881fb0be40ca85ad0b42010c20684070822082428a812b040a0b2423780eb007a0b6458280db03c603f486a42d9859208242ca813c83c7401431b84f10c1104f628a80650fa6389a095c2090b42010c22d81950b5a1034203841109960814164846f01d60cb401e813d200a18dc31982c90512401406d8b0501d60c243108583032a02540c083a70c3204ac1048637072202540ff8181074e00d408b836903c6277451a8a3b138625c417e90090ce2183429e87110e161dac384841883c742640f185b7086a177c47890af1389078e4eb885f10b628bc47f89bf12da0bf4804860d05b2078c29e870f0e161dac2ae86d30b6616d482f81de827b0b242c18209027a16540ee4649827e0c4a0eec2090a2a41e40ee89f912a613d451f41dd83ba156c83c413d8a2a1f4c4cb8995122a239c4c18cb9027a1bda31bc9f9146610d451f4633a28a182627989fa892f172481f803106ee0b4a22dc043081a101c2658209011e2ac4309849708b605bc0b888f7065a12bc40b837503d640fc73f802909fd16560d380fd84de09cc04a830901f905de0bb80b90a4911ae23589508aab22142aa887e88db11b45fb450593a6272c4e489b713a2259430486a488733b8c21c8f7489d30f0c4c743378b2a45a419b448d8c8e13a2234c46911f2241c23389008127063c351809280c3018434c40ada2d217fc28280ac838307ec0e084c6867f0cfc3cc4479873a1eb2037c3a100dd0a4623c8290875b12341d640f1894e03c2311c623158918660ca86d88c2b18cc7ab44dd933e446201cc65b00710f5614484dc86830f54482429d86821d72141c29d050517ee020801c8bef1b3c209437386e637622facdf51bd217546f8439599620e545f24469a18211a22a7ce5d0772153c1a9456b8ad626222d3c02f0091168e00c80b907ea0e322ccc1710a6e0ee22b2c35f19190eee1dd8fcb0ac914867ff85208ae731bc6ba87651ad1135e26b82c88adf0c247c5456d8296051c17f438f82e20ef41c7456b932a0f4444143b3803a14941d941db85f60c1c0ed4319863219f20edc18103b607d2234ca1708d228f21eac3d51485148629089f9079e2222008c9bb0022285a26bc4d7019515961dc83b70112444a03cc0790b4d15560dc888080f301e444683c11125149604289e08a4711c44a045219ffe2792274c64909d1032e06582c8887710ec21745118f0e072a271c3510419136e4ae895a88df2d1473482c888db17545f9446199be0cc468b44519cf6006a160c2c10586006a21dc64f0cae196c21d443d9e96391c1a842b3856a0acc00d4203931a080c4ca4439894612ac2568a730c1d02962ec85dd189900060008181014a021400e442b89563f52213c015011a) (ReplayFast.packedGroup 6 0xa240d281a700521f7440487470c5d04be144817711e60a240bb849f1d42000404b803f012a08e4077801d0432101c1c0841104ce000414481770c56025423e83bd1d4208e42a8809703fe257c10482fb025e0b8c0c08325039e11a403f8e8a84330a240bb84528253193c323825f025105fe33782ad20a501a6750862b0a7d012e00281bb055a05ea004c1e71b8e00241af8dbe801333f400480211829011e0188363008d002667e81e71b8e00246a781d309a612fc80d81e700d2371a004c0090096371c10081ff1c7e0d9c28a8ed10099012e6e4800903d6361460a90351cb61e0403740098012371c02580698ab63722025c0091b8e33f40258da903ae12fc77184cd182a3e04362868509f217746df404b809600bc00d82050089012e67e80091b8e12fc0d280011dc644a47ba84a309561394307854d00960ae46488dc9041a008c2ab8d85182a014c1d08e750f021e2472d869f149a05fc03482cf1f2d021e25f808720d5012e0888ee880930124000804a84171a843c5806e83cf05dc5ad834a83c7025425c41dd8c8e19ec06541db86c60eda0e2c4c3045101fe89e914100fd070e29485dd0bb234da0d9c6cf1eca3cfa0cac315003505fe28f81e682ef00043734175800205ce102801a8287255c49188df0e9e3b2209dc9cd11960a844c640e3841243ec00082090f9a0a5487b80e3134504ce00a8048811b00ac046412b82e205da094c2770391048e06f89a281fb27cc4d18f291371036e2938286819f132419640c994063c0c4b440b984fe1e8477440b59a52156c69540a3898604c2039c0731281019603285fe8137122c6e48d39047a332203ec55b07ad017602e838a8087341c6108df70736376a01cc1f90a6900de05a805d08aa0322000c03901a6000401b81950412010c03282f505e20f2c24080a3065900f60748f45022900e6021809b0072000401b80d5065a129c0ca82190b26045201cc04301360cb4251803d012a08140ff81cb00860cb425484a7094a0824032803d000200dc0ca80a3019e10247a280db01723a7c21682d300fa14dc01c40db8466036c37940b989462bb4083849f0952129413f82970016401424a83bf0b32100a051c49f094e045407380ed01d608c414b800b0146106204dc0b9081e033c06a809501360e9c06dc03d0f36069c30c805d1e6e0c1c201409b83fe081404a80b90812041c06a8001006e08240218065093e0cac01e819501360a5c06d8e9f0c8e0ce409540db81aa127c20c9155200a2c14314849503163d1205cc001006e065408a80eb0172291417382611f4a104c1d28770817300040ca811501d603b401b82090086019424f8205052e02e41d280db0ee102e624f841908261b3c3eb81e30a05026e761809b0c2101fe07e913c80fb3ff481f85c91d3d0006104804300ca00f4085800101a600dc0ca812900fa069c3f0824f04d2099c03f832d0906129c17882e90ade3a5c1178fc7057a09cc861831903e901f60ca800101a600f4104804300ca042c01b8133065a12a40918267080202e403e831503020bd42b7413381a6070c014880b05ea07744024131823a34d42608d36823b12fc25e84bb1a71045e20e898c80030444000410f9366038e1e289aa80e744b449d406b83663c243fb405f87263dfa000c0430002100401e810b032a017c74f842d0c8e193c32d813b1f8e01ac19684a5095214dc169406b874a0b4a02fc06b05ee0a24000806b05860afc15a80db049e08240218401007a042c039817302fa197c05c8f6100be0cb425183530a020efa02fc3a500bd036e10480430052204c40587f11012409c56c86fc80e70004200806b049e042c08e82b5057e0b0c11b8043007a0a2401b819501f60b9c04a81ff0302045c24281c704120194200846507220e94343854f00e6038c06d90fb0626043c0c484331346190c4b3410fa1e643ec1898435031226b451b864312d9038e104914521e501ce104808f200a24ec81b80db210643cc189857300e619bc0d6814281b7387c7168cb90eca34a2039c7910a76136c0c487670e161c044928ef7089901ae104804300ca0004200806b062a11ba032c4c900c901ae021803701f6082403980e3057a0ae4098810f05f6188403580a301b5043e0ca8095087614aa071c073062a0004021810b006e0654164856f0262038c502847f0dbe043c7e380810a95038e07182fa8263010c014880503ba202a071c401032a04742428095074a060437986e280e70004021810b032a08240398309057209cc071847f09b20cb4253907700fe3f1c86140e3834e065417d87af044e01f42954073862a042c85c8037032a15bc2bc40018412010c0009165056a0afc1618237006e104c1ee8289049e038c1f683f105ee05fc7b0807d032a010c01e820900e611a42dd8e550cbe0ecc0988a6f0c922a8a098c9d5068245140ba40738f6603ec099813100e505fe01487f1101220341088814826307845698b37153a09ac5db40739ec201f4021819501f6082472a805d074e01cc65f8d2f1b8231148908e3080e71e5c1af847900e624ea071c00105ee0004104804322ca0b0c01b8413007a038c06e9005160a0b6409e817f07e60fd41058f6107060efa071c339021600dc209800105860afc15a82090086459412780e3032a04c42348095068606042dd8f6082eb)) (q (ReplayFast.packedGroup 6 0x1d415591170412254a03ac209001e00043e68075040a43ec05d818d086e3b6c35a870f0f6e082400780010f9a01d410290fb0176063421b8edb0d6a1c3c359874901c228a431c904881770004102801b001e000410487cd040a43ec0c6807501c20efc0bb81bf0626064c0e781e503c21c3c35a86f9035a040405d849f090207bc812859701a208cc17080fc839f000410487cd031a073c03a41bf801e0004104820521f605dc3e6818d00ea03840df81e5039f073c76d86b50e1e07863db89f880eb01d44f941cf91e63d5a0dfc18d0d6e12720d6c9851db506ae0c88266831711a403f4153840e246a08bc1e7022e2f92097c55b07560e4c7d581a30f05045e08b8cb1025e0d8c653818b199104be6648117072a32c46328021198e12fc2ad8afb0e262a84047812e822f331c08b8cc90742156c0d68cc3074a06ac0a989e68357331c664855b0742319425f81aa835b0e7c6638c65097e156c0df81d318ee00bc02481ab997a0d5c1b181ab194e06b40d141bf998e156c632839f097e425412686c509321a1427d815386be32f2097cc65198e074c2d38c76822f31940f38cc7025e00bc63b8031194e155c08b81d3097e092c3bf86cd1f022f92097c1e7198e319425f8557025e329c0a98357199232f45f283a1035a068c0d5412f97ca06fc63281e7198e054c1ab812e837f079c6638c6503a60f1c63b41ad87420c7c0ce835709a2156c04881ab0d0a13dc2ed85d3035a3f7c3c08e5b0d7e320c81a8f870c161a720d6c51f190506ae3c18e751905068e39983d2831714740f38cc7178e3f7a0b9c02f009104be25f8f810d8a1a1466484bf0ab60e84728824c822f0d7465e410382e205a40a840d9932a082444140c58002040a058c19106720104085814d04cd02b60c88115015a0b4424f40ad80020ce40c880c50be61bd42f780b10a120bc410687f50159031605881910dea38fc06285e905e200042e840c580020ce40208f0d0322042c7de8180816300042bf82c50162022c10640b180020256192807880fb255c233894080ab0ce4199400f800205cc007404388da2fba01fc0211f59003e021812f000205dc23e800f1baa37b46ad8c231bee0d5c5308d09097e013c7c085cf0d861c5c3008415129d003e000847d007e010c097817706ae003c02a8da51a86367c0488cee80ab003c1d081a3011e02c418f809500a601546ac8ccf0ab612ec26886d5004201a410a87ca80ab014c18f802700fa341c01080c500aa084c3e5407d8ab601f403740b19ba6354467f855b0976134c0e98fa92129025669e8d9119c602460e99038801f023c048839d183e10340074091984212ec2ad807d1cea302a03ec7890e720f6a034c51f0e8639d2033c55b1a0d01662b481a3037e1af43788398807f000423e803e809f00840e987c4807f010c097817704120d5c01f804f07420e743418c21183e156c206849f056e2562027cdf7184634246ad86db1bda0e7c25f8f811be61b1420686851eb613f2007c3a1073a308460b8c1d184a307c0078401183500fe09781a70086025c04a803f02ee023c02c8237064a01a424a86830e360074027807d012236446ac8dd31a0e37dc0d0851f063e13540d581a90436019c16786971e3208ca048c55b0db501f61048a1280d30824047894300d2156c0488c23004201f2048cce31a121cb467f407d897e41bc6c98fe11b0d01a66c88c211a0e44046fb4059811e05dc000812f0086069c01f8095012e02c438d801d009e0d5c034805900fa0242058c1e1157a2d5452c81ad162d024605582530e323cda03ec12f034e010c04b8095007e05dc04783570fbe0074027806900b2094c192898c80d337dc61186d51a11016602c8c21018a341a02cc55b00d2016460b406980ee1b54033820b19c501663418be9010e2f5a021c12f012e025401f8177011e0d5c7bb81ff1eea3b8c7e584e500b208dc111804f00d2062c30b8043022e1b5460b8c0b184601f460c406980b20bdc1028069041219f400081ff1dc601a402c82f71eea128c255861101b213940d28fcb007e088c79a82f505ce444404a83bd040a06dc09785110d1202c4048800104123a2c1f390c5061a2b9438790d10da60f041f08a2a8123000410486150fca141202cc09703fe3b8c27284ad09563f2c7ba8069007e44447bb81a5012a0164141838f01221e9c3168631069902460e7809703fe3dd477184e5007e02547bb84ad00b2069414191111f960ef41028069041219f412f8091074a0cea048c001012e07fc7ba8ee309ca00fc04a8f77095a016438f804f1cde44447e583bd00d204bc0bb82090122455430a90d107221d6a048c001011e265c04882b70bea37b468183a30189073e000809703fe3dd477184e5007e02547bb84ad00b21c7c0278e6f00d204bc0bb808f05f2123c0e78c1d1bda340c8aa83a10189073e000820901224344214855b0fad01660d2871b0316016410e418b834a1c6c13c818b003903be0e684ad046901a603484ad088901a603481a5012a05dc10481ff1dc6128c19f80ee822f34245f48cff1a02156c30e40ef91e60c9408b406983fe08dc034803f034a025c04a81771eea3b8c07784a3095a0cfc00e849f10ae0c947508411080e103413383810e761bcc17d4069807e3ddc0bb867900d104be102812f0002186a097c001025e) (ReplayFast.packedGroup 6 0xb542a182d10672116216ac67705a7079c2b142d18412128c256854505a20ce44ec42d183ce169c5ad85be859f15242a285470e6e42ea120c5e104810afe7ab800a85733f2c27083bc855f05b40f98520808b09bc02242ab82e205a40cc821885430ee43e783bc83e7082439041a780763dba0c2c1850f0503be0f983b90aea15dc09540458082044c0e381f704720114077419d800205941094199884615fa07fc0ff06d504160828048811f03ac820406f832e08cc2bf80b2808b01042bd403f91aa23b2014c3391d4e069a005cd0303ce37ac25f8d8d183a00840ce800b1bda156c28f83a100de0d3c12681610f021e243c182370052297409b8e5b0d3e1a1401780311d4640d401f80491b9e0b3c0f5808f06ae0c7c2688ee31eea011403484f70956183c21c8587046637bc0cc82fa807b0ce401e819704190a762d986050b0a199c13c903a82970dfc03c4147828e052c0c042958ce62b22141c26f049e1b3a10ec229043901f603e8950850307bc16e821484db05ec383852284af0f3449d416182c239d20fcc6c320d506365eb8c5503ce326464d803119260244635802f009213ac1928076830707e4894407786c6324c64d8357030606345eb82071932156c63d8c5500ee01bc04887810f121e0c72d869f034640d47d685411b5a27320c6cc93192a060c5eb8c9909a20c7c2ad84bb06ae215463d8c5500de01a404887810f06396c34281a3206a3e1c27b860b0ba6176c34e418387422f5a0b2c1650ec1048e20681230d2209ea091c031047e00842078401024635c40e881d7048a357c63981831ad5048e200840f0062048c52e818d03a6374c2c68de28247103452e827b1ab209b40188d51098a103c200818d1aa6092404f85670246095a13ecbc71f5509ee89f8df884db074c299425f9a86074c6d2425583aa337a119c19701d62c42117c3390bc1078e74f909a81e703cc2d741e190f609b444b41cb848607820d3cfa3011902be31a862d0cc2095411780af04ee09f42bb825520ee078c0cc40af833218c4000857704aa18b40d382eb0cae08cc00a80af03960a1418a857c834f069c7b4422f85d63e620dfc7ab0c2906660df857704aa0bac117819904ee09ec12f82f309c506fe12f80948333132c2bb825505d608cc12f81a71f463a9c31881bf045e02bc17c86b1062e044c0cc425f8aee09541758233045e1ed426590770c6a18c431681a71d8a09dc12f832d00320d9c0d387b90926149a12fc22f0b96069c7628405064a144c32c41cb84be072a13fc3391d89058e0f588171d4d00d601a816284f300d43b542778c6218b40f742758f361c7a135c0eb02f109a613482b106d909a61a388ce84cf0bc410642658d8e110a0b5c18f02d509860f78613044501ae340806a8233046416b423f847e1a0a129c25303a2075c6be423f847e07440eb8c0484a734d40ea8cdc847f2fcc0ea8be682032f545e981d317c5035606a81008473035419040ef81aa03ba02ac0d500a902c606a80b080f7035403d423581aa15b20f1c0d503c508a606a87ec8073035401c421d81aa08720a6c0d50299089606a84568447035433440a781aa029a10dc0d507bd086606a8490842b0354225421381aa102a105c0d505fd07d606a82648213035408441ef81aa07d20c0c0d50301035e06b8ed7001e44ea0f2cf4307da44920f0c245022d06fe06a861f0032109a0bfc93b10fe0f444a9417d810a1f020b6c16d077d004650a89a7002226320bcc0d5032208fa0b5c4f502fd03760e186271a0503560f080d5037e079c0be81790c9a05ac32d85ff080210bc06e81151ead078620780d4839f175c08b40d5839e06fc0bc86550cbe19340b5865b060a045420880d501a615c20e7c1cf03ce06fc24a817d221203720e7c1bf03ce257a0dfc1e7060a006c000865d1f7906b61d0834e82fb0d8c0be865f077a0d9c32e800f012900961de8024809f1754027419b8222006a0c9ca07111e0f0c510418d8f8e31aa0afc02f16de003c39441438cee3b8204ac0951edd048e20b8762821f133c28d868a820b003c022403180620d8c024410184ea1642078c3090b9a0992071c3a101bf2fcc1ce8c4501c60e7462280f102022f8c06f871482030e742078c4481fb016c292838a81bf130c06f8c3e81e3103462640e3880230e2070c2552025037e36487730d96008c1248567133a095a05dc3a10ca501962588064802f005c14e407580660fe2032c4b501e100ee007807500021144032803b1e6901960078209040a43ec00087cd01760aac0c6845100ea05dc07080e3021e037c032870f0d6a0d640824065801e0824188819b0cca170403240e381c207fc0078209040a43ec00087cd01760aac0c6912f209a01d40f0870f0e161ad437c86e101c6048c08240e39c96000410487cd2126454c2d8908512ce057c4d140e1800211f205dc00100ea11f4000800f225e4134104808f09fe195c84940758412003c00087cd02ee01d414480bb040a43ec07182ab05420abc0f290f30ac2170c0708281041e08840a140e18412003c03a820500021f3487d82ab1ffa003c104808f03fe44a427f40d18b52128205dc075001e000410487cd0176038487d80d112750386104800f017601d400087cd055624ea05dc00f0412081405d90fa81a30a9417781e48177003c10480010f9a)))) (q (q (ReplayFast.packedGroup 6 0x13a406c401180220ba4116401185f210a417481e7047e0e840084139890e03167858104816719d41f140ad8f7205b2053c57f0a5604e2047c33902f101e613190870461018e2a983d880533cac08a4025805204440008029004a05f47b7402580820ce404181ab0052009406283290062079c16282c31da2020c19c845f00c6122417d857b0472139c0fb85be80c7079c25587f500ea05c40e0844f080e018c17d4029814e00a4047808306ce00042bf80310c560ef403c40a78052023c02083671d42000419c849f080e15fc0538165015a009476882e30b5200c431583bd093e132c19c80b31eea1fd40fe830305f502ce3158339038208340a581ee811f0a541b3802880f30e9c03c402983ce127c208819c804b04ac012841103ce127a012c0010dea00942658577011e0b0c18580b31f32006401482dd0435023e0128577022a16a40474025855604542bf849f0bd203b41b2802485571bd404182c30bed020e1558083025700040be80948107020c0f3828e81070abc20682d501050476262820a81070ac41ab82af03ce0aac16180010672103c0418401006204ac1de40838b9e01e43e48391191a026c08e855b0062321426884f70ef21e1473a8082856300041578f6f0a420e9401883b680673d2c01942af83ce103479742ab83ce114a154c4ef09e6255214dc469064a275214ac411093d06d626181b4851f1cc416b8fea850b09bc7ba427b9eea00bc082800104660832134c0530d1a40d2133c26707420e7c6f9426798460e7460f426585e600040998049005e099c1328049005e04cc1068b15098d099e0008339041a3da4263426588fe148212bc1330426112409a41f995f218ec0fc425580260412125c14f001508d609587bc843310341d341f9864622d20c4c18f031221f20aec02102b907c63da80ca82fb0af421e80c4824702240be810280e701cc0914033838e00cc15c41ef8cf207ba0b4c1eb0669057e0cc8798825b05c40b4857f043102b606980ac80a302e47ba4047820a08d47924037808e34e401b81e7009238dc017812c808f079c129803708a20004022c17f0e420f9201bcd3906ce01446fd80470222045c07d83391c6e00dc0228d8080a30a241b38e3703c2127c0eb8954806f34e408581110226010408b8e2f001e0d5c1b181e71c1638dc10581d303f21c5c72683310c0239842d58ff50752105470e8e2503d600dc1cb8180808f079c71b8d3900a236040e9820b001e0d5c627802115421b0c36287170d0a092c0238e0b03e20cc2028c15f022e34e40f38e370672095407d8045808a002404d809d02be014408b4255801e3afa129c1e1093e2552105c4c3222901960328ebc828f051c7924051897e01420f7d1690bfd054e26884bf02a5061e0c382f9030e0bc403e40a18552255203ec07d05ea061a03ec1870416255c1c8807d08e224bc43f818f122a07bc31e8603205a02840bd814504ad02864aa80a10e5e253a0f7c957041611c448a892f041621fc0c7839102f6095c1ce81450a1e0df42fe41878d260bcc46f869504160bdc49781870c26203c23281a312aa0df433783110e1e1e9423886750da2110c0f785830b62177c275817884170e440078073841201ca0f4c305050907867ad83d50015073619c84630e6103c676680f106520fea06ac16f01a901962e280648347168414a4017815e190200ac015002d018e75c806283430d6c0d14069834201a2097c35f025d06961298a60817303ac05c411b84f6046c0eb8254831706340c581d703aa31420c5cc6103a231ca0b1c1e113aa0f44520413b834a12b409d81cc82a7075c7d483fc827712c42bb860e827308047ba412384ae2502033c0671a11046e3478d3681bf037c62540ef84160412049c2091d6e00f203bc1f302d900f61578b5b067200f4291817b05561ef201ecb5b067202fc01e865901de01047998123111604ec0028a07140601c40a981630afe01dc04980eb134e0c0409c811b081a060c20b8de30baa379a0c1cdd30baa375a08dca030d8e0e0450681e911f205e408d8a1708d2199c30383ad1ba105e63688a4c8273155c20384011eb609942fa8a170c4a37e46128d95023a007c09f8160812702fc0028b5b0672081c0dd82fd0cde063c04983110e2205e447c813f027200d420d841f1ba210046e641638d8e1044204840f01a617d41c0826508d1054e002804b054e0a6c0cb898d1e9a269a09dc1990f79048e05f8b5b0cb203bc19c800b0246060c2b1867b0096246c3a28f550eb9048e00580bf1dca054a077c3390f760414849802d005e3e741428269001500f605f80790a2e00f44658105056200b4015800b1d3a3e7201ecb5b1e960834020803d01de060c77183bb038e0ef4272805b04ea08ca077cb5b06720aac7a5820d05e6065c19c83b9014e0e0c13380dd0246062a01ecb5b1e960834179819700820ce42658411081a03bc1198115007a3dd48128383031502fe75b88f3017d033e0b19112817f3adc067849f0c561044398800f06c60ce403c8203054205c40b4857f119602fc09d828f0576269a05fc40d0822063405f815111f1033e067849f09960cb2182cec30b8e29ca181c6730c5a167c19b42ff8ace105c1f442ef85de008c0108be085df2fc400f8c5e85c3436401184de85b30dbc01d42d7899615dc13f42d183ce) (q (ReplayFast.packedGroup 6 0xb401583b100422bec11b8147031a1c5411e80c104be132c00740c38016079c0618c2109860572061c55b06be06147d540c183ce37e413e80311bad02de0f380b701860b140d28253081a0302061c0b703ce030c24f81e1018b0c940d580030009030e05b80410062079c20680c1034a0d84043832509963754005840702be379420b8192818337cc0c38292816f079c0b981a5008902c61928004815b016c11c40a981a60f2c0818090814b059c06a40978976043a048c1110161021e253813a8103093c10e407d86ae00a4151835700520644012835705ea00a417c82e90cfa01f40ce8133042a154c0e0407d81a60d5c17a80291e56120408182c9033a05cc77c407b82fe00a60148149032207fa036c4810053034c0c88151024a3f3c0f380290cee02b43dc87311e5e407c10c40298052191c06982f5040e01b4099817300f500a617a80d3040e0b24036820102660be40c881031f9e05cc03d865704e6171c01482de80f7032c0f880e1082501b60698191024d00fe1068139007d018618e828080b30f440904053856e02942de404f84ca0132019ce470065010e7a5821e801b073c0c64003864a031403d83630f7a15fc0f385470ac6199415080e704021ffc3638659149a076c10380fb028a0ca4054848d00da013c00682350006025c6318c5b18ae045c0ab8c60801b1234194809906ae10041fb840707ea02dc0be813103ba146411b82f5053601841778bf11a66344c67b8cd91a5e33a4029831f09a20162001c32906c61ef40b880190132079c10381450752155c1ab8235012e01f4148838d0a3204dc00180810262003400f80c30d4e1aac39e87850122021a006c04300190246298852f0742162c006cbe717d600345f64003826e04c404080030d4e1aac39e8785010e14c41d082f50086265a043cd1505fe348a03ec5ed00f902062308d251a2e1c7420b8751087d013e1b187bd040e05142ab817106c6079c1ab8081009e01f411b80610202093c2f680210b4610041fa8519053606b4660404f803204dc14882e902460bd41c681f1081a0b2428c81170282098c0488021010e33140278c74812304045ea8bdd02b62f62043c08712aa24542c581c4810f04041d0816118ce074c6404081865202640f3802301020b2406580f300fa08ac09b817d0186030428c86ab0d5a00dc10587850d9214c483583a101f2038a040c023046e031c35686c904b61c540da803680fb0b24065822705f501b619483630f7a05c407380fb028a155c1ab806d012202040438d7300fa3002040cd2b17de0e8447c8081027e103469340878122033403e8e2b010e3812066cc3f1852021e0e9808680fb024404c8fd704ba08dc079807c812331745ef8cbb194232e40488c6e815305c40738075050a12ac2d1408198ba34a46958bef02623444696813f07420c7c2688d2708023484673856700d101b61b187bd00da006404c820701f6155c09b8291071a12ac03a812305c20bd4206807d0152033412484c501022f7c65d816118fd03366958bef0262339c1d08160815326344c182b901023b7406083a11a5501f66218e07006e35d469680911c59018646f820912820b9c03e8060810b099c049407b818a042433d86750c8a151c00a80a9010a0fac2a380150212191433a867b018a01ec054c0d30f36007406680a9217904262a382d281fb03f40844139831e04e216bc3390bf5048e19c81228003000431141898002062212bc00104ad08d619c8234825b0004096415f8672057a16ac0011509019619c806482c700040b1404580020112078c33901e10b160008ebe857f00047a342418672090201ec0010079066619c8198807f000401f426d800209b20dfc001037d09ae19c826a8097000402540fd867203f204ac0010129064e0008192819b0ce40664133800204ca046c0010119036e19c80da835f0ce40d742b98002220a158c0010aa9053e000814e855f00042b542ab8672135a151c0010a410a8619c875c84070004101417f800205fa14fc00107c90a560008558800b0004002417b800205ea128c0011d69092e00085228463000422441bb800206ea02bc33900ad08b619c8526843f00043ce42138002087a106c00111a90826000887e840b0ce41a241ff8002084a0fcc3390a0d07be19c90928383000481141b186723d120d5c0010a2d03a619c80e8833b0004106401d867200720bec339096d05de000888082eb0004446416f800222520a5c001111504e6000887a8243000444340f5941a04844dd40ef84b618ea053cddb0ab6377204bc25115f102065ef83a119750136000804c80c7079c32c403b853e0a8c4aa4029899616ba007c0170f7e432a000c001001e39ec0ba8097005205dc01880ef02de00ec16c86570362018c87c8777001500a60ba800f02ee00041048411080e132c01d8205010207fc13d912f00621e64150877b0b3616740fc82be80230ba4014839104120044390816c802303d4008804106723c340c880d3014d03d606c802907220bd407a814b0cea19ac75b813882f30e8411f414b80520e441048eb70f7205ec09cc23f0742069207ac0110322034c7884029812600440c880d3005100462438325040e121c17a80d90936121c06c82f50402082475a81390aae011c00840d98a160eba008c17b049603d419a8011131a) (ReplayFast.packedGroup 6 0xac0078041040e00144e6828905ea00fc186870b0dc2000c15a8a03134e1a6c2c740058082000c015800f05860014015800f04b6001a007c2070056003c166867703ce0b1c14585a50b2e09fc398400f8056004c265800f00521684057832f01d608b406d866d04ed00a601580130402132c103803301de1e9c57c8ee30555006600c817a802700ac103801303ce0a2400780770222042c00180310cb23fac13681bb08620cbc002866f000e052c4c6818f1f92280c0c9870f0da61e9401485d503be092465683ab194500a62db8289022e177c01483ab1a2e32140e9826f1ac500a668f8dff03a608f420b8d6700120a0c70740078026079c00780070baa00dc1d083931869004e009800f0709004e015804100260af44d38207139a052c4a081e700560a2439881430a7225a40dc8dac8027052c020802b0512081c4e680770006001401480ed031e3f24386878d0e1e1e940f386590d8e078c1ee8013142e00d405484651d56014201ac8f921ea08440f28a0c802700ac1448041040e273403b8003000a00a40f3818f1f921c2c37086751dc203c40094029940e00ac0208207139a063c1448fc900ee000c0148f530b06012c50b867505d62b2438587010e22063c17e8a03141a26ec07a80711ff600d44c680e5056a269a025c02b040e27340c782891f924394025405185ea2632025c70b0dc20104015898d056a08040094029840e2734014866f142900a6100802b0082081c4e682fd0512155c02580290006052c4a08853142a25a4501818f159a150438586e1002603245a782b5037a263417c8a170b16047c14e85e3097601a2025c2010056010410389cd051200fc188870b0dc2012c15a8013840e27340a58941142a25a44d385b90f1e05ac0098a028097012c0158207139a0a2401f83110e161c0447c820105fa0b244278853142a263402881170b16161c50b867505d62b2407b89bb141a281c30681190b6e09e41078aad012e026a028c02b040e066a025c02b040e2734144803f06221c2c370841103ce003c2ab8cb9197632ac5ef84bb1cf2147462e8c7f0f0209340e984730e462d3c02f4041840e006c015403383ce19dc2b187b9045e05b2015c207012601dc001800f0c2e012c06c80768033000c039401782e242f2009c00313c9003e007800300ed003e00982070036004c00782b504020bd41038289007e005c4e6830d0e161b840bd8295134e1a6c5014017801e0bd4103803f00260b0c15a820105ee0b9c14481bb052a00147e487110e161ae4370801705622d3c0ba4017878623f44de83491459004e10381e7001e07340258000801f003c0b6401189ca3b8a007c1e70cb2003c000915b040e012a007c01100260cbc075800f1d0606440c0805b0e5e0e22007c011001e0e2437780ac801f004c103800f002e0bac23b861308861c1403180ca802f081c0088013065e0bec2f282db044e05b405682d68027081c00882bd0026005c00c82fb0bca020c0d940198346005e103801300220af41c38155071244c425584a509621c0c10d82fb010606ba009c0111d06034c0c8808302a1004610382cd058e19dc2e18223044a0e2c02e8019002203f482b816d03f21b1c1204011840e0b3433b82c70b8608941c580190446003c008840504c21cac140833b03da0bea008c207059a19dc16385c3044a1514102855f0021003e10382010e7604a4052800f04de179400984ab044a07d403a867705f60b340a68fce8027080439d800f04de179410382cf0716004c02d8edf002e09ac52682fa802f08041c580131dbe0b3c3988e568023081c16682c70cee0a2a007c1c90856071a005c04d00520042003c0bb076a037a000c0b7000e079c0158001012602141d0840d00a500062e7800f002e00ac19283a50062079c32c8f330022002c0b98231008a1f6c03f808f065607cc09e800106f6189402b811b08220592015c5cf001e00ac00b402d80623d2c020835703ce0e941ba837706f20c9c1e5802d00663b8c1238275025a1d7a016c07f033a0bcc14d402b8062079c04a81991e960ef4894802b074a0c941958375079605fc0af807f1dce058a015c24b02f200f200bc00b009a0414016802b002e06fc74e8094802f0954026803103ce1964001801703de0e440a7400f8c2e00c400781e7081a0e9c01e400f8016079c05181830386014c1b983ab0762393c0604007801602dc0f380070062003c0538d011bb6372c30b84c306be134427b87790f0a39d46c4400f801e014400181f280a3079c32c8ff9004302c415f4017806209540f78614801f02540188f4b03ce067400782f1032e0bcc012895503560e941ba8379068203a403f8115005e1e6c028400f8016079c026810504aa003c016801507220ddc032862b0c29003e0f3803d0356114c13340078016079c28e8393001e019c68384bb00620d7c1b4852d19fe13440d084f70e4a1dd41b88717000e1d62007c00b03ce00c400b800f0761005e610812f182d003e06181a9001e130c1c9836903ce2bec00b8173005e0eec05f818d0e2a03042658087019e2e0c3988020817f0e4c1b481e7017d005e06181a909862bec1c9836903ce005c05fc411093e103c1d38a14802f00c41c9836903ce06340968715047a0ee4060825f0996005c1478021842602fa007c4c303ce0b140828251159e))) (q (q (ReplayFast.packedGroup 5 0x4340d88055005e00b2019c31500460a7a001c003002900961a88034800700ec02180450076065c0128047062a05cc00082a7004200cc00183ba808f079c18a800103ae074412280690822046a01dc0310075011616281e7008a08dc0ca8001034a08fc0eb81d11db21b0c72d80671a7d011602382c503ce00140ca80010486062a020c30d2012017200ac049064a0112005c1fd0015004e17680050636000415d82a5051a009445d400b9216002c456802b00b20a64152800512c200ac00981e701a1004e4b8800b0b9e004c00789668027004c0f380148027004c0bb83c912d500560208255067a04140f78657002901062e785f900560b1418a8a708017002c020804b1216001402d8001054e0a344b1405b8056015e0cb802480970bb4015404180560bb4008c0eb032e045407580b907b2004417281e8802302ac0088060807701c4015402d85b607a479b400f801e012c00c8057055a0104015803b007e00b41ab80350116154c31f81b703f5012e0258059862a000202bc3570089012e0078357008a0a9c021c2ed000900ee17883570076013403e80008077006401d80428033006409083cf139a0c944e280590031010e17a8004805b173c016400f80ae003a00ec02f003900f600287a3014100160258325000900b627a802c80470d44015400d801a0374036400d864a01b4006802300020d5c0f083630086038c01e40438bae156c0a98e068047000403685dd06c61764704800d004604740e5807301fe01ac04c809f013a1b0c71180091c9a16040218d7f00f21cfa021c04300b501ce000806d0bb20d8c08d805b00e33d2c028406d893e0312033d03505da019a006c18d022e00342ec8cb880d335641218c7280cf07ac0154065864a012202bc3d102dd00b615480568007000c0164063800604aa021c0030085017e00189f8804b000c012405d80060622027c003009d016e001827a80af000c4a94053800606fa028c0030129012e00182ae8093000c12540418006426201ac003034d00ce00181aa8057000c0ce40298006237200cc00313b5004e001896e801f000c51f400b80060b52003c003054500161018003800a0c94001400583ce081c003800500020b4426e4007800e013483e80050266080405c822102e6196422e4005800e000c168800b040e0b2c03682e70226095c002800305a2002c10382cb022607fc003825904b602f2005c2b3000f05cc0f382d1009a081c003800b052e1964772400b8002001e0f3804d021604cc005823105a20cbc32c8201050e001c04680890091001e10381130006020411482390aee0bec0598134800b11d4001c0770032) (ReplayFast.packedGroup 4 0x34000802d004a01941538003003e00a40b48006800700440118019031608ec00b81d5000500b6021803a8057002c01d4027846e00b2008c23703d60042012c2370079008e11b806e804308dc06b401f846e085a00dc23704e100660f58f748007000c67c401780063332003c053003d00160048451000a018c0074005800a0bc4004805f003219c4144830f00060024002845100f60a2438786d303b206dc00d4005862a00240108003000a08dc16482890032002402f8017007e434c38786d30056001c3168631007200cc01181df09e20afa003c01705d600240158451022604cc0b98007098e11ec12b40178012005c010c06308a1005e002823705920024228810b02260bec015817303fe0b6c00b401f800602d200dc0250055002618a80090006006c0158019051206dc0fb809100821c3c369832503b20122004c02b06a20142002c015000600141608289049e096412d804b05ea0bb40f5801900821c3c36981d903be06dc0118003006200245fa80371a5633ec6318ceb1a2a2c0c04e801f063e009c0ac87948013000c0048bef00422fda004c0030062067c004802119ce31746888cf505c200ba004c003033e33b400481171a2e027400f831f004e09a2010c5d5004100be013809d063e09a200bc2fb1df2162400b402d8156)) (q (ReplayFast.packedGroup 2 0x15c01d40018006003c0168005001200041798233000d002600181330462003c0168005020e013c00e80271d860004003c2e509d9000600d80008007079c01d82f10076000c00480068007000c0168021001200ec000802d0016004403282a7051a26d2001c0090076000c003c0130029000e01d802b0012) (ReplayFast.packedGroup 0 0x2000c02640018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25644 : (runProg 6 (evenMask 217) (s25644,get4 s25644 0) p25644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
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
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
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
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h84 h86 h88 h94 h98 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25644 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4182,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5791,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 (R u98 Z2167 98) 106),(R (R Z6927 u70 70) u108 108),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R Z3123 u108 108),(R Z7785 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4809 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,Z6106,Z1389,Z1389⟩,⟨(R u106 Z2392 106),(R Z7079 u85 85),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3318⟩,⟨⟨(R Z586 u4 4),(R (R Z5183 u48 48) u112 112),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6276 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2673,(R Z7230 u82 82),Z2673,Z2673⟩,Z3589⟩,⟨⟨(R u79 Z757 79),Z5533,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z6616,Z1911,Z1911⟩,⟨(R u113 Z2958 113),(R Z7397 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4402,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1262,(R (R Z5824 u48 48) u112 112),Z1262,Z1262⟩,⟨Z2209,(R Z6979 u70 70),Z2209,Z2209⟩,⟨Z3177,(R (R Z7835 u108 108) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z423 1),(R Z4924 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1406,Z6156,Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R Z7140 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3380⟩,⟨⟨(R u15 Z634 15),(R Z5245 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6332 u85 85) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7278 u82 82) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5606,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1940 40),(R Z6675 u108 108),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u106 Z3003 106),(R Z7573 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4538 u48 48) u112 112),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1298,(R (R Z5870 u48 48) u112 112),Z1298,Z1298⟩,⟨(R Z2266 u42 42),(R (R (R Z7029 u70 70) u108 108) u118 118),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u63 Z3242 63)⟩,⟨⟨Z480,(R (R Z5008 u48 48) u112 112),Z480,Z480⟩,⟨Z1433,(R Z6199 u82 82),Z1433,Z1433⟩,⟨(R u49 Z2546 49),(R Z7168 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5281 u48 48) u84 84) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1798,(R Z6443 u118 118),Z1798,Z1798⟩,⟨(R u63 Z2826 63),(R Z7306 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩,⟨⟨Z926,(R (R Z5702 u48 48) u112 112),Z926,Z926⟩,⟨(R u40 Z2033 40),Z6699,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3050 127),Z7627,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3886⟩⟩,⟨⟨⟨Z262,Z4682,Z262,Z262⟩,⟨(R Z1338 u82 82),(R Z6079 u70 70),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2345,(R Z7050 u82 82),Z2345,Z2345⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z519 15),(R Z5070 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1492,(R (R Z6228 u82 82) u118 118),Z1492,Z1492⟩,⟨(R u113 Z2633 113),(R (R Z7189 u82 82) u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3536⟩,⟨⟨(R u15 Z737 15),(R (R Z5439 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u98 Z1847 98),Z6579,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u88 Z2903 88),(R Z7368 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3746⟩,⟨⟨Z1037,Z5755,Z1037,Z1037⟩,⟨Z2096,(R Z6897 u70 70),Z2096,Z2096⟩,⟨Z3094,(R Z7673 u108 108),Z3094,Z3094⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4210 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5804,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6931 u70 70),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u63 Z3128 63),Z7795,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4864 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7101,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3323⟩,⟨⟨Z594,Z5190,Z594,Z594⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6283,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2687,(R (R Z7236 u82 82) u118 118),Z2687,Z2687⟩,Z3613⟩,⟨⟨(R u15 Z761 15),(R (R Z5547 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u97 97),(R Z6654 u108 108),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2972,(R Z7426 u85 85),Z2972,Z2972⟩,Z3816⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4422,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1274,(R (R Z5832 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2235,(R (R Z7004 u70 70) u108 108),Z2235,Z2235⟩,⟨(R Z3200 u30 30),(R (R Z7844 u108 108) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4933 u48 48) u84 84) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,(R Z6163 u118 118),Z1410,Z1410⟩,⟨(R u113 Z2529 113),Z7146,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3413⟩,⟨⟨(R u79 Z648 79),(R Z5258 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z6346 u85 85),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2755,(R (R Z7284 u82 82) u108 108),Z2755,Z2755⟩,Z3666⟩,⟨⟨Z878,Z5623,Z878,Z878⟩,⟨Z1977,(R Z6680 u108 108),Z1977,Z1977⟩,⟨(R u106 Z3007 106),Z7577,(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3863⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u84 84),Z4550,(R (R u68 (R Z190 u66 66) 68) u84 84),(R (R u68 (R Z190 u66 66) 68) u84 84)⟩,⟨Z1308,(R Z6032 u70 70),Z1308,Z1308⟩,⟨Z2319,(R Z7033 u70 70),Z2319,Z2319⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z484 u42 42),Z5019,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1442 u84 84),(R Z6211 u82 82),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z7172 u118 118),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,Z3493⟩,⟨⟨(R u94 Z707 94),(R Z5286 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1809,Z6460,Z1809,Z1809⟩,⟨(R u127 Z2841 127),Z7328,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3716⟩,⟨⟨(R Z965 u84 84),Z5717,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z2040 40),Z6707,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3061 127),(R Z7632 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z3959 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z4710 u48 48) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1363,(R (R Z6084 u70 70) u108 108),Z1363,Z1363⟩,⟨Z2357,Z7055,Z2357,Z2357⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z543 79),(R (R Z5123 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6234 u85 85),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2645,(R (R Z7198 u82 82) u85 85),Z2645,Z2645⟩,Z3543⟩,⟨⟨(R u79 Z744 79),(R (R Z5477 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z6587,Z1871,Z1871⟩,⟨(R u49 Z2921 49),(R Z7383 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3765⟩,⟨⟨Z1049,Z5759,Z1049,Z1049⟩,⟨(R Z2107 u42 42),(R (R Z6905 u70 70) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3099,(R Z7678 u108 108),Z3099,Z3099⟩,(R (R Z4106 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4242 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1236,Z5809,Z1236,Z1236⟩,⟨(R u106 (R u98 Z2182 98) 106),(R (R Z6966 u70 70) u108 108),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u127 Z3152 127),(R Z7808 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4894 u48 48) u112 112),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1398,Z6140,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7106,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3327⟩,⟨⟨(R u68 Z605 68),(R Z5225 u84 84),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1629 u30 30),(R Z6288 u118 118),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2696 u84 84),(R (R Z7260 u82 82) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3618⟩,⟨⟨(R u79 Z785 79),(R (R Z5573 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1924,Z6660,Z1924,Z1924⟩,⟨(R Z2990 u42 42),(R Z7431 u85 85),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4462,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1285,Z5855,Z1285,Z1285⟩,⟨(R Z2240 u108 108),(R Z7012 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u94 Z3216 94),(R Z7849 u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4968,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R Z6170 u82 82),Z1414,Z1414⟩,⟨(R u113 Z2534 113),Z7151,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3420⟩,⟨⟨(R u79 Z659 79),(R Z5265 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1782,Z6428,Z1782,Z1782⟩,⟨(R Z2776 u22 22),(R (R Z7288 u82 82) u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3689⟩,⟨⟨(R Z887 u22 22),(R (R Z5643 u48 48) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2015,(R Z6686 u108 108),Z2015,Z2015⟩,⟨Z3018,(R Z7607 u108 108),Z3018,Z3018⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4606 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1318,(R Z6038 u70 70),Z1318,Z1318⟩,⟨Z2330,(R Z7037 u82 82),Z2330,Z2330⟩,(R u127 Z3254 127)⟩,⟨⟨(R u106 Z492 106),(R (R Z5032 u48 48) u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1464,(R (R Z6216 u82 82) u108 108),Z1464,Z1464⟩,⟨(R u49 Z2597 49),(R Z7179 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3505⟩,⟨⟨(R Z719 u70 70),(R (R (R Z5303 u48 48) u84 84) u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1814 u97 97),Z6479,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z2850 127),Z7334,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3729⟩,⟨⟨Z972,Z5723,Z972,Z972⟩,⟨(R u40 Z2049 40),(R Z6712 u118 118),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3074,Z7656,Z3074,Z3074⟩,Z3998⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4726,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R Z6091 u70 70),Z1370,Z1370⟩,⟨(R (R Z2370 u42 42) u48 48),Z7064,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5153 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z6244,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2665,(R Z7218 u82 82),Z2665,Z2665⟩,Z3561⟩,⟨⟨(R u79 Z748 79),(R (R Z5504 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z6595 u118 118),Z1894,Z1894⟩,⟨(R u113 Z2940 113),(R Z7389 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3773⟩,⟨⟨Z1145,Z5767,Z1145,Z1145⟩,⟨(R u106 Z2113 106),(R (R Z6913 u70 70) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3110,Z7682,Z3110,Z3110⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4370,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1248,Z5814,Z1248,Z1248⟩,⟨Z2192,(R Z6974 u70 70),Z2192,Z2192⟩,⟨(R u127 Z3164 127),(R Z7813 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,Z4908,Z406,Z406⟩,⟨Z1402,(R Z6151 u108 108),Z1402,Z1402⟩,⟨(R u49 Z2514 49),Z7115,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3373⟩,⟨⟨(R u15 Z621 15),(R Z5236 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1645 94),(R Z6304 u85 85),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2700,(R Z7266 u82 82),Z2700,Z2700⟩,Z3644⟩,⟨⟨(R Z810 u112 112),(R (R Z5583 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1933,(R Z6668 u118 118),Z1933,Z1933⟩,⟨Z2995,(R (R Z7479 u85 85) u108 108),Z2995,Z2995⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4498 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1290,(R (R Z5863 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2252,(R Z7024 u70 70),Z2252,Z2252⟩,(R u63 Z3233 63)⟩,⟨⟨Z455,Z4982,Z455,Z455⟩,⟨Z1426,(R Z6182 u82 82),Z1426,Z1426⟩,⟨Z2541,(R Z7164 u108 108),Z2541,Z2541⟩,Z3456⟩,⟨⟨Z676,(R Z5272 u84 84),Z676,Z676⟩,⟨Z1788,Z6435,Z1788,Z1788⟩,⟨Z2806,(R (R Z7292 u82 82) u118 118),Z2806,Z2806⟩,Z3694⟩,⟨⟨Z922,(R (R Z5668 u48 48) u112 112),Z922,Z922⟩,⟨(R Z2025 u104 104),Z6691,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),(R Z7623 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4674,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1326 94),(R Z6054 u70 70),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2341,(R Z7045 u82 82),Z2341,Z2341⟩,(R u127 Z3258 127)⟩,⟨⟨Z512,(R (R Z5052 u48 48) u112 112),Z512,Z512⟩,⟨(R Z1471 u30 30),(R Z6222 u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2622 113),(R Z7184 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3521⟩,⟨⟨(R u15 Z731 15),(R Z5310 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1823 40),(R Z6488 u118 118),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2860,Z7340,Z2860,Z2860⟩,Z3739⟩,⟨⟨(R (R Z991 u4 4) u24 24),(R (R Z5743 u48 48) u112 112),(R (R Z991 u4 4) u24 24),(R (R Z991 u4 4) u24 24)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6892 u70 70),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3087,(R Z7662 u108 108),Z3087,Z3087⟩,Z4046⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4757,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,(R Z6098 u70 70),Z1381,Z1381⟩,⟨(R u106 Z2381 106),(R Z7069 u85 85),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3297 127)⟩,⟨⟨Z562,(R (R Z5161 u48 48) u112 112),Z562,Z562⟩,⟨(R u94 (R u86 Z1546 86) 94),Z6264,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2669,(R Z7224 u82 82),Z2669,Z2669⟩,Z3575⟩,⟨⟨(R u79 Z752 79),Z5513,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1901,Z6600,Z1901,Z1901⟩,⟨(R u113 Z2952 113),(R Z7393 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3795⟩,⟨⟨(R u88 Z1162 88),(R (R Z5783 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2121,(R Z6919 u70 70),Z2121,Z2121⟩,⟨Z3119,Z7686,Z3119,Z3119⟩,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4186,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1216 88),(R (R Z5792 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2168 106),(R Z6928 u70 70),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3124,(R Z7787 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4822 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,Z6108,Z1390,Z1390⟩,⟨(R u106 Z2393 106),(R Z7081 u85 85),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3319⟩,⟨⟨Z588,(R (R Z5187 u48 48) u112 112),Z588,Z588⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6278,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,(R (R Z7233 u82 82) u108 108),Z2678,Z2678⟩,Z3591⟩,⟨⟨Z758,(R (R Z5538 u48 48) u112 112),Z758,Z758⟩,⟨Z1912,Z6620,Z1912,Z1912⟩,⟨Z2965,(R Z7411 u85 85),Z2965,Z2965⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4406 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1264,Z5825,Z1264,Z1264⟩,⟨Z2214,(R (R Z6980 u70 70) u118 118),Z2214,Z2214⟩,⟨Z3182,Z7841,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z426 1),(R Z4926 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1407,Z6158,Z1407,Z1407⟩,⟨(R u113 Z2525 113),Z7142,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3397⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6336 u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7281 u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5613 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,(R Z6676 u108 108),Z1944,Z1944⟩,⟨Z3004,Z7574,Z3004,Z3004⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z4539 u48 48) u112 112),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1302,(R (R Z5871 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2295,(R (R Z7030 u70 70) u108 108),Z2295,Z2295⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z481 u42 42),Z5009,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1436,(R Z6200 u82 82),Z1436,Z1436⟩,⟨(R u49 Z2548 49),Z7169,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩,⟨⟨(R Z695 u30 30),(R Z5282 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1799,(R Z6444 u118 118),Z1799,Z1799⟩,⟨(R u127 Z2834 127),Z7320,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩,⟨⟨Z940,(R (R Z5703 u48 48) u112 112),Z940,Z940⟩,⟨(R u40 Z2034 40),Z6700,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3051 127),(R Z7628 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3903⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4686,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1341,(R Z6080 u70 70),Z1341,Z1341⟩,⟨Z2347,(R (R Z7051 u82 82) u118 118),Z2347,Z2347⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z525 15),(R Z5071 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1499 u85 85),(R Z6230 u82 82),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2634 113),(R (R Z7190 u82 82) u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3538⟩,⟨⟨(R u15 Z741 15),Z5441,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u98 (R u68 Z1848 68) 98),Z6580,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7369,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3747⟩,⟨⟨Z1038,Z5756,Z1038,Z1038⟩,⟨Z2099,(R Z6898 u70 70),Z2099,Z2099⟩,⟨Z3095,Z7675,Z3095,Z3095⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4214 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1228 88),Z5805,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2172 106),(R (R Z6934 u70 70) u85 85),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3137 63),(R Z7796 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4872 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1395,Z6124,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7102 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3324⟩,⟨⟨(R u68 Z599 68),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6284,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2690,(R Z7237 u82 82),Z2690,Z2690⟩,Z3614⟩,⟨⟨(R u15 Z763 15),Z5548,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u97 97),(R Z6655 u108 108),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2978,(R Z7428 u85 85),Z2978,Z2978⟩,Z3817⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4426,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1277,(R (R Z5833 u48 48) u112 112),Z1277,Z1277⟩,⟨(R Z2236 u108 108),(R Z7006 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3201 u30 30),(R (R Z7846 u108 108) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4935 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R Z6164 u118 118),Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R Z7147 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3415⟩,⟨⟨(R u79 Z656 79),(R Z5259 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z6404,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2767,(R (R (R Z7285 u82 82) u108 108) u118 118),Z2767,Z2767⟩,Z3668⟩,⟨⟨Z879,(R (R Z5628 u48 48) u112 112),Z879,Z879⟩,⟨(R u40 Z1978 40),(R (R Z6682 u108 108) u118 118),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3008 106),Z7597,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3864⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),(R (R Z4574 u48 48) u112 112),(R (R u68 (R Z191 u66 66) 68) u84 84),(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨(R Z1310 u30 30),(R (R Z6034 u70 70) u82 82),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2321,(R (R Z7034 u70 70) u118 118),Z2321,Z2321⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z485 u42 42),(R (R Z5025 u48 48) u112 112),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1445 u84 84),(R Z6212 u82 82),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R (R Z7173 u82 82) u85 85),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3495⟩,⟨⟨(R u94 Z709 94),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1810,Z6472,Z1810,Z1810⟩,⟨(R u127 Z2846 127),Z7329,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3725⟩,⟨⟨(R Z966 u84 84),Z5719,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2042 40),Z6708,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u127 Z3062 127),Z7652,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3967⟩⟩,⟨⟨⟨(R Z273 u22 22),(R (R Z4714 u48 48) u112 112),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1364,(R Z6087 u70 70),Z1364,Z1364⟩,⟨Z2358,Z7056,Z2358,Z2358⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z544 79),Z5139,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6236 u85 85),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2647,(R (R (R Z7200 u82 82) u85 85) u118 118),Z2647,Z2647⟩,Z3553⟩,⟨⟨(R u79 Z745 79),(R (R Z5484 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,Z6588,Z1873,Z1873⟩,⟨(R u49 Z2927 49),Z7385,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3767⟩,⟨⟨Z1129,Z5762,Z1129,Z1129⟩,⟨(R Z2108 u42 42),(R (R Z6908 u70 70) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3101,(R Z7679 u108 108),Z3101,Z3101⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4246 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1241,(R (R Z5811 u48 48) u112 112),Z1241,Z1241⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6967 u70 70),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3153 127),(R Z7809 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z4898 u48 48) u112 112),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1399,Z6147,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7109,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3345⟩,⟨⟨(R u68 Z608 68),(R Z5226 u84 84),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6290,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2697 u84 84),(R Z7261 u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3619⟩,⟨⟨(R u79 Z786 79),(R (R Z5577 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1927 40),Z6663,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2991 u42 42),(R (R Z7432 u85 85) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4466,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1286,(R (R Z5857 u48 48) u112 112),Z1286,Z1286⟩,⟨Z2241,(R Z7013 u70 70),Z2241,Z2241⟩,⟨(R u94 Z3219 94),Z7850,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4975 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,(R Z6172 u82 82),Z1421,Z1421⟩,⟨(R u113 Z2536 113),(R Z7161 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3432⟩,⟨⟨(R u79 Z660 79),(R Z5266 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,(R Z6430 u108 108),Z1783,Z1783⟩,⟨(R Z2777 u22 22),(R Z7289 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3690⟩,⟨⟨Z888,(R (R Z5647 u48 48) u112 112),Z888,Z888⟩,⟨Z2016,(R Z6687 u108 108),Z2016,Z2016⟩,⟨(R u63 Z3019 63),Z7611,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4607 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1320 94),(R Z6040 u70 70),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2338,(R (R Z7038 u82 82) u85 85),Z2338,Z2338⟩,(R u127 Z3255 127)⟩,⟨⟨(R u106 Z498 106),(R (R Z5043 u48 48) u112 112),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1465,(R Z6218 u82 82),Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R Z7180 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3510⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5307 u48 48) u84 84) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1815 u97 97),Z6480,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2852 127),Z7337,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3732⟩,⟨⟨Z974,Z5724,Z974,Z974⟩,⟨(R (R u40 Z2051 40) u48 48),(R (R Z6884 u70 70) u82 82),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3079,Z7657,Z3079,Z3079⟩,Z4006⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4730,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1371,(R Z6092 u70 70),Z1371,Z1371⟩,⟨(R Z2372 u48 48),Z7065,(R Z2372 u48 48),(R Z2372 u48 48)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z555 79),Z5157,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z6246,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2666,(R Z7221 u82 82),Z2666,Z2666⟩,Z3563⟩,⟨⟨(R u79 Z749 79),(R (R Z5505 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,(R Z6596 u118 118),Z1896,Z1896⟩,⟨(R u113 Z2943 113),(R (R Z7390 u108 108) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3774⟩,⟨⟨(R Z1153 u24 24),(R (R Z5775 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z6914 u70 70) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3112,(R Z7683 u118 118),Z3112,Z3112⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1259,Z5815,Z1259,Z1259⟩,⟨Z2193,(R Z6976 u70 70),Z2193,Z2193⟩,⟨(R u127 Z3165 127),(R Z7815 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4917 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1403,(R Z6152 u108 108),Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R Z7116 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3375⟩,⟨⟨(R u15 Z622 15),(R Z5238 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z6316 u85 85),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2701 49),(R (R Z7267 u82 82) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3645⟩,⟨⟨Z811,Z5598,Z811,Z811⟩,⟨Z1934,Z6671,Z1934,Z1934⟩,⟨(R u106 Z2997 106),(R (R Z7480 u85 85) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4506,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1291,(R (R Z5864 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2262,(R (R Z7025 u70 70) u118 118),Z2262,Z2262⟩,(R u63 Z3235 63)⟩,⟨⟨Z459,(R (R Z4987 u48 48) u112 112),Z459,Z459⟩,⟨Z1427,(R Z6184 u82 82),Z1427,Z1427⟩,⟨(R u49 Z2542 49),(R (R Z7165 u108 108) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3458⟩,⟨⟨Z682,(R (R (R Z5273 u48 48) u84 84) u112 112),Z682,Z682⟩,⟨Z1789,Z6436,Z1789,Z1789⟩,⟨(R u63 Z2814 63),(R Z7294 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3696⟩,⟨⟨Z923,(R (R Z5676 u48 48) u112 112),Z923,Z923⟩,⟨(R Z2027 u104 104),Z6692,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R Z7624 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4677 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1327 94),(R Z6056 u70 70),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2342,(R Z7047 u82 82),Z2342,Z2342⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z5053 u48 48) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1479 94),(R Z6223 u82 82),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2623 113),(R Z7185 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3522⟩,⟨⟨(R u15 Z732 15),(R Z5311 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1824 40),Z6491,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u40 Z2871 40),(R Z7341 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3741⟩,⟨⟨(R Z992 u24 24),(R (R Z5747 u48 48) u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z6893 u70 70),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3088,Z7664,Z3088,Z3088⟩,Z4050⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z4764 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1382,(R Z6099 u70 70),Z1382,Z1382⟩,⟨Z2382,(R Z7070 u85 85),Z2382,Z2382⟩,(R u127 Z3299 127)⟩,⟨⟨Z565,Z5162,Z565,Z565⟩,⟨(R u94 Z1549 94),Z6270,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2670,(R (R Z7225 u82 82) u118 118),Z2670,Z2670⟩,Z3577⟩,⟨⟨(R u79 Z753 79),Z5518,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1905,Z6608,Z1905,Z1905⟩,⟨(R u113 Z2953 113),Z7394,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3797⟩,⟨⟨(R Z1181 u85 85),(R (R Z5784 u48 48) u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2125,(R Z6920 u70 70),Z2125,Z2125⟩,⟨(R Z3120 u108 108),(R Z7687 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4198 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5793,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2169 106),(R Z6929 u70 70),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3125 63),(R (R Z7789 u108 108) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4834 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R Z6112 u85 85),Z1392,Z1392⟩,⟨(R Z2398 u112 112),Z7098,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3320⟩,⟨⟨(R Z590 u4 4),(R (R Z5188 u48 48) u112 112),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6280,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2681,(R Z7234 u82 82),Z2681,Z2681⟩,Z3593⟩,⟨⟨(R u15 Z759 15),Z5540,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,(R Z6623 u118 118),Z1917,Z1917⟩,⟨Z2966,(R Z7422 u85 85),Z2966,Z2966⟩,Z3813⟩⟩,⟨⟨⟨Z88,Z4410,Z88,Z88⟩,⟨Z1265,Z5826,Z1265,Z1265⟩,⟨Z2229,(R Z6981 u70 70),Z2229,Z2229⟩,⟨Z3194,(R Z7842 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z429,(R Z4928 u84 84),Z429,Z429⟩,⟨Z1408,Z6159,Z1408,Z1408⟩,⟨(R u113 Z2526 113),(R Z7143 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3405⟩,⟨⟨(R u79 Z646 79),(R Z5255 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z6340 u85 85),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2743 113),(R Z7282 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5615,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u98 Z1955 98),(R Z6678 u108 108),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u106 Z3005 106),Z7575,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3860⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u84 84),Z4542,(R (R u68 (R Z188 u66 66) 68) u84 84),(R (R u68 (R Z188 u66 66) 68) u84 84)⟩,⟨Z1303,(R Z5947 u118 118),Z1303,Z1303⟩,⟨Z2300,(R Z7031 u70 70),Z2300,Z2300⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z482 u42 42),Z5010,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1439,(R Z6203 u82 82),Z1439,Z1439⟩,⟨(R u49 Z2550 49),(R Z7170 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3489⟩,⟨⟨(R Z697 u30 30),(R Z5283 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1800,Z6447,Z1800,Z1800⟩,⟨(R u127 Z2837 127),Z7326,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3704⟩,⟨⟨Z941,(R (R Z5713 u48 48) u112 112),Z941,Z941⟩,⟨(R u40 Z2036 40),(R Z6703 u118 118),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3056 127),(R Z7630 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3923⟩⟩,⟨⟨⟨Z269,Z4690,Z269,Z269⟩,⟨Z1343,(R (R Z6082 u70 70) u108 108),Z1343,Z1343⟩,⟨Z2348,(R Z7052 u82 82),Z2348,Z2348⟩,Z3264⟩,⟨⟨(R u15 Z531 15),(R (R Z5098 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6231 u82 82),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2635 113),(R (R Z7193 u82 82) u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3540⟩,⟨⟨(R u79 Z742 79),Z5455,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u68 Z1854 68),(R Z6583 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2912,(R Z7375 u118 118),Z2912,Z2912⟩,Z3756⟩,⟨⟨(R Z1046 u22 22),(R (R Z5757 u48 48) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2104 u42 42),(R Z6900 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3096,(R Z7676 u118 118),Z3096,Z3096⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4234 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5807 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R (R Z6943 u70 70) u85 85),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u63 Z3140 63),(R Z7806 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,(R (R Z4879 u48 48) u112 112),Z349,Z349⟩,⟨Z1396,Z6134,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7104,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3325⟩,⟨⟨(R u68 Z602 68),(R Z5222 u84 84),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6286 u118 118),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2694,(R Z7257 u82 82),Z2694,Z2694⟩,Z3615⟩,⟨⟨(R u15 Z764 15),(R (R Z5555 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u97 97),(R Z6656 u108 108),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2986 u42 42),(R (R Z7429 u85 85) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4454 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1282,(R (R Z5834 u48 48) u112 112),Z1282,Z1282⟩,⟨(R Z2237 u108 108),(R (R Z7007 u70 70) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u94 Z3210 94),(R Z7847 u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4962 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z6167,Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z7149,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3417⟩,⟨⟨(R u79 Z657 79),(R Z5260 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6414,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2774,(R (R Z7286 u82 82) u108 108),Z2774,Z2774⟩,Z3670⟩,⟨⟨(R Z885 u22 22),(R (R Z5639 u48 48) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 Z1983 40),(R (R Z6683 u108 108) u118 118),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u106 Z3010 106),Z7604,(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3866⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u84 84),Z4578,(R (R u68 (R Z193 u66 66) 68) u84 84),(R (R u68 (R Z193 u66 66) 68) u84 84)⟩,⟨(R Z1311 u30 30),(R (R Z6035 u70 70) u82 82),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2326,(R Z7035 u70 70),Z2326,Z2326⟩,(R u127 Z3252 127)⟩,⟨⟨Z488,Z5026,Z488,Z488⟩,⟨(R Z1446 u84 84),(R (R Z6214 u82 82) u108 108),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2594,(R Z7175 u82 82),Z2594,Z2594⟩,Z3496⟩,⟨⟨(R u94 Z713 94),(R Z5290 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1812 u97 97),(R Z6474 u108 108),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u127 Z2847 127),(R Z7330 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3726⟩,⟨⟨(R Z967 u84 84),(R (R Z5721 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2043 40),(R Z6710 u118 118),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u127 Z3063 127),Z7654,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3978⟩⟩,⟨⟨⟨Z300,(R (R Z4718 u48 48) u112 112),Z300,Z300⟩,⟨Z1366,(R Z6088 u70 70),Z1366,Z1366⟩,⟨Z2368,Z7062,Z2368,Z2368⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z545 79),(R (R Z5144 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z6242,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2656,(R (R Z7201 u82 82) u85 85),Z2656,Z2656⟩,Z3557⟩,⟨⟨(R u79 Z746 79),(R (R Z5495 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,Z6591,Z1892,Z1892⟩,⟨(R u49 Z2932 49),Z7387,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3769⟩,⟨⟨Z1141,Z5763,Z1141,Z1141⟩,⟨(R u106 Z2110 106),(R (R Z6911 u70 70) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3106,(R (R Z7680 u108 108) u118 118),Z3106,Z3106⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4250 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1242,(R (R Z5812 u48 48) u112 112),Z1242,Z1242⟩,⟨Z2189,(R Z6970 u70 70),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R Z7810 u108 108) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R (R Z4899 u48 48) u112 112),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1400,Z6148,Z1400,Z1400⟩,⟨(R u49 Z2509 49),(R Z7113 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3347⟩,⟨⟨(R Z614 u108 108),(R (R (R Z5231 u48 48) u84 84) u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6292,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2698 u84 84),(R (R Z7263 u82 82) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3620⟩,⟨⟨(R u79 Z789 79),(R (R Z5581 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1928 40),Z6664,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2992,(R Z7433 u85 85),Z2992,Z2992⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4470,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,(R (R Z5858 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2250,(R Z7015 u70 70),Z2250,Z2250⟩,⟨(R u94 Z3222 94),(R Z7851 u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4977,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1423,(R (R Z6174 u82 82) u85 85),Z1423,Z1423⟩,⟨(R u113 Z2538 113),Z7162,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3434⟩,⟨⟨Z669,(R Z5268 u84 84),Z669,Z669⟩,⟨Z1786,(R Z6432 u108 108),Z1786,Z1786⟩,⟨(R Z2778 u22 22),(R (R Z7290 u82 82) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3691⟩,⟨⟨(R Z889 u22 22),(R (R Z5648 u48 48) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2019,(R Z6688 u108 108),Z2019,Z2019⟩,⟨(R u63 Z3023 63),(R Z7621 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4609,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1321 94),(R Z6050 u70 70),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2339,(R Z7041 u82 82),Z2339,Z2339⟩,(R u127 Z3256 127)⟩,⟨⟨(R u106 Z501 106),(R (R Z5047 u48 48) u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1469 u30 30),(R Z6219 u82 82),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2610 49),(R Z7182 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3514⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5308 u48 48) u84 84) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1817 u97 97),Z6482,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2855,(R Z7338 u108 108),Z2855,Z2855⟩,Z3735⟩,⟨⟨Z979,(R (R Z5728 u48 48) u112 112),Z979,Z979⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6885 u70 70),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3085,(R Z7658 u118 118),Z3085,Z3085⟩,(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4733,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1375,(R (R Z6095 u70 70) u118 118),Z1375,Z1375⟩,⟨(R u106 Z2379 106),(R Z7066 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z556 79),Z5159,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z6248,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2667,(R (R Z7222 u82 82) u108 108),Z2667,Z2667⟩,Z3572⟩,⟨⟨(R u79 Z750 79),Z5509,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,Z6598,Z1899,Z1899⟩,⟨(R u113 Z2946 113),(R Z7391 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3793⟩,⟨⟨(R Z1154 u24 24),Z5777,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2116 106),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3115,Z7684,Z3115,Z3115⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4387,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1260,Z5816,Z1260,Z1260⟩,⟨Z2197,(R (R Z6977 u70 70) u108 108),Z2197,Z2197⟩,⟨(R u127 Z3166 127),(R Z7817 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4919,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z6154,Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z7137,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3376⟩,⟨⟨(R u15 Z630 15),(R Z5241 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z6328 u85 85),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2706 49),(R (R Z7270 u82 82) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5599,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1938 40),Z6672,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u106 Z3001 106),(R (R (R Z7481 u85 85) u108 108) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3848⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4510,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1296,(R (R Z5865 u48 48) u112 112),Z1296,Z1296⟩,⟨(R (R Z2263 u42 42) u48 48),(R (R Z7027 u70 70) u108 108),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R u63 Z3237 63)⟩,⟨⟨Z470,Z4989,Z470,Z470⟩,⟨Z1430,(R Z6186 u82 82),Z1430,Z1430⟩,⟨(R u49 Z2543 49),(R Z7166 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3460⟩,⟨⟨Z684,(R Z5275 u84 84),Z684,Z684⟩,⟨Z1796,Z6440,Z1796,Z1796⟩,⟨(R u63 Z2815 63),(R Z7295 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨Z924,(R (R Z5683 u48 48) u112 112),Z924,Z924⟩,⟨(R Z2028 u104 104),(R Z6695 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z7625 u108 108) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4678 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1330,(R Z6067 u70 70),Z1330,Z1330⟩,⟨Z2343,(R (R Z7048 u82 82) u108 108),Z2343,Z2343⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z517 15),Z5054,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1480 94),(R (R Z6226 u82 82) u118 118),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2624 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3524⟩,⟨⟨(R u15 Z734 15),(R Z5312 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1826,Z6492,Z1826,Z1826⟩,⟨(R Z2881 u24 24),Z7342,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3743⟩,⟨⟨(R (R Z995 u4 4) u24 24),(R (R Z5748 u48 48) u112 112),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2083,(R Z6895 u70 70),Z2083,Z2083⟩,⟨Z3091,(R Z7665 u118 118),Z3091,Z3091⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4765,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1383,(R Z6100 u70 70),Z1383,Z1383⟩,⟨Z2383,(R Z7073 u85 85),Z2383,Z2383⟩,(R Z3316 u112 112)⟩,⟨⟨Z578,(R (R Z5168 u48 48) u112 112),Z578,Z578⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6272,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2671,(R Z7226 u82 82),Z2671,Z2671⟩,Z3578⟩,⟨⟨(R u79 Z754 79),Z5519,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1906,(R Z6611 u108 108),Z1906,Z1906⟩,⟨(R u113 Z2955 113),(R Z7395 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3799⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5785 u48 48) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2128,(R Z6923 u70 70),Z2128,Z2128⟩,⟨(R Z3121 u108 108),(R Z7774 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4174 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4202 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5803 u48 48) u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z6930 u70 70) u118 118),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u63 Z3127 63),(R Z7790 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4855 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,Z6118,Z1393,Z1393⟩,⟨Z2401,Z7099,Z2401,Z2401⟩,Z3321⟩,⟨⟨(R u68 Z593 68),(R (R Z5189 u48 48) u112 112),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6282,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,(R Z7235 u82 82),Z2684,Z2684⟩,Z3596⟩,⟨⟨(R u15 Z760 15),Z5543,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u97 97),Z6628,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2969,(R Z7425 u85 85),Z2969,Z2969⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4418,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1273,(R (R Z5828 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2230,(R Z7003 u70 70),Z2230,Z2230⟩,⟨(R Z3199 u30 30),(R Z7843 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4929 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z6160,Z1409,Z1409⟩,⟨(R u113 Z2527 113),Z7144,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3412⟩,⟨⟨(R u79 Z647 79),(R Z5256 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u98 Z1750 98),(R (R Z6344 u85 85) u118 118),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z7283 u82 82) u108 108),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5621 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6679 u108 108),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z3006,(R Z7576 u118 118),Z3006,Z3006⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z4546,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨Z1304,(R Z6030 u70 70),Z1304,Z1304⟩,⟨Z2318,(R (R Z7032 u70 70) u118 118),Z2318,Z2318⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z483 u42 42),(R (R Z5017 u48 48) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1441 u84 84),(R Z6204 u82 82),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2569 113),Z7171,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3491⟩,⟨⟨(R u94 Z703 94),(R Z5284 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1808,Z6448,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R Z7327 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3706⟩,⟨⟨(R Z964 u84 84),Z5715,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2037 40),(R Z6704 u118 118),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3057 127),Z7631,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3931⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z4694 u48 48) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1357,(R (R Z6083 u70 70) u108 108),Z1357,Z1357⟩,⟨Z2356,(R Z7053 u85 85),Z2356,Z2356⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z539 79),(R (R Z5111 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z6232 u82 82),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2636 113),(R (R (R Z7197 u82 82) u85 85) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3542⟩,⟨⟨(R u79 Z743 79),(R (R Z5469 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u98 (R u68 Z1860 68) 98),(R Z6584 u108 108),(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,⟨(R u49 Z2920 49),Z7376,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3763⟩,⟨⟨(R Z1048 u22 22),Z5758,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2105 u42 42),(R (R Z6901 u70 70) u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3097,Z7677,Z3097,Z3097⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,Z5808,Z1235,Z1235⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z6962 u70 70),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u127 Z3151 127),Z7807,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z353,(R (R Z4890 u48 48) u112 112),Z353,Z353⟩,⟨Z1397,Z6136,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7105 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3326⟩,⟨⟨Z603,(R Z5224 u84 84),Z603,Z603⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6287 u118 118),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2695 u84 84),(R Z7259 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3616⟩,⟨⟨(R u15 Z766 15),(R (R Z5562 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1923 u97 97),Z6659,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2989 u42 42),(R Z7430 u85 85),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4458,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1283,(R (R Z5853 u48 48) u112 112),Z1283,Z1283⟩,⟨(R Z2238 u108 108),(R (R Z7011 u70 70) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u94 Z3213 94),(R (R Z7848 u108 108) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z446 65),Z4966,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,Z6168,Z1413,Z1413⟩,⟨(R u113 Z2533 113),(R Z7150 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3418⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,Z6416,Z1770,Z1770⟩,⟨(R Z2775 u22 22),(R Z7287 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3680⟩,⟨⟨(R Z886 u22 22),Z5640,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2003,(R (R Z6684 u108 108) u118 118),Z2003,Z2003⟩,⟨Z3013,Z7606,Z3013,Z3013⟩,Z3868⟩⟩,⟨⟨⟨Z194,(R (R Z4605 u48 48) u112 112),Z194,Z194⟩,⟨(R u94 Z1315 94),(R (R Z6036 u70 70) u82 82),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2329,(R (R Z7036 u70 70) u118 118),Z2329,Z2329⟩,(R u127 Z3253 127)⟩,⟨⟨(R u106 Z489 106),Z5027,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1447,(R (R Z6215 u82 82) u108 108),Z1447,Z1447⟩,⟨(R u49 Z2595 49),(R Z7176 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3498⟩,⟨⟨(R u94 Z716 94),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1813 u97 97),(R Z6476 u108 108),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u127 Z2849 127),Z7331,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3727⟩,⟨⟨Z969,Z5722,Z969,Z969⟩,⟨(R u40 Z2046 40),(R Z6711 u118 118),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3071,(R Z7655 u108 108),Z3071,Z3071⟩,Z3994⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4722,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R Z6090 u70 70),Z1369,Z1369⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z7063 u108 108),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z550 79),Z5151,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1538 94),Z6243,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2664,(R Z7215 u82 82),Z2664,Z2664⟩,Z3559⟩,⟨⟨(R u79 Z747 79),(R (R Z5503 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,Z6592,Z1893,Z1893⟩,⟨Z2935,(R Z7388 u108 108),Z2935,Z2935⟩,Z3771⟩,⟨⟨Z1142,(R (R Z5764 u48 48) u112 112),Z1142,Z1142⟩,⟨(R u106 Z2112 106),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3108,(R Z7681 u108 108),Z3108,Z3108⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4354 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1247,(R (R Z5813 u48 48) u112 112),Z1247,Z1247⟩,⟨Z2191,(R Z6973 u70 70),Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R Z7811 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R Z4900 u48 48) u112 112),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1401,(R Z6150 u108 108),Z1401,Z1401⟩,⟨(R u49 Z2510 49),Z7114,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3372⟩,⟨⟨Z618,(R Z5232 u84 84),Z618,Z618⟩,⟨(R u94 Z1644 94),(R Z6302 u85 85),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2699 u84 84),(R Z7264 u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3642⟩,⟨⟨(R u79 Z790 79),(R (R Z5582 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1932,(R Z6667 u118 118),Z1932,Z1932⟩,⟨(R u106 Z2994 106),(R (R Z7463 u85 85) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4490,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1288,(R (R Z5859 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2251,(R (R Z7022 u70 70) u108 108),Z2251,Z2251⟩,⟨(R Z3224 u118 118),(R Z7852 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4980,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,(R (R Z6176 u82 82) u85 85),Z1424,Z1424⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z7163 u108 108),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3437⟩,⟨⟨Z671,(R Z5271 u84 84),Z671,Z671⟩,⟨Z1787,Z6434,Z1787,Z1787⟩,⟨(R Z2779 u22 22),(R Z7291 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3692⟩,⟨⟨Z917,Z5654,Z917,Z917⟩,⟨(R Z2024 u104 104),Z6690,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),Z7622,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4634 u48 48) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1324,(R Z6052 u70 70),Z1324,Z1324⟩,⟨Z2340,(R Z7044 u82 82),Z2340,Z2340⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z506 u66 66),(R (R Z5051 u48 48) u112 112),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1470 u30 30),(R Z6220 u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2621 113),(R (R Z7183 u82 82) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3517⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5309 u48 48) u84 84) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1818,(R Z6487 u118 118),Z1818,Z1818⟩,⟨Z2859,Z7339,Z2859,Z2859⟩,Z3737⟩,⟨⟨Z985,(R (R Z5739 u48 48) u112 112),Z985,Z985⟩,⟨(R u40 Z2053 40),(R Z6889 u70 70),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3086,Z7659,Z3086,Z3086⟩,Z4042⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z4747 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1376,(R (R Z6096 u70 70) u118 118),Z1376,Z1376⟩,⟨(R u106 Z2380 106),Z7067,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z557 79),Z5160,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z6260,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2668,(R Z7223 u82 82),Z2668,Z2668⟩,Z3574⟩,⟨⟨(R u79 Z751 79),Z5510,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,Z6599,Z1900,Z1900⟩,⟨(R u113 Z2947 113),Z7392,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3794⟩,⟨⟨(R u88 Z1161 88),(R (R Z5779 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2119 106),(R (R Z6916 u70 70) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3118 u108 108),(R Z7685 u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4398,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1261,Z5823,Z1261,Z1261⟩,⟨Z2198,(R Z6978 u70 70),Z2198,Z2198⟩,⟨Z3175,(R Z7834 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),(R Z4923 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1405,Z6155,Z1405,Z1405⟩,⟨(R u49 Z2522 49),Z7139,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3378⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6330 u85 85) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7271 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5604 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1939 40),(R Z6674 u108 108),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z3002,Z7569,Z3002,Z3002⟩,Z3849⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4530,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1297,(R (R Z5869 u48 48) u112 112),Z1297,Z1297⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z7028 u70 70) u108 108),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u63 Z3241 63)⟩,⟨⟨Z471,Z5003,Z471,Z471⟩,⟨Z1432,(R Z6188 u82 82),Z1432,Z1432⟩,⟨(R u49 Z2545 49),Z7167,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3463⟩,⟨⟨Z689,(R Z5279 u84 84),Z689,Z689⟩,⟨Z1797,(R Z6442 u118 118),Z1797,Z1797⟩,⟨(R u63 Z2824 63),(R Z7304 u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3699⟩,⟨⟨Z925,(R (R Z5694 u48 48) u112 112),Z925,Z925⟩,⟨(R u40 Z2031 40),(R Z6696 u118 118),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z3049 127),(R Z7626 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4679 u48 48) u112 112),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 Z1333 94),(R Z6068 u70 70),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2344,(R Z7049 u82 82),Z2344,Z2344⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1483 94),(R (R Z6227 u82 82) u118 118),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2632 113),(R Z7187 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3525⟩,⟨⟨(R u15 Z735 15),Z5418,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1835 40),Z6572,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u88 Z2892 88),Z7367,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3745⟩,⟨⟨(R (R Z996 u4 4) u24 24),Z5750,(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z2095,(R (R Z6896 u70 70) u108 108),Z2095,Z2095⟩,⟨Z3093,Z7666,Z3093,Z3093⟩,Z4066⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1388,(R Z6104 u82 82),Z1388,Z1388⟩,⟨(R u106 Z2391 106),(R (R Z7077 u85 85) u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3317⟩,⟨⟨Z581,(R (R Z5179 u48 48) u112 112),Z581,Z581⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6274 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2672,(R Z7229 u82 82),Z2672,Z2672⟩,Z3579⟩,⟨⟨(R u79 Z755 79),Z5532,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1907,(R Z6612 u108 108),Z1907,Z1907⟩,⟨(R u113 Z2956 113),Z7396,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3800⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5790,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2135 u97 97),(R Z6926 u70 70),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3122 u108 108),Z7775,(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R (R Z4175 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25644 ok25644)
