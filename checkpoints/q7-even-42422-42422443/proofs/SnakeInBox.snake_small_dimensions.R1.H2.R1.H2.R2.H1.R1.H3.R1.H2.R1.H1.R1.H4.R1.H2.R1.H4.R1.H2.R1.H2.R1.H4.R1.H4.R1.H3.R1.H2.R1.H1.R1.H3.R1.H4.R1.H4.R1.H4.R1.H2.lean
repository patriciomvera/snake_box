import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s29205 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113262784528424) (lf 90119) (lf 90119)) (node (lf 89464347826477860678582280) (lf 954868685796278318) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448465) (lf 8707529810309797806088) (lf 14027448465) (lf 14027448465)) (node (lf 16712016057) (lf 8560181060790966075442) (lf 16712016057) (lf 16712016057))) (node (node (lf 11745239183) (lf 954846693550129168) (lf 11745239183) (lf 11745239183)) (node (lf 16443138197) (lf 105012756471820) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139035) (lf 8560199052099731406856) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105473) (lf 8560226109981379395658) (lf 2105473) (lf 2105473))) (node (node (lf 12282175639) (lf 116558433419288) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860061) (lf 105014500917286) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584161833) (lf 8117315071340380995604) (lf 7584161833) (lf 7584161833)) (lf 3359031)) (node (node (lf 8117414157133615939732) (lf 1080980469271363612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 663561) (lf 1098979471933562936) (lf 663561) (lf 663561)) (node (lf 9445818464107210014928) (lf 8707908129171172032550) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3309941))) (node (node (node (lf 11208302727) (lf 878304194132918326) (lf 11208302727) (lf 11208302727)) (node (lf 1548429) (lf 7084387493895012302902) (lf 1548429) (lf 1548429)) (node (lf 8929206034056162730178) (lf 8560054936911655288840) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2072701) (lf 7453376419664914595896) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072136) (lf 864770297587630096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 891787499385962504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 666609713886167052) (lf 16980353243) (lf 16980353243)) (lf 2105537)) (node (node (lf 88520954912905) (lf 7084387477402337886232) (lf 88520954912905) (lf 88520954912905)) (node (lf 139101174472861) (lf 860290894329774122) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726059) (lf 7453286327881157722132) (lf 15906726059) (lf 15906726059)) (lf 3260743)) (node (node (lf 1269911) (lf 927841584031383592) (lf 1269911) (lf 1269911)) (node (lf 663627) (lf 1062958370959122502) (lf 663627) (lf 663627)) (node (lf 16846315731) (lf 846774590507466800) (lf 16846315731) (lf 16846315731)) (lf 3383707))) (node (node (node (lf 83572548509830) (lf 981891934036115520) (lf 83572548509830) (lf 83572548509830)) (node (lf 8781505959233624260750) (lf 9298239979323086733370) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 7453286321284087955464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719069) (lf 9003056044246666379320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422724115) (lf 9150404794865009737744) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 105012756086796) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248788689) (lf 1062926485121531916) (lf 17248788689) (lf 17248788689)) (lf 3326229)) (node (node (lf 12550627475) (lf 9298275989428408090648) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241712) (lf 108858027065392) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1957999) (lf 8560280123490093989908) (lf 1957999) (lf 1957999)) (lf 3195219)) (node (node (lf 1319069) (lf 981890277923356712) (lf 1319069) (lf 1319069)) (node (lf 44535523139655) (lf 990907373118521426) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982863572) (lf 936852081955274800) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 981891930814890000))) (node (node (node (lf 13624500363) (lf 1080981571400237142) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 981901280824475726) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711852185) (lf 7453331357280361742344) (lf 16711852185) (lf 16711852185)) (node (lf 1056863) (lf 7674755370644922777670) (lf 1056863) (lf 1056863))) (node (node (lf 151734483877909) (lf 1135023663994601488) (lf 151734483877909) (lf 151734483877909)) (node (lf 33539064487979) (lf 1062954524816015372) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 8117459182130410602508) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 86322065875085) (lf 9150368772665060474908) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839052807) (lf 1044940128856637490) (lf 5839052807) (lf 5839052807)) (node (lf 62129722695761) (lf 8560118003799113007142) (lf 62129722695761) (lf 62129722695761)) (lf 3514795)) (node (node (lf 127005875298439) (lf 1080981565829988392) (lf 127005875298439) (lf 127005875298439)) (node (lf 936862535504150670) (lf 6936606350433440595976) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2039929) (lf 1044949469739221040) (lf 2039929) (lf 2039929)) (lf 1135014318682636312)))) (node (node (node (node (lf 1138823) (lf 131954482479144) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 9150449847353957941294) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 6936723444023752441864) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 9002947954557074407474) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222791) (lf 9150269686876188377104) (lf 11745222791) (lf 11745222791)) (node (lf 2007225) (lf 666607518017028104) (lf 2007225) (lf 2007225)) (node (lf 138003407790235) (lf 8707800026287440527368) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034801) (lf 8707854105766852788298) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642887) (lf 1116976278524985368) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 891803992060379174) (lf 106115557187741) (lf 106115557187741)) (node (lf 136355549880550) (lf 7674611227969055965204) (lf 136355549880550) (lf 136355549880550)) (lf 3391803)) (node (node (lf 270359) (lf 9298275991627431346204) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 936853738470637628) (lf 1663051) (lf 1663051)) (node (lf 1153054011731804368) (lf 7305712387385840779306) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1116999922186387510) (lf 11208417415) (lf 11208417415)) (node (lf 129754989936780) (lf 9298023804341949300790) (lf 129754989936780) (lf 129754989936780)) (node (lf 8929206034056095482002) (lf 828737101985349640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889558077) (lf 8707755016679445807160) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 114908697059465) (lf 981863889644093456) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 990866691188293640) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 8559955859918876213260) (lf 139103053766813) (lf 139103053766813)) (lf 3285391)) (node (node (lf 10805780617) (lf 8855301930079440338968) (lf 10805780617) (lf 10805780617)) (node (lf 16980091037) (lf 936842187357421610) (lf 16980091037) (lf 16980091037)) (node (lf 16846250155) (lf 8707691946493453205524) (lf 16846250155) (lf 16846250155)) (lf 3424585)) (node (node (lf 1564823) (lf 1116992771199516712) (lf 1564823) (lf 1564823)) (node (lf 614413) (lf 945866978798223434) (lf 614413) (lf 614413)) (node (lf 2007157) (lf 1098976173398310960) (lf 2007157) (lf 2007157)) (lf 3506559))) (node (node (node (lf 10201727113) (lf 116562058567758) (lf 10201727113) (lf 10201727113)) (node (lf 35737416622097) (lf 9298086860234290741312) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430134423) (lf 8560090965708674318344) (lf 14430134423) (lf 14430134423)) (node (lf 139104664527037) (lf 8707755018878469062716) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10403094675) (lf 954868683783012368) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 860290892316508172) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 7674674273965792755724) (lf 942183) (lf 942183)) (lf 3490073)) (node (node (lf 14698373275) (lf 864776894657396764) (lf 14698373275) (lf 14698373275)) (node (lf 106115557171361) (lf 114355585286192) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449731119) (lf 9003074038853966594068) (lf 7449731119) (lf 7449731119)) (lf 3359063)) (node (node (lf 12953329809) (lf 116562057609256) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 1062970471157170268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798647) (lf 1062952873400696880) (lf 7986798647) (lf 7986798647)) (lf 878287699444989976))) (node (node (node (lf 1946296333) (lf 1117012567442522202) (lf 1946296333) (lf 1946296333)) (node (lf 12550824083) (lf 8043744299713359953998) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278219) (lf 8560136001704948105224) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 8117504250012521594950) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 117108525670547) (lf 9298275985030361579536) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 860278798225293332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 8117477196528920117260) (lf 16577798375) (lf 16577798375)) (lf 3162411)) (node (node (lf 121506572230797) (lf 9150404801462079504412) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486173319) (lf 891817741928415288) (lf 127007486173319) (lf 127007486173319)) (node (lf 111225898279995991999184976) (lf 7674692302657953431590) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342691)) (node (node (lf 126456052375686) (lf 1117012562409111592) (lf 126456052375686) (lf 126456052375686)) (node (lf 1712209) (lf 7748263089678137262088) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259417144) (lf 1044950569250865200) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 878307490923020316)))) (node (node (node (node (lf 1597579) (lf 878304193596047406) (lf 1597579) (lf 1597579)) (node (lf 15772115115) (lf 963886880167477294) (lf 15772115115) (lf 15772115115)) (node (lf 1522266157846519826) (lf 8560036922513145774088) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16980599003) (lf 9003074055346641010738) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187857) (lf 6862891436130552741904) (lf 1187857) (lf 1187857)) (node (lf 16443220117) (lf 765686709819359240) (lf 16443220117) (lf 16443220117)) (node (lf 1126020867820175514) (lf 8707809033486695284744) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249050865) (lf 8707854109065387671632) (lf 17249050865) (lf 17249050865))) (node (node (lf 31337759285257) (lf 8855220865286147522584) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107357) (lf 1044926379995160614) (lf 12685107357) (lf 12685107357)) (node (lf 16644964585) (lf 801722100888240148) (lf 16644964585) (lf 16644964585)) (lf 3408193)) (node (node (lf 221199) (lf 927837185984806952) (lf 221199) (lf 221199)) (node (lf 12175328519692063694858) (lf 1044940129527726140) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7852679219) (lf 8560181056392919564330) (lf 7852679219) (lf 7852679219)) (lf 3539321))) (node (node (node (lf 1122313) (lf 116561320296506) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 7600923351756606799930) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134705007206611) (lf 936823494652854280) (lf 134705007206611) (lf 134705007206611)) (node (lf 68726792364093) (lf 8707773031077955321912) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 114909770817673) (lf 6862972500923845558288) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651925142) (lf 1062924286098661384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 8560036924712169029644) (lf 139103053717661) (lf 139103053717661)) (lf 3440913)) (node (node (lf 1269787) (lf 8855364980474223640600) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 1062954526829281322) (lf 516143) (lf 516143)) (node (lf 8389501035) (lf 8560136008302017871892) (lf 8389501035) (lf 8389501035)) (lf 3391821)) (node (node (lf 2214830097) (lf 963872580610506792) (lf 2214830097) (lf 2214830097)) (node (lf 761937) (lf 1062960575552520266) (lf 761937) (lf 761937)) (node (lf 139104933028083) (lf 936849882931986480) (lf 139104933028083) (lf 139104933028083)) (lf 107212047712272))) (node (node (node (lf 9597722763) (lf 1117005970372755534) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446953) (lf 1117009268706312256) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108003719927611542) (lf 7305739390291907379208) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131196) (lf 8560199080687033729084) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161207443) (lf 9298023783451228373008) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 936853735249412108) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 7305757406889440149516) (lf 1990887) (lf 1990887)) (lf 3473693)) (node (node (lf 51131384569883) (lf 981870486713860124) (lf 51131384569883) (lf 51131384569883)) (node (lf 1153027620231151776) (lf 127556167467056) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175194287) (lf 846767993437683750) (lf 16175194287) (lf 16175194287)) (lf 3490135)) (node (node (lf 352291) (lf 1117005965339246632) (lf 352291) (lf 352291)) (node (lf 114912858300559) (lf 1062977062656868447) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130775) (lf 1044943972181000240) (lf 16712130775) (lf 16712130775)) (lf 878304192119652376))) (node (node (node (lf 10537279629) (lf 1135043458626453624) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376620322962) (lf 1080983771564343386) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 50033349713947) (lf 7674737322161552801800) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105535) (lf 8560235114981610897478) (lf 2105535) (lf 2105535))) (node (node (lf 14295474325) (lf 954848893110288408) (lf 14295474325) (lf 14295474325)) (node (lf 7010609527555859234970) (lf 860290892853379092) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911015) (lf 8560226075896518934540) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 121506840682645) (lf 9150422815860589019164) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 936849883938816056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 111225898279994892218925104) (lf 8707755006783841157158) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3375473)) (node (node (lf 57727649128487) (lf 1135043453861691432) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965263) (lf 9002641686692668473352) (lf 7583965263) (lf 7583965263)) (node (lf 136905775456441) (lf 1062977062656868400) (lf 136905775456441) (lf 136905775456441)) (lf 981891931620196380)))) (node (node (node (node (lf 4764803079) (lf 981891932828155950) (lf 4764803079) (lf 4764803079)) (node (lf 1941675) (lf 8855401021365870575662) (lf 1941675) (lf 1941675)) (node (lf 120410953392339) (lf 7453250292487068925960) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846250203) (lf 8117414170323392626744) (lf 16846250203) (lf 16846250203))) (node (node (lf 44533509398537) (lf 9297861653864642740240) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 801715506838388744) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 9003001974662858768392) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 8707908158857985982556) (lf 2105593) (lf 2105593))) (node (node (lf 84122774184073) (lf 954863186761662488) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 1098969576328912934) (lf 12953559197) (lf 12953559197)) (node (lf 7181262891) (lf 990873288056373268) (lf 7181262891) (lf 7181262891)) (lf 3522881)) (node (node (lf 1319067) (lf 1116988373152940072) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 936857580520210502) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 8707854088174666743850) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 1677860873) (lf 1116999922454822970) (lf 1677860873) (lf 1677860873)) (node (lf 855780147877691534) (lf 9150449853951027707962) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832803989) (lf 1062924286098276360) (lf 14832803989) (lf 14832803989)) (node (lf 139105067245789) (lf 8560280143281303289912) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 936836693155233932) (lf 8855220860888101011472) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953558569) (lf 860268902083624972) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 936825693676109836) (lf 778319) (lf 778319)) (lf 3178773)) (node (node (lf 10537361555) (lf 1117009266021957656) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 105015306240048) (lf 1564847) (lf 1564847)) (node (lf 16175177963) (lf 9002902902068126203924) (lf 16175177963) (lf 16175177963)) (lf 3457359)) (node (node (lf 4362346513) (lf 1135009369000722472) (lf 4362346513) (lf 4362346513)) (node (lf 761869) (lf 990906273606893648) (lf 761869) (lf 761869)) (node (lf 16443662549) (lf 1062950674377408560) (lf 16443662549) (lf 16443662549)) (lf 878307490117713936))) (node (node (node (lf 11476787339) (lf 131955624009840) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 9150666030031676768320) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 2040023) (lf 8560117987306438590472) (lf 2040023) (lf 2040023)) (node (lf 9445872510601273245884) (lf 8560280145480326545468) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7748434236364146507923) (lf 963886878154211344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 990896930777956364) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 8560136003903971360780) (lf 1990851) (lf 1990851)) (lf 3440927)) (node (node (lf 51131384569877) (lf 6862972507520915324956) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 860288695843356722) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 7305712385186817523750) (lf 16040911023) (lf 16040911023)) (lf 3473755)) (node (node (lf 88859811084653856798556166) (lf 131955623329832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 6272523563778688778248) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 990902974870536240) (lf 16577781975) (lf 16577781975)) (lf 963877532842246168))) (node (node (node (lf 5301739535) (lf 6715299469142098378768) (lf 5301739535) (lf 5301739535)) (node (lf 1548467) (lf 1135039061720793200) (lf 1548467) (lf 1548467)) (node (lf 138003542139091) (lf 8707754990291166740488) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 8707908146763358076998) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 819738698689347608) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 1044916484390510612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266164902) (lf 8707854071681992327180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227955)) (node (node (lf 121506572181645) (lf 9150449837458353291292) (lf 121506572181645) (lf 121506572181645)) (node (lf 860231) (lf 1044936275599810616) (lf 860231) (lf 860231)) (node (lf 141303419347177) (lf 8560226090190170095654) (lf 141303419347177) (lf 141303419347177)) (lf 3506545)) (node (node (lf 31339370061833) (lf 954865387261345838) (lf 31339370061833) (lf 31339370061833)) (node (lf 663569) (lf 7305577260705321746440) (lf 663569) (lf 663569)) (node (lf 16712114361) (lf 7305757427780161077298) (lf 16712114361) (lf 16712114361)) (lf 107214061027368))))) (node (node (node (node (node (lf 155655) (lf 14228676648) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 7896071250339426730030) (lf 1400875) (lf 1400875)) (node (lf 132505178595473) (lf 9002677715489687502856) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445854497302812360888) (lf 8707755013380910923826) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892722831) (lf 7895891089861657165840) (lf 13892722831) (lf 13892722831)) (node (lf 1548473) (lf 127556167467103) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 8707773004689676255240) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067577) (lf 8707800062571324244042) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 963853888912687128) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 860285396503117862) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121032745) (lf 9002758786880050085908) (lf 8121032745) (lf 8121032745)) (lf 3424567)) (node (node (lf 8117414157133615939724) (lf 1135023664799907868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 860169) (lf 891817742196850748) (lf 860169) (lf 860169)) (node (lf 1153054011731837160) (lf 828755793683021866) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3342709))) (node (node (node (lf 13355786375) (lf 878307492667850806) (lf 13355786375) (lf 13355786375)) (node (lf 1941693) (lf 9150422830154240180278) (lf 1941693) (lf 1941693)) (node (lf 8043744303020015894674) (lf 8707628889501600137224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727732084845) (lf 7674737348549831868472) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 82209907429036952849055752) (lf 927820693310341136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107957927) (lf 909801897895477256) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 6789068428839538032652) (lf 14832853149) (lf 14832853149)) (lf 3162371)) (node (node (lf 10805780629) (lf 9150422813661565763608) (lf 10805780629) (lf 10805780629)) (node (lf 1548445) (lf 846770194809847850) (lf 1548445) (lf 1548445)) (node (lf 16040943819) (lf 8560090972305744085012) (lf 16040943819) (lf 16040943819)) (lf 3293511)) (node (node (lf 1269903) (lf 116560446799912) (lf 1269903) (lf 1269903)) (node (lf 5436432397) (lf 1098987168514957382) (lf 5436432397) (lf 5436432397)) (node (lf 16846315699) (lf 891810587452260400) (lf 16846315699) (lf 16846315699)) (lf 3408255))) (node (node (node (lf 83572548509830) (lf 1080971125838446656) (lf 83572548509830) (lf 83572548509830)) (node (lf 35737416622121) (lf 9298276008120105762874) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248573974) (lf 7674647250169005228040) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719037) (lf 9003074058645175894072) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570207763) (lf 7084387473004291375120) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 76972189679628) (lf 66524279136281) (lf 66524279136281)) (node (lf 2105553) (lf 9002812825677532119052) (lf 2105553) (lf 2105553)) (lf 3375385)) (node (node (lf 14698111123) (lf 783712100156768284) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 111063492804656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211023) (lf 9003001981259928535060) (lf 7584211023) (lf 7584211023)) (lf 3277139)) (node (node (lf 10805780625) (lf 1080969471201902632) (lf 10805780625) (lf 10805780625)) (node (lf 61028197523471) (lf 1044950569250971730) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023543) (lf 945859281344233520) (lf 2023543) (lf 2023543)) (lf 1080971122617221136))) (node (node (node (lf 7453250302387237781643) (lf 1117010368419266646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 1080980472626806862) (lf 12550856883) (lf 12550856883)) (node (lf 2039961) (lf 7674692286165279014920) (lf 2039961) (lf 2039961)) (node (lf 1007727) (lf 8117477228414757322822) (lf 1007727) (lf 1007727))) (node (node (lf 86321931657363) (lf 8043744265628499492880) (lf 86321931657363) (lf 86321931657363)) (node (lf 67624059232307) (lf 1062926485121916940) (lf 67624059232307) (lf 67624059232307)) (node (lf 7449927719) (lf 8560181039900245147660) (lf 7449927719) (lf 7449927719)) (lf 3227943)) (node (node (lf 103914386186389) (lf 9297942725255005323292) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736550504854511622) (lf 1062954527366152242) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129722695729) (lf 8707691956389057855526) (lf 62129722695729) (lf 62129722695729)) (lf 3162467)) (node (node (lf 100067236438150) (lf 1117010363385823272) (lf 100067236438150) (lf 100067236438150)) (node (lf 1071971074416656526) (lf 7305541231908302716936) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 66528306077753) (lf 1062963868517138480) (lf 66528306077753) (lf 66528306077753)) (lf 107212853018652)))) (node (node (node (node (lf 1204359) (lf 136352529055784) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 9298023799943902789678) (lf 11745452171) (lf 11745452171)) (node (lf 63228026216531) (lf 7305658325498614562824) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255135803) (lf 8560280139982768406578) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 9297843639466133225488) (lf 13892706439) (lf 13892706439)) (node (lf 16443187349) (lf 860278797419986952) (lf 16443187349) (lf 16443187349)) (node (lf 1126020867820241098) (lf 9002947931467330224136) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658034753) (lf 8707908148962381332554) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429905047) (lf 1134990677302902808) (lf 14429905047) (lf 14429905047)) (node (lf 1548475) (lf 909818390569893926) (lf 1548475) (lf 1548475)) (node (lf 136355549880550) (lf 7748398204264028389396) (lf 136355549880550) (lf 136355549880550)) (lf 3506491)) (node (node (lf 270351) (lf 819750793317302312) (lf 270351) (lf 270351)) (node (lf 6107553867) (lf 936852082962071612) (lf 6107553867) (lf 6107553867)) (node (lf 1153054011597586640) (lf 7453313361573549899818) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1135014320695902262) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1080980471016194102) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 846751500763267080) (lf 14832804051) (lf 14832804051)) (node (lf 68727329366109) (lf 7674755362948341383224) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88520417976457) (lf 1080943082922639376) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418983) (lf 1044940126038065160) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353237) (lf 9002677717688710758412) (lf 16980353237) (lf 16980353237)) (lf 3293443)) (node (node (lf 12416458905) (lf 9150449835259330035736) (lf 12416458905) (lf 12416458905)) (node (lf 532543) (lf 945860936517435434) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 9002839851673342902292) (lf 15772246187) (lf 15772246187)) (lf 3490121)) (node (node (lf 1564815) (lf 1135007169977434152) (lf 1564815) (lf 1564815)) (node (lf 7315628107) (lf 990902975072010314) (lf 7315628107) (lf 7315628107)) (node (lf 204517216788594) (lf 846777889042399280) (lf 204517216788594) (lf 204517216788594)) (lf 113262784528419))) (node (node (node (lf 1138699) (lf 963883583041880142) (lf 1138699) (lf 1138699)) (node (lf 62126769446959) (lf 963886881375436864) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577650887) (lf 8707664918298619166728) (lf 16577650887) (lf 16577650887)) (node (lf 139104664395965) (lf 9002902924058358759484) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013707411) (lf 7896071233846752313360) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 846753702135431180) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 8117396131735627300876) (lf 942187) (lf 942187)) (lf 3522841)) (node (node (lf 8043618171440365453450) (lf 927827290380107804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 869299194305118368) (lf 115461539381296) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194347) (lf 8707628905994274553894) (lf 16175194347) (lf 16175194347)) (lf 3408215)) (node (node (lf 1319057) (lf 963883575726948392) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929432590) (lf 1062970465587028060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986667575) (lf 1098981670956531760) (lf 7986667575) (lf 7986667575)) (lf 107212584583192))) (node (node (node (lf 86321394720907) (lf 1135026965952036954) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308986035) (lf 8855401038958056620110) (lf 16308986035) (lf 16308986035)) (node (lf 67626206978123) (lf 8707709954294892953608) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105595) (lf 8560226107782356140102) (lf 2105595) (lf 2105595))) (node (node (lf 14295408787) (lf 702645107438092312) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 860280997248581652) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 8560199054298754662412) (lf 15638257863) (lf 15638257863)) (lf 3244331)) (node (node (lf 121508719730843) (lf 7084387479601361141788) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023044231) (lf 909832140437930040) (lf 127008023044231) (lf 127008023044231)) (node (lf 111225344864161882050265136) (lf 8117414160427787976742) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3178857)) (node (node (lf 1035927981531652230) (lf 1135026961187029032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 663631) (lf 8117197971152999383048) (lf 663631) (lf 663631)) (node (lf 13872528070710125199416) (lf 1044956066809086000) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 927848736091652124)))) (node (node (node (node (lf 1597587) (lf 878307492130979886) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422538) (lf 1080980470479323182) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1522279351986053138) (lf 765686706665242632) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16980598971) (lf 7305757431078695960632) (lf 16980598971) (lf 16980598971))) (node (node (lf 26939175837705) (lf 7084252365015470014480) (lf 26939175837705) (lf 26939175837705)) (node (lf 2007189) (lf 105012487651336) (lf 2007189) (lf 2007189)) (node (lf 1126020317460381850) (lf 9002956938666584981512) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105597) (lf 8707908152260916215888) (lf 2105597) (lf 2105597))) (node (node (lf 10330320810210796666888) (lf 9297942723055982067736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980091067) (lf 1062954526560845862) (lf 16980091067) (lf 16980091067)) (node (lf 1925227) (lf 846758097833033748) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 188431) (lf 116559909863464) (lf 188431) (lf 188431)) (node (lf 129207314800843) (lf 1044938474623066172) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 8707755008982864412714) (lf 7718199347) (lf 7718199347)) (lf 3187075))) (node (node (node (lf 1140924423) (lf 963877535123947578) (lf 1140924423) (lf 1140924423)) (node (lf 91277957943850287122169870) (lf 954868686601584698) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785941) (lf 945830694041813000) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658288700) (lf 8117504242315940200504) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720655664502898824) (lf 7084333429808762830864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 1098953083654234120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763703452) (lf 828739301008605196) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3457297)) (node (node (lf 3959660571) (lf 9298086838244058185752) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 1062942977796333610) (lf 1581247) (lf 1581247)) (node (lf 8389533805) (lf 7674737328758622568468) (lf 8389533805) (lf 8389533805)) (lf 3359055)) (node (node (lf 4362346525) (lf 981886979388424232) (lf 4362346525) (lf 4362346525)) (node (lf 893009) (lf 1062960569982378058) (lf 893009) (lf 893009)) (node (lf 16712114419) (lf 945857082320945200) (lf 16712114419) (lf 16712114419)) (lf 878297594512916496))) (node (node (node (lf 10403029131) (lf 1135020368882270286) (lf 10403029131) (lf 10403029131)) (node (lf 62125695639569) (lf 1135023667215827008) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761493) (lf 7453313342881852227592) (lf 1761493) (lf 1761493)) (node (lf 9445872513900345000124) (lf 8707773033276978577468) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013756563) (lf 954876380364521488) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297241) (lf 936825694683004940) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 7453331359479384997900) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 33537319477269) (lf 1080949679992406044) (lf 33537319477269) (lf 33537319477269)) (node (lf 1153027620231119008) (lf 129755190755376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943823) (lf 936839987327270950) (lf 16040943823) (lf 16040943823)) (lf 3539287)) (node (node (lf 417827) (lf 1135020364117164072) (lf 417827) (lf 417827)) (node (lf 131405666967751) (lf 1099005865245966440) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130743) (lf 1062958370958917680) (lf 16712130743) (lf 16712130743)) (lf 878307490654584856))) (node (node (node (lf 85771571798154) (lf 5756068777307456864272) (lf 85771571798154) (lf 85771571798154)) (node (lf 12685090995) (lf 1117012568583372890) (lf 12685090995) (lf 12685090995)) (node (lf 104576584825608357357895706) (lf 7748524298456525225992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 8560280150977884684358) (lf 2056439) (lf 2056439))) (node (node (lf 954848893111279762) (lf 9150287705672744402968) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9224227824150620029098) (lf 909808494965243924) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781959) (lf 8707800028486463782924) (lf 16577781959) (lf 16577781959)) (lf 3178801)) (node (node (lf 103914654638221) (lf 7600923335263932383260) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035945575395639430) (lf 945860937456959544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192107241) (lf 9002902911963730853926) (lf 132507192107241) (lf 132507192107241)) (lf 3441009)) (node (node (lf 31338833174537) (lf 7084369475098456277038) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465169) (lf 666607514862911496) (lf 5436465169) (lf 5436465169)) (node (lf 16712130745) (lf 1099005860212703280) (lf 16712130745) (lf 16712130745)) (lf 1080971123422527516)))) (node (node (node (node (lf 4765048839) (lf 1080971124630487086) (lf 4765048839) (lf 4765048839)) (node (lf 12684976269) (lf 9150666020136072118318) (lf 12684976269) (lf 12684976269)) (node (lf 120410819158163) (lf 7674611221371986198536) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846250171) (lf 8560136028093227171896) (lf 16846250171) (lf 16846250171))) (node (node (lf 82209907356971112272592904) (lf 783705503087001616) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796951) (lf 860288693024784392) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605853) (lf 8707908112678497615880) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 9003056064037875679324) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268893333) (lf 8855256894083166552088) (lf 10268893333) (lf 10268893333)) (node (lf 16980123837) (lf 105014769352746) (lf 16980123837) (lf 16980123837)) (node (lf 16040960235) (lf 1044916484390125588) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 1319063) (lf 1135002771930857512) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 990900776048754758) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 8707908131370195288106) (lf 16443662515) (lf 16443662515)) (lf 3506557))) (node (node (node (lf 2751602697) (lf 927848738507571264) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176664260774) (lf 9298023806540972556346) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364884) (lf 1098953083654111240) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067245757) (lf 8707854095871248138296) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 936836693155233928) (lf 9150368766067990708240) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558553) (lf 666609717040283660) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810641) (lf 945832893065068556) (lf 1810641) (lf 1810641)) (lf 3227925)) (node (node (lf 10537361547) (lf 1135023664531472408) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 105015708942384) (lf 1581121) (lf 1581121)) (node (lf 16980484331) (lf 9002920916466635718676) (lf 16980484331) (lf 16980484331)) (lf 3490127)) (node (node (lf 10805813401) (lf 927847081589604392) (lf 10805813401) (lf 10805813401)) (node (lf 892941) (lf 1044949469739343952) (lf 892941) (lf 892941)) (node (lf 16980582645) (lf 1098979471933243440) (lf 16980582645) (lf 16980582645)) (lf 927848735286345744))) (node (node (node (lf 13624270987) (lf 136353670520952) (lf 13624270987) (lf 13624270987)) (node (lf 11216124835161333678096) (lf 9298239982621621616704) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761433) (lf 8707691939896383438856) (lf 1761433) (lf 1761433)) (node (lf 1056891) (lf 8707854098070271393852) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 981901276663726096) (lf 1220629) (lf 1220629)) (node (lf 136902151184537) (lf 990868890211549196) (lf 136902151184537) (lf 136902151184537)) (node (lf 133056612319426) (lf 8707709956493916209164) (lf 133056612319426) (lf 133056612319426)) (lf 3473695)) (node (node (lf 51131384569869) (lf 7084333436405832597532) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 860290894866645042) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 7305739406784581795878) (lf 16040714415) (lf 16040714415)) (lf 3490139)) (node (node (lf 100617059360903) (lf 136353669906472) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 630578717843881992) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 1062960569982206000) (lf 16577781943) (lf 16577781943)) (lf 981891931351760920))) (node (node (node (lf 5301985295) (lf 6862873421732043227152) (lf 5301985295) (lf 5301985295)) (node (lf 16443220147) (lf 8855419057754612645974) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439131) (lf 9002902895471056437256) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 9003056051943247773766) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 837753097467265048) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1062930883168428052) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 9003001976861882023948) (lf 1908841) (lf 1908841)) (lf 3277107)) (node (node (lf 121508719730829) (lf 9298023790048298139676) (lf 121508719730829) (lf 121508719730829)) (node (lf 581641) (lf 1062954527768805432) (lf 581641) (lf 581641)) (node (lf 132507057856721) (lf 8707800042780114944038) (lf 132507057856721) (lf 132507057856721)) (lf 3539313)) (node (node (lf 57728186064937) (lf 8855274920576303972398) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965201) (lf 7674512142180183867400) (lf 7583965201) (lf 7583965201)) (node (lf 17249018089) (lf 9002857882564526833714) (lf 17249018089) (lf 17249018089)) (lf 107214597963816))))) (node (node (node (node (node (lf 155659) (lf 117660831105064) (lf 155659) (lf 155659)) (node (lf 10994736874783047434250) (lf 8043645202929371578414) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174948497) (lf 747672308155727880) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 8560199075189475590194) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 8043465042451602014224) (lf 11745222795) (lf 11745222795)) (node (lf 12685090965) (lf 129755190755423) (lf 12685090965) (lf 12685090965)) (node (lf 120410684874907) (lf 9002920909869565952008) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 9002947967751213940810) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 981868287690604568) (lf 14429642899) (lf 14429642899)) (node (lf 12953559227) (lf 860288695038050342) (lf 12953559227) (lf 12953559227)) (node (lf 13282196226605860044840) (lf 765693303735009300) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506487)) (node (node (lf 8117414155484147122316) (lf 9150666010240467468316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047094281) (lf 891816086688284732) (lf 7047094281) (lf 7047094281)) (node (lf 1085498367919587536) (lf 990885382684278826) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 116561320263734) (lf 11208351879) (lf 11208351879)) (node (lf 1941645) (lf 954868686333149238) (lf 1941645) (lf 1941645)) (node (lf 8929188018558074372242) (lf 9002776794681489833992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727732084797) (lf 8117459206319666413624) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 79724190736521) (lf 116557896548368) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 936823495659749384) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766869) (lf 7674512144379207122956) (lf 139103053766869) (lf 139103053766869)) (lf 3219847)) (node (node (lf 10268876937) (lf 9297996766251510611992) (lf 10268876937) (lf 10268876937)) (node (lf 2072765) (lf 891806191083634730) (lf 2072765) (lf 2072765)) (node (lf 16040943787) (lf 7674674278363839266836) (lf 16040943787) (lf 16040943787)) (lf 3342663)) (node (node (lf 1564827) (lf 963870381587218472) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 936859785985917002) (lf 761931) (lf 761931)) (node (lf 16309182643) (lf 990889780730806320) (lf 16309182643) (lf 16309182643)) (lf 3441023))) (node (node (node (lf 9664798854) (lf 1116999922857476160) (lf 9664798854) (lf 9664798854)) (node (lf 26941189333009) (lf 954876383585747008) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430134471) (lf 7748434226463977652232) (lf 14430134471) (lf 14430134471)) (node (lf 141304224653533) (lf 7674737350748855124028) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570453523) (lf 9297996761853464100880) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 860285394758287372) (lf 35737953443865) (lf 35737953443865)) (node (lf 1712289) (lf 7305739392490930634764) (lf 1712289) (lf 1712289)) (lf 3424537)) (node (node (lf 12550627467) (lf 819740897712603164) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288176160) (lf 111057050353712) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584210991) (lf 8707908119275567382548) (lf 7584210991) (lf 7584210991)) (lf 3293523)) (node (node (lf 12953329817) (lf 1116998268757737512) (lf 12953329817) (lf 12953329817)) (node (lf 100949364644900102929465414) (lf 1062964968028889170) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147479) (lf 990895278289027120) (lf 8121147479) (lf 8121147479)) (lf 1116999919636250640))) (node (node (node (lf 1155085) (lf 1135024766928781398) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1117009269645836366) (lf 12282388627) (lf 12282388627)) (node (lf 136353804877976) (lf 7748479262460251439112) (lf 136353804877976) (lf 136353804877976)) (node (lf 974959) (lf 8560199086184591867974) (lf 974959) (lf 974959))) (node (node (lf 10268876947) (lf 9150666003643397701648) (lf 10268876947) (lf 10268876947)) (node (lf 32439015923739) (lf 1098983321835044876) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 8707754992490189996044) (lf 6912794663) (lf 6912794663)) (lf 3309863)) (node (node (lf 121506572230805) (lf 7084369465202851627036) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 1098983324385181746) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722499121) (lf 7305757421183091310630) (lf 62129722499121) (lf 62129722499121)) (lf 3260771)) (node (node (lf 126456052433063) (lf 1135024762163740712) (lf 126456052433063) (lf 126456052433063)) (node (lf 1071971074416623758) (lf 7453115184498247565320) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13872528070710259515496) (lf 1098992666072973360) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 878301993364799516)))) (node (node (node (node (lf 1597575) (lf 138551552344104) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 954876382377787438) (lf 15772016811) (lf 15772016811)) (node (lf 50033618214931) (lf 7674593206973476683784) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599027) (lf 9003001997752602951730) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892968591) (lf 702640709391581200) (lf 13892968591) (lf 13892968591)) (node (lf 1548437) (lf 747672311309844488) (lf 1548437) (lf 1548437)) (node (lf 990912328639266970) (lf 8117513223126915891208) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8657969217) (lf 9003056054142271029322) (lf 8657969217) (lf 8657969217))) (node (node (lf 7896026202252887867526) (lf 7084333434206809341976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 936839988334166054) (lf 12685107357) (lf 12685107357)) (node (lf 16108036326) (lf 8117333085738890510356) (lf 16108036326) (lf 16108036326)) (lf 3350935)) (node (node (lf 778273) (lf 837765192095219752) (lf 778273) (lf 778273)) (node (lf 7181393995) (lf 945860937725395004) (lf 7181393995) (lf 7181393995)) (node (lf 1990771) (lf 7674674290458467172394) (lf 1990771) (lf 1990771)) (lf 3473785))) (node (node (node (lf 13356032135) (lf 878307492936286266) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 1117009268035223606) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 891787497708060680) (lf 16443416787) (lf 16443416787)) (node (lf 68727329366077) (lf 8117477220718175928376) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 114908697043081) (lf 1116971880478474256) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 1044909887320743944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 6789149493632830849036) (lf 14832803997) (lf 14832803997)) (lf 3375377)) (node (node (lf 12416393353) (lf 9298023787849274884120) (lf 12416393353) (lf 12416393353)) (node (lf 516155) (lf 1044940128319766570) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 7674692292762348781588) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162443)) (node (node (lf 855771900466610318) (lf 864793387331960872) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 6241738765) (lf 1044946177043005514) (lf 6241738765) (lf 6241738765)) (node (lf 204517485224050) (lf 891813885987192880) (lf 204517485224050) (lf 204517485224050)) (lf 878285499884830736))) (node (node (node (lf 2885804043) (lf 981897981551394894) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688721) (lf 981901279884951616) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430036119) (lf 9002812823478508863496) (lf 14430036119) (lf 14430036119)) (node (lf 139104127525053) (lf 7674755365147364638780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14161191059) (lf 8855301925681393827856) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 891789698409218060) (lf 12953526455) (lf 12953526455)) (node (lf 1594336947366314018) (lf 8560117989505461846028) (lf 1594336947366314018) (lf 1594336947366314018)) (lf 3375389)) (node (node (lf 1286173) (lf 116558701854748) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 120959097602096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175194343) (lf 801731996492890150) (lf 16175194343) (lf 16175194343)) (lf 3424599)) (node (node (lf 1581217) (lf 981897974504865832) (lf 1581217) (lf 1581217)) (node (lf 114912858300615) (lf 1098999263142862940) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130803) (lf 909835981346619440) (lf 16712130803) (lf 16712130803)) (lf 878297595049787416))) (node (node (node (lf 9731940491) (lf 1117024662070427760) (lf 9731940491) (lf 9731940491)) (node (lf 16308920467) (lf 9150548944137946316878) (lf 16308920467) (lf 16308920467)) (node (lf 51133398212635) (lf 9002857859474782650376) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105591) (lf 8707800060372300988486) (lf 2105591) (lf 2105591))) (node (node (lf 10537345173) (lf 6862891440528599253016) (lf 10537345173) (lf 10537345173)) (node (lf 138001260109995) (lf 105013292957716) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 8707773006888699510796) (lf 15638257831) (lf 15638257831)) (lf 3309867)) (node (node (lf 88521223348365) (lf 954865386053386268) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 909828286174543928) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 111225898279995991998988336) (lf 8560136018197622521894) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3260781)) (node (node (lf 31339370061863) (lf 1117024657037197352) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583965263) (lf 8559919828922833928200) (lf 7583965263) (lf 7583965263)) (node (lf 16712130805) (lf 1062970465587003440) (lf 16712130805) (lf 16712130805)) (lf 116561320050716)))) (node (node (node (node (lf 106662426919046) (lf 927848737299611694) (lf 106662426919046) (lf 106662426919046)) (node (lf 1548459) (lf 1117009267498352686) (lf 1548459) (lf 1548459)) (node (lf 1522279352254488594) (lf 6936741458422261956616) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16846315739) (lf 7453331383668640809016) (lf 16846315739) (lf 16846315739))) (node (node (lf 44531361882121) (lf 954848892573417488) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675520901268) (lf 74773166424072) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1810525) (lf 8560280116893024223240) (lf 1810525) (lf 1810525)) (node (lf 17249050817) (lf 9003056057440805912656) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330428900450345598996) (lf 6863008534118911098904) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021021) (lf 1062940778773078054) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742795) (lf 891794094777827348) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 778263) (lf 963865983540641832) (lf 778263) (lf 778263)) (node (lf 120410416439435) (lf 1062954528037240892) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 9002902914162754109482) (lf 16577896691) (lf 16577896691)) (lf 3375485))) (node (node (node (lf 1677795335) (lf 981891933633462330) (lf 1677795335) (lf 1677795335)) (node (lf 91277957943850287122137102) (lf 7896071256936496496698) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319253) (lf 990866690986606600) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672121417788) (lf 8560226100085774745656) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7674566190327676371080) (lf 954858788178214928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 1098983321566609416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 846753699786522636) (lf 778331) (lf 778331)) (lf 3490065)) (node (node (lf 6107144219) (lf 981901277200597016) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 1098983323848310826) (lf 1564859) (lf 1564859)) (node (lf 1639378441600868458) (lf 8560181044298291658772) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3408207)) (node (node (lf 2214797329) (lf 1080966172666970152) (lf 2214797329) (lf 2214797329)) (node (lf 663565) (lf 1098989367538212938) (lf 663565) (lf 663565)) (node (lf 139104664576213) (lf 990893079265738800) (lf 139104664576213) (lf 139104664576213)) (lf 878301992559493136))) (node (node (node (lf 11476770955) (lf 117661972848726) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 8855401031261475225664) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711868629) (lf 7674674271766769500168) (lf 16711868629) (lf 16711868629)) (node (lf 9445872513899808129212) (lf 8560226102284798001212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161240211) (lf 7896134284241535614992) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 945860934504169484) (lf 12953526425) (lf 12953526425)) (node (lf 1990891) (lf 7674692288364302270476) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 33537050976269) (lf 1116978477548240924) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 134153237332016) (lf 1630403) (lf 1630403)) (node (lf 16040943791) (lf 1044926379994775590) (lf 16040943791) (lf 16040943791)) (lf 3359067)) (node (node (lf 1368103) (lf 117661971955752) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 1099008059235991647) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880279) (lf 1098987168514752560) (lf 16577880279) (lf 16577880279)) (lf 927848735823216664))) (node (node (node (lf 1171471) (lf 684626310882066448) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 1135026967092887642) (lf 1515699) (lf 1515699)) (node (lf 104576584825607806998102042) (lf 8117459179931387346952) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056431) (lf 8707854103567829532742) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 9297861658262689251352) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 936830092729516052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781927) (lf 9002947933666353479692) (lf 16577781927) (lf 16577781927)) (lf 3244337)) (node (node (lf 121506840682637) (lf 954868684588318748) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 990893079467360312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192107217) (lf 7674755353052736733222) (lf 132507192107217) (lf 132507192107217)) (lf 3457393)) (node (node (lf 57728185999399) (lf 954863188238057518) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 6567707497755597504520) (lf 62127843434513) (lf 62127843434513)) (node (lf 17249018101) (lf 1099008059235991600) (lf 17249018101) (lf 17249018101)) (lf 1116999920441557020)))) (node (node (node (node (lf 9597689991) (lf 1116999921649516590) (lf 9597689991) (lf 9597689991)) (node (lf 15906349227) (lf 9298239972726016966702) (lf 15906349227) (lf 15906349227)) (node (lf 133604958691475) (lf 7748398197666958622728) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846119099) (lf 8707709980683172020280) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429028706310520840) (lf 819734300642836496) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 65424767508531) (lf 860290892048072712) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389369885) (lf 9003056017858387312648) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 9003074085033454960744) (lf 2105585) (lf 2105585))) (node (node (lf 10268893321) (lf 9150404799263056248856) (lf 10268893321) (lf 10268893321)) (node (lf 12953559197) (lf 860285396771553322) (lf 12953559197) (lf 12953559197)) (node (lf 16846266603) (lf 1098959680723877908) (lf 16846266603) (lf 16846266603)) (lf 3211591)) (node (node (lf 1319055) (lf 837769590141796392) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 1044943978019749958) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 9003056036550084984874) (lf 16577880275) (lf 16577880275)) (lf 3539325))) (node (node (node (lf 2751668233) (lf 116561320345664) (lf 2751668233) (lf 2751668233)) (node (lf 1071961176664260750) (lf 1080980471284629562) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 6936777487219280986120) (lf 1761367) (lf 1761367)) (node (lf 139105067180253) (lf 9003002001051137835064) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 936836693155217544) (lf 9297942718657935556624) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524816023607) (lf 860278797688422412) (lf 66524816023607) (lf 66524816023607)) (node (lf 2105565) (lf 990868890009862156) (lf 2105565) (lf 2105565)) (lf 3277077)) (node (node (lf 12550643867) (lf 9150666008041444212760) (lf 12550643867) (lf 12550643867)) (node (lf 35738222010417) (lf 105015977410608) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980517101) (lf 8560226080294565445652) (lf 16980517101) (lf 16980517101)) (lf 3539279)) (node (node (lf 10805813393) (lf 116561117970472) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285802479628) (lf 1062963868517261392) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16712114389) (lf 891816085010481200) (lf 16712114389) (lf 16712114389)) (lf 116561319952400))) (node (node (node (lf 11476885643) (lf 138552693776508) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 9298276011418640646208) (lf 1466419) (lf 1466419)) (node (lf 2040021) (lf 9002839845076273135624) (lf 2040021) (lf 2040021)) (node (lf 1056887) (lf 8707908141265799938108) (lf 1056887) (lf 1056887))) (node (node (lf 151734215417874) (lf 1080980468466057232) (lf 151734215417874) (lf 151734215417874)) (node (lf 1116998273120780440) (lf 1044940126306500620) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892455) (lf 7453376395475658784780) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 954858788983521308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5839118407) (lf 936846585403932722) (lf 5839118407) (lf 5839118407)) (node (lf 8855513644349823500462) (lf 7674674288259443916838) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539291)) (node (node (lf 127005875364007) (lf 138552693194792) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717199) (lf 6567671468958578475016) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577650871) (lf 945870276460675120) (lf 16577650871) (lf 16577650871)) (lf 1080971123154092056))) (node (node (node (lf 9731956875) (lf 7084234350616960499728) (lf 9731956875) (lf 9731956875)) (node (lf 1466517) (lf 9298276037806919712880) (lf 1466517) (lf 1466517)) (node (lf 138003542139083) (lf 7674755336560062316552) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958079) (lf 9003074066341757288518) (lf 1958079) (lf 1958079))) (node (node (lf 10268893331) (lf 864774695634141208) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 1098983322371915796) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121098345) (lf 8707908114877520871436) (lf 8121098345) (lf 8121098345)) (lf 3309875)) (node (node (lf 6936696433977169445004) (lf 954876381169827868) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047012361) (lf 1062950674377728056) (lf 7047012361) (lf 7047012361)) (node (lf 141303419347153) (lf 8560280133385698639910) (lf 141303419347153) (lf 141303419347153)) (lf 3178869)) (node (node (lf 57727649128457) (lf 9297996778346138517550) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965201) (lf 8117233999950018412552) (lf 7583965201) (lf 7583965201)) (node (lf 141303956185273) (lf 7453376416366379712562) (lf 141303956185273) (lf 141303956185273)) (lf 107214866432040))))) (node (node (node (node (node (lf 1161947396767301638) (lf 119859854393384) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 10994736881380117200906) (lf 8855301942174068244526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131955422773392) (lf 6789149491433807593480) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389615707) (lf 8560226096787239862322) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706443) (lf 8855121781696298680336) (lf 13892706443) (lf 13892706443)) (node (lf 1515669) (lf 630578720997998600) (lf 1515669) (lf 1515669)) (node (lf 138003407855771) (lf 8560226073697495678984) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067521) (lf 8560280153176907939914) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159239) (lf 1080947480969150488) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 860290894061338662) (lf 12953559227) (lf 12953559227)) (node (lf 136905372803303) (lf 7453250299084138692628) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 8117414157133615890572) (lf 9298239962830412316700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1477237857751449608) (lf 909830485197799484) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1153054011731837136) (lf 1044928579018031146) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 981891933365026870) (lf 13355835527) (lf 13355835527)) (node (lf 15906349197) (lf 9150449851752004452406) (lf 15906349197) (lf 15906349197)) (node (lf 8929206032956583854226) (lf 801715503818473480) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926889558125) (lf 8560181064089500958776) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 114908697059469) (lf 963849490866176016) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 945830694914506760) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733455517) (lf 8117234002149041668108) (lf 121510733455517) (lf 121510733455517)) (lf 3260675)) (node (node (lf 12416393365) (lf 954868684319883288) (lf 12416393365) (lf 12416393365)) (node (lf 16980091037) (lf 909820589593149482) (lf 16980091037) (lf 16980091037)) (node (lf 16846250187) (lf 8117396136133673811988) (lf 16846250187) (lf 16846250187)) (lf 3375433)) (node (node (lf 1237135) (lf 1080963973643681832) (lf 1237135) (lf 1237135)) (node (lf 893003) (lf 936859779543466058) (lf 893003) (lf 893003)) (node (lf 9224480056519836713138) (lf 1044932977064558640) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473791))) (node (node (node (lf 10201669766) (lf 1135014321366990912) (lf 10201669766) (lf 10201669766)) (node (lf 62125695688745) (lf 8855365002464456196160) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650899) (lf 8117369107938839773192) (lf 16577650899) (lf 16577650899)) (node (lf 139104664527069) (lf 8560181066288524214332) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10134659219) (lf 7600923328666862616592) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 860288693293219852) (lf 66524816023593) (lf 66524816023593)) (node (lf 140752254009504) (lf 7453313345080875483148) (lf 140752254009504) (lf 140752254009504)) (lf 3473689)) (node (node (lf 14698111115) (lf 837755296490520604) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268019740704) (lf 114362027737136) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449960495) (lf 9003056024455457079316) (lf 7449960495) (lf 7449960495)) (lf 3342675)) (node (node (lf 1319065) (lf 1135012667535654952) (lf 1319065) (lf 1319065)) (node (lf 100948774286038799349235726) (lf 1044956066809110620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121147447) (lf 1044938474622779440) (lf 8121147447) (lf 8121147447)) (lf 1135014318145765392))) (node (node (node (lf 1140957195) (lf 1080983770423492698) (lf 1140957195) (lf 1140957195)) (node (lf 16308953267) (lf 1135023668155351118) (lf 16308953267) (lf 16308953267)) (node (lf 1794139) (lf 8117414143935113560072) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 8707773038774536716358) (lf 974943) (lf 974943))) (node (node (lf 10537312403) (lf 9298239956233342550032) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 1098955282677751820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 7674755338759085572108) (lf 16040927463) (lf 16040927463)) (lf 3424553)) (node (node (lf 103914386186381) (lf 954863187030097948) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 860290895269298232) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129454063665) (lf 7453331373773036159014) (lf 62129454063665) (lf 62129454063665)) (lf 3309923)) (node (node (lf 126455515504774) (lf 1080983764853276712) (lf 126455515504774) (lf 126455515504774)) (node (lf 1071970524325265550) (lf 7674476113383164837896) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872528070710259515448) (lf 990907372917112880) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878304192388087836)))) (node (node (node (node (lf 1204363) (lf 878301994572759086) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 8855364992568851546158) (lf 12550758539) (lf 12550758539)) (node (lf 1522279352254513235) (lf 8117315064743311228936) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16980599019) (lf 8707908135768241799218) (lf 16980599019) (lf 16980599019))) (node (node (lf 7600842263877932630150) (lf 6420169578360718196752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2007229) (lf 860280996443275272) (lf 2007229) (lf 2007229)) (node (lf 1126020867820241050) (lf 8560235080896750436360) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249050873) (lf 8560280156475442823248) (lf 17249050873) (lf 17249050873))) (node (node (lf 1253401) (lf 954858788715085848) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 990883183862710310) (lf 16980091067) (lf 16980091067)) (node (lf 16644907238) (lf 9002776801278559600660) (lf 16644907238) (lf 16644907238)) (lf 3375425)) (node (node (lf 221207) (lf 864786790262095912) (lf 221207) (lf 221207)) (node (lf 6107521035) (lf 990896933999181884) (lf 6107521035) (lf 6107521035)) (node (lf 7852679251) (lf 7453331375972059414570) (lf 7852679251) (lf 7852679251)) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 927848738104918074) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060971) (lf 9150666024534118629430) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916693) (lf 909801896485978120) (lf 14295916693) (lf 14295916693)) (node (lf 68727329235005) (lf 8560199078488010473528) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 114909770817677) (lf 1134986279256391696) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 1062954524547579912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 8117315066942334484492) (lf 16980353181) (lf 16980353181)) (lf 3408145)) (node (node (lf 6789122479188201341064) (lf 954876380901392408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516151) (lf 1044928579018416170) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 8117414150532183326740) (lf 1941613) (lf 1941613)) (lf 3244363)) (node (node (lf 2214830105) (lf 116560715268136) (lf 2214830105) (lf 2214830105)) (node (lf 7315480589) (lf 1044946171204460618) (lf 7315480589) (lf 7315480589)) (node (lf 204517485248629) (lf 909828284765110320) (lf 204517485248629) (lf 204517485248629)) (lf 878287698908119056))) (node (node (node (lf 5033517067) (lf 1080977173353726030) (lf 5033517067) (lf 5033517067)) (node (lf 35737416572945) (lf 1080980471687282752) (lf 35737416572945) (lf 35737416572945)) (node (lf 16577650839) (lf 6936804508817045258248) (lf 16577650839) (lf 16577650839)) (node (lf 9445872513900345131228) (lf 8117477222917199183932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013723795) (lf 9150449830861283524624) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 909832137485139980) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 33537051025429) (lf 963856087935942684) (lf 33537051025429) (lf 33537051025429)) (node (lf 9445602264933595545760) (lf 120952655151152) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175194319) (lf 828753594659766310) (lf 16175194319) (lf 16175194319)) (lf 3473751)) (node (node (lf 319523) (lf 1080977167783411752) (lf 319523) (lf 319523)) (node (lf 131405666967755) (lf 1062977068226936936) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130791) (lf 936857579513495600) (lf 16712130791) (lf 16712130791)) (lf 878301993096364056))) (node (node (node (lf 10537246859) (lf 1135039060579942512) (lf 10537246859) (lf 10537246859)) (node (lf 133602945163411) (lf 1080981572541087830) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626072694859) (lf 7453376393276635529224) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105583) (lf 9002947965552190685254) (lf 2105583) (lf 2105583))) (node (node (lf 14295441557) (lf 7084252369413516525592) (lf 14295441557) (lf 14295441557)) (node (lf 138001260109979) (lf 860288693830090772) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 8117504218126684389388) (lf 16040911047) (lf 16040911047)) (lf 3326251)) (node (node (lf 103914654638229) (lf 8855274910680699322396) (lf 103914654638229) (lf 103914654638229)) (node (lf 963883583311200390) (lf 936853738202202168) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 111225898279995991730552880) (lf 8560181054193896308774) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3285391)) (node (node (lf 26940786663433) (lf 1135039055815114792) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465169) (lf 8707493781512778776584) (lf 5436465169) (lf 5436465169)) (node (lf 16712130793) (lf 1098999263142838320) (lf 16712130793) (lf 16712130793)) (lf 963877533110681628)))) (node (node (node (node (lf 2617319431) (lf 116561320198190) (lf 2617319431) (lf 2617319431)) (node (lf 1400973) (lf 1135023666007867438) (lf 1400973) (lf 1400973)) (node (lf 12470512453668972421138) (lf 7305676339897124077576) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16846315707) (lf 7674692312553558081592) (lf 16846315707) (lf 16846315707))) (node (node (lf 44533509398541) (lf 8855139796094808195088) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 860285394489851912) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 8707854069482969071624) (lf 8389369947) (lf 8389369947)) (node (lf 17249018097) (lf 8707854110164899299410) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330428900450345598984) (lf 7084369463003828371480) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581245) (lf 1098983323579875366) (lf 1581245) (lf 1581245)) (node (lf 7315742763) (lf 936830091722620948) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 86441664369572614215221262) (lf 1080959575597105192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 1098983325056270396) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 8560226092389193351210) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 1080971125435793466) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218744414351) (lf 8855301948771138011194) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482325) (lf 1044909887320358920) (lf 16443482325) (lf 16443482325)) (node (lf 139105067245805) (lf 8707800052675719594040) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 936828446616682632) (lf 7895990169053459496976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515577) (lf 1098953083654496264) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 909804095509233676) (lf 778327) (lf 778327)) (lf 3522833)) (node (node (lf 6107389979) (lf 1080980469002928152) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 1098971775352168490) (lf 1564855) (lf 1564855)) (node (lf 139104396091627) (lf 8707754996888236507156) (lf 139104396091627) (lf 139104396091627)) (lf 3440975)) (node (node (lf 4362346521) (lf 1116994970222805032) (lf 4362346521) (lf 4362346521)) (node (lf 893021) (lf 945870277333106768) (lf 893021) (lf 893021)) (node (lf 16980549875) (lf 1044936275599491120) (lf 16980549875) (lf 16980549875)) (lf 878304191582781456))) (node (node (node (lf 13624254603) (lf 119860996104282) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835161333678120) (lf 9150566950839874437184) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430150809) (lf 8117396129536604045320) (lf 14430150809) (lf 14430150809)) (node (lf 9335178535360133824700) (lf 8707800054874742849596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14161436819) (lf 8855364976076177129488) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 945832893937762316) (lf 16711688377) (lf 16711688377)) (node (lf 1925315) (lf 8117414146134136815628) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 51129237020685) (lf 1134992876326158364) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 134148203995184) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 1098969576328527910) (lf 16040911055) (lf 16040911055)) (lf 3391835)) (node (node (lf 30239724216359) (lf 119860995244072) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967695) (lf 5460866824533992112136) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880247) (lf 936859778536783920) (lf 16577880247) (lf 16577880247)) (lf 116561320017944))) (node (node (node (lf 3154255887) (lf 6420151563962208682000) (lf 3154255887) (lf 3154255887)) (node (lf 12416606357) (lf 1117024663211278448) (lf 12416606357) (lf 12416606357)) (node (lf 121510733439179) (lf 8560181037701221892104) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 9003002008747719229510) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 783709901133512728) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 990873288258060308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15503777959) (lf 8560280119092047478796) (lf 15503777959) (lf 15503777959)) (lf 3162419)) (node (node (lf 121508719763613) (lf 8855301932278463594524) (lf 121508719763613) (lf 121508719763613)) (node (lf 663623) (lf 1044940129259290680) (lf 663623) (lf 663623)) (node (lf 132507192074449) (lf 8560199068592405823526) (lf 132507192074449) (lf 132507192074449)) (lf 3482023)) (node (node (lf 57727112241161) (lf 7084387489496965791790) (lf 57727112241161) (lf 57727112241161)) (node (lf 925777) (lf 6936642379230459625480) (lf 925777) (lf 925777)) (node (lf 16712114409) (lf 9002839868166017318962) (lf 16712114409) (lf 16712114409)) (lf 1135014318951071772)))) (node (node (node (node (lf 10134560903) (lf 1135014320159031342) (lf 10134560903) (lf 10134560903)) (node (lf 15906201741) (lf 9298276001523035996206) (lf 15906201741) (lf 15906201741)) (node (lf 133605361344659) (lf 8117333079141820743688) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298289549712696230074) (lf 9002857885863061717048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907429036952849072140) (lf 837748699420753936) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 891817738707189768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853205) (lf 9003074032256896827400) (lf 14832853205) (lf 14832853205)) (lf 17248952513)) (node (node (lf 12416393367) (lf 9297978751853001097240) (lf 12416393367) (lf 12416393367)) (node (lf 16980123837) (lf 860288695306485802) (lf 16980123837) (lf 16980123837)) (node (lf 15906726091) (lf 7305712375291212873748) (lf 15906726091) (lf 15906726091)) (lf 3227975)) (node (node (lf 1564833) (lf 864791188308672552) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 1044943972181205062) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 828760191729549360) (lf 16577880243) (lf 16577880243)) (lf 3359103))) (node (node (node (lf 84122371432583) (lf 963877535526600768) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664227982) (lf 1135023666813173818) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003799) (lf 7305712368694143107080) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304224719085) (lf 8707908139066776682552) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1812111379) (lf 7084369458605781860368) (lf 1812111379) (lf 1812111379)) (node (lf 31339772715033) (lf 860280996711710732) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810593) (lf 1044912086343614476) (lf 1810593) (lf 1810593)) (lf 3293461)) (node (node (lf 14698127515) (lf 9298239960631389061144) (lf 14698127515) (lf 14698127515)) (node (lf 96716463925156082222497824) (lf 108864469516336) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 138554573168874) (lf 9002947938064399990804) (lf 138554573168874) (lf 138554573168874)) (lf 3162451)) (node (node (lf 12953329821) (lf 963875879145439272) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 1098992666073096272) (lf 1695823) (lf 1695823)) (node (lf 16980549845) (lf 909830483788398640) (lf 16980549845) (lf 16980549845)) (lf 963877532305375248))) (node (node (node (lf 13624369291) (lf 981902379597906006) (lf 13624369291) (lf 13624369291)) (node (lf 11289920813158002606098) (lf 963886882314960974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1745049) (lf 7305757404690416893960) (lf 1745049) (lf 1745049)) (node (lf 1056879) (lf 9003056046445689634876) (lf 1056879) (lf 1056879))) (node (node (lf 151734483853330) (lf 1117009265485086736) (lf 151734483853330) (lf 151734483853330)) (node (lf 1531963) (lf 1044912086343999500) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 7674737324360576057356) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 85837127663781805736280076) (lf 8855220867485170778140) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6912925767) (lf 990889780932476978) (lf 6912925767) (lf 6912925767)) (node (lf 1974385) (lf 8117396146029278461990) (lf 1974385) (lf 1974385)) (lf 3318163)) (node (node (lf 127005338427527) (lf 981902372551442472) (lf 127005338427527) (lf 127005338427527)) (node (lf 1071971074416656582) (lf 6789032397843495747592) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9150697582724241866934) (lf 990906273405468720) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116999920173121560))) (node (node (node (lf 9731956871) (lf 7600743184681767469072) (lf 9731956871) (lf 9731956871)) (node (lf 2007219) (lf 105012488036360) (lf 2007219) (lf 2007219)) (node (lf 121510733373595) (lf 8117477194329896861704) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058960071049406) (lf 8117504252211544850506) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10268893319) (lf 927825091356852248) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 860280998456541222) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 747678905225494548) (lf 66528037642281) (lf 66528037642281)) (lf 3326259)) (node (node (lf 8117288054694580748428) (lf 981901277469032476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 860241) (lf 1098983324787834936) (lf 860241) (lf 860241)) (node (lf 141303419314385) (lf 8707854085975643488294) (lf 141303419314385) (lf 141303419314385)) (lf 3277173)) (node (node (lf 57728185999369) (lf 7600923345159537033262) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948559) (lf 8559955857719852957704) (lf 16174948559) (lf 16174948559)) (node (lf 17249018041) (lf 7674737345251296985138) (lf 17249018041) (lf 17249018041)) (lf 107215269134376))))))
set_option maxRecDepth 524288 in
private def p29205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbe3c2872e8deb1e1437a47638f261d8a351c7930d451cfe3c9873e8cd31e9c334479f8f4619a23b4c7a90cd11d9e3d286688ecb1e7c33444cd8eca13323b1c76309991b7e3b484cc8dbb1d9c26641978dba065a36dc6db032d1b6636f81968daf1b640cb46ab8dae065a003c6ab000d1a9e35380068d471a8c00342e7865a0b9a174c32d05d111d625a8474888312dc2204443896e110a1e3c4b9078d0f1625c83c4879712e41e54f77866a3dda7abc3331ead0d4e0e683529eb30cd47ac4f6b86b23daa7a3c2d51e8d3ce628c8f389e1f0d5c7874f1186ae3c4277cc3571df13c261ab8f089da70ce47694ec7866a3b1a11dc3390475090619c8240873f0d5c1cf439986ae0e621cbc357072d0abe19b82ae85670cdc15942b5866e0ad2210c35908410be619a82f885e70cd417942f1866a0bc2214c3590851108e1ac842286e70d541b942ad866e0ab2158c33705613ace19a8eb286e30d541b8436d86aa0db21b7c35506dd0e6e1ab839a873b0d5c1ce442786b2109a1a6c33306990d3e199834e86970ccc1a54eab86ae3aaa1bac35506e93b9619b8ee49f3b15442c44f9b8182097c78e80de9f3302ec01281e68d8b1e2c362423d83c607a4278823c8dcf1e2c37347518ec21d42381c78b0e053e5e6dc862d1b753e562a885829f2708241784f91806e30a27c7c1c301753e3635f87809f1700947c281e69f1313d427686029f0f051c7674375805a13dc1ba4f858112021400a4f8389a600340f34d199a3237140aa8cbc9f0318442548652884b0d642124f7f867202047694f7d83660bf4099815c9ef7051c03e81ac8dab1c6c36a4f79838604ba7bbc61305e53dd6276850e9ee715342a584da9ee30cdc08082ac8f131e2c3c44917922e3dc447e82bd11f13dc616482c3133d245e16582c1058e245a5fecbfd0f960b243ff4bfd85960b1c3e94bf780e20612495c92b17ee05640ad8bd697ef2ff40aa8bea8a1713b4285492b97ee2f840ab8c66884b1694212491d92562472680cd010fe93dbe09d806f02f935ae348853d0ca1109606b84249017202c42282c50fbd340642282fd107132be6808caf02aa35aa7b6c4d3001a07a217ac33505e9289e0cc81a1025d1bbe38686ee925724ac16282bb135124ae4e282bf144d247648e8909057224aa7b5c0cd084d3da600680409ecf3d8c7b2c02103d13d8e27a84f10cfd3d8610482f284bf074c12f4f5f837604ba7aec24d14113d6e1ac80cd08493d6630982f49eaf1a541a74f5586b210927a9c53b09b53d4640087d5058a20ea7a7c125008d3d361598101020e011a7a5c35509d60dc27a4c4ed03c93d1e19981c506360d3a11ac07704690bde19a82f69e8b0cd430982f69e8704f40c14f41837a01c405c423f867208fa79fc333037e0d2a79ec23b1e7715642aa84da86a71a841a94097812e3cec1d38cf89e770e9404bcced076e33a204ac097185202546594097812e02645ef4f3983a2013c10346bf8ebe1afa79bc2cb0b551b0638686c09e6b0edc1dc8bee9e67133c268861e9d6b13dc75a4f3189da3c32797c4011e5b020c1f14f2b86661a840e6834e9e531a840e683509e4f1514198824d00ee08ca792c08101713c8e34a83509e431a1c1a14f1f83920d4232cc07100de196401280149e3b02f435c4f1b9e1a1a3c33f4f0b83963c2a78cc5f10bfa19fa37bc04f040902f63c986f6816f02f40ce80b69e2f091c12888b29e2b020c05a4f1389b616c429f429f865e0a7a137c0151d7a09bc1584f1180ae0e62787c13f02760e62378c7a10de11b3e3cc86ce9e1b183c30684da9e17020405d4f0980ae0e6a783cde3074e375a679cf0707520e9c6794f079d060eec6734f058a4e0e5c30a84da9e0732241d38c7c9e030ccc1a94eff8322027a77ec6110952195277dc13508e53b060468ec09df3015c1ce4ef78652195a77ac3b7077233ca779ccef07763a42778c32f03ae151411a81930541061e04081c9016506160c28199030d3bbe06080de9ddb15442c34eeb8c2619fa774c7490f421b0a773c62d0b593b962ee810b05613b8e2bc85730cfd3b8606180de9dbf163c06184148d7b1dbc35e4edd81f2171476dc1171db317a476bc6c90ec21e3a76ac54f0b0d3b4e2a8823e9da30cbc07b85c7054217a438087a10f0d3b3e308848e9d9b1424765c5ef0bf619fa764c3571d91162e01481e88b0b1614337858a9d9314ac030839a9d8f186c1794ec589b615742cb867e9d87032406381ac9d83156c1f14ea1867208f23a1c55b07cd19660b0816d00de06b406387428caf195c33586588e8701cc00a816102da3a82396c02b00291c8e08082cf025d1b96372875f0e451c763c9872c8dd31e4c37446a98d521d0a37dc6a90df51a96352871c84730ce411c46e18f261b8275fc6f90dd71e1437546b38eee1aca082c1050212005275ec1070206005275dc0ff01fa00521a8c33306a13ae609f848e9d6f01dc12480a09d6b00b40f44eb3861206fc1a84eb18e0e1e843ca434586560d12757c19b0342060a756c3b9075238b2755c13b027e0e72754c66f06aa0d5c1f34ea787520eec7184ea586ae0ea41dd8e528acf06740d181828acb159442187b9049a204a2b2cea5103609243e145618ace15942b08dc68acf37242b38e5c9d4b092c12a87b29d470094750c02903593a7e12582551175) (ReplayFast.packedGroup 6 0x2c0c1498b170cee0cd43388333135a0b8457f82191626194431689c6a1d32af40d5819f06662a2c059809303f22282873c44521cb13ac1b950e38b26031420950e18b2216aa7b5c5991ed5437e19b833921bb00840f1508b8a8a422a75bc4031d6d436e19686090ec93fa634681b904aa3fa22cfc5a30b3d18d630486349e7b00547c28f3ca1b301a40d8815ea1af1a740e58405098d43562a283fd049a15ba869c5210a7d434633686790b05433e2e280f9088543360e2834a8e5b06b4068872ca197052430e848ea19301f403f8014a18f04ec09c90c5807e0052861cfb5068d430609990bf8c120b9a7a2c3131e8941de0e69076a14f176c15a4187839202040c390a71d4142f624e8fd8a1770dec6e850b3839242ca85cc2d70d363c027ecc3011fb142261809088a16f3af400a82650561429e33790a6830f085c0c350b5858603dc2e382a0a1670c5c1a547a18a061e82858c4fd13e142be0858450a15317142f34187830e42a4040866f047e00840e4831706960b5402350ad812e0ea41dd8e8881a3035406881aca03326d44f7901912a542ae078817ca1530724853c31706a1429600480469e470c6c79150a3827a0c340be50a1866a04f40d6509f8946131a84ec13d05ed426e01c9044a133156c04683e4a0a706c4342806920a540f63b2903c9dff06c435a86d31dfd425e07d85cb032e1c1414f50958112076c11f46db8db6027a849c40720ff156c83f50918dda101a847c039022d0ba60c782e8a11b181c31a508b849a15b2839d07302b942262998fd8a10f19cc2eb85dd1eb6123a7a1c3111e85421609c80e902fd420e7c2823ea1030d641ab848ca0ff023411f507d827a0602838d071022d402e8058736a0f71b6439e5079828606b283bc6a1098d3d867b080a0a0eb19ac337849103460f8a36ac6d502bd41ce369870a9fb304cc3048fd902bd41c636286d69e7b082c75046ed811a3cf2003c0070dd941be10f8eeca0db19dc32a506b838240527fdc6871ff60d1a834cefb0029419e0d180baa0cb1b143898346a0c700ac22684f306e5418629e8586a0bf04fc2518182a0bb01f405c505b80ea1aaa82cc3a91c99415e1a2905582be1b4c38b50538a663bc27e4c6931f914146348853d1dd9413e33a8fe2a09b1a7c78f504b89761952824c0db0229405e0999016a08f04e409d8014a02f0c0480b504581ee045a791c1c91e45410e09f8182a08306b415482408db71acc36d503f8eae1cd281ec7710ad93c5e280803b1e2d40ee33686730ca940e634986130ca940de65e83a5196d40d62ea867ea0670e2c2a483c88b3f167c33f5031837e40be34f8350a05b19bc11f501b827a406a815c023008540a61dc83a91bb1409e30884a10ca93bc603b85451de140961048fe303463d12811c13305fa057a810c3030d0e0d1280fc729070d407603b8249013d406e1048fe30cea0bda80cc133202f182417450158d3a131a809c68720230d14807c6350efe1c42806c0e30029402e3a68442a01300e4050500780ea06442b84fe18d1a3f82802c1911fd1400e37886aca003069c0974fff8c160e2c2394ffd86863fee7d181169ff33af41594ff780f60f2a7fac61d09253fce03680149fe303ec2214fef838602ca7f6c10105613fae12480771fd30d147da809e9fcf15141258fe09fcb02047f1c2091d413f867dc8fdf9f4a15b27eec5330d0a127409a8607071618d47dd84729fb71d543664fd98c6a1b5636a879c9faf072c04180ba9fab04dc2394fd382020aca7e8c02103cd3bfe77f815e9f9f177433f4fcd89da079a7e5c12d00913f260e084af098d3f1e2a780830b123c841f24fc5827e12427e1c54307913f0601d80a09f7f13dc1b94fbd826a126c30384729f771cac3cd475d8d961d722b8c2e904063a822b5c5710cbe15aa7dcc1b31f6f1a341a24fb58d6a1c5a7d9c0811d413ec60408f4c9f5f1dd42b74fad876a32f27d5c61109213ea62a1835d07953e9e1d7815e9f4b1c643bd4fa38d921c5a7d0c38b06ba39827cfc35d070d3e4e77d80449ec31ccc3564f4d8aa23a8279ec55b1d413c86275850e9e2f0284768856e8ddf1acc368435386660d4a36fc6ef0dbd3c160df8f009df7007400f81ac8dbb001c36e4ef5838a3c02779c1970ed13bc604f856d1da31adc3bd4eb78a9e0f92020c00900812ff62a78580923b181c3af480b80f202823d4c551047509be19b826e8f4f0cdc7a647a586723cf23d1c2471de11e861618ed08f333bd47794797866a3e4a3c9cbfd101508d619882348f170ce47b04785922e24723bbc2531e2d1d861958f208def146437b475f896a3bea3adc3571e090d1e195834684670cc4119420783a2081a102c1d104091c6e0dc8eb685430cbc15041d9839e0762118c331046109860e9826086870cac1a1434186560d0219fc32b067d11ce25a8472879312e41e446d98e361b6238cc71b0e311b2e38d86ca8d6f1c6c35b41978ec2065a369c7610da51cee3b0873a8e571d843ad46b58ec21ad2386c7610e551b263b086c88dff1c3437f40078ebe001a3a2c75f0e891dd63bb87748e731ddc39c474d8f161d32394c78b0e511dfe3cc87968eaf1e643ab47318f321cc2384c7990e111d963d087648d571e8435547558f421d523a4c7a10e911cce3d087328e0f1e8438347018f421c023b7c76f0efd)) (q (ReplayFast.packedGroup 6 0x2bb28bfc5c722fb15a42f4917b8f121dca8bcc081047145de3008510a2eb06640d180b2a2e706f40be5171879e3c228b7c02306e144d62c880c104c143060609134a12f12dc84b4ef1849a3bc2137c4d904dd426e0da909aa0a70fec8294fe78d1a3f9a7f5c1b91fd53d9e86f8f669dd70cd4775503380f640ca80dc31120353ffe09b8ffea03b06e480e4fa987e23ea284fc3012181417e0e0909ea04306cc8104f6b8382417a37bc1d10ded1e8e16085c70f4510d621a8f6a9d6f020c75b4f478d2a3d1a8b6cd97045a35e28b5c199034602e28b4c3ef00f206e43b08fb50135459e23b839ca2cb17dc7ba516389ce13a433f429f8b8e0a7a8b0c31122bf0824857515d894641aa8adc05500a23a828acc00f015e05d403951578cf219d42d38f72a2ab134c284515380560dba8a8c1a1033605fa8a7c51b09b545362778370a297009c0d64c7798ee39ae1c08e6a9cdf39bc1bc83771d2939be73d837f1cdd076627081d89cd70e0c1bd8e6a98ef31dc643837918e131de1bf837718ed452604181aca28f06dc08a51458fb2136a8a1c1b3037206dc4394e4f876e0e9c72751418aa6136a89fc4c703320674248867507c544f603c83f50a860f2a89dc05f08fe0e7289cc66f0cea193a83cc1c31ef641e486242db8d360b6a89bc1cb080a02e22b8c131034615c2811c1b3204544d62c8825ea26742a43a48786a0f704b402346e3845a1b8a236d07b079111ae236846b1de544c60108046a25f17943c487669dc3163c7c68ee0a25b0b2c76e442989aa10a2895c0610a560e7a894c7890bd1449e06e8f8d9f1a16b2892c3290ca9448e1a38faf9f5e1c52890c51f072d415e011836ea00b12741fd806903621a141818255200a415a88fc5c501f21a2c16483470e261b143a68789022e43ce22190eb86fa17a2857c61d02920bda81bc30306022482808c6870c0e4042814d029206d0b6e0e282db1e013efe0168fbe9eb30c3c7ac4eeb8d223baa5cbc01b03b12e56300850e971b1d1437e4b7f82aa3b825b9c61109152dae2ec84da96d3147c1cd4b4b8a560e7259ac12b023e06b2598c7470d820372578c5dd215d083e004839a828b083c0a282f08dc7076412c86f50dc52bbe1308eef060216b2576c76515d71e1c2f44ae5874e2b8256ac1b320ad2b4614c8b7a882b03142c98414957f43cc3b4476f800a09823b6c76f0ed92af63458346957313542e0441389d62c120e7cabf04fa2af44b581cf04f209d45728ab915de2dcc5638b670b1e030c10b8ee7163e1df428b873f0ec6104c26e84e5087a2da41d983a706da2dbc1e68b6a95732b9413c8abf04fe09f455e8ad115722bc410b8aeb222a2bb2568c6710a5e19dc3288ad516622b2477387810d7e3b840ac83b315b212ec5684b3192d60ccc10b8b3116422c6c31681ed067a271a598c0c30b1e25ac19c833316622cf40f6822d166a43ac4c74b35866e0ce44c54b319dce44543c086bf1dc205641d98b2b969a12ec5a34ad595aa2e3410b8b4b222a2caa572c27504f209fc5728b9716fe085c59a911516a92afe55f8ae104ea2dec13c8b95042e2cc45a99115867a25ac0f683390666445255fc225157e09d45634abf84f2086455f896b06720ccc5648ac103da08b419e898ea23b003c039511b8602288288cc4bb01713b9e2c78ee684af08b412b51178bc616aa3aec75d022d4456116898ea2270f34203511186f22cfa887c5991ea92a7e2c3850892d725ac19b83391e922a7a886c4d5042543c62fb8508973b15ec2844a9f92d62e7486f90f106f20e0c54f4b9da1e22e7486f837b1555442e0ac80dea213133c29f474f8e721d3a883c5c1220b135429f5103815a44060928042a1ff03e485490fd9dae045287dc255049a2802516c2b9145943e628f8f08a1ef14ac0308212a1eb133c1cd50f3897201ec0cb50f1866e0ce427b802d03d543be28f8ef8a1d3010c58bc00900e52c4e1e68ec8960f11dc77c4b05888a2c0e01183729603049c16e4aff8b32170255ec335066e2a2e06b85a504e125ee28f853e8807100c05d496b8cee0cd43388339066625ac10b822504422c0457f8b13160e25ec582828904ea2c5c3288b030c5a0b844dc89fd048628ea4bdc96b04422c1c10b8aff1602089419a867d0ce20ce4199833d151609fc58182e113ee26b4122824703f2230c4bd8a3695172c1c580833d162619dc33e867106720ccc58b86510c5a282c4e38245048e07e44688a5b12f72a2c056858692d743a44b5897b160e088c55e8b12a1db164406090eb04be1bf405e86bf0efa037416485aaa1d70af415d8ae8957b0eec55e4f378b220304875825f0dfa02f435f877d1e6e0372875c2bf05822ba606e8f8d0b5525ee5828b0115d22af40cf81a5066e0ccc17d8155067a05f44a48965057e0b04477897908c225d24b5cb0121d22ba455e8677066a067c0d2833906660a0c1448275160e05f458b8b0302aa43ac4a4896b12b60b841238aff12ee08646b5897b162543ae5838335067243ac10c8aff05c2251c1218958a1d72c5c58386770ce20ce458986510c5a258c121895692f718b44bd50e996020a34583827d16060a1c5828293066a0cdc199833d21d243ac876821915fe0b8451082bf024a2482876cb07160a2c5c33b8671066e0ccc58986510c5a28a415f8125125943ae1468b0704fa) (ReplayFast.packedGroup 6 0xdfc63152d187060e0472a4d718032005c6b852958b4a4a526e7c37b1b9d4b3e6d6837b18514b366e9837b18713746966837f06ee3742966cdcf06f2378295cc6750cde19442db91409f5f1a347d78fb8a447070c05a92b924454b2e0998ad4a5930dfc7e252c78cfa4b160688422a58717148c7522989fa15ba8d8c67d236120a69148828a58319d433782830512194a915c6750cf248aa942c68d068d48a694282c924514afe346856c99c70dec67152bd8cde19e495dc5bb0c054ae60cd81a701694ade18882f6a4fb0c94104826b1eed0be633a814124fa0be295ac1b7036623ca959c0cd0b4d4ac619286750cde1944521c5b71e7520a641487de92e3290c17f830312e1290e4c482fd14854abe1d48e2a9dfb0ca477e529fa54a2342948c1a1034e018c75d42138a460f3c1cb40598cfa1494109926500b206b2856d29f04aa4a42327c4a50c9d025e04b83b921593eee34382ff1ffe3eec31a52ad9992024c62a51c58716339a854c0f9238a42a2955c0f103091c9e01c83fd09fa171407c8726a54b4a94449830111854aa629986349d633ac480b52a79c3a0e9c70a4a75893a126453a5211895648447b952a585fe0c0c448529d88a2119287dd0fb253a293a951c6750cde49b6255926ca54306dc0d78892a53f4a441248a1ca53b0924509529b9192237412588b4a533146c29f529786160bda944d28911a1496e33a925b1ee51bbe377809aa52b035c213529381da3d7a920c6750cf20c2c131924105e94a4652d824d1415470600d91c0a51f12b4835528d8332131a945c367005d4a2645e824b11cd422634290889ebb0c0c8c74e9fa5123a7c52c824914353a7e74f8f5ca513239474f88cea42319d43379210a4b30c8c073817c8fb31f5492c87d91f421f6a8f9c4b923e547b633a867923d94a1e18191aea50b48a415e87ce9053211415d8828a5070e94940c3b919d549fe1858263028949f633e927b819e4722892c6750cde449293cce3f24ef0eec66652758396020c20080b8a4e71a341a1526580ba4992938c68b068549a61aa9268a4df0334079526d8b7e194a2f5c4fd0d1217aa935ce570ac63952934c3572426499e04183e0a31f1a2c8c752658a4a084a931c1bd00e202ca930c4ef06d9462e0cd918aa4bf01fc083802ea4bb0e947454a3794b625dc1808a36a4a7494c4bc525b864a16dc6b5525987d61f5292bc3eb1075485e0cd9216a4ab08a417a8212a4a725841258984a427134c90952518cea19bc25d8652a49f148c1cd524d89fa492e64a8e7386f639ca924c05300a206b2780c12d1e01491e0138370a39b17141ae91cd088510262048440a48b1664245521f9d76487c00a50678332419a921c2631eb249060d082b0a47f148c784523d801e03ca91dc3eb148948e621b842b22ad48de1828f28a46b12b486b52338956435a90ac19b242943ce16490f29d633ac431a523186363ca287ec5c501f243f42f4522f859a0d4a916c7710ad148ae2db85a6a4531f4c1618822a44f0b5c1a9522589ce1432911c12f01ca4322910c2d506a5487e072812ea3f30b3c8fc521d89a213542ae521b86323ca2879c0f90b8a06dc34583030ec23ff4389874d0f1243ca905c4b91ffe182c90545e781ee171c2f3521985620abc08381e6a42f069c05d5215834e02e2909c4d70ab948462da864ea41f04f4186920d84c60bd2905c7570f3d482613c86509a4b12ec692520789ce14228a0c557228147ae0da91eaa40b3b0c0795125895e449276bced7228d2bae57591d0a4070a24328520184ce0aba8ffc3590b4a136a8fec267056147ee1678feca3f3099c7f64aeb8b8a1d2457551f78b8a17a2732cc6f070639928b6d16d131d47d609f817ea3e70e2c23651f19ffe47be81f9032a3db124c0d08450a32301ec7e8c0fb1fa1461607c8ffca017171c8c891849fa30d742e5900a9f8b38d41bc8e229f333f447cc44a989523f128f5c0391f3d179e87e85e6a3d3003c005808ea3cf098c44f51e584c63b928f1c3831b2d478608582b4a0630c6481851df85aa3bd28bfc4fd22fd47765f3838319e117ae2b4917b0bd5476e22989daa017402c1e5465d8cba46327cfc0f923a23ba677481168e1b0fc434484fd0ad21c347cf51d181f247428ecc2631eb1475e07b829ea3ab097414f51d38922122c0a18f54a3a30d742e28442a2fb1a248be51cf894212428e6c193079546f68de8c88a3973b0c08651c981a606b28e1c0832385471e2e380f71db5471676b8116a387014c02b9149232e0f82753cea7199e0e9c6634e3d8c6218b471e51c189ca0d8a8dfc10b05651c3638687789cf3326c1bd8e78a37b0dec7364b9789ca2e5a8ddcc5506f6388a8dcc2d7231146de0d983030ec146d60e580b2a3671d5c38851b181a2109a8d7c1350daa42328d6ce5b0976395a8d5d199005a156c8a651a993860af44d351a78d163ff28d2c2cb1251468e8d08c5903e2301a8d0c1fd233f07bc6b0519d920e270c15d89a69ffb06dc7fe519b803e11428ccc02d03cd3b662e38ed9213531ee63d83791939465e015844d06e546562038c76a327008400f82b4a323436c3c3501fa03e1cda393c35d1f3e110c3a48726a31f0d0c894d1290e2546361ae8442a317069c059518983923c028c3d149010215728c2c5c70bd1460e0118f4aa2ff1a248bf51818b8e))) (q (q (ReplayFast.packedGroup 6 0xc5c79445eb92e628c41808a488a4b25244e383011359137e17f898683a314042b540b5a32602d43378675064a074432a81c30452482429284bb017245ac040807d24a902d62f580b5015a01b4192919b03a2480c052866f0cea1b9c95e9193007e070c97a867d0a8219e408e81ad1f8a137c7b38dd1134e49a495c8a0f002a085c06a84512591269e373919303a202d4192811d09be070c33e80a5035a01b4038866f0cea19442db865525624c3c00982090942052a26fc66f0cea0c9426f86508bd7074405a835525724a420e8c0b5232600fc8c3914d015a0fa429d853d0a5e1b9c192919b257a070c97a86750a8219e4092931d24263f4c200845b08be12ec90e925103a216a41cb914f205217ac0f681fb1afa0e946bb45eba35217ac4d3868909fa171c2b4917b0bc9453e0c29319229e45fc0f88ead195945fe71783a51c71453e2a0914f22fd4c768c981c30cfa02d48c380a9023a06b40928325015a1b9c33a86790ab612ec928818508b6117c2db8a4303a20044009814b248608249875187a32602d429d853d0dce0c948cd92bd007e070c97a85410cf2047410c82250172461c8cf8081010613bc159845b1f8a374450792c99af246a42f589a709fa0af48b64a0f87d60fdc5078a470486273a7e2cfc525920ddc7134d7983da07ec6bc5053849a414a975c17925d14b4e34992d2a54306d495051cf8c22473a903c573240d47f62eb91fca3af0b0c8eb4ff78a923fda8fcc5d723f112a630884a8a37f17748df519989ee46628b8c52322e111ae25a846a8e5b0d54396446d897211b278bc3fd1e2d410619c9040a3270c948c9919b8cea19bc273931725d619428c9c3250cea19bc8cd84bb0caa1b9c95e8325016a466c2009291097602b485292f50cf22da4928827f008e464c3c2931b9d5a33341bc8cc4a63336dc1bc8daca3371b9c95e80b522320c9433a866f0cf24c6432886550b6e16fc2508465084e011c011919aa633072c05a8225008e01fc05c51878cfa45ac8c380b8a35713c48d5514d87a6453298bc573244924e616282c7127133ce6dc83bb196533b667983b319d94c5698a83b30776332298ace37076a333a989cdb9076636c297bc1cb098d4b061dc83b11991480e0568584a233002c02346e7a232480a100c2010dce1c4a676c3b5074233b293ed27d1e754a46011914ca233089405a812d2582011c03f9118a4ef26fc8c8899ea233072c88c525386ee0dfc723522389de0f648b7521380424bc28e9c3a519cd46c602f8485029546864fc8a0105fa25728cfcf2525e1412e121825114253e1e1218a0e816b412c05a8405016d3de62bb80b69a9f15d405b4213864a35aa05ad04b03961bdc78a921d24264c4c19292a30cea19bc05a845b244612ec928865503a2084c149821925223de236fc2bd134517ae4e889a913c646444cc41d1a3a62da40078f551f0d02d6989904b03961bdc78a9225257a487419292a30cf2119405a9125095e3f247b58eaf0ace146c8d8930908a102d682581cb244a0c9433a866f016a353c989904b03961bdc78a9225243a484c36f85eb257a3c8c33c8325254611948df878525ee074425d9251052646844954d4f8bd64c4c82581cb0dee3c5491292bd1e4619e490e92130dbe0c949518465237e1e1433a866f1a9e074405ac655097602d20e8d3132096072c37b8f15244a146c97b8219261207426a7d2530a06467c62c45eba626412c0e586f71e2a489495e8f230cf2487490986df064a4a8c23291bf0f0a19d433785411a9e4bdc1f484bb24a219542d4852f0bd5453e33a866f0a82195432984c70a5e16a41f485eb93b217ac4e2899904964c526a7c95512a6353c8bf84fd24ed1b7e278914f0dbd4c560d992faa6274bdc25d92c0a62309d415a4f158396100478a4d4f92a60fb44a546f7810202ca36fc6750cde0c9432892b125e2163401484de8b1b13c40f244df8cf209fc15841f784124a5a0e8c51b1b0630a46d68db703a207dc26f8d4f09e207a47b6855d00123cec1158b690b1a36bc28c86df0ded4c3e8bc8f6d1e754c3648388fd049623da4d3c99f1316092c4d352fba5f64a127bbc2631eed4c2e97089c2a5cb30a46db81f71a9d02d605a8f1525c9482633a866f04fe4822901c6750cde0a0c901530989de0f4c2ae5307a5f63eda8bfc94512aa45fc4a9530587062f7a981cdb7070630a25f6c03d022d2f8e5f1837917d939ee1c1837b1cf54c06281850114ed4bfe28185011279447e0db911ea5fb1a2457552fb9f4a4afa97cccbf077237aa97bd04b016d4bd60e4831b1ead4bce4c989bd04962762781cf0307420ecc64152f189e2079a977c42f24dd4bb62c7859118894ba6219926ea097412c97484e70cea0c946b592eb8b76143a6e7cdcf07020ddc6164dcf9b9e30c2974d22520954b9e0a48f58a0970894825921720ce19f40e580bb22924b9603f914d18ed4ae619292b8a09719d4337832520954b8e123890ca5c326d417e8952a5bf4b7c9708843048e204a970c2510486206a96fc8090ff2092c3ff52dba5b630c496ec3831bc14b6e1bf8381186d4b6690b90670176452492350bba17630dc1bc8c2ca1770e0c85d52d78cea19bc32885b71ee54b2e17e92caa35346a44f652d598aa0e0c71a52d38956131a8f1d1e318420dfc60d51e38702478a968d2d118d2) (ReplayFast.packedGroup 6 0x4dfe49e82c514b14df626b853ea6f7133c284537986de0dcc79784cf07394dde19c869d0aa219fa8e4c337020647249bac5d305614dbe13282ac9daf1a2c07c8ed723ed4d26823817ca51b3dcc2c1519187fe41aa89fcced20eb12ec04b500f82aa256267cc799076a0ec467c4ff58bee143a65ac2cf1fa532862a4919092e725cc650815919693f5e8cc808d26993d7609f81c1094606027a0c3390ab219fa76dc1bd00e2060a76ccf730b112dae8bd8f40953f13ac1b64a8189423b3a53fc5f71e4129ee13f82f48dab0f6446984908c671b543194a7383920d2a534c06915a9299e1918180949b131c0e38464926b0b34795492f8292187417a48e389d62c0a46dd33d0b8123562ab836507c9234e1ab936e8ccf0b0c76c4619a01e0d0a0a3c1470286005230ac4eb08a106360a48ff4820b041425c84b7031a185422e8a5f07ee29fc9b68a6e832b1a4c0ca4615831a041425c84b70c2a12f430c84a1093e297c53f8a4d1e5d186625b84b5097229a41fb83f914f64db44714615831a12d425b861507ee0fe453d90d711c5185608283e90c2a41d489f4615831a23520cac4a1251a473a0c6c45308b6234c25e818d0972041422c8935032a0ccc25a83e907ee0fe430a854f149a1284538461588a612d41ef8f2f06aa112c1b288db0cfe0f6630a861909b506561bf84b9125e0f644e4418d91a6116422d8453020a0dfc33384b9031a0fa40ca84a1094624d45408a45125e299c539897c950312e4082845308b2234c1f4837f032a24d425184a1097a116c333818d07f2293479788c91102238444a8a7385923d72526c37f0cea19f42a7929926460ecc5e8493594ca0fdc1fc8a7726da237a469c45308b204141bf84b907d20fdc1fc88d3126a293426392f7033a2374535c54f07c5234e46990d714c52936337869d11ba14240418a80820b0ec408283b3076a2f2c1128ada926b0ec45e348d5896e12e41fb83f914d6435c46a419588b6114c25a8a6114e624d452682c9032a00c401c8fd711b50f6601e83d89507020c1f243d985960652082c105097212d425b83d9150629a41fb83f914f63adc4714a83820a12e425b849f14be04141ec849f096e2a0c2a783f714dd2a0e25b83e907ca020c53fc3f911b10f6654f847f08fa04141bf84bf097a2dac1ed83d91506465c5818a7f03592a0e27584f3150619fa5b5c36d264e13ac5414a9f820a12e425a84b707d229a41ec84bd07ee0fe453d88e3153e147c2c34a9f896e12d425c8a6907b63be489b4a8189d60f92082c105153e12fc540866180be0e720cac667031a06543308eda950b19e41ec84509503041454f8a8094c312e425a845314c12a0677c839d00b60ed454081ad089a0ddc5664105953e11dc23e847f26ee0e5425f84bd08b22a141bf8a8306ae04140d683db07ba11449a48b6a94ff0e0453f4a8586ae0ecc1da9375150208945425375a6ea4c8a9bbc37f153e11f41ab8f0907660ed45718adf1502175477184a10a7d4dd62a793748bab13a42ea5375a2c619fc2eac5d509b52a7e291851f07660dfc5e884cf07d212f422c8a9ea6e71114215847722ce135421053718a3a147c245536f8a3e136a28cc4b9096a013c28c8390a6db153c797536b86e6116c02351178b1e4d8c39f877d222d4da60118046a6cf002c079536587b6491a9b1c4b5096e163c207536180ae00529afc4b5096e030c2084ae7844a2b9a12fc59304bd4d7634a834ca6b700840225359a1ee0f8a9abc3370ba619fa9aac53909b544b60da803722594cae127868d26552d2e0308b4aa69b00b49a653538a0e136a9a8c5d10c054d3e34e854f098e06741f24ce19d4607aa5f5ccf719c20df40218beaa69b13dc1b8534b899e143a7edcfff1fb64362839c13320e6405a042c009010a07a476953459d924d141cd459d8b42167433f53498baa19fc2d08450a68f2da47649345810a3a829a1c025268313b40f4533f8c023c8299ec5970b2a19fa7e0c24f03720fcc7e040e981d23e12996c0e71f0941be34b8eec9f633ec434e840520de4cb299dd2290cca17a22e6c5cf0b9a136a84dc34703261c4c362908ea0cb06e415d90652135430e0dc90c2a6730bec794533785b21442169c2d31fa5430e86180a0a66b0954942533387fe153c998c69d0b114cbe34d9188a11f06d48474fa39f464a125b7cb6f076a2b1a20fc41f09253e3677785911f194cb60409136a657151403b8f16a6534c844cb88ab0492270a94dd0fb25354c9e1b69261264b13cc33f5323a2c61422990d32104aa092c44d5321931e0934450531f9f7e08fc2ad9260a63b00547c28021047d4c3e4e288ad04aa27b2964c02706dd4af60dc8344a5730c8c0768184a4531a2491452b1a186027a948c101025d49a633c82b2a4b31344284525589fa17a2386c5430e1949460dc809b1f6a0d0a90ec4d1248d4826022801d00460f92901c3f51fd146a60118044a3270e0c61a518793b613f44ec5111a2222d42894d129068d45fe18e8f1ea2f706740d1807124b243228a7c527072d43c633a866b0b053f7e2b08dc09ecf16ec689c3250cad292633a866b0b0d28c62838f0c86831a347ef834088e713ac28643c98716150c3428533092e181c2b487790e561cec23981910791283e4a18953049625224d3c4e721e1261e17f894692e7055c0ad8d128dcf)) (q (ReplayFast.packedGroup 6 0x20943dc883b10860fd400684d306aa101c0ca884726fa14cc8de8e6d00860de423185091d2506563dc801106ae3f240ca87e900e6210403491c488e3128c2384c8f8ef21ad404e4635860218d242ac469191d20962ad835506ae02341f347f98342066c0c047578eae093c12187b28eaf1ec412487f88daf38e41c18c568cd30d541ab854f07cd179e006804688eb08942c14471827e420221fc3570a7a025a1bec7ed06fa066409e813f1062215c2f38e97087e40bc41e853d1f7510fe2f38e9706fa04fc42b84b5027a20c4305832d03462164881843f08e21f5c23a937d07d23f2223ac8590a5e116c231885510b61a242e2876509fa48b2238c1b5036e1ef441e86a122fd10fe1be81a310b2440c2f38185027e215c09e88310c160cb40cc8131001a480c7e483e908e21ef420088491e460e2c41e868d087e01ec40b8f4f0ded10fe25a8fc308da1cd439c94110eae19a43eb847508b610fc42a447186fa04c409e8831065a04fc42b84b50bce06140d188592206480c7e483e91d2e14bc238882501b6065c36b87790d8a4afc41e8f2b056e049c08a87d6a57f095495f5203a6fa3a5a881c35506ae15042a183e710913a5e1ab8096904b504407687d68db701c43de45e780e20df40b08065027a20c40d18199001a1ef4794883d0db60fa42f394110fae116c42a80fb104a011439146db88e20d541ab8fc920d60f8442e885910920bfc90145e7826206e409e8831065a068c238813f10ae12d403286db049e200a238c35506ae01dc03c940486fb0df4794883c86fb420442b9409038206042f3837d10ba1a1ca0587d7036e0caca088065096a0d5c1ac84971db61ef488188590a660fec12a8ef11d2e3a2440b847107161b6c424855b281d440e0068357232241ac4249103071600e463f437d90ba00341aa835726fa125c8c8906b0af621241c58e871cc60df48818c7e9f7714bc42e937d092e3eec8c888488bcf502c3eb81b70382060406d94112812420442b84b50d26504c4188137282a179c32b86530cea505a2f3c1b706aa0d642f354179f920fa419580650a5e087c29e885900e21ef412a8ef10db6205c03a8ea0a82b1a34345885910b616ec29e8656a8273d6430982810ca550461aa835901ee03e4a03540f86aa0d5c03a83e7281b0e2c4244743811a1d0aa05c1bb01da0602a04c1c1030543fe13193748bcf16a42dd885b0592179c87f9407904a2bc442a540590921d0c40b540389a2141c9464f898ba60abc7c49218a80304e40738180a7ff168421053fd837e0c640c053fb85fe18242b850a1837642829fccfd71d4147d60dd91f4a7ef0b2c163892ca7eb19fc24193eca7e7191431e867ea7e30c047585079804641e402253ef879a2da2780c69f1e014fb62ce8426a7d73c842c45079804641e4023537984c60ad29b5c4f30bba2c0a80fd01f1fed470e2029330a0f3070c011835527d6020c2009275238601947f98ebb1e9e4dac22d922326f241e40a38671039e131c9b980d8a7d7116c82b53e9979e0eec56e53e785fe18d25d8c3bb07522ec29f2c48308754f8e4c78ff713754f8628d851d0cfd4f569ea825304a221f29efc9c5136e0bfc4f853d991ce093c52d53d784a223227f8c323030929069eb8906946f19ac2d3496f8a3614847d944df946e137c4b783031481137e17e84de9dd341fc92793d88b97172c07c8ee91fe14f760ce866f1d414f6e1d38e2aa7b33b2411d53d7910e093c49453d590ea23f412a8906a7a7166421353d1839602e2987d30f27a2094c12888cea7a323941278a58a79b23749e689d8a79f41fc76453cd849e293a935c25304aa26f2102c283045107662b0926a800308b428b81d9000208129c1d38319fa4e0c1d98cf0a097412c5008247149d4f2e9e58245048623229e5ca01049e22d29ddc4d52775281e3bb8a07048a090c4664a079172093c50353c986323cfa03ec08300fa0e6a9e3c1f11ab94f16037923c829f228415e889c817f053c05f80de924f1b9c49353c38cda19e42c4476f85c21dbc1034375a3323ad43768ee506e94f0607c8ee9219d0f261f683c8a77f0fec84551e18bba47829dec47725294eee10687a4a7730a2413f8ee4a76f149c23e839ca76b0f349a653b380b60f441cc53b188fa453a9d7c1e91e92009475042d38ba60b4a7dacfb5013949562e29254a75b06c40348ef0a7570bf47dc53a98576092c97d53a782660c040af51af893646ba822c2bb20894dae0e580831e5e499c05d855700464daa9d2d3a5115e09544e353a584a2094c46853a389aa109a780c1c51e014e86268850e863f0c7c817539f8b3e09c2574c58f01862ba220dc143083612328e1c1cb00ae3cbc33e85572385028e185915e813b02740c580a2a73b1a2438987150f121dd499d539b864a4a629ccc1a105e94e5e343813509362b5289ec07924053d860dc825500f23d8489e53958bae099c15a5393862e0d329c8c69f06994e3e18f935ca71b072485c52a98d0a4aa29c5c69f23114e262c68f490b114e1e04091791d4206b42ac858a85d30ba4150447988f210823d0c1d70f414e1694a8af09acf4df489f425f818a097a1d1c3a31acd4e0e1da83bb1d254e0633c921305654abe28f839ca397472c0d64ba5876a0ea45d24cc9a55e33241d08cc6a55f0ed49574cf9876633e28d2c2c72349) (ReplayFast.packedGroup 6 0x19439587191ace20fc8db8f6d05922142414c85f21e621a23ecc3bd06061a1c24e814d06ae0d6436786d30e221e6c8db88290fb242347e182c910793f0e1ab83591f851f6615b801106aa0d5c1ac852f0a6644fc039920305921f743e88f6d080a06343ec5203907221b492091f38d3a10142c34793a16a0ef48f986cf0e221e4a8f9d0b5077a1a1c24e83572046019489f852f0c6a1e7438c87938f2646da85ac14d207f1a840e6801106ae0c5c8178f1f207d208619d819510220b3441087fd03ae42d2403c2cb100d10fe1aa835901f203dc21f51ed8b8e10fa8e2c35506b2201457887faa2070bc417981990cd60d3a55fc549157d3ce609e93fc9d7f04d48f94e9783661a349434e899b5e0e9c6dc482b8b2620aa733c08307cd339e34390c299bf1824303883499770d747fb4c8f909212b43f5491d90b612b43fa484785aa3caa422c0690f8d210e41f87d490833ca41de483f8716247241ec839031a21a23c1c35307791bfe2c8825f0dfe1e0c2d5483b8ba60aba415c0c510470b841308ebf1e71204e09e82f0901f0c5c9c84417896e12d420b47e98d363c7a3e9c0b51f651ee617d833d077a1cd634d834c8e6320141ae88008cb7098c15782ad0ce64e622b8c825103915a6339865088d70dec66f443f90562bc443243bf865e0cc440743bd877e211c21f81cb08d60ef41df8847281e210421f819510260d541ab83e9080a1004421883b0a8a01ec1c590330e661dc439887e90932502c2b8852f0cb615a41bc883d0956398a398c3bd077e211c257832919750ef621f806500e20efc423940f10821fa424c83bf108e10fc0e583bd08d74b4c41e43bd877e211ca078841087e1a4c0ca881307d2100441d903307161cd439883bd0a5e480ca09443f907a11ac647843f108600341aa845f08ba010c4229155249911ae1df8847191e0fd44208195102610fc42185450f7201dc198800d06ae20f422e845f08a621148aa87d3008620fc411868909fa00e40da80f908d63202647cce70f720efc4238c8f1d1212bc7334e89832a10fc2b28357205132ee955883c991f0efc423940f1082065421f856506ae0d646478cb708d232ea647cc8f032a10fc2b28cbc9ccf01a43f4443f887e323e1df9203108d10fe64783bf087e211a647c3bf108e004403983290a7a20f4258882d8b7e195a1dfc3bf0fd247141df87e90c4220b4733884326fa14cc6474e67a57e3db441d4c8f9d2e01941f483bf0fd211c44208497032a204c1ab8e89071620ec7b6840110861ee42b28685277e440c647482d877e1fa42388841092e0704310835506ae131c835866f10864df41ef85331cea20ec74883c11d110efe3108e6726fa3db441d83bf105a1ee4a0b90d6905b0d641ab86211cce4df47b6883b077e06344168195102601ec24e81b100d20fbc8de86cd0da21ccc3598ff722ff0dec04d4e67832a204c1aa835706b2399c180882d031a0efc41d8f6d1086414c75887b8877f210424e819510260efc1c5891d0eb21ce492b90329ccf0534310801106ae399c421869d1eda20ec9168ced00e6435c2c2858724ae134c8f6917f0966117428751ed86aa0d5c73083a71cd945fe1aa835706b247b48bf522d829a00441ab840500e644fa7b6c35506ae153c1ff83de9ccf0654409835506ae414c3dc8e6710763ac620092669ccf065440985450d0a12741ab8359097201ec7ee8841031a20b4954879b0f2a1cec86d8823108a3ea422c883e832b20940ca8e67245a061c41d87e9108e4e9c42186851eda5054416849d0a663f74758884104061ffca0bc49f107950567b6922d032a399c0c38847274e210c412883b0fd20d5c1ac818d1fba21027b6c1951cce48b40c388470fd2020417d8301105a3f9410482390cea0bcc1318f6ca45b06540c38e670fd2209441d835506ae503c420838b0932480c916541386aa0d5c74b92f71cc602b41bd8c7ea81f12841fa540ba4063a5aa02c0b51fc9399e0ca8e67065206f403886f7001a12bc7a78bf69ccf4e9c9be8195030e11c44208847274e210c412883b06aa0d5c299838b07920de473353a79f62065281fc0731acd3f0e3ed818d0fa106563738194864306fc1908f569e870e9c73f47ff86ae0d64840848b034619d475043f586ae0d645b94195832a15441fa45719f8640fc3af4195904a20ec3dc835706b20fd41f78571105a0634420838b032a3d0c3ff80690fd20704188813d0412428c13e82f09e87209441d83f50ae220b40ca8ce78022471403947ff86ae12ec673419586b20d5c0c6884107161ee41f787ff032a50146734195802201cc0ca92bf108d1ffe03280690fd207047a14571904a20ec1fa87ff0ae2211c0cac7b907de06549d387e90a7a0ca432b85bf06f950161aa8357012e33742bd837919d54e9e3dc800d00220d541ab814d00d201cc04b883d0af6117c3e9804300722f8a2b8c7ff0f72209441d801106ae182495f87e900e606c4034849d060246f467486cd07161c1c2b8908110814afe1aa835708e221041c58497245b398c1ae883d08a620fa3ffc7b92406211c3ff81b1238a1fa2901c4ab10791ffe24a882510760fbc03c91c50fd201a48de86d10d66026c01d87fea38b12b441e51bd80d24e9a8bfc35d107d208e1aa83590b8e17144118af1107d440e1aa837b1ce93eee078843a87eb)))) (q (q (q (ReplayFast.packedGroup 6 0x2144431838b06ba0e3473180ad07723372009c01306c20fd426c800d09ae134c1ab845f0956114c42f9145053e48cc7b687bf0086212c01c838b18fe0edc29e8c82853f135c269801306c2117c26c84ab08a645141fa885f10c2455427e829f25a60efc006835700861004056884b07164a0474343bf86c2117c255845322aa0a7c96983f510be0d5c1df840110960e2c1c6837b19010efe1ab87bf081a00e4640429f801a0d540e584c508d1004e22f801282bb153c2c1411586aa0d5c7334013802617943e481150e921ccc1b083f50fb6003400884d306aa0d5c255849902ba1eb403983f900d244fc5f58b9d19dd0576255869306ae02d491992f71e5e1f741f487d50a86473208ac36107ea1f6c09a85bf06b21b34255843b01b6126408a81b303620ef479187ac822b1a4c0ae82fb0ca648c430983bd1efa1f42009c5e506c20fd41ac80f90b7e004c3f881af053e1b0c255843b01b6201c08a429f86c20fd42f280130fe206bc07c84b70e021d241df91d1109a209440c83310d5604c4099883523b23d64413825d05860a7a1dfc361002601d42df83f506aa0d5c25591d1109a3db41f3913927364a8a009c3610b7e03e42f285c5096e0d541ab83bf0cce10fc009832b0d160b248d3811727820bec36186c50e021a4c25592a30ca618143098767094a1aac03a83c307ce20bc17e87ea894b04d42524013887e03e41de831b00261b0c08b82b726b9199e1df83610cce1c9c34581b727820de476e43bf8bca17141b087ab0d861b243a4878f219e0efc33387270d1643aa1dfc749219e1714009868b059243aa009c43f0e0216fc07c84b7087a0fd4009800d00220d640ca83bd06661a5418d84ab039a3cac21d8653059a184c1df814b1042472c09b905a8f570d842df80f90bca0d643d7843f0f560ef418d84ab1e5610ec15b90488f5716fc1ac82c90f551ebe1b085bf01f20d6433387270f57451c06d84ab08751c9e1b08f230779199e15b82c925ea0ef2252c131026e1f9c7ac91d904ba475c3f243f5894a0fd22f2c361096312c41ac85bf1f7515c60de80710ded15962a285430f9a20943ea4469808631da21fc1af036a1eba205c35506b217148f6436188be0d821e4c2531e2d0e3e15b82c9077a1a7c7824361887e0d541ab85e506c20e3c8aa840b0fea1fcc27e8469093e12ec3f8926707921faa234c7f306ae4df4299925d1d31102e038879c871f10fc2f28361001a0d541ab9155008611a41c787c90f5e1fcc63b84fd007212ec64a83a519010e3e234800d0086114c21f85e506c24554205835506b211c407884ad08760e3c2b881b50f8615943e0457186aa1f743ed8565892e4932234c4530bca10fc1b0840b06b224743ef87f50f8a03c40da838f0875102e342868310d90e3e238840b06aa0d5c3d581a3071e15041f3884f0faa1eec42588510a8a13f401c88151dba0b240ca438f88e215943938667081616a42348571071e44bc3ec84fd0f851f6603b87d9104a065442787d51096095488f47d989fa206a2b8c7c510a201dc2b8446988e215943d581310e4e199c2348323030a01941c787df10c61f1443680f900720ff435587c78d5a026a1c7c00d0086455426c84d709a60d5c2e291450f7e2184206838e8f5707045334793861a41f2393c32b065a0cc40ca83bd1e722042333c4b7096a217a2b2c6050c12181c66f920f1f861f044338869104e13f4333446988e2102c0e0835506ae1d94387877114ce04c40d1813d1de611a441283e11d520fa42b283bd05123c122b2c33b0aca0d1417f8839245220da234c7d501f2212a205c00d008645541aa8359081610341ae87270f1a1e4c01c87c308d21f123c9c35506b21f7c3ee846989fa49342348e708f1b0d541ac8c7508d231ca393c7c110ce1f6c3938868881b136426b84d306aa0d648a288630f7e218442f803909fa2154926440b89b2135c2698357071a0d748a288630f7e21841c7c03909fa32021c6c35506ae39921b0c35506ae3db41b0838f0f5e1eec23884ad08a61f041c687be871f3db41aa8357246a435c20287eb093e114c1f587f11f421fba1b0cf6d09b2135c269835506ae0d843e487d508a611c425691450fb60e361ae838b092e398a1b0c0911eda00341aa835706b2010c229878d191e1fac42587ab08e200e4426849718fe323463a838f071a1034205835f06c21b723c6c35506ae00e43c9835d0f1a31bc48e83a518e91e4e22983570fde11c4256885f0716125c63f478d807206d47cf82b705921e0a2f2c43f001a0d541ab83590fc221c43fb847101e212b4435843b0b52114c43285e510de3db491a88530f8e010c1ae8039071631ba2f2c5c506aa0d5c34484fd0bca1e3c3c687510eea47444298825103e435475887c6887f0d540a687930fc221c40d7843f207e0ef419582c90d161f643e3882910de114c8aa886509fa3b745758e6b0802214a414cf6d21ae3ec4429849f103e01ec435854907d63afa3ecc011012201cc3ce8f6d10a61f848f5845310c91e761ab8d668f2742d41de8303036612741ab84530f261f643ce852f227e01940af8131026a3f0c414849f21011e761818687036612743ce8fc3026a42348d790d90f3601943d6872b24ea210a3cec35706b21e74414818d107243cc419479d86061a1c0d9849d06ae42348d7879b0f3a) (ReplayFast.packedGroup 6 0x187c4068133032e1c2c9fd84bb210111be38d9003046910fe33a865288170e0c6c8437d80220df416283f588ba200a1e3c35706aa3ac21e1c5d305650e3e997801086fb0adc1de83050e6a00421a8c1d50cb50cb61d08ce88643184c1898d6a862b3ab4665429f853e376c1d984bb1e0d0a7e1d383a10976378a0e6cded074e37620c6c6930ca10456339865280273cfc53980728023045414f8013064220c40e6885d0022216434483131e520ef40c6825504961ef4a028816831b0fdc1ac8357031a215c18a87ed0932184c19685410a8a409440b432d9e520ef41958693065a12ec25a835706b2375c6ee846f074e40f2196c4b506ae0d6432a8dd91bce14bc23783a120790c5618a814d095e0df2008c013022a20c40e6885d0c261a44189853d0caa12bc348801106ae44fc25d8073061302d42c341cd80260d641ab81151062063442b8321053e136431086830b8207341a887ed065a07041e1838f077a0c24817438f80260d641ab81151062063442b8321053e1a0c26c86210b8207341a8832d07863db4424838b078e1ef41f784bb1d06089414f835700260d6408a8831031a215c190868309b218842e081cd06a20cb41e18f6d10920e2c3f683c70f7a0fbc25d81c1214603b43eb838f050e38aa1e3c32b1eda21241ac8357031a215c30384b51f62205c2a487690e760fac81943c38fda181c31084b50f3a216403283c30db60cac1fd81b904aa3bc481e88170a86209464743c38fda18843ce817b10810d4600981151062136431085c1039a0d641ab818d10ae125c008814d09660f0c1fa807321ae216474b843e865b004c08a88310fda0c441be41cd8a662164297862106b20d5c0c68011227e07340a684b321ae01ca0e6c35906ae063442b853310b23db4424838b0a5e44fc3f6831100e20df43de84bb07de3a143168e4c822b0a7c0098357065a04541a886830fda0c842388857092e0734297853310b23db489f884900ca01c47ff838b241615243de8759102e0fbc03c86b30e7206541e381b922fd07361a88013022a0a7c34181cd0fda102c191837c88171fb419187ed08e2215c24b860908163f543aa879527ce2102205c7ed08e2215c24b83a10716323c7b6937d235a0bfc2054469856e0d4a205d21b0779087625c8abe822b0d4418081cd029a004c08a84b3043a004442b83c307ea01cc25890d70bc90fd61ab879d19d23db4a0643c380ca01a43ce90d70f79045608a860906a3004c0e6885c843b127442e4115839a0a7c009835506ae0d6410e81150ce619e4249848b0332068c24a83c306a20f9c25d840b22d508761ab83590cd612f4245411586ae0d6410e9081092619d41e184950976072c1a88115039a0a7c00983f508170194234840b09621796369879b25522162258c14d039a12c2205c14d039a0cb414f840b10a621bc25c86890a861e7c36784b1a04610fa234c065022a0cb47d885870a5e089c79483bd0d1606cc8118fd90da6102c429881f097215243b443f589a61e74287858887870534009801100e61ef425d84950266004c0e6829f06ae33b429784bf06a24364369879b10ba1a0c31a421d839a06641a883c307ea131c1f48011029a01cc009829f06ae025c85a83bd0d161ef403484690ffe087466b83a519a511a61de80691fd6205a1fac011029a0f0c039819906a204cc0e68357092a120425d8ced0f3a14bc9bb83f5087f40fc1de43f5853e1a2c0d9875715aa404c42243c38346073426b83c30a7e089489b43c3834206641a88133053e0f0c24a83f51e523a941de868b0366408c36686cf0e0e1c44173834304ba0adc16382bd05621fea1fac1cd09a60fd4202850f0b090f0e0cc83510786435c0e683f584421e721e1c357071b393c72983a51cb50d4617d82fd06a20ef20e6d40f07860fd40e6838d087e101c4128011029a01cc1f4829f00260d5c89f852f0f7a205c2348858894b116c02144698d124eb221fc013080221221c6c1cd071a0fd424c83c3071645541aa835709760c7e73183791d0d07361fa838d078610fc0e6831e887f10147b68013077a0bf424c813710923f6c3de43f580261fb4257832706f90f0e1c68693002600441aa83571f920f0c26392f7033a01cc1f087ed002612643de884900d20fbc67743c387ea12547e4838d0c1612d4196829f00260d5c42c83211eda21247ff872b20a2205c2a491f10ed20fbc34587bd077a0f0c826864d19d90fd624a838d053e004c1aa83570d120c841fa85410a860f7c4244321853e004c1aa835906410fd630584b5065a0d541ab87690eca482c395877110923f544129267102e1ef41d393be878700447918072877f095412887b0871b004c42b436180e608a2190c5c50b8e501a14fc01310b5028663a83791929004e1b083f5002621a425a845f0fbe0a7c3e281b5071a06541de881d066201dc25583bf08a641dc428886307d23db401c80f910da093405086b10d5a1b143558117026a0adc19087f4871b0d841e1838d0c260bec206c69324d90f0e009845f0fbe0a7c3e281b5077e2144412881d04923db44368fb707fa00e438b86b50e350efe009829f0f8a117c3ef836107ea21a4006835506ae12ac2298863008600e41ae878d18dd0e3619d801306c212c4680429f80260d841fa886906aa0d5c34984ab24664bdc200845322aa)) (q (ReplayFast.packedGroup 6 0x3451845cd801a1732401c00d265920060068ff88fff00349a947fd801a4d523fdc00d25ad1fde00692108feb003492d47f3801a487a3f8c00d22811fbe00692388fdb00348ab47eb801a431a3f3c00d1e791f9600690c88fc7003485b47e1801a40323efc00d1e751f7600690688fb700347f947d9801a3e2a3ebc00d1ee51e9600687a48fab00347a94659801a19623e8c00d1e611f3e0068f1a8f9b003478947cb801a3c323e4c00d1d891f160068ebc8f87003475d4015801a005226dc00d09b51f0627f939c8f7f19d42c447bd834a19fa333c6870ccd1eee24b883e8f730c4c81247b786064e5a3dac3e919f11ece34492548c9f184432747b183724caa3d7c0791f811dde3bb93208b430b4487f44798b4211e23d6c1b926691eae081936e883f0ffc9a741438286107a187c30f1eed04160828af48f3f04145a4479d820a2a923cdc10517751e560828bb88f1b04145864783820a2d723b3c10516e11d660828b288eaf04145694749820a2ef239cc105174d1cce0828bb68e6304145df472b820a2e62393c00d1f091c6e16491a68e170cbc84b426f8bae09ba361c3ff1f91197e0dc86ad0d661bc438a82350cbe1b0a36dc0f920e11b0e12483468d57071c263469b8d26409a34ac105171519a60df9042838b07147ab41978a0206dc16281968ccf0bfc95e46358c22194a30dc00d0386186c01f90c51fe6417230dc00d016e3e3c03f8ff28c170ca45fb45e7801a49f21e5c35d0e661d241e586652319172e9e791788adf00345b54565888a3efa201c083080513662f685f50cfd135e0bc84d380ae01ca238c5750afa4cf21fac55127010f1e2e784f8877f1a5c3008588877b0ef41d883a11bb10ef66eb83a51bbd0e3e00686170c364d4a1bed2ed189a164c649435992e634621abca0726510d5665b83bb1bb507269e6926b27ae22920cbc68d2245062e9ea8a40826f0fec1f6887e80230dec1bc8c68801b004422e81c9026e00341288802801b04dc1fb801108c611641ac800d039204dc0cb84d909ae134c1aa8357071e15943ea914506ba0ef4942818b03663f443e487cf00e20b441be43bd8022118c1c781370aca072434687150eea15bc28087ca871f04dc0cb81c9036e4a1438986c5002211741c79411022d0e3e01e83f500210d661e3800d839204dc1df800c85b700e4861400d80220034231804308e200441aa866883930ef49138010832b3f8c0d18796826f199c1ac85e70b96072409b8011032a118c3054195801a41ec1ac85e70b96199c0e48137001a134c0f487c3032a4b7c8bc827b8102085c8da419580221a6c16d4137801a134c0f486db0f6a06540068045071e0cbc0cb86350eae1eec3d48ed30972082403a81a30f6e09ec3d680f7036e045c36186ab097604dc34a42dba37200420cac197002206541de87b305b6075c7b482d7180d07260e485e7001a00441aa86db008a19a236dc011001a118c2028047071d072613d84d30a1a00341aa81c88cd319a430090ba8cd3065c6144667801a024402285cb00220d5433386012176004412782d70779199e2f3800d012201141c784d3032e0d541ab8c5118a60de462c850d0af60e9c62d438f832e00441aa8c770c020e3c62845cb8bce0d6440487fb0cce1ec40cb801104f61f2c0da84591eda201439885ca8ccf0d5475b88010022003413d8047080a31dc30086668bcf00442318359032e0d541ab84710cd2182c38d8e210db6179c2bd870a8e37003426981e91efe1c9c38d83551d6e004422c87308e4f065c1aa837b1ab519a62388031002218041aa8c77080a19a238dc03d0f9a075c3e746698fba00f4404435980220b441ac447188e219a43e5463586ae20949b6875688e300f4238435984f60d64305c8090fba065c00684d306aa011c286803d0bf50d663c1827b00220d541ac8af10e3618d41e18f83104a182a334c03b0f5918d60d3866906aa0d64578860b9ed2065c1aa87270c161f2c3d887310c69182e0cb8355049e1efc3d6860b0f751c9e7b4819706aa4b3a38dc27b00221c6c1e18fb11f051c6e0068047080a485a385c3a71c51182e01e860a8db7065c1aa83811c451a5684087c08ccf065c1aa835718a2314c1e08c548c6b00e4628460b86ba31422fdcc5106f231622f3c19706aa17961bd83831c4d0e3e1bb8c5486fb33141d48e20832f00442318196869f15ec85d4197832e004422e87d684f7118c00841c9808e42ea0cbc01108ba065c15b84d304f614341a781c9058a200a13dc5e50022065c34c82b71f6246242028f83077a09ec1be434f869e0df41de434f832e0adc1c7427ba42e0f0a0e4c0110ba6134c0ca83bd0d3607241a7860304f648622f2c10f0bcd12c634792ba86fb0aec16287fa832f0df40cb83bd058a11c601c87b0832f00440cb85fb056e4e4a0cbc2b70022065c23883bc832f065c006810f00860d543ab90ba86fb065c006810f0086134c1aa837d0a1a12c496f90ba89630adc00884718d364e4a1bec2b700221a5c1be939307790df60cb8f83001a043c02182b700220d541ac82bb058a1d5c3fd8c2d15e20f0c39881a70cd1065e006810f00860df415b801109b2135c1aa8825032a0cec19582bb036e0b147a887fb0ffa47143d884b900f20fcc1ae80f900723d8463888090d2e15449ab8c2d0f72317c19183250fc6) (ReplayFast.packedGroup 6 0x3adc9b48402a08f06cc1a34f61900a17dc7b050438cea195281fc0e700293ce60d287bd027a3ce266ace570776335281bd11901e530b62a5854d185940d60ea81e51ec725ac7b14d65a2a63592819c4e51e2535968cc90a706d9217633f93f50b3a21746b2502f8cd619d42c04c7598ea143a240c4811e65018e0d080630f890bbe17780d304e140b619b87c5002a06b406982b4828700545b48142a04f11742595025828e1982675c3a119d540364e382bf1451400e4de90018576268a647cefb191d38ce9608e33076a332a38dc0f90e353ffe2a892129ff325544a282bd12913fce338867d0b013f6e96a83811fb53fb698882b29fb70dfc62c4fd58f8a1f0c16e4fc389a217027e0c2cb058a25e27ddc05708fe0e626bac3a71ae911ae2358be69acb149c30f40198032005c6b24fa1873633b27c7c33709b639942cf9218817302e48524f8b8d2e003486885830c06152c4284c6f907a31bc0d64f8599a64d449934f838bba042c159827523c13dfe63583831cb93df66e3838318553dde13c8283056130be1bd8c2e9ee7070c3f948f590ae23d27b6ca9307062d427b4c02f10113d86348865086131a441844cb7876a0e8465b42c385960b0c44e4f578b3e1ffa7aace6505613d4e7328fec9ea300e44464f3f807222b2296c52d09b506a60cf81a9025d3cf67ba90a69cc71a242f44e0398960dec701463b8c764c8a3f5c6731e7901ae05280ab0fd601ac7314f3d8a5a399279dca8b08753ce69f0861e9e631a442c14f2f9dca3efa78dc59d1ea93c5e0cf81ab01651efe33587be9e2720f41b94f0f9d46078a786c1bd02fd3c1e05780a703593c16732867e9de30b4442886029d4b0ce411d8ea1004a3a9276cc02503d133a60048ce899c7116c1b74be397c60e0c6714ec5907a0dba75fc5d305a212c275ec68f26ad3ac675888749d77154419c86970b9a19fa758c2bb11393aa615d89aa9d4b3d8c0f44e978a3a185c26d45d9a06a176426d444f88ca131422781ac9d0b133c7224d459a8a0e0c6004bd799520e0c5eb4e798b3a39c60688f549cd713941b84d359cd62ffc1bd8d349cd70e0c1bc8bf89ccb176c2eb84da9cc71f0c0d64491828e1242727c5270cfd391e34c84c69c8b13542ef4e2b81b21c9a714c5f30bfe19fa640cc8107020ddc62f4cc597be0dec6624e27833e06ac05d4e23837605f263cc6710cfa160a5c8ca9d07062e42610d2531caa0de47224c179cf20e0c1bc8c78881730842058c1698430de41bd8c209c431a5c4288e178b9a180a646c11b024606b2008c011191938569828ccc9bcf0d2c1a6819d2059363670a83a11c2d362e6c583a11b193766329867309f21f2a6c8d17522e535ae68086730961359e02f8b689a33174c301480383460674401817c8ff71a443fd8582855707544b5859f05564f8426d4d018b761a3c3284cf983d220243e281ac99d3002c4064cdf834633760ce818099a719cc3358602996b05d40b481ac934f19d44d38652991f04340d64c8d9c8e0e0c62f4c819c8a0dec6314c7f8a1231d62e687ce98e70ddc1c08cd123062f82638c63f267931be226836e8173070c05c40418082314608e812903590f066698cd107823352616c8511041301e40481ac97d7032c00a4bbf8c5618c46e54bbd833e06ac05c4bbb87b2122a5dcc66d0cf2161a5dbc14b03592e9e1e182b309d214225cec251048e282a5ccc2491329122634f91de85a73f4c16984e90a1d0e7e2448527073d121e24387bc972f0b4c28784e919692e2e07782948f5f08041a3465f8cbe1eba501c245049e280a5b8c61102952dae23185108fc302e48b580d90fc904860a080148233046409092490fc201cc0b08efa96bb3c1c1d983a11bb52d2696c8dce8cbf0ae40eb865e965306748004b0d866e04040d64b01a15e4a5257ac0e50e4d2b560e1808103592b4e5419208957f0b3c94947e1a4921f840394aa58cfe20f48a64a7b83463c3c7558a438aa60f92212d1bf084929068d593f9233128c60b081ac879301e42a183c8945b1f4429f45978b8228b42ca85970aee15fc33f4a2da4b21702319c1330c1218ca465c243048a232a48ecc7f07722f92476c83d06e11d7607c875c90e300847e6486f89a21432436c2c712e110a6214839e90d71804580486989fa14044aa4867858e28b2432c0090089218e193818090c3109c2cc860d0ca5217e19a86930c2613923e3c1b50f8d217623e93e490b71a44830485989424bda42bd03711da0bfc4774855825a4c62429c28f14f521462d984da909f0adc9c58784909b164431685170b5a1df437480bd0edd212e0888ae890931a1429993be908b14cc97d4843836212748de4841871203dc236483fa3de1eea41ec02b229520e60348efe906f052430e830b241920d60a4861d2196109417a4833a1de0e742938654906306ec513817c905f022c00a42118422136a414c4ed09d600bc00a48278c221942412c6850a664232410c6790cde180a3e3c07901f200e41e587c68dcb0ca40c244ef89da1432272c4ef2649006e272801b045a0d8c3728b96801b0034a01481f801a420a40ec00d1485206e00693ba8dab003436a4819801a4d821ecc00d07b1175600685d4902f00349464147801a051a40ac00d269120460068ed8901b003498e40e9801a03a2404c00d208d201e006917a900b))) (q (q (ReplayFast.packedGroup 6 0x40b4541452b9c420ab4295876c9e0b0cdc782491f858a0ae448f50b5a16a4672886c26325cd41ce77490d699e30ea46784f63874e0ea46604f4f8eb619fa51ac96712ea23c44c08a3512b933fe29d8e6519fd283e7b18f4f04a2283a67fc0b527e5269667f8df31a363cdc6d3490386ba26944df82bb12053aa6754900c85d70bac88682709c6f083471b5001864a35aa6abc5d30fc508fe4069073047d35366a689072002270a6a6d1a526fd33fe0fa8d4d19fe3cdc6ab5139899e143289bc9bf23a226ea86fcec91f65437613f8e7ea1ab0a3413e90d50451412e82592f2a1ab435487b50d7969624bc87b4f639ec625da86ac92f225542d612589a193160aec47b48ff91fe268415d89baa11b42344e3509791f60bfc485508d8496266a5e4d1090a1928965e490d5144a0afc4935081935e26f417f89dca0f726f44ee8303129941ce2d98820a0b717b42fa9059a7c214fa816c0b5253125b64b6898305fe25d24c2c19f02f921a643489850a06254a70dc7f107c908fe3ef823e9c27384c1bc8e1a92df25bc7d980b50a7d407e88c87c5226249a44065001859227b27e3d0950fcd3ec67b18303143a090c4f74f798a0213f44e24ef584a2092c77a89911332114c38689949ec7283c121895e9e9f283c123895a9deb094412589929daf3ccc6394ad58d162b544f0423da1be008486e8081047938de0ee84da9c4339944004dd78f8a0ab26d6c0b9009136362cf82ae9aeb167c4384d699002353e2eb85db0ffa434265bc31705b9323e0cd817c8cbf093c32f4ad5859246123e3c3f30f8d28d60db8a34945b14745164825892e209254dc2c91dad2a4e5498a9a8c2f185c85a4abf86722b5242cc101157d168e349885885df168c1774c7383aa3d8a5dec4f50cfd0876198821c95c30ce49c34a358a8a4ea2237c24908dd23e6180907290e31ff43eb84f890cf32dc427cdd7075232e23f7c2cb119d1f863f083b327b51f8671883a11c6d1a7e116889a8adf219c51282c114a1124e34f8ef489034f2c4de88a50492264a202cdad1b61100e43280728747166c82d43099382263c4d69139137502e620283090171050e023911902963bea05cd0d7080a072c34e80b9238616143df867d0a9e0e8c6a780bb242e01c403f87db1022050c259826d0fdd0e8e20280b90b0a089405c91c30a9615341d190971c410e8e89b801d080a072c05c91c30b0a48542a7867d0f7e435c34e83a308be20442b7814309650e8e05c9137003a425c20281cb2386467c2a5913700fa48549e182b3109e332205cd0d7080a02e422e85070bde100c1d18e27016e3b8c03883d909650e8e20182250745100e05c86010396118c20185f70a0e117486b840523e629242a584811ef2419c0388f090966124c8ff92eb04420a52240d1f30cfa10140e580b908c6100c30083531f62141c7cc85ef08ba116427d90d700624464852924f074601c4052804709661e9c647801f0292016411084811b1a35a48d04481890235d486a923a89030f044e483eb2002240c47c8ca111ed0f064df89bb131e0d741f5901e874702e4231908c817310148a08f39228202e4112850f09d2435c20281cb226e2ef490a801d1dc63d3c846845b08be11e43f040b9a282143c27493a11f6221c486b81cb0172019403680a5039e3b8c1d182ef1df6314402343a38a1e13a481687c526f2120477d40b9a282143c27484050ae61a749f58fc71f6221c429c9137242a02e403a801d20f6425c1a98279008e15bc3f2845b08be09a44388cc9074614944e483eb20b20f021d1c3a310da25942f583eb146a0c0452e82c1145128d64fb8a35210228821d1cae1196e31cc0f683a2a0f741ec1595141a3e6139c2874b8d882a2e3412f4e7f8f8a0ac2677c32d1cfe0ea4677432d87620cb279ecf3d0a1d1db613c82288a6b1db429a513987d647c2897d12f19820ecc65c512f876a0eec6f1512385922522890c00903cd43fe4ed89bd059224027abc6970ae63d5a7c7c5730af213b47c75003a2621e9a73bcc671b8a07f472c4e579cca0aca712ce2506f6315a726ce7706f6326236fc9db0dbe26f2716c3251a01370619282289b170e9c7164a9392d607cc0f68a929af7395c1d38e4c9aeb2d740f68d751af52a6e4b58b3b03de2a6a6b4cd8b16ba08b46ae83b31ac5357e62b8db503de357a5e4d00312012b866b481ed1b812b6656c83b707722b8256ccbc907762b62875cb5307762b0286ac2c50572246205cc07d01720e6a23ec47d2241433e34b860292cb25e41608964a193386c6d581fd189d431e1dd8c5a93fb468c97249b993fa26e271ace35278e36c24c3cdb1076a32ca292c525130d4036806892c9d533aa448550c5985a1622184c53d0611425e2029097044a47cc2c2854d172927f6121830305fa27f24dcc24312b20bfc4b145258a4a0c0c17e89b8930f255c4c38948a16f09a417850b584d60bca84bc405016e04b4846d13700fe011a841c49d0c3306cc30c491d875a247230cc6870c3142062a48fd08a5b1f5c296507da0fa2f941d38beea0fb0eec1d48c82a0e303443ed4f7b81a24fb2403c80724c50cb61da832c82873dec0a1506984ba427a830c2670fad4176133883a8bb3176433f400d8d2e003282dc59901b141362a8858ca093017c1cc4f39844a02da75bc13f1e7136b61bb8dac8807) (ReplayFast.packedGroup 6 0x390c3178e3a922b245416282bf1441245649082b912293de645788a105fe227a176c2ed1ef14466697811118cd3ac675888a0a1ff372c6e4862b1b8935466a881f3185542e656a8ef88213042485c4c0b9b9e07e40f68c0d06ee302a839c44524c1410601c88fc8fff20ec1e1859f0342066c0d387ff0a524102656ccbf07062f6a4b8ccad076a25c2656cbdf03de32b2030c06120e5431e0bc8072a173022c94550a78c6222ba852c8a1111a0c0c4575097a18e2f7a253c4a71df10e561ca801480c70abc1568e65034e147c0314ff7834e018a074c19d01d205fa718c05b0359333e2cf933d0529332e66583b9077638ea665cccf076e332a6c5ce31076e362a718ce3b074a38c24d0c8ff27c63fdc4d05063895620b281bc06f100140b692480729f77425c47e4d5f9f7621d25cccb99137d24e67dd82c91ef524966af89248b3b43fc49c892705962942210c59d08411fbe81682c50fdd40b643e82c71111407e2a982cb10ad40362a88fc6a0070edc70e4fbb91fa092447b4fb181ce19627bdc9c5049226626b1c02d1001357e1db8d5e9abb154440f497198aa07bc6ae492598b6358c0f78db891eb3dd4169470b80ee1c2a42bc85711ea24b417e89248aa725c42a94e4f8016393a754c06917c5247e806891f1d51376e1d28dda9ef314a430f4f4fa69a3d3a0a7c14f1159121e24381ac812b02549568db09ec7458c26d4f4fa37e0db48a984f305653bd62ad8ef49e3f0abc83182ac9deb02341204ea790ea22b416488a09d4713b49d74e518cfe13942ef4e4f8012052c7514cf184f233be73282ae99d748647a44cb7a4f609c2647c1b725090f7656a839b090a0f740d643df8fe20f7a3dac52509be1ed427f85538aa628e41808a5c947f49fc09082f092db0564654432d865a25b4529830114650d261a4837283a314cc0e847b58a4a137c27f89708f331ed43cc432d92da0c0c17e8a3e82870cb40a18cee967f051c82446a1876a33aa2a9c97112f10d2679984e482ef2d2c76041438772474a058c1a1191d02ae0bb816b0359011e0588049008e02e4056802301560ccc19c83370286412c1a480490172050c05583330672412c19b845d05b9050e05580b1008e008c02480ad168e0ddc59f40ab8162011c00f8023009202ac05680b922623bec0a18161206e0a34143827d06960ab41a4c45d0a2239420a1c1430162012405580471df6007c05c9131069202c402480ab008e3bec056814308ba007c01191310aa61a849978cf11f891a8602480b9016244c41418f291c9e412a2a9c0b1044a012405580ad0d32131c0238023014a154c7dd8b5c8aa70f84541855322750d2630085f707860884912829505de3b2a0a1c1430162012405580471df6007c01180a5015a4464852907706a61a847948169196e0d2424f847b0fd72bc42324143809202c403880b90a22011c01180ad0fd6050c728c7851f89393e10b9178828702c40238049015a02ac00f9131214a400c8df82ad0cda1194263849f028533ce28f913a8fd702c402480ab008e3bec00f8023014a02b489882dd272a089410b8fed0cda19e470d84c71f761faa0a1c263028533c615b83c3144905ce0b981670359331e9e4807292234c346638911048624a2663c25125c5330633d86710c0532be3f883e6862b3ab418a83a5198d286650c8fb0976f2b541cb423d847a45e2243c4871ef52dee56a839c86930ccc1a48307176d2b6656c83b70772330256ccded077632f21aacf6306a92b562918e4e9437493c7a7485d8a46149c714480d88ee108a2e5ccf11d010b5e791853e848f2b1c1dd8b7a847f158c8ce40b19b5a0b5c02482470162429488c91310fca08fc9978a1a8a5716ec347853b1c2d08fe4069225047d091e023801f2232012489882d7016241e48528dad0a22172c12390b30a561e147e28ea724ea130c25d8ec921aa0e6c9278229099e1354192830b051e412c229843b0bbe2b6442e452b8a5644fa123c5cb1b5a1444023801f2232012489882d7016241e485280312166091c3c28fc524ea2da425d931a875b12b49554247a16640b4111852f0a221f947f68f831c420ab432d85c30a3e14ec13e83e727a20fa425d8ff1141e091c6a68ef51ef20f040f68cb1195e0eb46bb45cba2620b5c8528049030e407c2e591790f0a086475345eb935a092c4c642d7a14a0b5c141827522620814839913e85af02c40248dad0bd60b5c10c896f1437117482549b987ee0fac4e745eb85063ca46d68049043225bc8168047003e44643f2913104ea0a0c288852f056e02c483c803105ba3fb48f09395214e170c3398e650faa0bcc28f83e708ca4f4425d92ab07d2091e56a89b91432286c26f85eb048e150c8be8a089437336472883ad1cb128662818f7914b126e61218ef51372286c488871b14312b5685c8a0f1e3e33cc56a50b987823ec67bc89c295ab241c56a89ec9e3f283c7d88cf38496266447b899521e6266a058c049228202c48a3914b21723c7c67980472262007c1e1915788ba2892809c663202545563478e16a297451c8528049008e44c400f8f1f1ec633cc1aa90b30a561e128a3cf1f1ec60d54852828304ea44c483982049e3f01248a090a51e3e10045b44f1fa28a450265bc2dd196e3c7a8a2c4bb205143d61e690f522dd450602490a510ce44bc5b48dad26d2)) (q (ReplayFast.packedGroup 6 0x283c17e8fef2616090c4fd4fef84a217aa786c4bb1e193eb604091b49bbf137c29293a504a64a9265cc6ed269a1e9490e823887630ec47d68dde87630ee41d88cb89c5708e40d181a71c553e960d1819d02f9032e11d87a5047219e433a872701964aca7c0c7271d413d7e3f28fee9daf016c5b44eada332078c2c6802507cd21c617881a110e13a9e7fb82b4905f021c4174e8b9d2a0e0c645443f8cde10fa08ac66d02292dbe5b7888c9c8715142a18990892731cc3ea447ba276390a1a0c545068111e623c8493206611ec9624171824e388a0b2c17102ca06b2744c4e927e539ee857832c99ff0cdc67f4dbd8f96194a6c7c61127fd36364c083fd112935d64958d4f070635066a0815519ed357e9ce8c8e9aa33b5c0f34bd782b2056c5eb4d4f98ce0e0c72c4cf1a16227ba63dc857007a14924b4c969250931e67c08860985f33dc1d48e86981704fc2464b7181aa46c25b7c8af0602227a580c069013925a67d2856a92cb16d431b84e50fa9249633986790cf61762330c51f0cc123d65808a8a91e70ea41dd8e8a90db0b1c47945278a4e3c22418c1e518e6184c0ea896b03ca078c7878c730012002c5b8437186e220c23ffce7b18f506a61248942812b025423180950c3206a23f9c3c11ff1124e0d181ab206511ae4a48069114106a6235809509261fcc36f809508d606a47ed8e15021a116c1ff84bb041e3ab23f9cd4f1fa50f064b282c7057225a20d4c225012a11ac3ff81a90d2211ac3fa8582835302540d48a27092611ac3f982170442161487890d105ee3f4c47a83c10a4a21b400848f593fa14948018e1890db116c34e83ff264d145628b85151b1d1ffe05c807300a2014c63c8c8c8fe70894235809508b61a7425d87fe88d702542358619985e21b2235c619051a11ac2bd861905261fcc414c4bb0cad1fce235857b012a18640728d5d11ea03bc24980b90a1e13ac3f984bb105214942408b6e90530f0449247f388d615ec04a80e51aba09f4091811b028a21c43f98829042e022c86a90748c33025416986188dbf117c2b74619812a124c30c8c0b0adf15bc36f461988d615ec30c8221228118662358095165206a42bd857f1816143c27491630c320a547e186390c220ffc5db8d8a8c3315ec2bb857f19e2071c1ff84bb24f64e7c30c8d8a99e32a2c30e92949817117c04a4bfd838e4a425b7cc2b06f636f24c3c7cb0ca111f641e81ad11da021c00a446b812a124c678847d17fa21b428780b909d6302c0a78ff907f201a4235447d99e2354410c87a90446025424980b908fa03bc240898688fb2dbc2bc85731652333c3fe84eb22c6386c23e486d864621b26a8d31519e3089489843c1878230266a881f903da3022617c0ed06e12ff67e985d709d21ff45dc4a299cca3f4a23ece3308fa3322438c14505e2068c414486d81da20c21e0c55310da0b044b2911b14510dc603782af8f863d7a04ac69d012a0dc41e08539055e385c2e6845d17fa0ffc2ba8353144a0cdc7a7933d10e12ff604a82af10231a7486242af8782025429c83710d3a20441ff857506a61e1419b8e65055e3d3c6ba4811812a0dc434e835327862044900878492e30dcc7898009029524e67a790ba8fff40bc5fe8ff3264e31da36bcc1707762f8a30cc33521962eda107c36d06de133c10745fb88b20dba1e0c0951f160254868835306e21a743c282af04ce205a1b8c09507820dc470a84bb0bcb0ee436b43c1812a3f6a1b8c225012a02e47ed810d07fe12ec6658d8b1e123c44267852706da0dc42228eb9162d04362f285fa812b0d4c04a83c108ba33c41e0810d06a6025429c845d1eae20ec51243c1812a04341a985730af613ec34e80b90f0a46fc30c84e909d60acc0d38dcf18163b4c1f283c08c331e1419b85390ffa39946c64095821a15cc2bd869d012a141c3ff8b6f0a72173433f845907b2186466492af0eb6016c1f24619953e0dcc004808b255e0f8a04ac10d0af602e43ff8095130e18644b888a48c3304342bd869d0ae602e43ff898706a6143c5b7916310b6181404a852f251e38cc4b88495114222bc852861911191ffe112810d8d3a02e41a9810d0a0e116422e89391abe0ffc2bb8a25066e4d5c1ec87ff229e2a7c2408c2e9abf24e4086845d06a61a742c387d720ba2892678c337144924e6086845d06a624e41ff84bb199602e411082170f5212047444939a62a1a742c38ed50a963732086c353021a33c449c47ef8fde3a9a49cc9391abe451a744cdb91d120edc02b83991b6a01cc8638f5c9b9b3c243f04d5f821a0d4c678c785237e119249cd14126291eae22393f4821b0d4c89887ab021a0ffc9a58785227e33c476482288f5704348a09130821b451c89883ff021a0d4c27d80b926961e142298f090f563d3c6178d5d07833a9c6af893900720f02617d2cd074e30bc6e65147a2620ffc9a584bb1e12362a8a0c4bb19952fe61bb8bf8821b4d2c1a9869d021a03c425681c123221e4c549850f09d2458c8a0818502fe0c9c09f8f32a2833c2481b87851b1504369a58353226212ec28784e9021a332c3c287ab100233c493f900d227e407e87b8228821b44c454984bb098a0ffc9a5845306a602e488e8b171e12088400a882d2492043432d8d8b203e0e32898d3a10d3a1f5c2c34e4387a206b271ec3e307be022c1b94e3b9c7a) (ReplayFast.packedGroup 6 0x13622f5c5eb136902a63f480b91c4e0cdc742803f015a02a4628840109762cfc18a870d0a2240a40fd8c2fa50630ba386c45b066e314401f803108be02e459f913f0a5e276c4e489d50e1a2762742ce270fd242cc2008f4f0172144422f8e851e2b412c85d4e8583861bdc0368f7303b6497a713c4010fd242cc22f8e27015a02e46c3823d1d92086489f4e2788b61fa485980b90a22117c71391410ade0432713c45f0fd202e48598d8680ff01fc7b94d878a2245ac2b7904b1b6d0bae32382ea957f1bfc63247e985b20a2405c8171023e361c05c8511025a070c22d8abf1c4e1fa463b4abf9e2a0884794845f023e361c55f80b90a223c1c25d865720963a1278ac12d1e2a0a0c1148da79d9244fa6c3c0b9025a117c0d1917322ea419c110821709763ca432b8da704ea361c8258ea10cea1e2c1964d878a2245ac6c34da78346369c8258ea122e20e326d3cdc9076e37126c3cd871be6369c4268df0a2e702e40b84df9987a0dec6fc4e7d993e0dec73e516ba602461a8a7d3851dc9452e05c85109ca318dc31f8e5096632cc476f514983aa25ac9488a2719c1451e4928450a2870c8c40a4a29856228a47cc4c7398e630e27a9cec71ea534ce1bd8d32a0db19c483651339a360e0c5f9513187020dfc624510784ca3e62867d11516ed3cee79d82949f330ab415884f51f31365e74a8d971d26381c4268e54a0b711fc82442419f7e090477a926099ef416c67e83b719ed416e1dd83b91d3110a63168c1681ab035402f8485085109ce8508273030204e41678270a00713f49ce4f538c2e136a787c7db23153a1619a8b3d0f6a2d426d2c5451f5d28fe17881a303423b1c51f8ce3005d361609d8eab1d0a2dea6a0c1a701b220ba66dcdc51bde37b46d2884d1b09055e0ab8d4099330ecc64c439fa06a0e7c7874c99876a336a639cc13185630ec4268c26988f327c1db8c988d43312c1db8c468b971a842e54a298cf23a822cdc2451411124e31f86370a763d4c514859b092507ae63981ea813706d404d47e383c21f8a218c43101b10486178814502413fb646588b6977b07942c68f33177925ce124898a82af055c4b944f98cfe13e41ec4fcf81c619627c2c5cd219d3da601e88569e73016c70d4ef1a0b6441a175c53b0c8a385a000c1f10001017602e82ea9aaf0b446ab4cc1a442011a1cfc05f073d31d698b8c749693389c5a4464399823e1231dc6430c753b6e2e98ef0934f19bc4d3485590aa42ea419c057106525b61a693dd0695055e49581fd02ae25b466c4ec59012060a756c3371f9d3a2e0e0881482ef05dc77a46358d26128431a4e318cc238c495745678ace3abc7b481829c9713442eb92189c571c9c6d9c7df1d4136be84a81db0cf22002415cdb31b56360c6d7882b1b3d19660ea896b0cb1249633689249bab142c92c87a4918b23dc4cc82c9131d22fe16382c1117d226694f92a5118a0bf444c43e187c60f842ab83729acb095497041958412185c3ef8275032933fe75a87431d59338e30b8a3f03c2136a221c5c501f244cc221496fa74a4f644f74965887e4a620b8c5ff02e1016602c83e691af0fdc1f583f911ad121e2248447090d23b641783e490bf082c85847b98b6e1fc22ffc12d008d0b5e31f8964856b37541bd8c3a82e345dc0b887b921764b6c15a85ff1eda0b5a3f4d1491d890b5e0e5840108b217ec1b693270012002c03f883d2212217c308926302950ad60b882b5023e1ee41128ce321750ad6112817121764b6c3dc8401269a072c78b9175107a23b48a684cf22120b5c10c82b48be71a4c97b41718f723ce40b886010a2205c63dc81710be6088c3f445f3844608944b787b902e23c5c2f9496f8f7205c47d681cb080202cc03f85fb00222f8c4b78287141e055469a496f895e159a0b8c171062e3ca40b8c223044a05c44b787b9100e283c67f801117c605541438d3499ff131420080b32212491a0b8c3251aca1ee467f81c31c5608940938d35002245d40b88be302aa283a715d0030f7133fe6b287b905ba33fc4b78225002245d45f18edb23b2283c4fd815b1432492a4b7c7b9043225ba6b2cd6504321ee429d930923320ad408f822519c7070c78b917519c50ad629d82dd066e0c3c7328e2b00e201b405780a71faa06b415a80d3029618443498f049c57462c7f64ce3a29220f46714d65843232e20f3ce4f03cd30fe1bc8c3e8f73088c3dc4c9da3c235923dcd1770f712f5e725837b18d91ee679491310f720d5c96d4a359d160dfc1c08c9c8f733ca4898835709763df43dc82d905a2117451a8225050e3fc251ac4bb218a0fa451a47b989762f5c8a18bd71e5244c41ab90bb23321ee411283ac97af3ca48988357097608941438e2a946b14bc112828717ae28d28a1c225257142b68569288a2633ca489892db18ee450422981c8a2834c7c044808d06dd44c6203911b84321bb286ac2ff1369431e69e838317f543168c98dea9c570d6443492f8886310c457f441d883a38aa698c6370c7e4c8a0abc15702b634c220ec7a5083a42c639382389a8339dc495835903fa350282ec95500d222b2819d14324e117ce34c85f320b140be9e280728f730b747c184648bcf179c3dc500392de087c37b4ff982ca4d9a7fbd1052212234c94c83e69fe701bc00a4fef8c6e18fc2db84929f6307544b58fb093f7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb2159d0371d5e0aca2dac2c9138115a633685688b6306944c245678c8218e499e8f6289633be411444af8a7a3d82193c0b91eea0a2e0248094822b049402341098d2604541938109051617dc2d888168213045425781091ded0ca62c68f490b0504267e483270d86045408484c50d2612bc77e832920622b3c3fc903b051220b413f82b1095315bc6c54327821212bc3728fc9064e045408484c50d2612bc77e8329224a060432a8833034620241f383690f950a2e08a828a86d70e9c69043279f920c9c20343678b7e2b92193c4af0212182a16bc0ad1f2504561938fc9095e042408a8bf70a7a101a08ac36b02123f242628693095e1b0c19387f90302068c0d281570a76202408a836705ae16d465743678bea0d9c21ac7b907cd0d9e01683d306ce395c99e8e50822b259408a436b82123f2426284af0a3e3aac43141099f9204242f6851f1d5613142578329044a060a145c4af1ded04566de836907cd0426258832909523f2426284af01da5004078843505163abc76285ed0a760dac0848fef005a045494e436b8046451c23241098a7614f419484af1f9213140c181a51d8a1a4c2b38465021224941b584071b7a15c43e445ed895e0a4c77b428b86523f2426284af280203c407684b1051601c40b0806f1f620054112906d0fba02542328109080d12c614583291f92131434984af08c617b42dd8f670962194c6de87d109d6011c1128566851712bc14581571ded17b62f68114818f031c7834ae58b76119221ac693095e10bc21a8c78959f3c44824817e955720bc400867926d60f9a29bc6910c6e14dc2b98c711ec528fe1ff8ed492fb09541fe861492cf18047ba48f582f2481244ac2c71b61211615081d520fd202e12a90030f591fde08780468f57094416283468ed303e4847474f8e9e32ea382c0f917d9197e2a183ed1089193e1648d5e8c2b06d401c868b0592181684d90c28bfb01e440583cb0d59175602380b6817700fc02380ba840f145c1034597807e011a2a9cbb115ca2b3a27cd37b0a12175430a44518b7e193a21dc3b71e8510961d983a71cc10c36337904285eb02e417a88a708a6229217ac0b9061a1a742c182f50fee2292186c0b90d2e3e5444d85830a9e228c03d854b0a8200342c283e91fa23b6c44e42f58172154444d83310cde150445784b70b0a43c445686830b8a0c343b482f50c12223444f923708490c3605c88ad0a9e228c2a0843a85eb22b42e28683096e1c143b48609113e3acc09e88ad241e0c3444e814f05ea03ec8ea4425817222b42e288a10d0e154444d83310a9e228c2a68541096e434422884250ed20adc0a7860923ce4862228c0b90a9e228c2a0858508770fa43a8873b239910962c283e9236e1c5c39d8cba883302e417d82b7067a4e44450439f80120116023803f00890c7e2fe857f0a210a962fb85968547109447a412b85460894095819f034a055c143828302fa17fc7b6896b066a0ccc5c8852503de07c4555412b82560a8e2bd8170832b002c02241578a7a05c2047c01d011d04ae7e5822505060a1c0b8857d0aea0a8c0ab82cf02560ffc18f84bb1fe2117c75a82d50a7a0652151c15705aa0b3c14381710aea117c25d83ff1fe20a0c10c823b09020d6420c894c82af0a1c0b8857505460b440ab82a50afa1b9c29e84c509760ffc22e8ff1063e0a0c0cad029090206541968010863f4d1c1cf42a584322902151c157050e05c429c86e705ba0a94151853d098a12ec1ff8ff1269a0a0c10c8ce3063e3b5c6b381ac863f004461782a78aa6140c2924157850e055c25d8ff082af0a1c37381710aea0adc25d82a705a238a43028283043215d411d83ff08ba0c7c0ab841992ba25f444a89670cbe25d218fc53d0a5e117483d89bd129a420c4ee42a78a7215d42be821904ea08ec37383ff05ba327473284f9176e3a9a102ceb519fe1eac22840a9815201c41918d9081530a9c14180a904ea081486b913e854f1b9c03680af014e0a0c054803f01720b747ea8f0704ea085c15391e114822bc451f80d10296106478a42a7842e100464e8a3f007e119425d843b16e20c7a054c03f030e0b747d68081015e085c8bc8fb3054e19d40544c9da332327218fcc17076e0c7a054c0a90fbd312e61d83831be52f7663683831cbd28de3368a36967f072c9694a298956195a0b2c1bd0306039c0b2497f8396020c20080ba8fd3125c53a897e8f9b14cc6bf822d1b310c7e1d3831e8893112473842ed8c5e2efc6fa41c39bda18b46f740e38b3e0bb433f407f97ba0eec625406b95aa01f201fc07f01da00fc0d2807f00d601c4711406b864601fa01fc07f01c601ac071812501c600fc0e1914300fd038e071807f00e202da071c0e300e201fa0b2c7e502c9038e071807f22ea3c32071c07f01c601fc0388f5e8c37068c932935883b307647ef45a78c26063211ec4e506e502a615181db20e2169a03fc45f01721fa403f84630f9901fe23180a90fd2070c03f80811e4a02ec30d811d24f6085c04080bb145208f203fc45f167e02e405487e900fe047405290b31b0e070c7cc927b0c3501fe59f806d01521fa40e1807f01752cfe05c80a90fd2117c85980b7023a186c6c381c3220d1f362888337066645ac2b78b768e1b38d46bc8de103ea354a054c463015117d62fa85ed27c21f3477885570c6e) (ReplayFast.packedGroup 6 0x3b32230c56908c217c457e83a9077234ec6a1897b0a3e18f4322916318e911862308c030706351a34fc45d0a2117c634f8d490be20eec65545f18d3e35242f883a71a7517c634f85f10b0a20ae8b88a368be3015c34f8d4908c22bf410b83b31a7e15fc41584eb079a29042878a1b0be20252415c4611056300a34fcd1d0d3e118460181ef03fa07e46818d4712ce34aa34fc56910ae11846018d1d012608646818d1d0172343c3d4869e90af11846018219148220ae1bd8d388f6b015c26980290f8632d2230c4611a8e41e41bc8d388cdb33a4022446188c218ae69f83b3076a35242b4c2251955118623085618a22129e2cb8463009111862cb935b0b2e06546ae857b1a9234742cb804910ca3c0424083a707760edc2308d3b1956350c9a584a700e514261e690f889af481c2848e89221100a602190e9003a007c65a402583aa25ac58b8025005232d2176c1a31d560f8214ecbe7075231f214dc3f91131097e77282ab237d09060d382b11db1077e7df8ef5259209020e1d0ff05da070a0ecc3b71bb504667df90ba8197046410b822504420a4c578828704fa077c14d829d05ca076412f80cb1bbe135c2b0425f83b2088410b828704fa077c172829d15e20a6c0238dab185215a463d41d98442085c143827d03be0b9414e8af10536011c1498119044a07642b0825f0ad2215c2928f69058a309c60982e1147515a6110822505262bc4143827d03be0a7468985691cfe10e491e425f85ca0a7414b8da11b96164431585ad1a261df497580bd04be370a315cdcb1b4216442d6877d017a097c6e192eb16a51586065896e83b3088410b828704fa077c172829d15e20a6c1498119044a07642e98e7f247a15841ab915b244a20822b0c62108722d520ecc6210442085c143827d03be0b9414e8af10536011c08c8d4d0a1607646ef85250f6a3da461b41d982320a1c13e81df0a16088410b8af10536011c149822500ca07642b0909106ad142e285937b19dd0d36891895485cb3b1c671865a853b01bc7d88dd685370d341a584cf03363d520efc2211e5209f41438af1008e0a4c08c8217044a0884336882b03be032c1ab818b1d6a1bb45728ddf12de135c14d829d18d90a6e0c5829b05ca319c72d81f90a664672172c62b18d60a760fc80391d610a6e06d849525d637e448b818b25422494758919d11fe095434284b90a8601e44cf89ad12920cbc14d829d0c123bcc17288f8924b07e415f8abe89af249426b92a6905708941498221042e0464578828704fa19b44158d13087240ba415c82b123e36ac6dd8d831b7221346cf482b808e019441581211ea60bcc005887119a61e147cb856090572d5426b92eb105610e45124b55808e31cc66d8bbf18f637225a9c04709a60e342928f6918e519b61438af105260464112822102f23ec40788ef703be19b451289248cdb247c6dc83b71b690d361a6896d04fa19b490c4af190d603b40914561985636ac6e38dcb03fe178c4f689c5115a15843468feb227a266437689d095cb0484044878a82330a1c572886b023202547e7812295cb2b9414380471f620252572c047050e085c1128073162e014404a8f4d1f9a4bc451bc69d0b05261608c886b90d6261451b84d706720ccc112835716a60e9c5a14a37930a06ac0cf84bb017526160cf8671098e2b94056897f0cee069451b803f25de123c788828d0526194c4c28225071a0cd4199852495cb01941468293042e073c4358339066608941ab8b3d16aa2ce458d884d16a528de0bc886b044a0ce4199807106ae2d341db8b52930b0a1c08a8a9290d719f4338847512d6075419b8333022a21ac04a496580ae43d2492ce3b1c3e38643158e1c8a6f14dc6984923810202ea490c69d1f39218e0dd83111ede1f0a40fd14121311f3e3e782c5059628e23e7c923058e2482294c49d255110ce1338e4a86c3326466a426f8a52465c3e783d901c63d520efc357050e09f440d8cef03be1e1422e81c883bf011c0e4835720fe0a1c0758453103e4984912810c81970d5c08483610196086410b907f1b4d032e1b0828705260d5c146827d10c6077c91e9367008e49bc13780cb0cae03cc19c8237097e3b0a1b0c28705260d5c146827d10c6077c91e9367008e49bc137836101970d5c14982190faa1bb40658cb909da4652137c60d04de28dc32882191d49077e13e828d01d6207c7c087e7043208340ef8657130e136c2198a3690c71f7c21f92e924551e2e827878a8ff343240fd81f918d11fd634582c7049e44a23eec53d0ff51eae2cb8f0a840300f40db868d0a0208043d542138d1e16ec29e87f5042620142c147c98af23b8c8b185cd0a1d048e01f8123023640b23d6c171045110be2178f5a8dcb1444361cf75012918e601080448833082c1378e3682cb18e40b282251985059620c82190d86088c6d4829502ca3304023803f06ae4d6c06541659b521b0c6fb82231bf60cf414a821900ca2d94626809303f21b9401f8a7322ea462c1788165129214940ad853b016a38347aa93f30b9a1e12372c8a127924e3c8818b6e883308643618df70172088c4078da91bf61b94626809303f21062372c195008e4d6c8588b8b09011b0e31c91730c720894661812b076a3822320c477169518e670883b3076e382425d8e0c8c17017c02045f58bb208f22f6c2551f6a)) (q (ReplayFast.packedGroup 6 0x45c402b93b702a63194714826102ca01ca130cc6d0b222a740e9814d02ea05a477786b90e7e1d8c87184dd087a0d7c7898c5e82cb02e428880a882a717fc0268283017e0edc6338a9d10e1013605f836b00c203042ff80b104ea0a2415b816502a62ad46238c250a2e01341d38c8507660eec6458bf101be1ae437480bd0ede21c41be404d82a601341d38c84809b05545f8814d188e0134103c47710ad013661282e115662adc060837d1926098437e8745009a438a0a9c5910c5a0edc7c6884d00fe28c42d6814d02a6307c5478bd90efa02f439f9135074e0b7c17183b31832306c02b80730172029c0578207183a1054871875d0ebd081e02b8b71160e1cb489c840a82cb02fc1b580610bfe02c41418289050e0594623862d1f1a085c4954165817e17fc1448165042e0eec5f84165817e01842c8862d02ca1df42d64165817e17fc1b5873f042e0eec1d38be5169619042338edf17d102fe03085ff01620dac1418289193e31ac0b28c23017e3e34777862f0d72325c39f821720fa2d2c32084671dbe32420b2c289016217fc64f836b00c22abc1418c6b050e0b840ab913517de1bf405e86bf0efa3bbc870814d0bc2208c641805700e602e42888c9b01520dfc64440bf82aa085c5f7404d8182098437c86eb0dfa1afc10380dd01be02fc02681af0db501fe0aa8f8c80c317fc13a8061152e0a240588283187a226440a836b00fe0ecc35083a71886224462080b900da45c428893b71e3101861c082750506205444c82d902ca4cfc30085110a1e3dd42af84dd09ce0dec6ac83a7002e07bc6fe86e300c2362216cc8150bfe0a0c13a933f1bf1059601c803b102a09d414482830162226420e831f02ca18b420d82d909d6139e1bd8da2883b0dec99f8dfe883709d41448165113218b401c803b050602c440a882905120a0c058831f05b213a427684e709a2133c13a82871216277416a9337138e09244cd841d20fe3d046ae8209268a12ec20d861e85b3143c4c382d91215226640a82750bfe02c499f8e0291232a5c0b2862d074e310402b8073029a21c47708c4490e310ac2f8481590e212ec40a487184ea02c42ff887107061a82438ce0b076e383a40ac2750bfe205242bcf1100ae25fc0394815a262381c1c1913118852036215880d001e4dca409c2e1009e081a3f6ce591d3618b474c45b181862cc2289c24f1ac9118650589c7048a23420d4c24f03510efe0d98abc85a307246ae8480854f04e424293a31d55055e0aa82a6825703042c88aee816302c48b9812a816308942ea821905a20dac141827505120a1c0588157029a3f2c6218c8b18c6306c153c2e11dde3c7489a4157850e0a2413a828305a2089410c80b102e20dac0ab86750aa20bcc2ff85d5188630c46318be718360b840aa889112b209144a34157850e0a2413a828305a2089410c80b102ae05c41b583bf053611843df82f30bfe321c1538c6288c30efc2878f750bfe034c606823b188630c46318be7183608b4170900e85370a0c79440b182e2175405885131e5205c41df815708c21a742ff85890a1e034c14d8c80816305c47d290311e9a02c4289c5730b620e162ff8c76816302c42ea83bf070a3cf434e8834870b02c47d282dd0376205434e93eb271217fc01742d1850609d4144828700620e14112821902e2055c6c8812b0a260b422d8c7ed0a9e41ca289c5b10a9e144a2d8c51320e61fb2289c3bf08c31a749f542d190263e947a680311b2204ac05885b11f4a3dac745869d005e2ef416881e10a1e31da1c2c283043200c413a817102ae02e409584610c024cfc2878c81070a034e069887088c302e4018828304ea1efc96882f3070b3ca4292803b11310dae14385ff06d60e142308d44870b45cc11285ff08c20a1c095838519520ed469e4385a18e0e1442b446186d60a1c23085ff18024cfc1bd8d3688c30a1c99f85ff02e215ec23083811a650dae1dd836a88c32fe45fd436b850e0dac23083b319491186143836b076e12ec653436b8a260a241438461157e09d410b836b109a0e9c6834a3b9e22015c03985358106072c05d4513842e14d42898289050e118455f884d0766342229ac28705122afc10b8513097611844268afc8a270a1c13a85131a460a1c13a933f0bfe347c1bd8bf48a2709d410b8abf05120a1c230851314763442289c275042e0a241438461157e158c28985ff07062fd2289c62d0b2221342d685350efa144c39f8ef908ce1054685847715fb0edc6864abf850e0a0c55f45358a6a16b255fc3b71a5e12ec1d98d2c8f471bc438087a28e9f1d3c8e84a3f85a20f0a51dc84d1a0903ce02d882f0735031e06380f281930e9c0644a31818216448934823818216444114a1b851209d4746884d1c0903261d98e81076e12ec74340c78192031c88e443b876610ea035c1ab00d5050634e8a3e81a7050485b405d81a601720f1c1e909a236cc0f149fb82da21ac51843dd8cf20f7233dc7f11c79113e33d844e923b125448e4967867627ea41fc1490c3a4a5a1f6c3ed107d20d62c4812b0b050c4625183111069249629e8917864a1a6a1cbc39d1e720e5a47cc1af036206cc43e455d807e011c931451b8a3615722eac03f0ba9215e1bf8bfe8c570d5c0b8834a8be32c1c23b84d52766109c8ac80d088c318ac2308d49076e12ec6a145698f96) (ReplayFast.packedGroup 6 0x85c85882211ada0d2c19e83570ff611843188d7d02d201ca095c1f103f6037c83c801706f2356a075c5ff01bf03ac09581fb01bd04ae09580eb182207b406f412b81d607e406f40eb81d6037c0ff81f31aa903ae6028c3703ea037e00b89fc81bb10ec74183a51d21034e00b829480031ba437080008183019c99f84eb09de46ac7df8fd71eea3ad48cc857f08963d341378eca817f02541ab40bd8a3e25fc03e90f9236902c628187f4815306d47d1908e814b294c2998a4e8133238429988dc81270824572407f851a005c3f280eb033a029c052807f16ba01f42678b4880ff02e4040819d0696412a033c07f00ce13ec7b6807f09f6019c83c911080cf005c033809300fe13ec33e867106720ccc112858306ad019e0498065039e01fc27d80b9044201c41128597172225ac0f88335066e0ce419989672616267c2b180668127005c0498597002e024c03f896b03e213ec19a867d0ce2067c0d2833906660d5c83c85830a7a088c1bc8481170642ac292409392d6075419c8333012a3c5c1ab407f866a0ce405e807f16a2024c56e83a9175a43dc5968017219d024e03f8b51017a25ac19a83390666019410b81cf165a2d8411682e113ee0cf400b8b7680ff02f403f896b066a0cdc1998093013201944358217039e2c6c59c801705c22cec14c8a21052a267416385f7144502660498ac107720ed4595409380fe0cd419c80b10126407c2a94093802e0264058809300fe067c19c80a90c55026605881cf013102c605e807f12d60cd419c833300ca085c0e78017017e02c4116911516b20b844c689f7049e22c205fc017044a19dc19a867106720ccc05c859700e22a4c29286510b7e412a05ec07f12d60cdc19c8b3d017a019410b81cf16422d6c00b822d16ce07b414c898a817b01fc56483b9076a2e3c25d8b888133024c00b8ac501322b1a058c017163a026458f40a980ca024c4b581d50cfa06ac04a857b20f221945d283e516d101fe03f8221012602a404c822304f22b141dd8b628153005c1118246813325ac19b8339066607b414c899f12e6227203fc07f01320884560409980ca0ed48758b470af60ee41d48b4d168619344bd40938b2e3c5a03fc07f00ca088c9f4407f84422b72033c96b15a22d8a030c0b9051501362768cea80971f5c2a88e4b209900663469046802f005c003c00706d6013403080b105060a248bb80b9003228c401c803d0095006600b836b00c2013400c91770172030414180670dfa1afc77780dd060600e401e8f291141019e00c80070c521894058801700fe0dac030804d22ee157c1bd84fb0b2203040e982b7218244d4170830105fe037c35d86bd0d7e1bd43c090e10bc23dd428784dd09d613346c98ba11ae2085c04c80931ba633942a3806704b50266197918080ff0dac030804d000e0064316801701620a0c1448a31007200f430085110172012e4528a29115d005e0268383002d00d605c803f120d005e00c8007002e01fc03085ff01620a0c1448287109a032410b8b2d08160b7c8f1401780fe001c02680610bfe02c41b58289050e005c0258035226a1bf405e86bf0efa3bbc1c190e1029a0e045e785e100e602a4749403580fe018400c804d01620b8410b83831b35005e003836b0032013403080c101620dec0498017006a02f48609135052e0b8410b8d931d6a352a01ac6b9006a0372049c0c103a61a8c35386b90efa1bec095407f80c2001c00c836b009a17fc058807f0126055c60b8383270623cc5898d9a81270e0c67e407f8032001c316804d00c217fc1b58283050e01fc31683b71f1a35d41c084bb23b9013e222880c800f001c02685ff01620a24027933f1cf9013e1c18e9c800f001c2ff828918964cfc15a4007809e18048a5804f0c024cfc0038019009a17fc0588283051214447ba93a10fae024c0f7837b1ae5024e04984bb0cae429c72640938d3a161a027c04d07060a242ff8a35076e12ec74d403385ea22aa003c04d05120264049800719ea0edc25d8cfa800f006402680610bfe0a0c13a8289042e001c99f8601007200ec7ba85110a1e1ea4069803305c223ec4c682d5049226b2019c37b1b29001e02680990512013c74a8289042e36745e9801906d6013403080c103a617fc0588283050e00cc3ff82df000e286a027c3830099001e409804f000d006600c8283051217fc5ee8289050600642ff933f17ad006600c83bb003202c4141806507720d841f491ac80330a0c05880190bfe3dfc14180b1003201341bd933f1c910066141836b00c216440a9804d017e4cfc0a682e30c0203040e982e91eea144426e80190172085c039804b00ae145436e42e9972a054a171c37b19a1054e2ff8283076e4b4425d8d4e817f02fc101851702a50b7e13082d910ba02a216cc057079a01cc7ae839884c30f34784415380c216441b5804d03a602c4141827505120edc77786b90d7e0e0c1c087630f02137487085e10a1e396425d8d96817f01842c8836b009a0a0c15b8f9b06f60cbc1d380bf0d2a2c8c5c38b13170902fe2c881d31f1a3bbc7cd86270c461ae435e86bf070614c405e84cd0f0244d42e490e115da17a427187870e021c1c174404d8bfe0a0c05f804d02a60eec10b8be082a702fc141804d0bfe305428b828906d601841db8c6701622a7414383b307760e9c6318be118c2))) (q (q (ReplayFast.packedGroup 6 0x19c6c244df80ce3bc226ec0671c6113660338bbc890f019c24344cd80ce40b20f3c06703cd11e6033847888fb019c7fc442180ce108223dc067217111de033897088e3019c65a444b80ce11f221ec067199d0f7603383dc8693019c1a4443b80ce4162214c0671e3510760338e4e8837019c5bd40ab80ce02aa0b9c06702e510560338ad48817019c5db43ed80ce3d5a1f2c0670bb10f2e03388da878f019c63743c180ce18ea1ccc06719190dfe0338c5086fb019c735437780ce31c21b5c06715490d7e0338cf886ab019c41e434b80ce139219cc06708e10cde03384d8866b019c59a433380ce4b12197c06726790c7e03393268603019c67042f380ce3e4a174c06722c50b96033859e81a3019c06842e380ce3bea170c0670cfd06b603381ac85bf019c73c42d786463d7216ac0670d2218448b1429980ce058481f816d10790a2e09e885284eb29c453c8a4f0f6e260212dd3a10b81091e2a18fa907961cdc3b8874d0cba15b211fc1b52011087625d8dec83f706dc82240cf8ffe10a4008407f802e42cc0328221044a085c03680710b2e0a2c14c81fb043a01fc067801712fe08fc5208cb91e9e091a11fc4bb18ed033e00b8065017221bc89c84ef05be3884123407f80ce07ec1458225044200fc05c80171ad613bc067807f0872072c47a421da15e409c3098e2c83f70a64145859700e201b410b82250442019400b90b3007e02e47b38275123e087430b90af05be283c24e81fb04b60cf411f919d0f9a263a11fc1f903da303a0fdc0b9141e127401f8911215e165c75a8f490b1a07942678ef91cce08fc88c833d05aa07e40fd8c9485ab46744c788ff07da270211fc01704fa0a4c66982f2843b165c032803f0172005c16a829305ae08747d984ef1041087648f8a0f1e92087424e87ed1cee08fc72d42d7a2f2091a16ac03f05aa0b8c06942d5802e09fc79d8a2484eb005c2e987c51aae16844008e7f03b609f44888a0f04ea0b5c24e845d14f109d688c852509be07e413a8533192d0a66145806d002e02e414c85d3100239fc13f84ef0d32180a14cc299051608941108017216600fc48f82d505c2070c171c5bd14490b862cb84bb25b50b5601f801721660884112828b0532247c16a85f703850b5605c850d09d6165c25d8dce85330a2c03682251c5a3d9c9db829e8517005c85982d5042e005c036803f21661e143e291fd05be0a2c10b801700da00fc85987850f8a47f416f80b91a9a01c416b829885bf1f7c7d942d7941e127413a42d58b2e00fc3c280b912fe144449c4299802e01b401f90b30f0a1f148fe80b91a9a01c410b822100ca0b5473f82e50cf23ecc14c42d59a9a1e1413182651c560a664888a0f04ea06bc29986851fb21f3c2f5428b80da005c859828b095602e4825428b844a088400b8d1320764372141c4f50fc509d65ce908c84b702e401f8911035e011c604919d216a14cc34291af1381091e05c8a0f007e247c24e8911035e011c10e8c09233a42242f5421d923e0c0448a8524819f011c1108735042e0894084868f1ad638b47b385bb104e025433986750c1e1f2c3098495052a3be411d84eb043a01b440084bb019e2d740fc8f02843b0d5c14f40cf80ce19d49cf82ef233a0fdc88e80cf1cce3c1c1848b5d067a35ea107c0671d95031e03380c683ff16dc26d41f580ce06ec60341f3801e217a0f8c30b0f1507be00b86e483a7154433641cf838e1c8a0cfc2191ecd055e00b8a7282a703e410e412b80ce45c41e680df0a4e31bc22584c30f79037e1e6820e80b3016409580df008e41fc01f81952162086410b8ec906a903ae0ca827080b3037c023812500b2055c13c819e80bb019c01f81291f25016602c80df008e00fc8d4815280b3037c02380eb219a055c02e8059024a067c131845f08c6361a0d5c067007e04a408e8f93027a40b202cc06701be011c01f91a902ae017402c822510ca065420387c3105e071c0d68185029618d47fb418589764ae202cc06701be011c01f91a901d643340ab805d025621940ca84070f8620bc0e38185021201641148cb50386117c50b8a5314f21ec44704059a1ee01620c2c073045243dc1aa415781be011c0ab8185034b118c22f85c0830b037c02380eb04fe3dc4910805d0b7e16ec6c3415781be011c075827f1ee2488402e85b30b72361a02ec0df008e00fc02e8225235203ac8688fd302563e2c42a80df008e122436f405d81be011c24480eb025601747b88115033e0a3c0ab9079030a3e2c61683c70b661ff20c2c56f086e06141ac83c082af011c01f8156833f04ac06f8047007e26940abd1a910a9017603380df008a007402380eb18a2055c86887a700ba1db20abc06701be011c01f819523522194075812b043235a40a985750afa4e7c41f92af2289054e6e8812b81be011c096806702a6037c0959079008e00fc4328195008a1f0c00e819f02ae086466090b1140e14e40d28ccd1f8a0ea41dc812918a238bc71c847b1acd069603380df008a0074023812b033e055c0a981ed19620ea41dc8d771afa33cc628419f82a604ac0cf81ed077632c20cfc52f02a604ac93c41579c7e07b46c0415380ce037c02382250256054c0f68e3f007e011400e83a71c5e1ed41db8e3882a7019c06f8047007e089409590791ac235bc6c0837710ca0654386812905ae) (ReplayFast.packedGroup 6 0x9ea097c12f08be023c07e80ed08c606ec191817d22d629ec2e5412f811e2daa055c0170c31023e0dd80ab12421a742c480ed0a9a023c00b812e82d74b1c8f484228157023c244869d22ba03f4076846308be04240dd803f26964e846e784811dda02ac7ba821f0f49023e0768463037600fc047915d20d60424432821b26964e841ce913f01571454851861e811f04b408e848920d6125434e915d01fa00fc49087bf0b124ccc1fa8865206a023c02c90a1015637447e28c21067a0c22097d149012903f60dd845b025e03f408484a3097a047c0b5808708be0d541a4847901da00541348d4082d706ec22d812f01fa12f408484a306aa0d240768863214104be07e845b0946042425e8463027a0d24011812f10b2138a097c0ed034206ec07e84bd08b60424251813d0692008c09784bb1f7e047c0bb861b02d205ac0d18a6b0f59047e0fd836d063e04f479940fd88b606ec08f80fd03460f540fd40fd88b6047c06f84c301da117c08481bb02e206b41e3835501fa0f4c214848d0f260d220b8c11f0986116c084813d027e05c41b68f33063d05c607681a10376047c261845b021204f409f8349004604bc22f80df08c60ffc17284d5157205c40dd80ed012e09cc14d42e5823e130c22d8109027a04fc1a4836907a60ffc0d0845f01be118c26d853f07960b9404b829b81da05cc069411f823e03b422d81bb05f2008c5819057099e0bb4533411f81da06ec08f830123ea0a6a180c11f0376131c33780ed08c6117c084830106aa009c0b3836f07c63aac26a8ab906090dbe22f8301004e116c0dd835502ce047c076846302120db42688fc3060b09cc069430188b60dbc1b984cf05da117c22d836f023e06ec8359077007e06b404683db04f50be60dd84c70cd603b422d845f025e2ca451380ff232e45448a984cf09a20f84224848f1df10a6e3cc84dd028509ee94d83bc83d70c0479981ea848f06e4958421b82d20bca100c3231edd07ee1aa836e83e30c8c06940d1a096072411580d083a301d40cb92270901065e0cb890f03a207c450082c5132507c623481d083d303e412341d1832e243c0af88b500ea07a4500803907f2116450887690d8e1acc3ba8b0112ba042450b9031142607444c941e982be22d40cb890f036a01d40f4833f0e261b140f841e983d21c4c362815f116a065c487807503e31da422c8a1083d30bec19d815f116a065c48781b500ea323c1a38a130d0e285c10086130a7a34020cbc46300e902c68cc805880eb1b9c50a815f116a01d450683f30162243c0fd8a00816348840af88b5142a116c50885c51402264c0dc80b080eb28540cb8a130a9e0ffc0f481f1267201d442d8a1680eb0804500868b056e057c45a830312ba0fe424089930c2a00ec48790c3023e01d48504201940227e48d082ff0212285a0f8c1e903e20a6c50041f183d20adc50a815f116a0cec0dc868b24e21c4c3c483f903e2243c0fdc4810c2907c615b845b142217142f48503132507a650a819714260ffc1a98a0102be22d41fc8481112a264a0cbc15f116a065c50089930076094c2af8511142a13f41a985ff186d065e0af88b507fa285440582c71325061e27d805882bf03440c3833b0172412c182803f121e284c0af8a1509fe0fdc327415f81a2061c19d80b920960c1401f890f058a284c64787130d8a06dc01e8201022e07ec0ea80f5147e27d2068c0d1028f1f4c01f804704f503460c383050676034401f80470102072c93182fb065a1e2c7f1820905f209ac71540d1807e011c78583e90102498c05c81471d4203442a0898111e209440cb41479e163eb44bf82191d92086c1c640d1817200fc19d8081008e498c0e58f0b03e23eb403680651d4232e411c86750ab215548b880d103d212540af87c503b6051c0d6415f83660cec01f80b9144a2b84098815f0d9e1c44939876114f107a601f80471e1602049318fad018e02e4248848b03b62a2c0f488510442034a0f4ca250a220b7408640d181023a842ac8239007e011c65c8fad00da072c931841d03d21f6c6ab80d10fd507c6023820903e20c2c41f826314ea12cc5128e7722ee3862182c187007e02e44c989d91202020434681b7008e498c4a6830512fe3eb44e4806508762774299849d1fba3f644eb80a3135d10ee01f80470102498c1828f0b12fe0c943e982191d920e3625d838c860b253419d907b05fa179c4d742cd8a860fc47f0419f8d0a42f20c3c1870afe4e3450087ab0802061c2bf938d140202042ae8975148a116452582cd06ba450434c80b90976067c52980a5093a10ec73a419f833e1f4a166c03f124e03e404085c30ce619e48c68fe51d421d2c519820304321c2480b8e2d14a5061e01f89270b1a061c4c982cb0172284c27f8689007e011c7918a1706a63ca44bf82cd060a28344fa89f90972150c805458d8bc202e452784fd007e249c4de803d017214442ce8597002e31622bfca51030e28522bac4c5078d15a60d1905b148644ea033c0670be1059603381648acf019c65b426f80ce09ba020c0670081154e03385688a6f019c29b402980ce00a226bc06709ad048e03381228a8f019c305453180ce159a28bc0670be9145603387c889eb019c63f42a580ce0a9211ec0670479139e0339204840b019c102444980ce1122272c0671ca1038e03380e289c7)) (q (ReplayFast.packedGroup 6 0x13241b1837906f61c7c3978391020a2a241408a98820b013c08a810515f22bcc062802902e105a63a086a503920dec00d837902d22ab48b28a8c82d30de43a086a50392006c0b4878d22ca1e6a0b4c3790e821a940e4804f015a05a49ad8b1082d307240278639018a2c541d383b7161600a40bb40c582fe006a027c0c50976013a047c2bb05b5013e02783b902d2031402781ab039e2e6c1bc8bc7011e0eec5e541cf818a130c0b4801b079a008c8a690570bf60df4197845314c218442e041ab80360a2455481ab07062f1a0d5c01b030b17dc3724177803607248b28b0e82d305a40bb417f8bee15ec288417d86f22f420bbc04f07520ee45d541758c7e15f429f416989760316027801b07761d240bb864707521ce44bd851f017203143cd838306f21e74395813b2446008c9db84bd0a2d031632384370af215cc2fb83ca8187128c09f81c102fd0306149801a815f164c0628416809f006c02782931575013e0278adb076e2b8c057801b085a2b5c9af87470d82030c0278adb0446442c56540af8eae006c0278adb030a2b7c15285f70a6e0edc571404f89761d5a00dc175003600c40578169009e0e0c1bd817d039e2f2c5e383a701824cfc0d58baa839f006c01880af02d2013c1db83a517a2005c5d980c103570254889417d809e2e6c1db8ba082e307b457b405d803e00744fd401b82fa02bc0ba805d1552006c0658af68037013c0ba8bcb015e05a400d84b501b60e9c5d5805709a643d40a68b9b06f22f1c31c8b0f03921c9439086c10d523bbc76f8b5f1782085c1108017008e06ac1518b971e7501760be804f03f60edc558804f00360edc057817117a218e458a80db02ea12d42ff81cf1742072439086a91dbe2f141d28bb3008e01740d5822109a62e5c79d82a6839f02bc01184a511c505c600d83b702d2013c1bc8ba10046010c0968b7d222e2f140b881ce83f702bc0be804f019607b61db8afa839f0e945d9417d82ea05f2057c17502d202bc0e741eb88a62782057c17d015e029c1bd81eb074e0edc5d5812b173507ae0b4804f17962e841d2812b1765073e0ba8169009e05f405681ce82fb05f40278ae3076e2b6a0e7caa9076e2ac20bcc1790872048c063417b96da2e1c19e8b44805302b4014801509a505d625d816983d605f43ab804f0e92006c0b4817503da1cca0bac175074e081c39c4175829a05e40bd81050d2a18b47c6878308564ef40fd416982fa1d5c0f5801b009e1d240e7810503da1ccc0fa814d02ea05a40bd82e30d2a18b47c6878301ae20640fdc3a70e7107d61d387390b2e134a0f6d3630e7e1df477382210d29073e0be81cf0ead07ae0278749076e1e520e7c597019505f60be804f07761d220bec3bb02f9072625c84b7238106ee174850e82fb013c25d83b91795017e5d78519165d013e112801b002e017c3ab83a90e7205f43cd804f0e664d8c2c787470e7e1b043be82230d2a2dfc2d581050bc200ba027c2250baa147c0bb9167009e04ec395837b0f3905f602f82250eae006c1d48739002e1d9c1bc872b02ee445c027873280bf12ec02f801b07520ee40dd8017178e2dd45d585e30a3e0de45cd83cd02fa45547c2853e82fb12e425b817d14d906ee02f822309760ea41dc857b175625ec047843f0aa62aa4275837b1735017e02f81bb0af6005c1a98511097212dc22e8459149629bc52f8255080223620ddc22515be06161bc8acd070641e4543417d88a629920b3c37907062e6c0b38aa882ef1d5c1dc879482e3111406f412f8fca157202fc22515861e7c1dc84bb169d006e0978bd515ce0ea45da812f17aa1cc41dc8bcd00362e8c9f783cd00124ec4260837c8037006c1bd8ab680b74fbc1e6805b00be15d200dc01b00461cc40978bd502e22ed428f93ef079a409402d857480372e8c00b8b810c722d5c0978bd5097212dc58c81ed0036086459b4171825e2f541d48ae682d702542394167a1ea04ee02d8546825f0edc5e684bb0e6103fe9a593a10b82466c29840fd807e011c403408f8af6165c28f897b080e0f441e786930a8e13d4957861105d100be08a86e4802b0424076808f007e06ec22f845b098604bc0b5801507fe00bc07e82cf27922ff403784bb08c60534288805d032a01140e4916b02ce008455586611df22ae468d8df303863b846f440fd830a023a017c08f09764ae490d808f002a0ffc22f845b098604bc07e846301fe1d0c017812d1b0d00be19180ed00de03f400a846308b6023c261812f01fe1d0c3e184bb0376060466f880907ce00bc2ab81e481ff3be42678ef91c8a11ea00ac03f02e2023c20380150aa206ec22f846301da12ec261812f1d423b4c07f9095020207d207fc4070aa21b9c56780ff1eea3e5207fc4070af615bc41a821f06290056076808f09763fc407f813b027200fc00a8177004204b4047840702fa0b4c6b4417d807e05dc096808f080e40c425d812f01da06ec567822508be023c25d8463095105de07f813b02720054047813d034205c409780ed098603f4084802f039e136207fc171011e12ec09780ed037600fc20384c302120dfc19a8b0d035a025407f879303d505c6076808f09760c8c66f416b866610841eb84070aa205aa097c0ed05ad02ae11c8356811f02ac096803f025e06ec9e4845f011e03f40ca821b05e6085c9ad90b114f6) (ReplayFast.packedGroup 6 0xef4433821b080502b62fb80ad0a21035620985ff1b62165c9ad8045008e33040a78b97003a15bc9d08e1b06fe10ac22b80d507790726278851a820b18dc08241ab8ad63b44580419b8c8a18f40cd81bb09763f1431e864506963f6c8b7853b16060f948cb8b05150a0894664419b85d64c5c31e820e82ff076c20c416783461c9c1d1816682df011c01f8219032a42c20b1c16302de06b20becdbf074e37220bdc59718b105e6768823e82ef083c0dd41758d161a1c53e417387f20fdc4734171841e143a0aec69d02b9040e92f81031e1d05b61139174829f129c0a78169802e02520a7c4630a1a13ac9129139029e489c0b4835720fe07cc11d8219042e3e820b4c0170baa2a0c03f82251b99053e023850d09d6373a091c14f117e048a09bc13712620fbc443416784da034a074c1a301d105864858533120d048e45688cf05722302090c5630191044609081111a4904860908ca30772349a090c2251a4e0edc6944111876a328c1d982251a51041631f82e081c3075c11a8665054102163008734805b13dc016835e80970adc02580851f160adc02580850d2e14e470b85cd044a04244088c2d064616cc25d8eb72811021602382b7012a021406c804701c2089415b84332332012c08483230ffa0a0c0f0927f18ee15f47b58d5081c3012c2c28105022220ac0704111820a038402590f1020a0adc06c8085086601bc141852c820b0adc06c80850866012c10c80c18d3a205a042c2b701b2042419181db0aa2106480688091d42040c0738265009f030466e404b856e012c193404da7ee242c16489c68097048402382b7012a13b40848085009601340ed81050416013a082c69726ae174c2768ea104820aac0828a48809b174c088804c8097021415b8047012a1f5c133804a8243011c15b80950212066c042937520c204462e9869709da4d5c15583d91492038c082c00501c30c8c11440858d2e021415b8047012a13b40f2904d1d460834191843d09b5021602382b7012a3dd402382b7012a13b434b80f101ce1f6407081e5209a4d042c58ea3010a11f47d8820d0b9a3aec1ec82190836025a070c047056e02542e980e7201a09f402640d9856e4f243c240c581f206d401c80c4818f201410740c587e617f2030c39909cd017627f85e104a6157c288803b00ab011c61b401f824a007400f847c80a7180404a404386f63452014c0b92449008e0048d62800b02e400b82251f1615dc109800d101e1174002820f0bee131425d8463071e0f64030804700462c5c88e87e703cd008e1919401042e3e0424081c313ba24ec52982c5259d006e1128f8a8017076c6ab400581721a5c0058005004600a40b6816106d619d402180951f7e4d34226801a8087089434b86010b0500a600581790d2e02e401180e1000a089458b812300e6031c977805500a611547b3848d1f7e0d2404a830b04ee0482011c5cf018a00a458b400b88ba089405c8023001e002c88e8043229a1a5c00580c505c2202400681090b06465c30090e707b2025406c80e31481008e01186970172453406282e100ba04142838f4b0c0243948cb8095040a09bc52041058d2e008c8a684748047089405c802b004e008c0168b1708e205cc04a86970bf2195c22c84c507fe3d7408f40e1882a0982062c6730ba208f2060c43101a500164c2800521d102b62fb80ad0bfe117c19340ad8bfe02e42fb8ff5064e21940ca825b0a9a13a416a81291dd600540a582f280eb3dec127859a8003000481e40678002436a02fc0010db101460008764809f08dc1af401b87aa06b2001c42d221d0006000800314fe006a001c01b0002000c39585f7018a2e8414783b7173610dc07f400180020e0c0008051009e006c1478003173e1e6c5c98b7901822be408884bb178e05641db80e117a21ae4284821f0e3a017a000c003009e00045cf879b00ce2ab2000c04f0006000403a8aa10f3a2a349da8aa3074e089455840758002041431c8003009e2c243c68b1512ca0e9c5854001809e08940278075042e000203ac003009e1e7c5a0806715290006001804f00021d645928b33152225941d38b268003000c027800117422ac43a48067815a01760208042800308b40ea805909c20144027801b051e00042b183a70de61dac12c82570a0a02440bd85e1076e015c7748075086e059c3ca40518512006a021c0ad2056005403940298056002c0b0816d0895001602e80428007006c0028003085a00a40b4837b00a2019c1d38aa280a3013c00d80ad008201440394169809e05a4112817c82d300a41bc80c88053000c002802900ce14bc0b4837906f62ab20b4c04f003610b42fb82a502d202e41e0937b0d363be20b4c01b085a0a942cc804f00a20c9488e869b084d019e002837906f62ab40628ab08053013c002801b000610b405684d300a200a40be804f003610b405684d3054e45c4877851f21f2120c0ba83d1066e0b841bf844e8053013c002801b000610b405684d300a20e241bc83b700cd000e0028003009e0de41bd8bc3154e03145e283a7175200a41db8bc0820b0894027405182120a92020c05100a60102033c04f175e019c5e3400580061ccc1bd879d06f200143cd40af8c720162002c01b085a013c2fb8aff0a6e1d2408481f48007006c25c84b5096e05a49af80af0822103c00280030996)))) (q (q (q (ReplayFast.packedGroup 6 0xd02091ca031fd9044e24382de81ff019448e409b84c60ab2024c0472442011c231809b009203fc83c8049008e00fc0ca812d0446086431c90b106ae15ec29e80591c26117c00a907a81ff011c096822519660ee425d8db48137012425d8047007e065410c8639216221940248223044a04b409292b9013615ec6b487f308be0b441ac409b8c72049401f851106ae016422f80fe8093026c023803f10ca06540948125025a012411182190c720a548d482f32162044c1ab85391c420bbc28a8f8500b239bc61081230102178c19e83f922d9044e023803f02520bcc8d48865044604940968049052a18e411280d5022614e471082ef0a2a3742089c047024a00fc231801508be14448b58d8d1a3632fc0aa8dc68137011c01f81950252049409680490446086431c829523520bcc858803f080a0d5c7e285390a2a2e5c1774049808e026c02480ad0bfe18e401f845f08c6116c7e18b0306a6050c0898dd082871a747ce84811ba10126323863f0be61aac024411382de0d5a04dc1130672011c31c845f01360692089c0470c72117c04d84de81ff0d644a6409b8b76165c084886500e63f2c024811d025206542db8649092614ec29e81c50c6e18fc32387d50136101c83f8d8681370d2c526914707ca4f4c1ee814281272c0c7df809481031b9c04989ed138a026c1258999261e08dc0a38080813703fc089809b13b503fe089810912aa1a4c07f89c505fa26dc309815d0ca616fc4ed415d84b2044e04989ed138a27c404080151212044c11d40ff81fe276a09ed013260d03fe17d80ff0137271404989ed021225547dc87170d6a117c484809b02ba04f459f415d915a3cfc580413d938a024c4f6810912aa3ee438b873b0da6117c95a809b0802114c4e889e30a863ea41ae82cd03220f141d58fa681ff0bec04d89c5012627b434689f10102005448481b7068a1c543ba80ff0a664c1c2b58543027a274420088ac81ff0bec0498081095a07044f884c708a619ac4f18015121203e44e2809313da1a340db83450e221dfc389874d013614cc412930713d219942048eb88137024c4f683e907fa0fc4456853513a1024e05c88ad07f2024c05c88ad00ea03544e2809b12aa04244f88093133202e4456807501fe4f7c17d8077002a24241ff8f3f13a2339c2a482b70f0a0d4423740ff817222b403b810913e21a1c00a890903720d1438b86b501fe0fa411f40ff817222b40dc810913e21a1c1a287170d6a1a740e0905f202a27a424a90110a5e0c8c1fc901d00ca0d82049c09b12aa04244f880151212271405c88ad0372024c02587610e261b143b4815c813727140a680ff13e2096c11a82570136242211ac49d0172053482e86870f6e4b2c11a425b81fe27c405c814d20ba27141818687115a26641fc8fea84b312ac4ed40ff81fe095e22f89da81ff02e445689c501fe27440a6905d12121f1c0aed1db13c503fe05c88ad04ae053482e853d0d3a0ffc0ae905109f6266480e86b10d5e1ca436780ff0d56107c484835b1e7e0e1a07fc4950956408c4db831301fe0c8212bc53d017222b41f7814113a10846791803f056e1e14921830f0bb6175c108423b81fa22b211bc9ed138a4c3c125803f1332011c2b8409385f64f7c044c093203609a40448ff31005026e04080b9115a01d42a889f1138a255418181b30d0e3cfc1fc8069046e026c27d89b7146e028c29791af13d108de05c8f3f021e011c2a888ad06060fe404d89b7061608240498fe318d21ea41319342813701a442186090d9a1b4438386b3200e026a040c9f112aa08dc01f8081121108de4f689c5200a22b2040c08112a908d64db80a313d102064e289f1046a22b44f6830303960fdc2998fe7133202042008922810308d445689ed07ee0c0c2998fe71332020424e8687036e043c4e88fdd13d2011c8da80651fb2028c4db4235a00a27b209ec4fd0dce2864113810919e2044e084868d01224c3c02483fd007241944d4822d056e08d419181130cb604f40ea89990a8a11ba089c109036a26dc9ef866718c61c4c38b84bb0d8a1ad4089809d01b601947f8423587fa06d40c980f9047e278c35991e50e2a4f7c7db422d87fa00e467381930151089e48384fd1211065e4838039115505e61fe90fb032e01dc0bc908a84371fa44c1413d827a098c3cb420787fa202a102c35d1cd1067e299819e83f706e40da892883eb1e644bd814283e73cbc41d41ed9e9e1e120f3c4650d3234620eec4cf03ba33ba0f0c5510a9a153c890924e83b702e48ce8e4311fe0fa43c281db08b242d493b898e83b7390c47f83e90f0a0adc25d84590d32076c48f86850a6615b43bc873b120626820edc367064a334c329410382060f0a05dc4bb1b15020e1f480b90176020c4dc41cf88a627920b5c03d111503560e780d503b637846e78565267e05aa0e7c1cf1a2e0784297912f050e36c403f80ca83c3378c11281db03c23782029c21900a60fb41ba41e181aa0ec44278dcf0a3e13ac8cb913b26ca12fc0d641cf83ce073c0f041e781aa30c496e80d514fe373a06ac1151a2e03540f0c1db1bc1007e21c801e83b713ec96d90791ba1073e6ee80d5186237940e78f211b9d073e2f08601109636c206ac0d51bba02b46f281cf0bc21fdc57441cf81aa37740568de50b2e4d2c0238865021e04a42d88467073a) (ReplayFast.packedGroup 6 0x1a465e8357014600d44558069138627bc1818cd70d0e06c44da8133108618cc11b86cd0e0e427c14690ed194d010601a88ab138627bc181814d026a010486c86cd0e0e1d543dd89cf011a156c3768fe304064062041c0350dce270c18188ab0442020c4da80a306ae3712041c06906061a1c0d888430c661b342d487070196092a01ac03513860c5c01a8157138500d601a803f13b2011c07e80ab12fe114c0408083139e27843a78147132d03f64f780fd12a6276401a80ab010243cc0f540fd93b203f40de8071210a04ba07ec4ad13b1036e17f90be815711744ec409184764082020c09106ae270c343801914d1008646f88c9058e229200fc01f220100766e88c77008a0e1407e80db18ee01046638021003a089410b8585015503f663b80fd003a011c024837f19da15a43cc40fd808a31da074c45d0d32137c30140db8b2e31da041c1cb0105030e53a821a813f19440cd865280cb06c4034819e809735ec1d983a11ca5006600c810901d2030c00c809f002a036c24a8901137a2294025808100ca03161fc861480cb03a404f8019002a125406d80c30096167445289bd120227740688481008e45848c885512102272401c916900ca03fc9a38f34809727744de8687114a0054480845913aa03e401c80c501a20c4402590811ff903160e0845913aa1a644de8687114a0054480813f018a41944e489a323222764299822d02f20adc2ad808d022606b48e48c0b020e0e52074c0c30032125418c80fc8187027c4ee849713ad027e00c921b02a2125c06d8019092a03a404f81591381027e0b2845d01021a0c0e0801501e21e4c061809f136a114c17f89e1032e1c6a04fc45d01021a0c0b280f103821e4c061812d1152114c45384fd013d04b622e80810d06059407881c10f2609cc061c01510ea24140c581611f7623ec48381b901860d1c30483fb00ca1c3c97d812d1fd21c1c2a0900711ed059622e80f10102059416b89c082cb0054164816481d3006400a815101b6012c074416585ae2412074c49500324644229845d01021a0c00a80e910ea228445188a7036e47441ae875308861c64317834281d3006400a849701d224140acc0f105ad03a624a919108a611740408683036a00e407489bb13961c6c31790a881d300e494783e908a611740408683038201e48f589df137e04fc30a8249132a45844d882ff1ffa494407a806501d206b20a8c0db00321254457801508ba242c0408151138e01340ac89ef08a646444f291eb13a5056622e8081002a25f4485415188ba020400a890b115e114c4f28353056e1da48f586c913a61e3c8c8815081fb06fc09f8669046a060206dc0fd0031027e2e281b705922a6c8c780db05f63d7200cc01902ca027c05c803f0dce056424b849d12a2095c4a988eb129211740db83f710d2020432785c50592283c8c780a30a49056600c8165013e1b9c01f80b912ae27bc48589c70d1a06bc0e7845d010217140268cf1231e056487e409f82ca00640b68957092e027c4a8416d82ca006424e8499013e27aa0b2c019129a12744ee409f892a027c446825702ca41dc22f845d11d600e4234826882cb252422f88eb08ba095c446845301020b247a8911f23d609a412c81a882a31ecc4f7409f8dce006424e845f115e073c04f890b138e22bc22e808100721c6a04fc1b105f614940a8915f125e20dc4cd825d1356247c385401984c2126424a809f0032059448b89d682cb1a4c97b85970dce10040b2845d0102114c01f816d0d1213f40f48905139a27044ef82c915d507a6349845082db02e4288803f0d26279c6a68611063e043200cc597017200644f389d9017a05b200cc52f0d264bdc1f486e7080200fc05c801908ba11640af80d1139224044ea807b03d10066297869325ee0fa42cb86e7080200fc05c80810032034405e845309fa05b448289cd13be16d497e416d96e63eac216816d0c690066040803f09fa15ac3b9877b0e9a1c6400c89bd08a609ba00cc081007e006432793ab042223ea137d13711f9059634992f70b2e11742df882d050a059204fc6e7092a098424c826f0c2209c413b88a5137a03444ec806907f209ec040916b12fa240422d89d5040e17142b782bd221a26bc09982fd27563ebc38b870f0cc6027c3838b8d05cd09ee4de89d908c6240401c85ed144a3af419289a71d7d09de1308495093209bc2df826c84e32494137c9d71152117c0348905007209c483b845d08a6270404089df04ee1c6c13789e684e322a413883ff13ce09dc37389c084ef117c482827392fa117404042719152117c48289cd0f8e114c4ef426f85f60bf44d9853d20710986130894c84db0c9431a4261892a117c475845d010209b405c8b3f08a609844a988690802253c3448aeb129509b622f88eb111a3d44136845320ee253c13482b7271d09a60da808104d23e7c4a983ff129509b6040888d08be23ac4a482c9040e254c29e832520c509a6344855f036a00e44348edc84c30adc16492f51291096e00b860284b3207c4a5425788a6253a125d06901a508ee8d98fbc83130adc02580ed06e1027e3a886b50882064c0c4809e846f12748db830320a908d603880ca83a309c406941c58c3e0b820bac68d02e906960af81d0832310fc6ec417f9f1e3d220b7c3270a2105761bb84e48287005c0bf412d8496)) (q (ReplayFast.packedGroup 6 0x14e401f85730af205dc0248673012a1b940bf84ed07da090410c8f4c807f04b401f406380c61484677405381420e0c739403f809214e401f801704320254029806d00e231dc2b9857902ee13b40bf8ea30ce60aac05a407184460624112803f0af600445f1833d097601c40fc83b9014101c6112803f17c6088c00b9391017211aa036c03f069e0352029c049007e005c8dd8017007e15ec086403f802e00fc9a68130807f01242a7803f002e15e40bb8f210a3a014a01fc017007e466404a403f8a9e005c8a0907f06ca3ad407e857d04bd004e03680b9007e004c1fb8034807f00fc05c804700260fac1fb811712fe3e1c523406d80521eaa009c029017a00c405b80bd006200a401f80b900e201b406a9067044a088410b801307060dec07d8103020a395400e8e93076e3a3c9db82f7122246644b3803d22d9041601480b909de053c05c80bd006200a490b801709de2e9c009803f0a1e1e1427591ba820700a4112801700fe1f8207dc02919723ecc3768e6d247e109205ec597005202dc014801700fe3152009c22100da005c00940b3841e42ea053c83b0a1501f600b814680d738fc62d81fd1b7100a603e86e7007e02e405e851122ae02e405e85110b2e072c05386990ba600a403580b2805302e405e85110b2e1004053801702561a640149357227e28b408140bd80fa005c05386e70802165c01f80b9020a35343c28f4f0dae052c05e80fa829713f42808080820b01f400b814b014e1b9c2008597007e02e422c845d02a21b5c0af85d303ce053408281c90205057e22e803f1449054620080170d321164053803f0172190c06f836d06ce442489f407d802e029c03e414d979203a20a5c0a70396165c37b41218a6604f205dc4bb2189029e00b8225014e048403f80ba8257116454f41218d321b9c2008597007e02e48b880570a4e0e6c0a6841526ae44e42e8903501be01640ed810c814f165c05c85110242029c0e5807f02560432090c0b90a221b9c2008597007e052c05d87851a9a3d3c0908c16829702e4288803f02950536200917121bd052e85d81ed260504d62b18034817f41e48cc80be8263012404a412fa082228208bc017216501f625d807c81f712ec61740f9999638cc18a80f900fa03ec2bd8407079a33141dc8e2481f703e42f28e1480fb0c54665851f00fa46d407cc049199503d60ca82f310ca052a070c949048a224a06dc35701a9031e1cc80e5029502d61208ea0815b17dc05681ee813f4d5c751409d8aee031a03dc3132071017e04e80db14de03ec05a8a77006a0b0403d8a7901ea034404f8981149e4084389870300be237438786f101c2069438b86d301f2028c4218a3c81f301ec07a80d1013e260402f88dd00d209d207ac0db14de02d453b803500f629e402f88dd244203d449b40db81b6116c49b40db806a017c46e8037016a29dc04e82c100f629e4341809f130206c48b591c6813b00d402f8a2b01b624dc04e922f149d03d634185032259036e9108a2b016a29dc03d8a790d06027c4c08a4f01a2036c07a92cb04ea20dc51e40f5813e260402f806911b9036e04f849d130101ee05a80db1e8e293c0688a7700f6027c4c08035058e0efc38b86b500be237401d8b0081b700d402f8937013a293c18d805f006a02747948a4e816b00d402f8463126e02749138a4e813f027c00a8936813f486c527805f013a00d203dc05f07f2237202fc05f14f2027c5278687007e24dc0db807b02be034401a8347007a1c4c38786c50f121c1c3828a6f016a29dc8b587a1022e1ebc2f48a2b01ea063c0ea85c326f2478451e825d01b502d602f8a7900f6027c52780d1006a00fc49b81b70d0e0d1c38986c50e0a053204fc017265e00fc49b807b006a00f400b916b0a2205ea03dc2b700f642cc527407b807e04ba02fcf23149e04244c0803f126e06dc0af833102ca027c2008a6300f612ec05a8a6f01f232ec650873d1456054402f40b582be01ec2a48693016a00fc49b81b7066204d4538861105c2111c2ee8ecf16e628ac0988840826b057c03d8549016a00fc49b81b70662126409a8168813f059434980b51e46293c0848981007e24dc0db815f066217cc2d1849514e204d404f8a630a9201ec0b4c38b23e211b451e80f701f2184c5158ead14dd027e2d180b5013d059605a810907d20fac2d18a63013f3cb451d9274813b027c04e898111ba00dc162824f037204247fd8a78813f02744c088dd006e0b141278193021229e41fc8ce6813b237403482c511ba093c0dc809d0d661c54810833f077e0d1c53c82fb05fa29dc3408a3d0b76184c00b809e813b237401b824f07f202720abc069046d0546098813323b228f20a6c45914dd051e2959000825f24dc1628034825b0fa407e4113809242ea083c107007a00ec4404107914a00e448040ff9eea3d2434b84330fae4d5a07ec0170b0a012407e9331012a1f5c8fc904c81fb0074023816912424662055c0ab187e3122055c37b07063802041c8ef10da23aa020c1d9039900d64ec8019008200d422f81970105010625684ab0081020e22f804701050106020895281071b9c4e1808312a6070408489ef01e20c8c3c990d518cd020e3738035186a0d5c4e1804101060c946334083829a00d445585e70a250106373804113ce127c4f786e70082279c04180351156) (ReplayFast.packedGroup 6 0x3e0c0914079801a093c0108f2900a21a7403380790066243203cc00d00b2002c03a824f13e60b04028803f0042043c01b804705ba03f462d818518ba02e4316827080cf00fc194405180423ca40f7400d80423ca40f7803f028226440e9800b0102014447b88c523d60034229822280a3008479480508043002c033807901c204cc01081d303620c5c192898f037e055c462803388be0692010c31700f20384019802104920c9413840e180ce0c5c19181cc80f30c5c033830b02cd014622f822280670c5c0108067044600cc36688428067002c040868300a217140ea402180ce0c8c18b81cd039606cc00580810d160c940df830b02ce0bec01980790e1e49c422f802080f3002c040870700a2427c2e185c704ba47ec0e7403380ce0c5c0f7803f03e200cc27d83230396002c040868b05f608d412b8713032e1e248fb81d480cf0c5c108803f06460c2c19280e100ce093c4ad827113ee05044ff807907e606c4034884300761bba033c0e1064a0c2c191821105f6002c0da81ad035e076c0bd82c7034a114c0d691b70e1e06cc005817b0d1600fc0c085c500ce150451b84fb231d0386192830b0646002c121824504e203840e481290d061824099820b043617140fc82450486084401f8141033e117c121826b02a60902105c45303f1014630483310e0e01441179016839b250c4a4824903990756229800c837f271c4cd824902d1059e4d6898d049206fa006cb9903a9002e006800b244e07ba005c017001502764df825503a9003e04e803480170d4c005800d0b7a0342005c1671042082c00586991042334c752820d1c2d002e005800f1f8d082e0b3881b0d32385a0b3c00d09de003483f80b7029d038e11c87a5017b069c0b3409d839a09544a4400d807e1a5c006809b000a096c04e8577094e02f400b85ef041e02541ec820a817b026c002825b0aee02b4253809d007e003434b86010bde083c05e809507b2038c7a4822905523dda12dc03f21a21a5c12d8697007e160c2a5800d10a1090609582451219082e2bb803f050609047a6820b083641d2141c0e30ed903ce89d80f3073109ee27f8e6284ef4b6c85d83cd016d036e05b86ed03dd004e00980da825f004c09740bf802602fa070c01301c1007e009801e84eb004c46b402180260082139c0131ea105ae009816a826f004c09b409980260262083c013020d09c6009846084df004c16c4033802600ca135c01311f10096009802484d3004c4b740cb8026032a09dc0130275048e009812284c3004c269425f8026133212cc0132159095e009903282e7004c0b9424b8026377a11dc013214908de0098f78846b004c3f7422d8026331a111c0130901087e00982c28437004c465421380264c3a108c013140d07e600993ca8317004c0c541f180261dda0f7c01306ad07b60098e9e83d7004c88e4073802601ca0f4c0131101079e009888683b7004c45841d58026229a0e9c0131135073e009889c839b004c44641cb802622820e4c013118506fe009889e837b004c43d41b58026223a0d7c013117906b600988b28353004c43f419f8026231a0cdc0131115065e00988a4832b004c470418f802623220c4c0131199060e00988748303004c45b417f802621da0bdc013117505e6009888282ef004c43c416d802622220b4c013115d059600988e882bf004c44941518026225a0a6c01310e5051e00988c0827f004c47241318026239a096c013117104ae009887c8253004c46740b78026101a03fc01311a100a64428013802e165c01480b7044a01fc0098029262502be01f8a368143011c0758cc1023a18e42cb80af06ae424c05040af815e00d423185972352012408e801d0976052c6f883b71bd502be057811d81d6158207ec11d17c203f41dc84bb18cd0476094811d074e318208ec017189e047407a80fd0052015c61580730ac61fe40c4803482530894635411d823a157c288808508ba0344615411d802e313c08e8017012a00fc63580fd1eea00141dd8be0823b00d42778c08822f005c3fc40fda5a203f401f8473190103f663583b318c502e636187dc808b03f408480b9162e005c109804481fb03f425d8116808b01143724117807e0c9432b830d015a3cc2064c0c91935045601f82f4820b0c8c0e0813f094604140c080f1210d041619181830302500432c82b282070b147c840fb807e4342048c49b03661edc0488303075e404207ac0fb097603d472c83b919b103ee72a810301f63972081c3b31ca903ee11283b519b103d607a83b70976396207ace5d007e00a410f84071e52371c376835681d7026c6d683ff023a1a742318015098a02e401f84cd227e04ec1cd924f2696160a050d0790039026e07e80ad002e028401f8a49013603f407d80eb042e4272075c0a101fa026c07a80fb00de00fc5dc8a490172040c06980ff029e200404a93a101d5040e07e803f0aa241bc33686e481f702e458b911d008a02547e685510fcd03d605080b90195026e07e82210135028607e809b807e026c0508017012a292407f40bd812a1b947a486971f1102d601f82288107020c7e0834c8143026c01f906f03dd026e0e99079007e33b408a809b04f208a487b826b0fae2b4c764409b808e00fc6768799017202b406981f1061604a4179847f01e901c601f858680db026c23b403f802e))) (q (q (ReplayFast.packedGroup 6 0x37e002826881b7001443440d9800a2862068c00502e5033e002886e818f001489c40c3800a2f22060c0051a9902e600280b8817f00140c540bd800a244205bc00503d902d60028510815f00140f340a9800a24f2053c0050311027e0028a588137001448d4099800a04fa04ac0050261024e002812c80f300144af4075800a28ba039c005125101c60028a5480df001405b4067800a24fa027c00514b5012e0028a1c8087001453e403f80e608a2012c225044200948318005042e010c00686ed001600fc11082250196005c0718dd512da09a4050934d019d010e11280250086012c02b829f0085012e25680728087028400d8041076e4312020c0050d3d00fe01f80250b72085c112826103d638ac0068437008100fe01285b90b7a09fc10b8221044a032c01f84370142001400685bd0a2209dc020403f9c5636cc09c81a7009d009610b8221044a032c01f806700960424037827f001a002c14486ed01c63f0c55c85c11e12165405e8e7f03c63d94012804301b2362a025c067007e0884039804b00e2019c01f800d103a456a038c27f028a3ca4002824a809709841108225071a012a033c03f015a088411280cb01424b6c85d84bb04de010201fc22100f200fc10b822500e201d4033407180e2071c1108079044a032c2d3818d03d6097c306810103a101e600a8071800a01c40848225007e006c02f809907f6035425d8005007e0894038822101963d7402080471df244e413b407184423ca41128221007e01c403c81c3032a24ec529804713ba005c0814079844a088410b803f00e201d613084b31e5239ec0be40718cae098414f400f801e00140388977049e0542038c25304a2057a007c005001d01b600280d0807f001410b822101a2003400b896c8043008400b802e804300140104031800a09d200dc0a1187200c400d8005016e08740ec83cd2599006e1c080d4800b001400d803f012e12ec04d401b80ea006a035c1cb007a04aa00dc0171d92006c050809503c202bc14684ed1d461d6c34e8bfd013e05ba00dcec9016a00160758017000900467be801122820032002c06b000a1a5c038801b0cea154407f80948037006c035c0951eea03ec035806d26ee0032036c09500ea4d3485d406784c20102029c04700650146023839f002a01ca019c03318b6014401f80b704ea3152028c03318b6086461486ed001900ce0198051074e314c1d98c5500ae0edc62b9171276e4ed408684ed02e1014604a805318ba02b4028405380a603f4110803280a702541dd862d17be0e9c6298c2900ae01cc1168ee902120962028cc591852016409a40338a5e425a001c12708b6071c00a80e508c6046c00184bb097a00cc02880f30a46133c26a841500f2177c029827520b60e6457a83530025014e267852311da0e4c7df806c80a3000c25d8af100a200fc67640518066000c25d8af1024a172c02882751d820034433405187060a72001c0030067118c0174003851a000c26780a715e2046c23180ef024a116c42380331f7e395c2b7403397c60ee40294003851a000c578811b08c60394077812508b6071c00a8847012602fc7df836d00661a4c6de82810f7201440ae4033807e116c00a80330152019c060867b26e2030c06d90c4817f00fc0088053003a130c05b882f017e0cb46de85b70f72234c1f340bfa1963a5c06184dd086a194a049caf1024a1b5c0018af10236039422d81c7002a112c1b980930346002405f80c7207244fc06f81f4817f2eec06f879880072bc408d846301ca03bc092845b038e108c001842f09a2143c146863500661b5c2258485012d029e57880f8810b13f434480850ef61e4499d40858d6e1b2c11f8193211d01f6192803780fa16ec00584af006e195c8cd868f0bde0b84308913910de11cc25d80d5072e0f7c13a4037a3361a3c2f782e1095e0214300800b0b7617843108049017e1f4422e845908c6363c08392cf056a30cc07e8a250b5e029c3c0827d0d7e089401b8b7f17b5043e97f82268027026c00940e1807e135a064c0091b5d030601f90d2817f00fc23940b98016084a054c03f0a7d01e601f858080eb00fc0a0406b807e43c2033c03f12f5018e12a80a880a3005c0314045807e13e2021c0ed055d00de0218bf2806700fc882402189de053a006c017001a00cc1228021049a00d49c880450fba06fc01f80a100a202840068033048a008412680352722011401b87dd037e00fc00580bf012a305c00881e50c623f0c21b805280a302fc0674037801a00cc122824d006a00fc01b804580160112019c00b0066011605086e4806700cc01080451e52072a022c0211e52016410880450d3a019a022c211007e00de21980c08067003419d8243022a07ba006c00b006605ec006802100a2005c9c881ad007e00dc3fd81af008a140c07580f50c320c0c0da404580660084028803f006e1fec0d790f1001605ec0068017272206b41638047022e01ac17f83030c5a076c0da828b1c8207f462e40378016014400b8f7501d60252019c051007e0034010800b1e5201d40198037146e3ffc0f0803b0a06032201bc03300163dd2019c00d049e00847948051007e05044ff800b00ea00cc0238241006e0b2c03c8a0b008a1a6c1148a052256005c1c58c5280f30084794800d049e00cc120818700f2002c03a8683225a) (ReplayFast.packedGroup 6 0xc317815b000e2622004c0a10042118c22c8008804f008400f8deb01960ee465f401f8976007c02f4021804202b4015801700920d4c01785e108c6116422e80268057032c56c402189760082013c0cf1eb6041c61d8c291866289414b86ff04fa309a004c2930012005c4108cd30165002600b845d0d32000c022804300124d9c015802703820a6423e8e471ed6047c1e6800b2289010e34c829300850116148804326ce00ac013816280874394669823c807b05ec4b08a1f00760112018c02312d100b601d803d0039008e01183230061008e15b804300460c8c15b878508ca07047ae91bf0402453c7eb802c80470adc07680f101ce1e1423281c1020a17748df810b229e008c27b88090895010e0508618806f010c01b804f0076063a027c45f006e010c01d806a806f010c0278501006e002c001805101861174052801a80a300dc2538037001630da01bc04f000602d406c803701722974033812914ae011424b8a5112f200542568047192901161fb8533035500de01b80d9016a01240288044806f00dc02182cb002e00ca01bc037002a117c06c80b5009e000c0c7897514a60ff464384bb093a325201bc04f006e010a027c00508ba117c03980a701f6010c01d8003009e027c06080d90d063b742298070808b4e0c25d8cf68087010c22f89bc8087072c01a83fd0086178406c80b5025e011c64384bb00323252021c08108ba26f2020c45d08b20c4201fc5e1007d00de02e801c8053015410f801d8006066c37380af0a66010c00e8029006e0534095830301223f7405e80410351010e00e8029006e053424d8044803b010c0bf80af00b60c5c913893502da060c0bb87a30f0e007202dc003033600dc0a68043017a04ac810870f0de201840de883f106e080c02d40618006066c01b814d008602f409590210e221dfc1818529015d016e0bb80af02fe15140c1800d03ae08c2021c043008b000c0cd40438086028c0de4043806e053424e80af0a66010c34293f1040607a4229849f02f2077c37681a900de0812021c037029a02bc0728533093a01062ad808d015e1a1401b814d0dda3f8c10193f1037900de19181e9006300941d6401d8b8e0b0413d4003803a12ec0128003064a1a6c6e08b4b012d000e349803100f60c9429d8003073a198400e806f07a220cc3738017006e0424262813b00c203e4020804308c9010600e807b00060c9402d86e7002e00dc018845b229e1e12001c01d064a01bc03e87f100f600c400b80370d2601d431b807f07ce01040d3811d000611940228861019a4a54069400380062ca203fc6130c6e19cc00e832500de01f43ea8031006e0f541b2807f098a11942b3800301a501fe00e832500de01f43ea836509ee005c01b80311fa61192020c0750c6e19cc00e832500de01f43f8807b002e00dc018869303220f9c0ce81a70116021c020914f056201242328beb165101063498041021220c203ac32500fa1f5402080370d2606ec1a5807480fb0c9429d869309a207fc6de407b803a0c9403786110c6a01ec1e792450fe101ee3498325006e18d430881bb0a7601041708f05065e0f942ef84f300eb00340894041803a010488d806e8083009419286570d26195430781ff002e3cac01b803104fe332c0ee856e807f140c02b40318b7e009408484ab08be00c401f807d0dce005c07c8049008208d47548082807f12ac00e806f08a60f347df907f004a003481440318956344a00ec693003a01f401886ab01c202840754031808e007403e80b501d500760188075064a1a4c328860f003a2d2c2584031806200fc03ac02519d900c600e8693098e0674192807d20c619543e5903b149a2354205803101b9007648b86930942131c0cc861100fa09b42db86d50a6e0d2c00e40678252027c0338a3900ea25e40328a5d0c222944192840c80eb056452840678292187403381f7016d019e04f806714ba052430e8129014628242a2807720a621244bc87710de208cc10192b680cf052430e8a810d2612848e7807b1eb23d14189853b0b4a035c76486530fe20f942df910e80c701d415f80a880ab05b415f8146809b0adc1a9845f08c6010e5fe856e800f0424080921b000e0154026816500862974346803907fa02541628080809b015490d8101002a0424031804f00fe0ff4026808480c70404033810900aa0b2400380f3036e0d1c031864f0f82038a04ac1b70c09019e08480d080c704240808055018a025202ac0150212486c0038941009a005408480670336486c4968007040e2502003c6992436040400a8109008e001c03181030066247c2e9810f00ce24b40cd868d0a021ec40dc8105079201544898933018e033c376855b04120712087c10924360054023800700c6040c019845d058a294a031c015008e040402f8109121605a401c84bb003230d2003c015008e040402f83e92436042415b8007006a242c4e381690d1a00e4861819300c5001e00a8101008e001c22c811900b1040e01d816a8203486c08480de81d7017c00e82191972003202fd2db01d6373a02bc14b006900fe01f84a11696192c3238228807f12845a581090c96191c02b803e800b001402f4035800a00d2074c00501d103fe002810e81f700140fd40f3800a05d2077c00502c103ae002847281cb001409b40a5800a0292071c00519e1)) (q (ReplayFast.packedGroup 5 0x2c00b80a104fe42ec0f98eb508c6000a002c00908c6005c22e80a1244e00dc0058001002a014c61d8bf3058a0ae479b801d1232309c00287b104ce0994015801300310046008825300510036115800c80271f7c009402b8192004a013c143002500864b68012803f32e4009401b9bce004a00cc7e7002500560168000800f00fc05c400380b200063738003003e002c0008027006a0ff402380190a66008406a4001800e009c00f800b000200dc0db8003006a00547db8717005600dc00081b7003e002c00a8027006a00641fd8120802b0054013801f0016000401b81b7000600d417d85250412006c0178303128a0fec29982bb01ee4bec942865f0cca1c4c4a58703108900be17d801f0006149400a82090036009c01b8001006a255c48f806907f600e42f64015804e007c0058035006e1a340018001002601dc01785250062255c03483fb048e407448f86ad0de20052018c00b006e0c0c29282fb00ee00d42a2868d04e60ff4047846f19ce251415b8350805f009c009801f0016000401b81b7000600d47db87170e2a1dd401a88490057255c01a801907f620e2013c01f08ba065a00fc001006e06dc001803501020b2400f802b008e02d401f8031047600bc0138fb680630c8c044823701e900be0408003003e000401b803f059206dc01a823b00da4b0c229809c8057000401b8081059206dc01a800d250a011c013d00307d2017a00fc035000202044be8036802b0c2c00a801b84c616840d082f0802b080c1048f270025000600a8f29003a00dc0dc80bf0006242c01a83fd01de4014475800101fe00c2000c003017e00dc00f8fbb121600d400e900511d603bc1fe832b0d0a010448280890c0e004c2a2801b0002005c06185c301d1005600182fb002a00dc05f801f803a06e4485803501de00641fd813c802b000c485801d006a0c7418388eb00ca23ea009c6e7005600540238013004e00ec001800d003e006c1db81a5095a30d2015c003004e00dc009800d005e012c00f802a805f004c280802707fa00ec0018037001a007c00d853312c601a42f682c5058e244c231803c803f003400f402b803601e4810830300d2127438b83b31dfd009e00680930026000c0d785330036007e06180b10225004e01a81d30dce007c1fd8012803f007c4a18015008e000c4cd8035001a006429980218036030c05d401f803e1b9c01b401f83a600d400190051335004601a806305960b0404d4009802e0d4c004806d051a0024078845d08a6005c1a98003014202d401b800f01be0c0c0084009802e032c0508027003e00840048293218a4c0c6258cad0bc600ac1468f7c8057) (q (ReplayFast.packedGroup 3 0xa4c00b827f186e32fc68d8db7002a055400492210fe64ee408c8f708017001c002800300ae052c01f809900760284012801701fa2f6c019800905262fcc0aa80da8013000c9e48022800f0a3c002c017001200940508003000a002c0068001800e488400d80210002005401380110065001e00180b5006e001c07a833d022200cc666801502aa1864007400b800a00940508003016a32b47be913326061b9c0aa80030046013404140058142000c05a82fb04f208541918317006e0014006801f021a1ffc69a90ed0155001601b8003016a42ec02f930306ea3c7c00f83e900b21fcc01a80571b49000e00280ad000a) (ReplayFast.packedGroup 1 0x28003000e003405080250526005c1478000800f001c0028003016a002c07a80a1004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29205 : (runProg 6 (evenMask 217) (s29205,get4 s29205 0) p29205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h38 h82 h86 h88 h90 h100 h102 h108 h112
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u42 := (R u38 (R u36 (R u34 Z1723 34) 36) 38)
  have u50 := (R u38 (R u36 (R u34 Z1724 34) 36) 38)
  have u2 := (R u38 (R u36 (R u34 Z1725 34) 36) 38)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29205 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4224 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R Z5457 u42 42),Z995,Z995⟩,⟨(R u112 Z2065 112),Z6746,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u108 Z3117 108),Z7602,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4744 u42 42),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1324 90),Z5879,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2331,Z6860,Z2331,Z2331⟩,⟨Z3264,Z7800,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4930 u42 42) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1510,(R Z6238 u88 88),Z1510,Z1510⟩,⟨(R u36 Z2666 36),Z7064,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3572⟩,⟨⟨Z720,(R Z5175 u42 42),Z720,Z720⟩,⟨(R u36 (R u34 Z1831 34) 36),Z6491,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨Z2906,Z7395,Z2906,Z2906⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4424,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5587,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2130,Z6790,Z2130,Z2130⟩,⟨Z3177,Z7652,Z3177,Z3177⟩⟩,⟨⟨Z378,(R Z4773 u84 84),Z378,Z378⟩,⟨Z1366,Z5995,Z1366,Z1366⟩,⟨(R u112 Z2377 112),(R Z6887 u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z602,Z4991,Z602,Z602⟩,⟨Z1542,Z6306,Z1542,Z1542⟩,⟨(R u113 Z2733 113),Z7099,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3647⟩,⟨⟨(R u79 Z747 79),(R Z5239 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z6595,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u113 Z2955 113),(R Z7490 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4536,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1181,Z5706,Z1181,Z1181⟩,⟨(R Z2212 u44 44),Z6810,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3215,Z7686,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z414 1),Z4836,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,(R Z6046 u88 88),Z1403,Z1403⟩,⟨(R u112 Z2494 112),(R Z6957 u88 88),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3420⟩,⟨⟨(R u79 Z656 79),Z5056,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1628,(R Z6367 u88 88),Z1628,Z1628⟩,⟨Z2806,Z7167,Z2806,Z2806⟩,Z3699⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5263 u84 84),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1978,Z6659,Z1978,Z1978⟩,⟨(R Z3012 u114 114),(R Z7515 u88 88),(R Z3012 u114 114),(R Z3012 u114 114)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4684,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1260 u26 26),(R Z5818 u42 42),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2284 108),Z6831,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3235 63),Z7769,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),(R Z4888 u42 42),(R (R (R Z485 u2 2) u26 26) u42 42),(R (R (R Z485 u2 2) u26 26) u42 42)⟩,⟨Z1452,Z6094,Z1452,Z1452⟩,⟨(R u49 Z2598 49),Z7005,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨Z702,Z5100,Z702,Z702⟩,⟨(R u36 Z1774 36),Z6438,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2871,Z7340,Z2871,Z2871⟩,Z3763⟩,⟨⟨Z963,(R Z5300 u84 84),Z963,Z963⟩,⟨(R Z2025 u111 111),Z6720,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3071,(R Z7549 u88 88),Z3071,Z3071⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4244 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1051 86),Z5462,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,Z6768,Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z7617,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4749,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5959,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2341,Z6867,Z2341,Z2341⟩,⟨(R u63 Z3269 63),Z7813,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4935 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1529,Z6259,Z1529,Z1529⟩,⟨(R (R Z2694 u100 100) u114 114),Z7075,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3591⟩,⟨⟨(R u15 Z727 15),Z5192,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z6506,Z1871,Z1871⟩,⟨(R Z2910 u88 88),Z7414,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4464,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5607,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2135,(R Z6794 u88 88),Z2135,Z2135⟩,⟨Z3190,Z7658,Z3190,Z3190⟩⟩,⟨⟨Z386,(R Z4779 u84 84),Z386,Z386⟩,⟨Z1381,Z6015,Z1381,Z1381⟩,⟨Z2384,Z6898,Z2384,Z2384⟩,Z3324⟩,⟨⟨(R u108 Z609 108),Z5009,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u86 Z1546 86),Z6323,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2744 113),Z7116,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3654⟩,⟨⟨(R u79 Z752 79),(R Z5245 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6607,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2965,(R Z7500 u88 88),Z2965,Z2965⟩,Z3885⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R Z4624 u42 42),(R (R (R Z193 u66 66) u84 84) u100 100),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨Z1190,Z5731,Z1190,Z1190⟩,⟨(R u108 Z2219 108),Z6815,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3221,Z7703,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z437 65),(R Z4852 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,Z6058,Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z6975,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3437⟩,⟨⟨(R u79 Z660 79),(R Z5062 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1644,(R Z6375 u88 88),Z1644,Z1644⟩,⟨(R u63 Z2826 63),Z7172,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩,⟨⟨(R u79 Z792 79),(R (R Z5285 u42 42) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,Z6694,Z2001,Z2001⟩,⟨(R u63 Z3036 63),(R Z7520 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4052⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4704,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1267 90),Z5823,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2300,Z6836,Z2300,Z2300⟩,⟨(R u63 Z3247 63),Z7778,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z492,Z4903,Z492,Z492⟩,⟨Z1471,Z6106,Z1471,Z1471⟩,⟨(R u113 Z2622 113),Z7012,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3517⟩,⟨⟨Z706,Z5125,Z706,Z706⟩,⟨Z1810,Z6458,Z1810,Z1810⟩,⟨Z2880,Z7346,Z2880,Z2880⟩,Z3774⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5305 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2030,Z6725,Z2030,Z2030⟩,⟨(R Z3096 u44 44),(R Z7554 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4324,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1058 86),(R Z5488 u42 42),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6776,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u127 Z3153 127),Z7632,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z353,Z4756,Z353,Z353⟩,⟨(R u90 Z1333 90),Z5971,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2345 u111 111),Z6872,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3292 127),Z7828,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z579,Z4963,Z579,Z579⟩,⟨(R u86 Z1534 86),Z6283,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R Z7082 u88 88),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3615⟩,⟨⟨(R u15 Z732 15),(R Z5214 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1897 u33 33),Z6522,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2921 49),Z7458,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩⟩,⟨⟨⟨Z141,(R Z4488 u42 42),Z141,Z141⟩,⟨Z1151,Z5655,Z1151,Z1151⟩,⟨Z2168,(R Z6799 u88 88),Z2168,Z2168⟩,⟨Z3197,Z7665,Z3197,Z3197⟩⟩,⟨⟨Z397,Z4801,Z397,Z397⟩,⟨Z1390,Z6023,Z1390,Z1390⟩,⟨Z2393,Z6929,Z2393,Z2393⟩,Z3394⟩,⟨⟨Z618,Z5033,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6342,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u38 Z2761 38),Z7125,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3672⟩,⟨⟨(R u15 Z760 15),(R Z5252 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z6622,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨Z2992,(R Z7505 u88 88),Z2992,Z2992⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4644,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R Z5736 u42 42),Z1200,Z1200⟩,⟨(R Z2241 u111 111),Z6820,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3225,Z7709,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z447 65),Z4858,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1424 90),Z6074,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2531 113),Z6983,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3455⟩,⟨⟨Z681,(R Z5068 u84 84),Z681,Z681⟩,⟨(R Z1656 u88 88),(R Z6390 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2841 127),(R Z7309 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2007,Z6703,Z2007,Z2007⟩,⟨(R u127 Z3050 127),(R Z7536 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4076⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4732,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1287 u81 81),(R Z5844 u42 42),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2313,Z6849,Z2313,Z2313⟩,⟨(R u127 Z3252 127),Z7784,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4914 u42 42),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1494,Z6126,Z1494,Z1494⟩,⟨(R u113 Z2633 113),Z7019,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3536⟩,⟨⟨Z710,Z5136,Z710,Z710⟩,⟨(R Z1814 u100 100),Z6467,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2885,Z7368,Z2885,Z2885⟩,Z3826⟩,⟨⟨Z977,(R Z5312 u84 84),Z977,Z977⟩,⟨(R u36 Z2036 36),Z6730,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3106,(R Z7564 u88 88),Z3106,Z3106⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4352,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5496,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2110,Z6785,Z2110,Z2110⟩,⟨(R u127 Z3164 127),Z7639,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z372,Z4767,Z372,Z372⟩,⟨Z1343,Z5979,Z1343,Z1343⟩,⟨(R u38 Z2357 38),Z6880,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7849,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z593,(R Z4984 u42 42),Z593,Z593⟩,⟨(R u90 Z1538 90),Z6291,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2719 49),(R Z7091 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3619⟩,⟨⟨(R u79 Z742 79),(R Z5220 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z6575,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),Z7484,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4508,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1176 u88 88),Z5661,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2175 108),(R Z6804 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3209,Z7682,Z3209,Z3209⟩⟩,⟨⟨(R Z403 u88 88),Z4810,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1399,Z6030,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6952 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3412⟩,⟨⟨(R u79 Z645 79),(R Z5040 u42 42),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2783 86),Z7144,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3684⟩,⟨⟨(R u15 Z766 15),(R Z5257 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6639,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u90 Z3001 90),(R Z7510 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4664 u42 42),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1205 u22 22),Z5750,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6826,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3229,Z7727,Z3229,Z3229⟩⟩,⟨⟨Z455,(R Z4883 u42 42),Z455,Z455⟩,⟨(R u90 Z1436 90),Z6086,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2537 113),Z6989,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3463⟩,⟨⟨Z690,Z5090,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2850 127),Z7323,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3738⟩,⟨⟨Z940,(R (R Z5295 u42 42) u84 84),Z940,Z940⟩,⟨Z2015,Z6716,Z2015,Z2015⟩,⟨(R u127 Z3061 127),(R Z7542 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4100⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4738,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5851 u42 42),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2327,Z6854,Z2327,Z2327⟩,⟨(R u127 Z3257 127),Z7794,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4924 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z6159,Z1499,Z1499⟩,⟨Z2645,Z7032,Z2645,Z2645⟩,Z3557⟩,⟨⟨Z715,Z5146,Z715,Z715⟩,⟨(R u36 (R u34 Z1821 34) 36),Z6483,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨Z2896,Z7380,Z2896,Z2896⟩,Z3831⟩,⟨⟨Z987,(R Z5447 u42 42),Z987,Z987⟩,⟨(R u38 (R u36 Z2043 36) 38),Z6739,(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨(R u108 Z3113 108),Z7579,(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4196 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4228 u42 42) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5458,Z1023,Z1023⟩,⟨Z2066,Z6747,Z2066,Z2066⟩,⟨Z3119,Z7603,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z335 79),Z4745,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5943,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2338,Z6861,Z2338,Z2338⟩,⟨(R u63 Z3265 63),Z7801,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4931 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z6242,Z1516,Z1516⟩,⟨(R u36 Z2667 36),Z7067,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3575⟩,⟨⟨Z721,(R Z5177 u42 42),Z721,Z721⟩,⟨(R u36 (R u34 Z1834 34) 36),Z6498,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R Z2907 u88 88),(R Z7399 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4428,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5596,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2131,Z6791,Z2131,Z2131⟩,⟨Z3182,Z7653,Z3182,Z3182⟩⟩,⟨⟨Z379,(R Z4776 u84 84),Z379,Z379⟩,⟨Z1369,Z5999,Z1369,Z1369⟩,⟨(R u112 Z2378 112),Z6889,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3317⟩,⟨⟨(R u108 Z604 108),Z5000,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6307,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2738 113),Z7104,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3649⟩,⟨⟨(R u79 Z748 79),(R (R Z5240 u42 42) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1928 38),Z6599,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2956 113),(R Z7492 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4544,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1187,Z5707,Z1187,Z1187⟩,⟨(R Z2214 u44 44),Z6811,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3216,Z7687,Z3216,Z3216⟩⟩,⟨⟨(R u1 Z415 1),Z4838,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R Z6047 u88 88),Z1404,Z1404⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6970,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3432⟩,⟨⟨(R u79 Z657 79),(R Z5058 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,(R Z6370 u88 88),Z1629,Z1629⟩,⟨(R u63 Z2814 63),Z7169,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3703⟩,⟨⟨(R u79 Z789 79),(R Z5265 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1996,Z6663,Z1996,Z1996⟩,⟨Z3018,(R Z7516 u88 88),Z3018,Z3018⟩,Z4040⟩⟩,⟨⟨⟨Z244,Z4688,Z244,Z244⟩,⟨(R u90 Z1262 90),(R Z5820 u42 42),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6832,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u63 Z3238 63),Z7772,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z486,Z4889,Z486,Z486⟩,⟨Z1454,Z6095,Z1454,Z1454⟩,⟨(R u49 Z2607 49),Z7006,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3501⟩,⟨⟨Z703,Z5101,Z703,Z703⟩,⟨(R Z1791 u33 33),Z6442,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2872,Z7341,Z2872,Z2872⟩,Z3765⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5301 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2027 u111 111),Z6722,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3086,(R Z7550 u88 88),Z3086,Z3086⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4248 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1052 86),Z5463,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2095,Z6770,Z2095,Z2095⟩,⟨(R u63 Z3140 63),Z7627,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4750,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1330 90),Z5966,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2342 u111 111),Z6868,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3271 63),Z7815,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4936 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6263,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R (R Z2695 u84 84) u114 114),Z7076,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3595⟩,⟨⟨(R u15 Z728 15),(R Z5209 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1873 38),Z6507,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2911 u88 88),Z7426,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4468,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,(R Z5635 u42 42),Z1129,Z1129⟩,⟨(R u108 Z2163 108),(R Z6795 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3194,Z7660,Z3194,Z3194⟩⟩,⟨⟨Z390,(R Z4781 u84 84),Z390,Z390⟩,⟨Z1382,Z6018,Z1382,Z1382⟩,⟨(R u112 Z2386 112),Z6900,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3325⟩,⟨⟨(R u108 Z610 108),Z5010,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6326,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z7117,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3658⟩,⟨⟨(R u79 Z754 79),(R Z5246 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1932 38),Z6615,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R (R Z2989 u26 26) u42 42) u50 50),(R Z7501 u88 88),(R (R (R Z2989 u26 26) u42 42) u50 50),(R (R (R Z2989 u26 26) u42 42) u50 50)⟩,Z3942⟩⟩,⟨⟨⟨Z194,Z4628,Z194,Z194⟩,⟨Z1191,(R Z5732 u42 42),Z1191,Z1191⟩,⟨(R u108 Z2223 108),Z6816,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3222,Z7704,Z3222,Z3222⟩⟩,⟨⟨(R u65 Z440 65),Z4853,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z6059,Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z6978,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3439⟩,⟨⟨Z669,(R Z5065 u84 84),Z669,Z669⟩,⟨(R Z1653 u88 88),(R Z6378 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2834 127),Z7305,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3718⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5286 u84 84),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2002,Z6695,Z2002,Z2002⟩,⟨(R u63 Z3037 63),(R Z7521 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4056 u84 84)⟩⟩,⟨⟨⟨Z275,Z4708,Z275,Z275⟩,⟨(R u90 Z1268 90),Z5825,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2303,Z6837,Z2303,Z2303⟩,⟨(R u127 Z3248 127),Z7779,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4904 u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1490,Z6110,Z1490,Z1490⟩,⟨(R u113 Z2623 113),Z7013,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3521⟩,⟨⟨Z707,Z5127,Z707,Z707⟩,⟨Z1811,Z6462,Z1811,Z1811⟩,⟨Z2882,Z7349,Z2882,Z2882⟩,Z3793⟩,⟨⟨(R Z969 u81 81),(R Z5306 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 (R u36 Z2031 36) 38),Z6727,(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨(R Z3097 u44 44),(R Z7561 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u81 81),(R Z5491 u42 42),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6779 u88 88),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u127 Z3154 127),Z7634,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z365,Z4757,Z365,Z365⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5974 u88 88),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2347 u111 111),Z6873,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7830,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4965,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u86 Z1535 86),Z6286,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2700,(R Z7084 u88 88),Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u15 Z735 15),(R (R Z5215 u42 42) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1911,Z6523,Z1911,Z1911⟩,⟨(R u49 Z2932 49),Z7459,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4492,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1153,(R Z5656 u42 42),Z1153,Z1153⟩,⟨Z2169,(R Z6800 u88 88),Z2169,Z2169⟩,⟨Z3200,Z7669,Z3200,Z3200⟩⟩,⟨⟨(R Z400 u88 88),Z4802,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,Z6025,Z1392,Z1392⟩,⟨(R Z2399 u102 102),(R Z6947 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3395⟩,⟨⟨(R u15 Z621 15),Z5035,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6343,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u38 Z2767 38),Z7138,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3680⟩,⟨⟨(R u15 Z761 15),(R Z5253 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 (R u34 Z1936 34) 38),Z6623,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u90 Z2995 90),(R Z7506 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4648,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,(R Z5737 u42 42),Z1201,Z1201⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6821,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3226,Z7710,Z3226,Z3226⟩⟩,⟨⟨(R u65 Z449 65),(R Z4876 u42 42),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,Z6075,Z1430,Z1430⟩,⟨(R u113 Z2532 113),Z6984,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3456⟩,⟨⟨Z683,(R Z5070 u84 84),Z683,Z683⟩,⟨(R Z1657 u88 88),(R Z6394 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2846 127),(R Z7313 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3724⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5291 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2009,Z6706,Z2009,Z2009⟩,⟨(R u127 Z3051 127),(R Z7537 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4080⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z4733,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1315 90),(R Z5845 u42 42),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2319,Z6850,Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z7791,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z507 u66 66),Z4919,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1495,Z6139,Z1495,Z1495⟩,⟨(R u113 Z2634 113),Z7020,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3545⟩,⟨⟨Z711,Z5140,Z711,Z711⟩,⟨(R Z1815 u100 100),Z6470,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2886,Z7369,Z2886,Z2886⟩,Z3828⟩,⟨⟨Z978,Z5432,Z978,Z978⟩,⟨(R u36 Z2037 36),(R Z6734 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u108 Z3107 108),(R Z7565 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4360,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1110 86),Z5506,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2116,Z6786,Z2116,Z2116⟩,⟨(R u127 Z3165 127),Z7640,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z375,(R Z4769 u84 84),Z375,Z375⟩,⟨Z1344,Z5982,Z1344,Z1344⟩,⟨Z2358,Z6881,Z2358,Z2358⟩,⟨(R u127 Z3297 127),Z7850,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4988,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u90 Z1539 90),(R Z6294 u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2727 113),(R Z7092 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3620⟩,⟨⟨(R u79 Z743 79),(R Z5221 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z6587,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),Z7486,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4524,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1177 u88 88),Z5662,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2187 u98 98),(R Z6805 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3210,Z7683,Z3210,Z3210⟩⟩,⟨⟨(R Z404 u88 88),Z4811,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1400,Z6031,Z1400,Z1400⟩,⟨(R u112 (R u108 Z2491 108) 112),(R Z6953 u88 88),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3415⟩,⟨⟨(R u79 Z646 79),(R Z5041 u42 42),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,(R Z6354 u88 88),Z1606,Z1606⟩,⟨(R u86 Z2788 86),Z7151,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3686⟩,⟨⟨(R u79 Z785 79),(R Z5260 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6643,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u90 Z3004 90),(R Z7511 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4668 u42 42),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1206 u22 22),Z5751,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6827,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u63 Z3232 63),Z7728,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,(R Z4884 u42 42),Z459,Z459⟩,⟨Z1439,Z6087,Z1439,Z1439⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6990,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3464⟩,⟨⟨Z691,Z5091,Z691,Z691⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨(R u127 Z2852 127),Z7334,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩,⟨⟨Z960,(R (R Z5296 u42 42) u84 84),Z960,Z960⟩,⟨Z2016,(R Z6717 u88 88),Z2016,Z2016⟩,⟨(R u127 Z3062 127),(R Z7544 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4104⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4739,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1321 90),Z5854,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2328,Z6855,Z2328,Z2328⟩,⟨(R u127 Z3259 127),Z7795,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4925 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,Z6163,Z1500,Z1500⟩,⟨Z2647,Z7033,Z2647,Z2647⟩,Z3559⟩,⟨⟨Z717,Z5147,Z717,Z717⟩,⟨(R u36 (R u34 Z1822 34) 36),Z6486,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨Z2897,Z7381,Z2897,Z2897⟩,Z3832⟩,⟨⟨Z988,Z5451,Z988,Z988⟩,⟨(R u38 Z2046 38),Z6741,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u108 Z3114 108),Z7587,(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4204 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4232 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u22 22),Z5459,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u112 Z2076 112),(R Z6765 u88 88),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3124,Z7609,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),Z4746,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1326 90),Z5947,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2339,Z6862,Z2339,Z2339⟩,⟨(R u63 Z3266 63),Z7802,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4932 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1527 90),Z6246,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2669 u50 50),(R Z7068 u88 88),(R Z2669 u50 50),(R Z2669 u50 50)⟩,Z3578⟩,⟨⟨Z722,Z5190,Z722,Z722⟩,⟨(R u36 Z1837 36),Z6499,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2908 u88 88),(R Z7407 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4444 u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5601 u42 42),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2133,Z6792,Z2133,Z2133⟩,⟨Z3184,Z7656,Z3184,Z3184⟩⟩,⟨⟨Z380,(R (R Z4777 u42 42) u84 84),Z380,Z380⟩,⟨Z1375,Z6003,Z1375,Z1375⟩,⟨Z2380,Z6894,Z2380,Z2380⟩,Z3320⟩,⟨⟨(R u108 Z606 108),Z5001,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6315,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2739 113),Z7111,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3651⟩,⟨⟨(R u79 Z749 79),(R Z5241 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6602,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u113 Z2958 113),(R Z7497 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z4548,(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z1188,(R Z5725 u42 42),Z1188,Z1188⟩,⟨(R u108 Z2217 108),Z6812,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3217,Z7698,Z3217,Z3217⟩⟩,⟨⟨(R u1 Z426 1),Z4848,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,Z6050,Z1411,Z1411⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6973,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3434⟩,⟨⟨(R u79 Z658 79),(R Z5060 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1630,(R Z6371 u88 88),Z1630,Z1630⟩,⟨(R u63 Z2815 63),Z7170,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3704⟩,⟨⟨(R u79 Z790 79),(R Z5266 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1998,Z6667,Z1998,Z1998⟩,⟨(R u63 Z3024 63),(R Z7518 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4044⟩⟩,⟨⟨⟨Z247,Z4692,Z247,Z247⟩,⟨(R u90 Z1264 90),(R Z5821 u42 42),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6833,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3241 63),Z7773,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4901,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1464,Z6098,Z1464,Z1464⟩,⟨(R u49 Z2610 49),Z7007,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3505⟩,⟨⟨Z704,Z5116,Z704,Z704⟩,⟨Z1808,Z6446,Z1808,Z1808⟩,⟨Z2875,Z7344,Z2875,Z2875⟩,Z3771⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5302 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2028 u111 111),Z6723,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z3092 u44 44),(R Z7551 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4252 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1053 86),(R Z5481 u42 42),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2096,Z6772,Z2096,Z2096⟩,⟨(R u127 Z3151 127),Z7629,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4751 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5967,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R Z2343 u111 111),Z6870,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3273 63),Z7816,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z562,Z4955,Z562,Z562⟩,⟨(R u90 Z1532 90),Z6267,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z7078,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3613⟩,⟨⟨(R u15 Z730 15),(R Z5210 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1879 38),Z6510,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2912,Z7427,Z2912,Z2912⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,(R Z5636 u42 42),Z1130,Z1130⟩,⟨(R u108 Z2165 108),(R Z6797 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3195,Z7663,Z3195,Z3195⟩⟩,⟨⟨Z392,(R Z4782 u84 84),Z392,Z392⟩,⟨Z1388,Z6019,Z1388,Z1388⟩,⟨(R u112 Z2387 112),Z6920,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3392⟩,⟨⟨(R u108 Z611 108),Z5011,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6338,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,Z7121,Z2750,Z2750⟩,Z3661⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5247 u84 84),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u38 Z1933 38),Z6618,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z2990 u26 26) u42 42) u50 50),(R Z7503 u88 88),(R (R (R Z2990 u26 26) u42 42) u50 50),(R (R (R Z2990 u26 26) u42 42) u50 50)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1192,(R Z5733 u42 42),Z1192,Z1192⟩,⟨(R u108 Z2224 108),Z6817,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3223,Z7705,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z441 65),Z4856,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1421 90),Z6067,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R u49 (R Z2524 u33 33) 49) u50 50),Z6979,(R (R u49 (R Z2524 u33 33) 49) u50 50),(R (R u49 (R Z2524 u33 33) 49) u50 50)⟩,Z3451⟩,⟨⟨Z671,(R (R Z5066 u42 42) u84 84),Z671,Z671⟩,⟨(R Z1654 u88 88),(R Z6386 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2837 127),(R Z7307 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3719⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5287 u84 84),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2004,Z6699,Z2004,Z2004⟩,⟨(R u127 Z3045 127),(R Z7531 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4064⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4724,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1271 90),Z5826,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2304,Z6838,Z2304,Z2304⟩,⟨(R u127 Z3249 127),Z7780,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4909,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1491,(R Z6114 u88 88),Z1491,Z1491⟩,⟨(R u113 Z2624 113),Z7014,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3524⟩,⟨⟨Z708,(R Z5131 u42 42),Z708,Z708⟩,⟨(R Z1812 u100 100),Z6463,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2883,Z7350,Z2883,Z2883⟩,Z3814⟩,⟨⟨Z975,(R Z5310 u84 84),Z975,Z975⟩,⟨(R u38 Z2033 38),Z6728,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u108 Z3100 108),(R Z7562 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R Z4164 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4340,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5492 u42 42),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6782,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u127 Z3162 127),Z7635,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z366,(R Z4761 u42 42),Z366,Z366⟩,⟨(R u90 Z1337 90),(R Z5975 u88 88),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2348,Z6878,Z2348,Z2348⟩,⟨(R u127 Z3294 127),Z7831,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4979,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1536,Z6287,Z1536,Z1536⟩,⟨(R u49 Z2706 49),(R Z7086 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨(R u15 Z737 15),(R Z5216 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1912,Z6526,Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z7460,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4496,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1154,Z5657,Z1154,Z1154⟩,⟨Z2172,(R Z6802 u88 88),Z2172,Z2172⟩,⟨Z3201,Z7670,Z3201,Z3201⟩⟩,⟨⟨Z401,(R Z4806 u42 42),Z401,Z401⟩,⟨Z1393,Z6026,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6948 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3397⟩,⟨⟨(R u15 Z622 15),(R Z5037 u42 42),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6346,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2775 u22 22) u50 50),Z7142,(R (R Z2775 u22 22) u50 50),(R (R Z2775 u22 22) u50 50)⟩,Z3682⟩,⟨⟨(R u15 Z763 15),(R Z5255 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z6627,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨Z2997,(R Z7508 u88 88),Z2997,Z2997⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4652 u42 42),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1202,Z5740,Z1202,Z1202⟩,⟨(R u108 Z2271 108),Z6822,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3227,Z7715,Z3227,Z3227⟩⟩,⟨⟨(R u65 Z450 65),Z4877,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1432 90),Z6078,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2534 113),Z6985,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨Z688,(R Z5071 u84 84),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6398 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2847 127),(R Z7317 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩,⟨⟨Z917,(R (R Z5292 u42 42) u84 84),Z917,Z917⟩,⟨Z2010,Z6711,Z2010,Z2010⟩,⟨(R u127 Z3056 127),(R Z7538 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4092⟩⟩,⟨⟨⟨Z300,(R Z4734 u84 84),Z300,Z300⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5846 u42 42),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2321,Z6852,Z2321,Z2321⟩,⟨(R u127 Z3254 127),Z7792,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z4920,Z512,Z512⟩,⟨Z1496,Z6143,Z1496,Z1496⟩,⟨(R u113 Z2635 113),Z7021,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3547⟩,⟨⟨Z712,(R Z5141 u42 42),Z712,Z712⟩,⟨Z1817,Z6479,Z1817,Z1817⟩,⟨Z2888,Z7370,Z2888,Z2888⟩,Z3829⟩,⟨⟨Z979,(R Z5436 u42 42),Z979,Z979⟩,⟨Z2040,Z6735,Z2040,Z2040⟩,⟨(R u108 Z3109 108),(R Z7566 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4364,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1111 86),Z5507,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2119,Z6787,Z2119,Z2119⟩,⟨(R u127 Z3166 127),Z7641,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z376,(R Z4771 u84 84),Z376,Z376⟩,⟨Z1345,Z5986,Z1345,Z1345⟩,⟨(R u38 Z2368 38),Z6882,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7852,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4989,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u86 Z1540 86),Z6298,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2731 113),(R Z7094 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3644⟩,⟨⟨(R u79 Z744 79),(R Z5235 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z6590,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),Z7487,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4528 u42 42),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1179 u88 88),(R Z5690 u42 42),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z6807,Z2189,Z2189⟩,⟨Z3211,Z7684,Z3211,Z3211⟩⟩,⟨⟨(R Z405 u88 88),Z4812,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1401,Z6038,Z1401,Z1401⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z6955 u88 88),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3417⟩,⟨⟨(R u79 Z647 79),Z5054,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1617,(R Z6358 u88 88),Z1617,Z1617⟩,⟨(R u86 Z2794 86),Z7155,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3688⟩,⟨⟨(R u79 Z786 79),(R (R Z5261 u42 42) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1948 38),Z6647,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u90 Z3007 90),(R Z7513 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R Z4024 u42 42)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4672 u42 42),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z5752,Z1235,Z1235⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6828,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u63 Z3233 63),Z7730,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R Z4886 u42 42),(R (R (R Z483 u2 2) u26 26) u42 42),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,⟨(R Z1445 u84 84),Z6090,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2594,Z7001,Z2594,Z2594⟩,Z3465⟩,⟨⟨Z694,(R Z5095 u42 42),Z694,Z694⟩,⟨(R u36 Z1770 36),Z6423,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2855,Z7336,Z2855,Z2855⟩,Z3741⟩,⟨⟨Z961,(R (R Z5297 u42 42) u84 84),Z961,Z961⟩,⟨Z2019,Z6718,Z2019,Z2019⟩,⟨(R u127 Z3063 127),(R Z7546 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4112⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4740,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5872,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2329,Z6856,Z2329,Z2329⟩,⟨(R u127 Z3261 127),Z7796,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4926 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1503,Z6166,Z1503,Z1503⟩,⟨(R u36 Z2664 36),Z7034,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3560⟩,⟨⟨Z718,(R Z5165 u42 42),Z718,Z718⟩,⟨(R u36 Z1828 36),Z6487,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2899,Z7392,Z2899,Z2899⟩,Z3842⟩,⟨⟨Z989,Z5453,Z989,Z989⟩,⟨(R u36 Z2049 36),Z6744,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3115,Z7597,Z3115,Z3115⟩,(R Z4208 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),(R Z4236 u84 84),(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R Z1048 u22 22),Z5461,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6767,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3127 63),Z7615,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4748,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5955,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2340,Z6866,Z2340,Z2340⟩,⟨(R u63 Z3268 63),Z7812,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4934 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1528 86),Z6250,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2678,Z7074,Z2678,Z2678⟩,Z3589⟩,⟨⟨Z723,Z5191,Z723,Z723⟩,⟨(R (R u36 Z1843 36) u44 44),Z6503,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2909 u88 88),(R Z7408 u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4452,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1122 86),Z5606,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2134,(R Z6793 u88 88),Z2134,Z2134⟩,⟨Z3188,Z7657,Z3188,Z3188⟩⟩,⟨⟨Z383,(R Z4778 u84 84),Z383,Z383⟩,⟨Z1376,Z6007,Z1376,Z1376⟩,⟨Z2381,Z6897,Z2381,Z2381⟩,Z3323⟩,⟨⟨(R u108 Z607 108),(R Z5005 u42 42),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u90 Z1545 90),Z6319,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2743 113),Z7114,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3652⟩,⟨⟨(R u79 Z751 79),(R Z5244 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6603,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨Z2961,(R Z7498 u88 88),Z2961,Z2961⟩,Z3884⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z4552,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨Z1189,Z5729,Z1189,Z1189⟩,⟨(R u108 Z2218 108),Z6814,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3220,Z7702,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z434 65),Z4851,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z6054,Z1412,Z1412⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6974,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3436⟩,⟨⟨(R u79 Z659 79),(R Z5061 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1631,(R Z6374 u88 88),Z1631,Z1631⟩,⟨(R u63 Z2821 63),Z7171,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3706⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5267 u84 84),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1999,Z6691,Z1999,Z1999⟩,⟨(R u63 Z3025 63),(R Z7519 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4048⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4700,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u90 Z1265 90),(R Z5822 u42 42),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2295,Z6835,Z2295,Z2295⟩,⟨(R u63 Z3242 63),Z7774,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4902,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1470,Z6099,Z1470,Z1470⟩,⟨(R u113 Z2621 113),Z7009,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3510⟩,⟨⟨Z705,(R Z5120 u42 42),Z705,Z705⟩,⟨Z1809,Z6450,Z1809,Z1809⟩,⟨Z2878,Z7345,Z2878,Z2878⟩,Z3773⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5304 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2029 u111 111),Z6724,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3094 u44 44),(R Z7553 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4320,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1057 86),Z5485,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6775,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u127 Z3152 127),Z7630,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z349,Z4753,Z349,Z349⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5970,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R Z2344 u111 111),Z6871,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3291 127),Z7827,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z565,(R Z4959 u42 42),Z565,Z565⟩,⟨(R u90 Z1533 90),Z6279,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z7081,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3614⟩,⟨⟨(R u15 Z731 15),(R Z5211 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1880 38),Z6518,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2920 49),Z7436,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩⟩,⟨⟨⟨Z139,Z4484,Z139,Z139⟩,⟨Z1133,Z5650,Z1133,Z1133⟩,⟨(R u108 Z2166 108),(R Z6798 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3196,Z7664,Z3196,Z3196⟩⟩,⟨⟨Z394,(R Z4783 u84 84),Z394,Z394⟩,⟨Z1389,Z6022,Z1389,Z1389⟩,⟨(R u112 Z2390 112),Z6928,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3393⟩,⟨⟨Z612,(R Z5029 u42 42),Z612,Z612⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6339,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,Z7124,Z2753,Z2753⟩,Z3665⟩,⟨⟨(R u15 Z759 15),(R (R Z5251 u42 42) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1934 38),Z6619,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R (R Z2991 u26 26) u42 42) u50 50),(R Z7504 u88 88),(R (R (R Z2991 u26 26) u42 42) u50 50),(R (R (R Z2991 u26 26) u42 42) u50 50)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4640,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1199,(R Z5735 u42 42),Z1199,Z1199⟩,⟨(R u108 Z2225 108),Z6818,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3224,Z7708,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z446 65),Z4857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1423 90),Z6070,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2530 113),Z6980,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨Z677,(R Z5067 u84 84),Z677,Z677⟩,⟨Z1655,(R Z6387 u88 88),Z1655,Z1655⟩,⟨(R u127 Z2840 127),(R Z7308 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5289 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2006,Z6702,Z2006,Z2006⟩,⟨(R u127 Z3049 127),(R Z7532 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4072⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4728,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1277,(R Z5840 u42 42),Z1277,Z1277⟩,⟨Z2312,Z6848,Z2312,Z2312⟩,⟨(R u127 Z3250 127),Z7781,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4910,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1492,Z6122,Z1492,Z1492⟩,⟨(R u113 Z2632 113),Z7018,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3525⟩,⟨⟨Z709,Z5135,Z709,Z709⟩,⟨(R Z1813 u100 100),Z6466,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2884,Z7367,Z2884,Z2884⟩,Z3823⟩,⟨⟨Z976,(R Z5311 u84 84),Z976,Z976⟩,⟨(R u38 Z2034 38),Z6729,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u108 Z3105 108),(R Z7563 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4344 u42 42),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5493 u42 42),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z2109 u33 33),Z6784,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3163 127),Z7636,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z369,Z4765,Z369,Z369⟩,⟨Z1341,Z5978,Z1341,Z1341⟩,⟨(R u38 Z2356 38),Z6879,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3295 127),Z7838,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4980,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6290,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2707 49),(R Z7088 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨(R u15 Z741 15),(R Z5219 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z6530,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),Z7471,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩⟩,⟨⟨⟨Z158,Z4504,Z158,Z158⟩,⟨Z1167,Z5660,Z1167,Z1167⟩,⟨(R u108 Z2174 108),(R Z6803 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3208,Z7671,Z3208,Z3208⟩⟩,⟨⟨(R Z402 u88 88),Z4807,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1394,Z6027,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6951 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3399⟩,⟨⟨(R u15 Z634 15),(R Z5039 u42 42),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6347,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2781,Z7143,Z2781,Z2781⟩,Z3683⟩,⟨⟨(R u15 Z764 15),(R Z5256 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z6631,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u90 Z2998 90),(R Z7509 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4656 u42 42),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1204 u22 22),Z5745,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u108 Z2272 108),Z6825,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3228,Z7716,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z452 65),Z4880,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1433 90),Z6079,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2535 113),Z6988,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3460⟩,⟨⟨Z689,(R Z5072 u84 84),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6399 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2849 127),(R Z7319 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩,⟨⟨Z922,(R (R Z5293 u42 42) u84 84),Z922,Z922⟩,⟨Z2013,Z6713,Z2013,Z2013⟩,⟨(R u127 Z3057 127),(R Z7539 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4096 u42 42)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4736,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1317 90),(R Z5850 u42 42),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2326,Z6853,Z2326,Z2326⟩,⟨(R u127 Z3256 127),Z7793,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4922 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,Z6155,Z1497,Z1497⟩,⟨(R u113 Z2636 113),Z7031,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3553⟩,⟨⟨Z713,Z5145,Z713,Z713⟩,⟨(R u36 (R u34 Z1819 34) 36),Z6482,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨Z2891,Z7374,Z2891,Z2891⟩,Z3830⟩,⟨⟨Z980,Z5443,Z980,Z980⟩,⟨(R u38 (R u36 Z2042 36) 38),Z6737,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R u108 Z3111 108),Z7577,(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4368,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1112 86),Z5508,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2128,Z6789,Z2128,Z2128⟩,⟨Z3175,Z7642,Z3175,Z3175⟩⟩,⟨⟨Z377,(R Z4772 u84 84),Z377,Z377⟩,⟨Z1364,Z5994,Z1364,Z1364⟩,⟨(R u112 Z2375 112),Z6883,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u108 Z601 108),Z4990,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u86 Z1541 86),Z6302,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2732 113),Z7098,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3645⟩,⟨⟨(R u79 Z745 79),(R Z5236 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z6591,Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z7489 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩⟩,⟨⟨⟨Z172,Z4532,Z172,Z172⟩,⟨(R Z1180 u88 88),(R Z5692 u42 42),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2205,Z6809,Z2205,Z2205⟩,⟨Z3214,Z7685,Z3214,Z3214⟩⟩,⟨⟨(R u1 Z411 1),Z4827,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1402,Z6042,Z1402,Z1402⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6956 u88 88),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3418⟩,⟨⟨(R u79 Z648 79),Z5055,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1627,(R Z6366 u88 88),Z1627,Z1627⟩,⟨(R (R Z2800 u102 102) u114 114),Z7157,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3697⟩,⟨⟨(R u79 Z787 79),(R Z5262 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z6651,Z1977,Z1977⟩,⟨(R u90 Z3010 90),(R Z7514 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4676,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1259 u26 26),(R Z5817 u42 42),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6830,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u63 Z3234 63),Z7731,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),(R Z4887 u42 42),(R (R (R Z484 u2 2) u26 26) u42 42),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,⟨Z1447,Z6091,Z1447,Z1447⟩,⟨(R u49 Z2597 49),Z7002,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨Z695,Z5099,Z695,Z695⟩,⟨(R u36 Z1773 36),Z6435,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2859,Z7339,Z2859,Z2859⟩,Z3756⟩,⟨⟨Z962,(R Z5298 u84 84),Z962,Z962⟩,⟨(R Z2024 u111 111),Z6719,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3068,(R Z7548 u88 88),Z3068,Z3068⟩,Z4116⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4743,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5875,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2330,Z6859,Z2330,Z2330⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7799,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4929 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1504,Z6234,Z1504,Z1504⟩,⟨Z2665,(R Z7054 u88 88),Z2665,Z2665⟩,Z3561⟩,⟨⟨Z719,(R Z5173 u42 42),Z719,Z719⟩,⟨(R u36 (R u34 Z1830 34) 36),Z6490,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨Z2902,Z7393,Z2902,Z2902⟩,Z3847⟩,⟨⟨Z990,Z5456,Z990,Z990⟩,⟨(R u112 Z2064 112),Z6745,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u108 Z3116 108),Z7598,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4212 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29205 ok29205)
